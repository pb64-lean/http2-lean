import Http2.Client
import Http2.Server

open Std.Async

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def failed (ack : IO.Promise (Except IO.Error Unit)) : IO Unit := do
  check (← IO.hasFinished ack.result?) "acknowledgement stranded"
  match ack.result?.get with
  | some (.error _) => pure ()
  | _ => throw (IO.userError "failed write acknowledged as success")

private partial def drainPeer (peer : TCP.Socket.Client) : Async Unit := do
  match ← peer.recv? 65536 with
  | none => pure ()
  | some _ => drainPeer peer

private def finishFixture (connection : Http2.Client.Connection)
    (peer : TCP.Socket.Client) : IO Unit := do
  -- Bounded close may leave the intentionally stalled native send pending.
  -- Reading through FIN releases it before the test process exits.
  let draining ← Async.toIO (drainPeer peer)
  for _ in [:5000] do
    if (← IO.hasFinished draining) && (← Http2.Client.backgroundTasksFinished connection) then break
    IO.sleep 1
  unless ← IO.hasFinished draining do
    IO.cancel draining
    throw (IO.userError "HTTP/2 fixture peer did not reach EOF")
  (Async.ofAsyncTask draining).block
  check (← Http2.Client.backgroundTasksFinished connection) "HTTP/2 fixture retained background tasks"

private def serverWriter (mode : Nat) : IO Unit := do
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let calls ← Std.Mutex.new (0 : Nat)
  let probe ← Http2.Server.TestSupport.startWriter (fun _ => do
    calls.atomically (modify (· + 1))
    entered.resolve ()
    discard <| Async.ofTask release.result?
    if mode == 2 then throw (IO.userError "injected transport failure")) { maxBytes := 10, maxItems := 3 }
  let .ok first ← probe.enqueue ⟨#[1, 2, 3, 4, 5]⟩ | throw (IO.userError "first server write")
  discard <| IO.wait entered.result?
  let .ok second ← probe.enqueue ⟨#[6, 7, 8, 9, 10]⟩ | throw (IO.userError "second server write")
  check (!(← IO.hasFinished first.result?) && !(← IO.hasFinished second.result?)) "queue admission is not socket completion"
  check ((← probe.stats).items == 2 && (← probe.stats).bytes == 10) "in-flight write not charged"
  if mode == 0 then
    check (!(← probe.enqueue ⟨#[11]⟩).isOk) "overflow accepted"
  else if mode == 1 then probe.stop
  else
    release.resolve ()
    discard <| IO.wait first.result?
    discard <| IO.wait second.result?
  failed first
  failed second
  check ((← probe.stats).closed && (← probe.stats).items ≤ 1) "queued buffers not discarded on failure"
  release.resolve ()
  probe.join.block
  check ((← calls.atomically get) == 1) "failed queued bytes reached transport"
  check ((← probe.stats).items == 0 && (← probe.stats).bytes == 0) "completed writer budget not reclaimed"

private def tlsWriter (mode : Nat) : IO Unit := do
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let calls ← Std.Mutex.new (0 : Nat)
  let probe ← Http2.Tls.TestSupport.startWriter (fun _ => do
    calls.atomically (modify (· + 1))
    entered.resolve ()
    discard <| Async.ofTask release.result?
    if mode == 2 then throw (IO.userError "injected TLS transport failure")) { maxBytes := 10, maxItems := 3 }
  let first ← Async.toIO (← probe.enqueue ⟨#[1, 2, 3, 4, 5]⟩)
  discard <| IO.wait entered.result?
  let second ← Async.toIO (← probe.enqueue ⟨#[6, 7, 8, 9, 10]⟩)
  check ((← probe.stats).items == 2 && (← probe.stats).bytes == 10) "TLS in-flight accounting"
  if mode == 0 then
    let rejected ← try discard <| probe.enqueue ⟨#[11]⟩; pure false catch _ => pure true
    check rejected "TLS overflow accepted"
  else if mode == 1 then probe.stop
  else release.resolve ()
  let firstResult ← IO.wait first
  let secondResult ← IO.wait second
  check (!firstResult.isOk && !secondResult.isOk) "TLS sequence acknowledgement not failed"
  release.resolve ()
  probe.join.block
  check ((← calls.atomically get) == 1) "failed TLS queued bytes reached transport"

private def actualClient (overflow : Bool) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  listener.listen 1
  let accepted ← Async.toIO listener.accept
  let connection ← Http2.Client.connect {
    address := ← listener.getSockName
    writerLimits := { maxBytes := 32 * 1024 * 1024, maxItems := 2 } }
  let peer ← (Async.ofAsyncTask accepted).block
  let some preface ← (peer.recv? 4096).block | throw (IO.userError "client preface missing")
  check (!preface.isEmpty) "empty client preface"
  -- A byte observed at the peer proves the real socket writer has taken the
  -- item. The unread 16MiB remainder exceeds normal kernel TCP send buffers.
  let .ok first ← Http2.Client.TestSupport.enqueueAcknowledged connection
      ⟨Array.replicate (16 * 1024 * 1024) 42⟩ | throw (IO.userError "first client write")
  let some _ ← (peer.recv? 1).block | throw (IO.userError "client writer never sent")
  check (!(← IO.hasFinished first.result?)) "fixture did not stall native writer"
  let .ok second ← Http2.Client.TestSupport.enqueueAcknowledged connection ⟨#[7]⟩
    | throw (IO.userError "second client write")
  check ((← connection.writerStats).items == 2) "real writer must charge in-flight item"
  if overflow then
    check (!(← Http2.Client.TestSupport.enqueueAcknowledged connection ⟨#[8]⟩).isOk) "real writer item overflow accepted"
  else (Http2.Client.close connection).block
  failed first
  failed second
  check ((← Http2.Client.TestSupport.pendingAcknowledgements connection) == 0) "real writer completion registry retained tickets"
  check ((← connection.writerStats).peakItems == 2 && (← connection.writerStats).peakBytes ≤ 32 * 1024 * 1024) "real writer exceeded limits"
  (Http2.Client.close connection).block
  finishFixture connection peer
  try peer.shutdown.block catch _ => pure ()

def main : IO Unit := do
  for limits in #[({ maxBytes := 0 } : Http2.WriterLimits), { maxItems := 0 }] do
    let rejected ← try
        discard <| Http2.Server.serveApplications {} { writerLimits := limits }
        pure false
      catch error => pure ((toString error).contains "writer bounds must be positive")
    check rejected "HTTP/2 server invalid limits reached listener"
  for mode in [0:3] do
    serverWriter mode
    tlsWriter mode
  actualClient true
  actualClient false
  IO.println "HTTP/2 and TLS real writer lifecycle tests passed"
