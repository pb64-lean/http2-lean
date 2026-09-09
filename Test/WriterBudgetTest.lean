import Http2.WriterBudget

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

def main : IO Unit := do
  let budget ← Http2.WriterBudget.create { maxBytes := 10, maxItems := 2 }
  check "first reservation" (← budget.reserve 5)
  check "second reservation" (← budget.reserve 5)
  check "byte and item bound" (!(← budget.reserve 1))
  check "in-flight item stays charged" ((← budget.snapshot).bytes == 10)
  budget.release 5
  check "capacity reclaimed on completion" (← budget.reserve 5)
  budget.close
  check "closed admission is sticky" (!(← budget.reserve 0))
  budget.release 5
  budget.release 5
  let snapshot ← budget.snapshot
  check "settled accounting" (snapshot.bytes == 0 && snapshot.items == 0 &&
    snapshot.peakBytes == 10 && snapshot.peakItems == 2 && snapshot.rejected == 2)
  let concurrent ← Http2.WriterBudget.create { maxBytes := 8, maxItems := 4 }
  let tasks ← (List.range 16).mapM fun _ => IO.asTask do
    for _ in [:1000] do
      if ← concurrent.reserve 2 then
        let stats ← concurrent.snapshot
        check "atomic concurrent bounds" (stats.bytes ≤ 8 && stats.items ≤ 4)
        concurrent.release 2
  for task in tasks do
    match task.get with
    | .ok () => pure ()
    | .error error => throw error
  let settled ← concurrent.snapshot
  check "all reservations returned" (settled.bytes == 0 && settled.items == 0)
  check "peak bounds held" (settled.peakBytes ≤ 8 && settled.peakItems ≤ 4)
  let completions ← Http2.WriterCompletions.create
  let first ← IO.Promise.new
  let second ← IO.Promise.new
  let .ok firstId ← completions.register first | throw (IO.userError "first registration")
  let .ok secondId ← completions.register second | throw (IO.userError "second registration")
  completions.settle firstId (.ok ())
  check "completed entry removed" ((← completions.pendingCount) == 1)
  completions.fail (IO.userError "test transport closed")
  check "close settles all completions" ((← completions.pendingCount) == 0)
  completions.settle secondId (.ok ())
  completions.fail (IO.userError "second close")
  match first.result?.get with
  | some (.ok ()) => pure ()
  | _ => throw (IO.userError "successful acknowledgement lost")
  match second.result?.get with
  | some (.error _) => pure ()
  | _ => throw (IO.userError "failed acknowledgement not retained")
  let late ← IO.Promise.new
  match ← completions.register late with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "closed registry admitted work")
  IO.println "writer budgets and completion ownership passed"
