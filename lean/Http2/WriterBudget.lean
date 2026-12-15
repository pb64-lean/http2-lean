module

public import Std.Sync.Mutex

public section

namespace Http2

/-- Bounds include the item currently owned by the socket writer, not merely
items still in the FIFO. Admission never waits under a protocol-state lock. -/
structure WriterLimits where
  maxBytes : Nat := 8 * 1024 * 1024
  maxItems : Nat := 1024
  deriving Inhabited, BEq, Repr

structure WriterStats where
  bytes : Nat := 0
  items : Nat := 0
  peakBytes : Nat := 0
  peakItems : Nat := 0
  rejected : Nat := 0
  closed : Bool := false
  deriving Inhabited, BEq, Repr

def WriterLimits.validate (limits : WriterLimits) : IO Unit :=
  unless limits.maxBytes > 0 && limits.maxItems > 0 do
    throw (IO.userError "writer bounds must be positive")

/-- Shared bounded admission for plaintext, HTTP/2 and sealed-record writers.
Each successfully admitted item must be released exactly once by its owner. -/
structure WriterBudget where
  private mk ::
  limits : WriterLimits
  private state : Std.Mutex WriterStats

def WriterBudget.create (limits : WriterLimits := {}) : IO WriterBudget := do
  limits.validate
  pure ⟨limits, ← Std.Mutex.new {}⟩

def WriterBudget.reserve (budget : WriterBudget) (bytes : Nat) : BaseIO Bool :=
  budget.state.atomically do
    let state ← get
    if state.closed || state.items ≥ budget.limits.maxItems ||
        state.bytes + bytes > budget.limits.maxBytes then
      set { state with rejected := state.rejected + 1 }
      pure false
    else
      let bytes := state.bytes + bytes
      let items := state.items + 1
      set { state with
        bytes
        items
        peakBytes := max state.peakBytes bytes
        peakItems := max state.peakItems items }
      pure true

def WriterBudget.release (budget : WriterBudget) (bytes : Nat) : BaseIO Unit :=
  budget.state.atomically do
    modify fun state => { state with bytes := state.bytes - bytes, items := state.items - 1 }

def WriterBudget.close (budget : WriterBudget) : BaseIO Unit :=
  budget.state.atomically do modify fun state => { state with closed := true }

def WriterBudget.snapshot (budget : WriterBudget) : BaseIO WriterStats :=
  budget.state.atomically get

private structure PendingWrite where
  id : Nat
  promise : IO.Promise (Except IO.Error Unit)
  result? : Option (Except IO.Error Unit) := none

private structure CompletionState where
  nextId : Nat := 0
  pending : Array PendingWrite := #[]
  failure : Option IO.Error := none

/-- Completion ownership is independent of the writer continuation: cancellation
or a stalled native send cannot strand a queued caller's acknowledgement. Queue
admission must be reserved before registration, bounding this registry as well. -/
structure WriterCompletions where
  private mk ::
  private state : Std.Mutex CompletionState

def WriterCompletions.create : BaseIO WriterCompletions := do
  pure ⟨← Std.Mutex.new {}⟩

def WriterCompletions.register (owner : WriterCompletions)
    (promise : IO.Promise (Except IO.Error Unit)) : BaseIO (Except IO.Error Nat) :=
  owner.state.atomically do
    let state ← get
    match state.failure with
    | some error => pure (.error error)
    | none =>
      let id := state.nextId
      set { state with nextId := id + 1, pending := state.pending.push { id, promise } }
      pure (.ok id)

/-- Decide under the lock, but keep the decision visible until publication.
`resolve` can run synchronous listeners that re-enter this registry. A racing
publisher can safely resolve the same promise with the same result. -/
def WriterCompletions.settle (owner : WriterCompletions) (id : Nat)
    (result : Except IO.Error Unit) : BaseIO Unit := do
  let some (promise, outcome) ← owner.state.atomically do
    let state ← get
    let some i := state.pending.findFinIdx? (·.id == id) | return none
    let entry := state.pending[i]
    let outcome := entry.result?.getD (state.failure.elim result Except.error)
    set { state with pending := state.pending.set i { entry with result? := some outcome } }
    return some (entry.promise, outcome)
    | return
  promise.resolve outcome
  owner.state.atomically do
    modify fun state => { state with pending := state.pending.filter (·.id != id) }

def WriterCompletions.fail (owner : WriterCompletions) (error : IO.Error) : BaseIO Unit := do
  let (pending, error) ← owner.state.atomically do
    let state ← get
    let error := state.failure.getD error
    set { state with failure := some error }
    pure (state.pending, error)
  for entry in pending do
    entry.promise.resolve (entry.result?.getD (.error error))
  -- Failure closed registration before the snapshot, so it covered every ACK.
  owner.state.atomically do modify fun state => { state with pending := #[] }

def WriterCompletions.pendingCount (owner : WriterCompletions) : BaseIO Nat :=
  owner.state.atomically do pure (← get).pending.size

end Http2
