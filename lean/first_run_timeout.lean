import Std

set_option warningAsError true

namespace ReductionBounds.FirstRunTimeout

/-- Service state when the call arrives. Time is measured in work ticks.
A busy slot supplies one work unit per tick. The holder releases the slot
on completion, queued jobs are served in FIFO order, and admission and reply
delivery take no additional time. The run describes eventual completion;
a deadline is checked against that run without modelling cancellation. -/
structure ArrivalState where
  remaining : Nat
  queued : List Nat

/-- The caller performs local work at the same unit rate before making its
blocking call. Its clock starts at zero and ends on receiving the reply. -/
structure Operation where
  localWork : Nat
  serviceWork : Nat

structure Trace where
  predecessorReleases : List Nat
  grantedAt : Nat
  repliedAt : Nat

/-- Run the pending queue and then the target. The initial availability time
includes any work remaining in the occupied slot. Later arrivals cannot
overtake the target and do not affect this trace. -/
def runFIFO (targetWork : Nat) (availableAt : Nat) : List Nat → Trace
  | [] => ⟨[], availableAt, availableAt + targetWork⟩
  | work :: rest =>
    let releasedAt := availableAt + work
    let tail := runFIFO targetWork releasedAt rest
    { tail with predecessorReleases := releasedAt :: tail.predecessorReleases }

theorem grantTime (targetWork availableAt : Nat) (queued : List Nat) :
    (runFIFO targetWork availableAt queued).grantedAt = availableAt + queued.sum := by
  induction queued generalizing availableAt with
  | nil => simp [runFIFO]
  | cons work rest ih => simp [runFIFO, ih, Nat.add_assoc]

theorem replyTime (targetWork availableAt : Nat) (queued : List Nat) :
    (runFIFO targetWork availableAt queued).repliedAt =
      availableAt + queued.sum + targetWork := by
  induction queued generalizing availableAt with
  | nil => simp [runFIFO]
  | cons work rest ih => simp [runFIFO, ih, Nat.add_assoc]

theorem recordsEveryPredecessor (targetWork availableAt : Nat) (queued : List Nat) :
    (runFIFO targetWork availableAt queued).predecessorReleases.length = queued.length := by
  induction queued generalizing availableAt with
  | nil => rfl
  | cons work rest ih => simp [runFIFO, ih]

theorem noOvertaking (targetWork availableAt : Nat) (queued : List Nat) (release : Nat)
    (recorded : release ∈ (runFIFO targetWork availableAt queued).predecessorReleases) :
    release ≤ (runFIFO targetWork availableAt queued).grantedAt := by
  induction queued generalizing availableAt with
  | nil => simp [runFIFO] at recorded
  | cons work rest ih =>
    simp only [runFIFO, List.mem_cons] at recorded ⊢
    rcases recorded with same | earlier
    · rw [same, grantTime]
      exact Nat.le_add_right _ _
    · exact ih (availableAt + work) earlier

/-- Check the service from arrival, with separate allowances for work in the
occupied slot, the queued prefix, and the target itself. -/
theorem serviceBound (state : ArrivalState) (targetWork residualLimit queueLimit targetLimit : Nat)
    (residual : state.remaining ≤ residualLimit)
    (pending : state.queued.sum ≤ queueLimit)
    (target : targetWork ≤ targetLimit) :
    (runFIFO targetWork state.remaining state.queued).repliedAt ≤
      residualLimit + queueLimit + targetLimit := by
  rw [replyTime]
  exact Nat.add_le_add (Nat.add_le_add residual pending) target

def runOperation (operation : Operation) (state : ArrivalState) : Trace :=
  runFIFO operation.serviceWork (operation.localWork + state.remaining) state.queued

theorem operationBound (operation : Operation) (state : ArrivalState)
    (localLimit residualLimit queueLimit targetLimit : Nat)
    (localBound : operation.localWork ≤ localLimit)
    (residual : state.remaining ≤ residualLimit)
    (pending : state.queued.sum ≤ queueLimit)
    (target : operation.serviceWork ≤ targetLimit) :
    (runOperation operation state).repliedAt ≤
      localLimit + (residualLimit + queueLimit + targetLimit) := by
  have service :=
    serviceBound state operation.serviceWork residualLimit queueLimit targetLimit
      residual pending target
  rw [replyTime] at service
  simpa [runOperation, replyTime, Nat.add_assoc] using Nat.add_le_add localBound service

def repliedBy (trace : Trace) (deadline : Nat) : Prop :=
  trace.repliedAt ≤ deadline

def referenceOperation : Operation := ⟨2, 2⟩
def firstRun : ArrivalState := ⟨4, []⟩
def laterRun : ArrivalState := ⟨0, []⟩

theorem firstRunCompletion : (runOperation referenceOperation firstRun).repliedAt = 8 := rfl

theorem laterRunCompletion : (runOperation referenceOperation laterRun).repliedAt = 4 := rfl

theorem firstRunMissesSix : ¬ repliedBy (runOperation referenceOperation firstRun) 6 := by
  rw [repliedBy, firstRunCompletion]
  decide

theorem laterRunMeetsSix : repliedBy (runOperation referenceOperation laterRun) 6 := by
  rw [repliedBy, laterRunCompletion]
  decide

end ReductionBounds.FirstRunTimeout
