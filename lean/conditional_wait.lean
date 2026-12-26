import Std

set_option warningAsError true

namespace ReductionBounds.ConditionalWait

/-- The symbolic identity of the original OTP `from` pair. Fixture labels such as
`:target` identify trace records and do not stand in for this pair. -/
structure ReplyTo where
  caller : Nat
  reference : Nat
  deriving DecidableEq, Repr

structure Call where
  site : Nat
  server : Nat
  replyTo : ReplyTo
  deriving DecidableEq, Repr

inductive Holder where
  | idle
  | initialization
  | request (replyTo : ReplyTo)
  deriving DecidableEq, Repr

/-- The service state immediately before appending the target at FIFO entry. -/
structure Entry where
  holder : Holder
  queued : List ReplyTo
  deriving DecidableEq, Repr

def Entry.predecessors (entry : Entry) : List ReplyTo :=
  match entry.holder with
  | .request replyTo => replyTo :: entry.queued
  | _ => entry.queued

structure Admissible (call : Call) (entry : Entry) : Prop where
  distinct : entry.predecessors.Nodup
  fresh : call.replyTo ∉ entry.predecessors
  eager : entry.holder = .idle → entry.queued = []

inductive Event where
  | sent (call : Call)
  | waitingForDispatch (call : Call)
  | dispatched (call : Call)
  | waitingForAdmission (call : Call)
  | entered (call : Call)
  | releasedInitialization
  | granted (replyTo : ReplyTo)
  | completed (replyTo : ReplyTo)
  | sentReply (replyTo : ReplyTo)
  | receivedReply (replyTo : ReplyTo)
  | unrelated
  deriving DecidableEq, Repr

inductive BeforeEntry where
  | awaitingDispatch
  | awaitingAdmission

/-- The symbolic prefix distinguishes delivery/dispatch from admission. A wait
event records that progress is still pending; it carries no elapsed duration. -/
inductive Prefix (call : Call) : BeforeEntry → List Event → Prop where
  | send : Prefix call .awaitingDispatch [.sent call]
  | waitDispatch : Prefix call .awaitingDispatch events →
      Prefix call .awaitingDispatch (events ++ [.waitingForDispatch call])
  | dispatch : Prefix call .awaitingDispatch events →
      Prefix call .awaitingAdmission (events ++ [.dispatched call])
  | waitAdmission : Prefix call .awaitingAdmission events →
      Prefix call .awaitingAdmission (events ++ [.waitingForAdmission call])

inductive Phase where
  | initializing (pending : List ReplyTo)
  | ready (pending : List ReplyTo)
  | running (replyTo : ReplyTo) (pending : List ReplyTo)
  | replying (replyTo : ReplyTo) (pending : List ReplyTo)
  | awaitingReply
  | returned
  deriving DecidableEq

def entryPhase (call : Call) (entry : Entry) : Phase :=
  let pending := entry.queued ++ [call.replyTo]
  match entry.holder with
  | .idle => .ready pending
  | .initialization => .initializing pending
  | .request replyTo => .running replyTo pending

/-- A transition of one service, projected onto work up to and including the
target. Later arrivals cannot overtake the target. Unrelated activity preserves
the projection. A reply is sent to the current job's original destination. -/
inductive Step (target : ReplyTo) : Phase → Event → Phase → Prop where
  | release : Step target (.initializing pending) .releasedInitialization (.ready pending)
  | grant : Step target (.ready (job :: pending)) (.granted job) (.running job pending)
  | complete : Step target (.running job pending) (.completed job) (.replying job pending)
  | sendPredecessor (different : job ≠ target) :
      Step target (.replying job pending) (.sentReply job) (.ready pending)
  | sendTarget : Step target (.replying target []) (.sentReply target) .awaitingReply
  | receiveTarget : Step target .awaitingReply (.receivedReply target) .returned
  | unrelated (active : state ≠ .returned) : Step target state .unrelated state

inductive Run (target : ReplyTo) : Phase → List Event → Phase → Prop where
  | nil : Run target state [] state
  | cons : Step target start event middle → Run target middle events finish →
      Run target start (event :: events) finish

theorem returnRequiresMatchingReply (step : Step target start event .returned) :
    event = .receivedReply target := by
  cases step with
  | receiveTarget => rfl
  | unrelated active => exact (active rfl).elim

theorem noStepAfterReply (step : Step target .returned event finish) : False := by
  cases step with
  | unrelated active => exact active rfl

theorem runEndsAtMatchingReply (run : Run target start events finish)
    (finished : finish = .returned) (started : start ≠ .returned) :
    events.getLast? = some (.receivedReply target) := by
  induction run with
  | nil => exact (started finished).elim
  | @cons start event middle tail finish step rest ih =>
      by_cases middleReturned : middle = .returned
      · subst middle
        cases rest with
        | nil => simp [returnRequiresMatchingReply step]
        | cons next _ => exact (noStepAfterReply next).elim
      · have last := ih finished middleReturned
        cases tail with
        | nil => simp at last
        | cons _ _ => simpa using last

/-- A supported run starts at send, enters the application FIFO, and may be
observed through any finite FIFO prefix. The terminal phase is `returned`
when the matching reply is received. -/
structure Execution (call : Call) (entry : Entry) where
  admissible : Admissible call entry
  beforeEntry : List Event
  fifoSuffix : List Event
  finish : Phase
  prefixTrace : Prefix call .awaitingAdmission beforeEntry
  fifoRun : Run call.replyTo (entryPhase call entry) fifoSuffix finish

def Execution.fifoEvents (execution : Execution call entry) : List Event :=
  .entered call :: execution.fifoSuffix

def Execution.events (execution : Execution call entry) : List Event :=
  execution.beforeEntry ++ execution.fifoEvents

inductive Wait where
  | initializationRelease
  | predecessorCompletion (replyTo : ReplyTo)
  | matchingReply (replyTo : ReplyTo)
  deriving DecidableEq, Repr

/-- Interpret observed milestones independently of the analysis rules. Sending
a reply is distinct from the caller receiving it. -/
def waitsAt (target : ReplyTo) : Event → List Wait
  | .releasedInitialization => [.initializationRelease]
  | .completed job => if job = target then [] else [.predecessorCompletion job]
  | .receivedReply job => if job = target then [.matchingReply job] else []
  | _ => []

def observedWaits (target : ReplyTo) (events : List Event) : List Wait :=
  events.flatMap (waitsAt target)

def jobWait (target job : ReplyTo) : List Wait :=
  if job = target then [] else [.predecessorCompletion job]

def pendingWaits (target : ReplyTo) (pending : List ReplyTo) : List Wait :=
  pending.flatMap (jobWait target) ++ [.matchingReply target]

/-- Outstanding obligations at an operational phase, in order. -/
def remainingWaits (target : ReplyTo) : Phase → List Wait
  | .initializing pending => .initializationRelease :: pendingWaits target pending
  | .ready pending | .replying _ pending => pendingWaits target pending
  | .running job pending => jobWait target job ++ pendingWaits target pending
  | .awaitingReply => [.matchingReply target]
  | .returned => []

private theorem stepWaits (step : Step target start event finish) :
    waitsAt target event ++ remainingWaits target finish = remainingWaits target start := by
  cases step <;> simp [waitsAt, remainingWaits, pendingWaits, jobWait, List.append_assoc]

/-- Every finite FIFO prefix accounts for its observed waits and preserves the
obligations that have yet to occur. This holds without eventual progress. -/
theorem runWaits (run : Run target start events finish) :
    observedWaits target events ++ remainingWaits target finish = remainingWaits target start := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
      simp only [observedWaits, List.flatMap_cons, List.append_assoc]
      unfold observedWaits at ih
      rw [ih]
      exact stepWaits step

inductive Condition where
  | initializationHoldsSlot
  | active (replyTo : ReplyTo)
  | queued (replyTo : ReplyTo)
  | always
  deriving DecidableEq, Repr

def Condition.Holds (entry : Entry) : Condition → Prop
  | .initializationHoldsSlot => entry.holder = .initialization
  | .active job => entry.holder = .request job
  | .queued job => job ∈ entry.queued
  | .always => True

structure Dependency where
  condition : Condition
  wait : Wait
  deriving DecidableEq, Repr

def dependenciesFor (call : Call) (entry : Entry) : List Dependency :=
  let holderWait :=
    match entry.holder with
    | .idle => []
    | .initialization => [⟨.initializationHoldsSlot, .initializationRelease⟩]
    | .request job => [⟨.active job, .predecessorCompletion job⟩]
  holderWait ++ entry.queued.map (fun job => ⟨.queued job, .predecessorCompletion job⟩) ++
    [⟨.always, .matchingReply call.replyTo⟩]

private theorem dependenciesApplicable (member : dep ∈ dependenciesFor call entry) :
    dep.condition.Holds entry := by
  rcases entry with ⟨holder, queued⟩
  have queueCase (member : dep ∈ queued.map (fun job =>
      (⟨.queued job, .predecessorCompletion job⟩ : Dependency))) :
      dep.condition.Holds ⟨holder, queued⟩ := by
    obtain ⟨job, queuedJob, rfl⟩ := List.mem_map.mp member
    exact queuedJob
  cases holder <;>
    simp only [dependenciesFor, List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
  · rcases member with member | rfl
    · exact queueCase member
    · trivial
  · rcases member with (rfl | member) | rfl
    · rfl
    · exact queueCase member
    · trivial
  · rcases member with (rfl | member) | rfl
    · rfl
    · exact queueCase member
    · trivial

private theorem pendingWaitsAtEntry (target : ReplyTo) (queued : List ReplyTo)
    (fresh : target ∉ queued) :
    pendingWaits target (queued ++ [target]) =
      queued.map Wait.predecessorCompletion ++ [.matchingReply target] := by
  induction queued with
  | nil => simp [pendingWaits, jobWait]
  | cons job rest ih =>
      have different : job ≠ target := fun same => fresh (same ▸ List.mem_cons_self)
      have freshTail : target ∉ rest := fun member => fresh (List.mem_cons_of_mem _ member)
      have tail := ih freshTail
      unfold pendingWaits at tail
      simp only [List.cons_append, pendingWaits, List.flatMap_cons, jobWait, different,
        ite_false, List.map_cons, List.append_assoc]
      rw [tail]
      rfl

private theorem dependenciesAtEntry (valid : Admissible call entry) :
    (dependenciesFor call entry).map Dependency.wait =
      remainingWaits call.replyTo (entryPhase call entry) := by
  rcases entry with ⟨holder, queued⟩
  have freshQueue : call.replyTo ∉ queued := by
    intro member
    apply valid.fresh
    cases holder <;> simp [Entry.predecessors, member]
  have queueWaits := pendingWaitsAtEntry call.replyTo queued freshQueue
  cases holder with
  | idle =>
      simp [dependenciesFor, entryPhase, remainingWaits, queueWaits, Function.comp_def]
  | initialization =>
      simp [dependenciesFor, entryPhase, remainingWaits, queueWaits, Function.comp_def]
  | request job =>
      have different : job ≠ call.replyTo := by
        intro same
        apply valid.fresh
        simp [Entry.predecessors, same]
      simp [dependenciesFor, entryPhase, remainingWaits, queueWaits, jobWait, different,
        Function.comp_def]

/-- The full requested interval is preserved separately from the FIFO interval
whose dependencies these rules describe. -/
inductive Interval where
  | queueEntryToReply
  | callSendToReply
  deriving DecidableEq, Repr

structure Input where
  call : Call
  feasibleEntries : List Entry
  deriving Repr

structure Result where
  call : Call
  coveredInterval : Interval
  uncoveredPrefix : Bool
  complete : Bool
  dependencies : List Dependency
  deriving Repr

def analyze (input : Input) (requested : Interval) : Result :=
  { call := input.call
    coveredInterval := .queueEntryToReply
    uncoveredPrefix := requested == .callSendToReply
    complete := requested == .queueEntryToReply && !input.feasibleEntries.isEmpty
    dependencies := input.feasibleEntries.flatMap (dependenciesFor input.call) }

/-- The future source-to-model connection must preserve the resolved call site,
server and original reply identity, and include every feasible entry state.
The admitted trace itself must simulate the service steps above. -/
structure Corresponds (input : Input) (call : Call) (entry : Entry) : Prop where
  sameCall : input.call = call
  includesEntry : entry ∈ input.feasibleEntries

def Covers (result : Result) (entry : Entry) (wait : Wait) : Prop :=
  ∃ dep ∈ result.dependencies, dep.condition.Holds entry ∧ dep.wait = wait

/-- The FIFO suffix alone suffices for wait accounting. No dispatch or
pre-admission trace is required of a service refinement. -/
theorem fifoRunWaitOrder (valid : Admissible call entry)
    (run : Run call.replyTo (entryPhase call entry) events finish) :
    observedWaits call.replyTo events ++ remainingWaits call.replyTo finish =
      (dependenciesFor call entry).map Dependency.wait := by
  rw [dependenciesAtEntry valid]
  exact runWaits run

/-- Exact order for each individual entry state, including the waits still
outstanding in a finite prefix. A returned run has no remaining obligations. -/
theorem entryWaitOrder (execution : Execution call entry) :
    observedWaits call.replyTo execution.fifoEvents ++
        remainingWaits call.replyTo execution.finish =
      (dependenciesFor call entry).map Dependency.wait := by
  simpa [Execution.fifoEvents, observedWaits, waitsAt] using
    fifoRunWaitOrder execution.admissible execution.fifoRun

/-- The union over feasible entries may contain alternatives. Each required
event still has a reported dependency whose condition holds in this execution. -/
theorem fifoCoverage (execution : Execution call entry)
    (correspondence : Corresponds input call entry)
    (required : wait ∈ observedWaits call.replyTo execution.fifoEvents ++
      remainingWaits call.replyTo execution.finish) :
    Covers (analyze input requested) entry wait := by
  rw [entryWaitOrder execution] at required
  obtain ⟨dep, fromEntry, sameWait⟩ := List.mem_map.mp required
  refine ⟨dep, List.mem_flatMap.mpr ⟨entry, correspondence.includesEntry, ?_⟩,
    dependenciesApplicable fromEntry, sameWait⟩
  simpa only [correspondence.sameCall] using fromEntry

theorem wholeCallIsIncomplete (input : Input) :
    (analyze input .callSendToReply).complete = false ∧
      (analyze input .callSendToReply).uncoveredPrefix = true := by
  constructor <;> rfl

theorem completeCoverage (execution : Execution call entry)
    (correspondence : Corresponds input call entry)
    (complete : (analyze input requested).complete = true) :
    requested = .queueEntryToReply ∧
      (analyze input requested).coveredInterval = .queueEntryToReply ∧
      ∀ wait ∈ observedWaits call.replyTo execution.fifoEvents ++
        remainingWaits call.replyTo execution.finish,
        Covers (analyze input requested) entry wait := by
  cases requested with
  | callSendToReply => simp [analyze] at complete
  | queueEntryToReply =>
      exact ⟨rfl, rfl, fun _ required => fifoCoverage execution correspondence required⟩

/-- For disjoint adjacent intervals, external timing contracts compose by
addition. The event analysis itself supplies neither contract. -/
theorem composeTimeBound {preQueue fifo prefixLimit fifoLimit : Nat}
    (prefixBound : preQueue ≤ prefixLimit) (fifoBound : fifo ≤ fifoLimit) :
    preQueue + fifo ≤ prefixLimit + fifoLimit :=
  Nat.add_le_add prefixBound fifoBound

/-- A run chooses one feasible target. All offered bounds must cover the same
interval, and the chosen target's bound must be valid for that run. -/
theorem alternativeTimeBound {elapsed bound : Nat} {bounds : List Nat}
    (chosen : bound ∈ bounds) (valid : elapsed ≤ bound) :
    elapsed ≤ bounds.foldr max 0 := by
  induction bounds with
  | nil => simp at chosen
  | cons first rest ih =>
      rcases List.mem_cons.mp chosen with rfl | member
      · exact Nat.le_trans valid (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih member) (Nat.le_max_right _ _)

namespace Fixture

private def target : Call := ⟨1, 1, ⟨1, 1⟩⟩
private def active : ReplyTo := ⟨2, 1⟩
private def first : ReplyTo := ⟨3, 1⟩
private def second : ReplyTo := ⟨3, 2⟩
private def idle : Entry := ⟨.idle, []⟩
private def initializing : Entry := ⟨.initialization, []⟩
private def queued : Entry := ⟨.request active, [first, second]⟩

private def replySequence : List Event :=
  [.granted target.replyTo, .completed target.replyTo,
    .sentReply target.replyTo, .receivedReply target.replyTo]

private theorem finishTarget : Run target.replyTo (.ready [target.replyTo]) replySequence
    .returned :=
  .cons .grant (.cons .complete (.cons .sendTarget (.cons .receiveTarget .nil)))

private def immediatePrefix : List Event := [.sent target, .dispatched target]
private theorem immediatePrefixTrace : Prefix target .awaitingAdmission immediatePrefix :=
  .dispatch .send

private def idleExecution : Execution target idle where
  admissible := ⟨by decide, by decide, by simp [idle]⟩
  beforeEntry := immediatePrefix
  fifoSuffix := replySequence
  finish := .returned
  prefixTrace := immediatePrefixTrace
  fifoRun := finishTarget

private def initializingExecution : Execution target initializing where
  admissible := ⟨by decide, by decide, by simp [initializing]⟩
  beforeEntry := immediatePrefix
  fifoSuffix := .releasedInitialization :: replySequence
  finish := .returned
  prefixTrace := immediatePrefixTrace
  fifoRun := .cons .release finishTarget

private def queuedExecution : Execution target queued where
  admissible := ⟨by decide, by decide, by simp [queued]⟩
  beforeEntry := immediatePrefix
  fifoSuffix :=
    [.completed active, .sentReply active, .granted first, .completed first,
      .sentReply first, .granted second, .completed second, .sentReply second] ++ replySequence
  finish := .returned
  prefixTrace := immediatePrefixTrace
  fifoRun := by
    apply Run.cons Step.complete
    apply Run.cons (Step.sendPredecessor (by decide))
    apply Run.cons Step.grant
    apply Run.cons Step.complete
    apply Run.cons (Step.sendPredecessor (by decide))
    apply Run.cons Step.grant
    apply Run.cons Step.complete
    apply Run.cons (Step.sendPredecessor (by decide))
    exact finishTarget

/-- Like the #23 admission gate, this pause takes place after dispatch. -/
private def admissionPaused : Execution target idle :=
  { idleExecution with
    beforeEntry := immediatePrefix ++ [.waitingForAdmission target]
    prefixTrace := .waitAdmission immediatePrefixTrace }

/-- A delivery/dispatch wait also leaves the entry snapshot and suffix intact. -/
private def dispatchPaused : Execution target idle :=
  { idleExecution with
    beforeEntry := [.sent target, .waitingForDispatch target, .dispatched target]
    prefixTrace := .dispatch (.waitDispatch .send) }

example : admissionPaused.beforeEntry ≠ idleExecution.beforeEntry ∧
    admissionPaused.fifoEvents = idleExecution.fifoEvents :=
  ⟨by decide, rfl⟩

example : dispatchPaused.beforeEntry ≠ idleExecution.beforeEntry ∧
    dispatchPaused.fifoEvents = idleExecution.fifoEvents :=
  ⟨by decide, rfl⟩

theorem matchedIdleDispatchTraces :
    ∃ (call : Call) (entry : Entry) (immediate delayed : Execution call entry),
      entry.holder = .idle ∧ immediate.beforeEntry ≠ delayed.beforeEntry ∧
        immediate.fifoEvents = delayed.fifoEvents :=
  ⟨target, idle, idleExecution, dispatchPaused, rfl, by decide, rfl⟩

-- Both witnesses actually return, rather than merely sharing a finite prefix.
example : idleExecution.finish = .returned ∧ dispatchPaused.finish = .returned ∧
    idleExecution.fifoEvents.getLast? = some (.receivedReply target.replyTo) ∧
    dispatchPaused.fifoEvents.getLast? = some (.receivedReply target.replyTo) :=
  ⟨rfl, rfl, rfl, rfl⟩

example : observedWaits target.replyTo idleExecution.fifoEvents =
    [.matchingReply target.replyTo] := by decide

example : observedWaits target.replyTo initializingExecution.fifoEvents =
    [.initializationRelease, .matchingReply target.replyTo] := by decide

example : observedWaits target.replyTo queuedExecution.fifoEvents =
    [.predecessorCompletion active, .predecessorCompletion first,
      .predecessorCompletion second, .matchingReply target.replyTo] := by decide

private def input : Input := ⟨target, [initializing, idle, queued]⟩

private theorem fixtureCoverage (execution : Execution target entry)
    (member : entry ∈ input.feasibleEntries) :
    ∀ wait ∈ observedWaits target.replyTo execution.fifoEvents,
      Covers (analyze input .queueEntryToReply) entry wait := by
  intro wait required
  exact (completeCoverage execution ⟨rfl, member⟩ (by decide)).2.2 wait
    (List.mem_append_left _ required)

example : Covers (analyze input .queueEntryToReply) initializing .initializationRelease :=
  fixtureCoverage initializingExecution (by decide) _ (by decide)

example : Covers (analyze input .queueEntryToReply) idle (.matchingReply target.replyTo) :=
  fixtureCoverage idleExecution (by decide) _ (by decide)

-- Exercise the same coverage theorem with the pre-dispatch wait witness.
example : Covers (analyze input .queueEntryToReply) idle (.matchingReply target.replyTo) :=
  fixtureCoverage dispatchPaused (by decide) _ (by decide)

example : Covers (analyze input .queueEntryToReply) queued (.predecessorCompletion second) :=
  fixtureCoverage queuedExecution (by decide) _ (by decide)

example : ¬ Condition.initializationHoldsSlot.Holds idle := by
  simp [Condition.Holds, idle]

example : (analyze ⟨target, [idle]⟩ .queueEntryToReply).dependencies =
    [⟨.always, .matchingReply target.replyTo⟩] := rfl

example : queuedExecution.fifoSuffix.getLast? = some (.receivedReply target.replyTo) :=
  runEndsAtMatchingReply queuedExecution.fifoRun rfl (by intro impossible; cases impossible)

-- Same caller as the target, but the reply carries another call's reference.
example : ¬ Step target.replyTo .awaitingReply (.receivedReply ⟨1, 2⟩) .returned := by
  intro step
  exact (by decide : Event.receivedReply ⟨1, 2⟩ ≠ .receivedReply target.replyTo)
    (returnRequiresMatchingReply step)

example : (analyze input .callSendToReply).complete = false :=
  (wholeCallIsIncomplete input).1

end Fixture

end ReductionBounds.ConditionalWait
