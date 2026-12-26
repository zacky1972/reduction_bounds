set_option warningAsError true

namespace ReductionBounds.ConditionalWait.OTP

/-- The request carries its whole original caller/tag pair. The user request ID
is a separate field used by the fixture's completion control. -/
structure Request where
  id : Nat
  input : Int
  replyTo : ReplyTo
  deriving DecidableEq, Repr

structure Reply where
  to : ReplyTo
  value : Int
  deriving DecidableEq, Repr

def deferredReply (multiplier : Int) (request : Request) : Reply :=
  ⟨request.replyTo, request.input * multiplier⟩

inductive Slot where
  | initializing
  | idle
  | active (request : Request)
  deriving DecidableEq

def Slot.holder : Slot → Holder
  | .initializing => .initialization
  | .idle => .idle
  | .active request => .request request.replyTo

structure Snapshot where
  slot : Slot
  queue : List Request

def Snapshot.entry (snapshot : Snapshot) : Entry :=
  ⟨snapshot.slot.holder, snapshot.queue.map Request.replyTo⟩

/-- Projection of the actual queue, discarding later arrivals. The head and
tail of the runtime queue retain the entire requests. -/
def through (target : ReplyTo) : List Request → List ReplyTo
  | [] => []
  | request :: rest =>
    request.replyTo :: if request.replyTo = target then [] else through target rest

theorem throughAppendTarget (pending later : List Request) (target : Request)
    (fresh : target.replyTo ∉ pending.map Request.replyTo) :
    through target.replyTo (pending ++ target :: later) = pending.map Request.replyTo ++ [target.replyTo] := by
  induction pending with
  | nil => simp [through]
  | cons front rest ih =>
    have different : front.replyTo ≠ target.replyTo := by
      intro same
      exact fresh (by simp [same])
    have restFresh : target.replyTo ∉ rest.map Request.replyTo := by
      intro member
      exact fresh (by simp [member])
    simp [through, different, ih restFresh]

theorem throughAppendLater (pending later : List Request)
    (present : target ∈ pending.map Request.replyTo) :
    through target (pending ++ later) = through target pending := by
  induction pending with
  | nil => simp at present
  | cons front rest ih =>
    by_cases hit : front.replyTo = target
    · simp [through, hit]
    · have member : target ∈ rest.map Request.replyTo := by simpa [Ne.symm hit] using present
      simp [through, hit, ih member]

/-- Microsteps at the callback boundaries. The idle step of grant-next and the
send step of complete can occur inside a single OTP callback. After the target
sends, activity at the server no longer changes its outstanding reply wait. -/
inductive State where
  | queued (slot : Slot) (queue : List Request)
  | finishing (request : Request) (queue : List Request)
  | awaiting (sent : Reply)
  | returned (reply : Reply)
  deriving DecidableEq

def State.project (target : ReplyTo) : State → Phase
  | .queued .initializing queue => .initializing (through target queue)
  | .queued .idle queue => .ready (through target queue)
  | .queued (.active request) queue =>
    .running request.replyTo (if request.replyTo = target then [] else through target queue)
  | .finishing request queue =>
    .replying request.replyTo (if request.replyTo = target then [] else through target queue)
  | .awaiting _ => .awaitingReply
  | .returned _ => .returned

def atEntry (snapshot : Snapshot) (target : Request) : State :=
  .queued snapshot.slot (snapshot.queue ++ [target])

theorem projectEntry (snapshot : Snapshot) (request : Request) (call : Call)
    (identity : request.replyTo = call.replyTo) (admissible : Admissible call snapshot.entry) :
    (atEntry snapshot request).project call.replyTo = entryPhase call snapshot.entry := by
  have fresh : request.replyTo ∉ snapshot.queue.map Request.replyTo := by
    intro member
    apply admissible.fresh
    cases snapshot with
    | mk slot queue => cases slot <;> simp_all [Snapshot.entry, Slot.holder, Entry.predecessors]
  have prefixEq := throughAppendTarget snapshot.queue [] request fresh
  rw [identity] at prefixEq
  rcases snapshot with ⟨slot, queue⟩
  cases slot with
  | initializing => simpa [atEntry, State.project, entryPhase, Snapshot.entry, Slot.holder]
  | idle => simpa [atEntry, State.project, entryPhase, Snapshot.entry, Slot.holder]
  | active job =>
    have other : job.replyTo ≠ call.replyTo := by
      intro same
      exact admissible.fresh (by simp [Snapshot.entry, Slot.holder, Entry.predecessors, same])
    simp [atEntry, State.project, entryPhase, Snapshot.entry, Slot.holder, other] at prefixEq ⊢
    exact prefixEq

/-- The mailbox belongs to the first component of OTP from. A normal reply
then matches the reference in the second component. -/
abbrev accepts (destination : ReplyTo) (reply : Reply) : Prop :=
  reply.to.caller = destination.caller ∧ reply.to.reference = destination.reference

theorem acceptsExactly (destination : ReplyTo) (reply : Reply) : accepts destination reply ↔ reply.to = destination := by
  rcases destination with ⟨caller, reference⟩
  rcases reply with ⟨⟨otherCaller, otherReference⟩, value⟩
  simp [accepts, ReplyTo.mk.injEq]

inductive Action where
  | release
  | grant (request : Request)
  | complete (request : Request)
  | send (reply : Reply)
  | receive (reply : Reply)
  | background
  deriving DecidableEq

def Action.event : Action → Event
  | .release => .releasedInitialization
  | .grant request => .granted request.replyTo
  | .complete request => .completed request.replyTo
  | .send reply => .sentReply reply.to
  | .receive reply => .receivedReply reply.to
  | .background => .unrelated

/-- Release, grant and completion follow the accepted callback shapes. No
control caller is used when constructing a deferred reply. Later admissions
only append to the runtime queue. A different reference can stay in the
mailbox while the target is awaiting its reply. -/
inductive Transition (target : ReplyTo) (multiplier : Int) : State → Action → State → Prop where
  | release : Transition target multiplier (.queued .initializing queue) .release (.queued .idle queue)
  | grant : Transition target multiplier (.queued .idle (request :: queue))
      (.grant request) (.queued (.active request) queue)
  | complete : Transition target multiplier (.queued (.active request) queue)
      (.complete request) (.finishing request queue)
  | sendBefore (other : request.replyTo ≠ target) :
      Transition target multiplier (.finishing request queue)
        (.send (deferredReply multiplier request)) (.queued .idle queue)
  | sendTarget (same : request.replyTo = target) :
      Transition target multiplier (.finishing request queue)
        (.send (deferredReply multiplier request)) (.awaiting (deferredReply multiplier request))
  | receive (same : accepts target message) (sent : message = reply) :
      Transition target multiplier (.awaiting reply) (.receive message) (.returned message)
  | appendLater (present : target ∈ queue.map Request.replyTo) (fresh : later.replyTo ≠ target) :
      Transition target multiplier (.queued slot queue) .background (.queued slot (queue ++ [later]))
  | appendDuringTarget (same : request.replyTo = target) (fresh : later.replyTo ≠ target) :
      Transition target multiplier (.queued (.active request) queue)
        .background (.queued (.active request) (queue ++ [later]))
  | background (live : state.project target ≠ .returned) :
      Transition target multiplier state .background state

theorem transitionRefines (transition : Transition target multiplier before action after) :
    Step target (before.project target) action.event (after.project target) := by
  cases transition with
  | release => exact .release
  | grant =>
    rename_i request queue
    by_cases h : request.replyTo = target
    · simp [State.project, Action.event, through, h]
      exact .grant
    · simp [State.project, Action.event, through, h]
      exact .grant
  | complete => exact .complete
  | sendBefore other => simpa [State.project, Action.event, deferredReply, other] using
      (Step.sendPredecessor (pending := through target _) other)
  | sendTarget same =>
    simpa [State.project, Action.event, deferredReply, same] using (Step.sendTarget (target := target))
  | receive same _ =>
    have eq := (acceptsExactly ..).mp same
    simpa [State.project, Action.event, eq] using (Step.receiveTarget (target := target))
  | appendLater present _fresh =>
    rename_i slot queue later
    have eq := throughAppendLater queue [later] present
    cases slot <;> simp only [State.project, Action.event, eq] <;> exact .unrelated (by simp)
  | appendDuringTarget same _ =>
    simp [State.project, Action.event, same]
    exact .unrelated (by simp)
  | background live => exact .unrelated live

inductive Trace (target : ReplyTo) (multiplier : Int) : State → List Action → State → Prop where
  | nil : Trace target multiplier state [] state
  | cons : Transition target multiplier before action middle →
      Trace target multiplier middle rest after → Trace target multiplier before (action :: rest) after

theorem traceRefines (trace : Trace target multiplier before actions after) :
    Run target (before.project target) (actions.map Action.event) (after.project target) := by
  induction trace with
  | nil => exact .nil
  | cons transition _ ih => exact .cons (transitionRefines transition) ih

theorem traceFromEntry (trace : Trace call.replyTo multiplier (atEntry snapshot request) actions after)
    (identity : request.replyTo = call.replyTo) (admissible : Admissible call snapshot.entry) :
    Run call.replyTo (entryPhase call snapshot.entry) (actions.map Action.event)
      (after.project call.replyTo) := by
  rw [← projectEntry snapshot request call identity admissible]
  exact traceRefines trace

theorem traceWaitOrder (trace : Trace call.replyTo multiplier (atEntry snapshot request) actions after)
    (identity : request.replyTo = call.replyTo) (admissible : Admissible call snapshot.entry) :
    observedWaits call.replyTo (actions.map Action.event) ++
        remainingWaits call.replyTo (after.project call.replyTo) =
      (dependenciesFor call snapshot.entry).map Dependency.wait :=
  fifoRunWaitOrder admissible (traceFromEntry trace identity admissible)

theorem returnedTraceEndsWithMatchingReply
    (trace : Trace call.replyTo multiplier (atEntry snapshot request) actions (.returned reply))
    (identity : request.replyTo = call.replyTo) (admissible : Admissible call snapshot.entry) :
    (actions.map Action.event).getLast? = some (.receivedReply call.replyTo) := by
  apply runEndsAtMatchingReply (traceFromEntry trace identity admissible) rfl
  cases snapshot with
  | mk slot queue => cases slot <;> simp [entryPhase, Snapshot.entry, Slot.holder]


theorem onlyMatchingReplyReturns
    (transition : Transition target multiplier before action (.returned reply)) :
    action = .receive reply ∧ reply.to = target := by
  cases transition with
  | receive same _ => exact ⟨rfl, (acceptsExactly ..).mp same⟩
  | background live => exact (live rfl).elim

def jobs (slot : Slot) (pending : List Request) : List Request :=
  match slot with
  | .active request => request :: pending
  | _ => pending

def identifies (original : Request) (requests : List Request) : Prop :=
  ∀ request ∈ requests, request.replyTo = original.replyTo → request = original

def tracks (original : Request) (multiplier : Int) : State → Prop
  | .queued slot pending => identifies original (jobs slot pending)
  | .finishing request pending => identifies original (request :: pending)
  | .awaiting sent | .returned sent => sent = deferredReply multiplier original

private theorem identifiesSubset (known : identifies original requests)
    (subset : ∀ request ∈ others, request ∈ requests) : identifies original others :=
  fun request member same => known request (subset request member) same

private theorem identifiesAppend (known : identifies original requests)
    (fresh : later.replyTo ≠ original.replyTo) : identifies original (requests ++ [later]) := by
  intro request member same
  rcases List.mem_append.mp member with old | new
  · exact known request old same
  · have eq : request = later := by simpa using new
    exact (fresh (eq ▸ same)).elim

theorem tracksAtEntry (snapshot : Snapshot) (original : Request)
    (fresh : original.replyTo ∉ snapshot.entry.predecessors) :
    tracks original multiplier (atEntry snapshot original) := by
  have mapped : (jobs snapshot.slot snapshot.queue).map Request.replyTo =
      snapshot.entry.predecessors := by
    cases snapshot with
    | mk slot queue => cases slot <;> rfl
  have appended : jobs snapshot.slot (snapshot.queue ++ [original]) =
      jobs snapshot.slot snapshot.queue ++ [original] := by
    cases snapshot with
    | mk slot queue => cases slot <;> rfl
  change identifies original (jobs snapshot.slot (snapshot.queue ++ [original]))
  rw [appended]
  intro request member same
  rcases List.mem_append.mp member with earlier | appended
  · exact (fresh (by rw [← mapped, ← same]; exact List.mem_map_of_mem earlier)).elim
  · simpa using appended

theorem transitionPreservesOriginal (transition : Transition original.replyTo multiplier before action after)
    (tracked : tracks original multiplier before) : tracks original multiplier after := by
  cases transition with
  | release => exact tracked
  | grant => exact tracked
  | complete => exact tracked
  | sendBefore _ =>
    exact identifiesSubset tracked (fun _ member => List.mem_cons_of_mem _ member)
  | sendTarget same =>
    have eq := tracked _ List.mem_cons_self same
    simp [tracks, eq]
  | receive _ sent => exact sent.trans tracked
  | appendLater _present fresh =>
    rename_i slot queue later
    cases slot <;> exact identifiesAppend tracked fresh
  | appendDuringTarget _ fresh => exact identifiesAppend tracked fresh
  | background _ => exact tracked

theorem tracePreservesOriginal (trace : Trace original.replyTo multiplier before actions after)
    (tracked : tracks original multiplier before) : tracks original multiplier after := by
  induction trace with
  | nil => exact tracked
  | cons transition _ ih => exact ih (transitionPreservesOriginal transition tracked)

def carries (original : Request) (multiplier : Int) : State → Prop
  | .queued slot pending => original ∈ jobs slot pending
  | .finishing request pending => original ∈ request :: pending
  | .awaiting reply | .returned reply => reply = deferredReply multiplier original

theorem entryCarriesOriginal (snapshot : Snapshot) (original : Request) :
    carries original multiplier (atEntry snapshot original) := by
  rcases snapshot with ⟨slot, pending⟩
  cases slot <;> simp [carries, atEntry, jobs]

theorem transitionCarriesOriginal (step : Transition original.replyTo multiplier before action after)
    (carried : carries original multiplier before) (unique : tracks original multiplier before) : carries original multiplier after := by
  cases step with
  | release => exact carried
  | grant => exact carried
  | complete => exact carried
  | sendBefore other =>
    rcases List.mem_cons.mp carried with same | queued
    · exact (other (congrArg Request.replyTo same.symm)).elim
    · exact queued
  | sendTarget same => exact transitionPreservesOriginal (.sendTarget same) unique
  | receive _ sent => exact sent.trans carried
  | appendLater _present _fresh =>
    rename_i slot queue later
    cases slot with
    | initializing | idle =>
      exact List.mem_append_left _ carried
    | active request =>
      rcases List.mem_cons.mp carried with head | tail
      · exact List.mem_cons.mpr (.inl head)
      · exact List.mem_cons.mpr (.inr (List.mem_append_left _ tail))
  | appendDuringTarget _same _fresh =>
    simp [carries, jobs] at carried ⊢
    exact carried.imp id Or.inl
  | background _ => exact carried


theorem traceCarriesOriginal
    (trace : Trace original.replyTo multiplier (atEntry snapshot original) actions after)
    (fresh : original.replyTo ∉ snapshot.entry.predecessors) :
    carries original multiplier after := by
  suffices ∀ {before actions after}
      (trace : Trace original.replyTo multiplier before actions after),
      carries original multiplier before → tracks original multiplier before →
        carries original multiplier after by
    exact this trace (entryCarriesOriginal snapshot original) (tracksAtEntry snapshot original fresh)
  intro before actions after trace
  induction trace with
  | nil => intro carried _; exact carried
  | cons step _ ih =>
    intro carried unique
    exact ih (transitionCarriesOriginal step carried unique) (transitionPreservesOriginal step unique)


theorem originalReplyOnReturn
    (trace : Trace original.replyTo multiplier (atEntry snapshot original) actions (.returned reply))
    (fresh : original.replyTo ∉ snapshot.entry.predecessors) :
    reply = deferredReply multiplier original :=
  tracePreservesOriginal trace (tracksAtEntry snapshot original fresh)

/-- The reference multiplier does not change the post-entry wait order.
For every finite valid trace, retain both its unfinished waits and the
whole original request. No progress or delivery deadline is assumed. -/
theorem referenceServiceTrace
    (trace : Trace call.replyTo 2 (atEntry snapshot request) actions after)
    (identity : request.replyTo = call.replyTo) (admissible : Admissible call snapshot.entry)
    (fresh : request.replyTo ∉ snapshot.entry.predecessors) :
    (observedWaits call.replyTo (actions.map Action.event) ++
      remainingWaits call.replyTo (after.project call.replyTo) =
        (dependenciesFor call snapshot.entry).map Dependency.wait) ∧
    carries request 2 after := by
  refine ⟨traceWaitOrder trace identity admissible, ?_⟩
  rw [← identity] at trace
  exact traceCarriesOriginal trace fresh

/-- Returning requires matching receipt and retains the original payload. -/
theorem referenceServiceReturn
    (trace : Trace call.replyTo 2 (atEntry snapshot request) actions (.returned reply))
    (identity : request.replyTo = call.replyTo) (admissible : Admissible call snapshot.entry)
    (fresh : request.replyTo ∉ snapshot.entry.predecessors) :
    (actions.map Action.event).getLast? = some (.receivedReply call.replyTo) ∧
    reply = deferredReply 2 request := by
  refine ⟨returnedTraceEndsWithMatchingReply trace identity admissible, ?_⟩
  rw [← identity] at trace
  exact originalReplyOnReturn trace fresh


end ReductionBounds.ConditionalWait.OTP
