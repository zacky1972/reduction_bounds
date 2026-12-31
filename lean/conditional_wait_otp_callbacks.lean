set_option warningAsError true

namespace ReductionBounds.ConditionalWait.OTP.Callbacks

open Lynx (Term Dispatcher)
open Elixir.ReductionBounds.Fixtures.OneSlotFIFO.Service

def atom := Term.atom
def tuple (items : List Term) : Term := .tuple items.toArray

def state (observer active queue admission : Term) : Term :=
  .map [(atom "observer", observer), (atom "active", active), (atom "queue", queue),
    (atom "admission", admission)]

def request (id input originalFrom : Term) : Term := tuple [id, input, originalFrom]
def call (id input : Term) : Term := tuple [atom "check", id, input]

def idMapper : Term :=
  .function false "Elixir.ReductionBounds.Fixtures.OneSlotFIFO.Service" "-enter/2-fun-0-" 1 #[]
def held (item : Term) : Term := tuple [atom "held", item]

def notify (dispatch : Dispatcher) (observer event : Term) : Lynx.Result :=
  Erlang.erlang.«send/2» dispatch observer (tuple [atom "one_slot_fifo", event])

def continueWith (next : Term) : Term := tuple [atom "noreply", next]
def controlReply (next : Term) : Term := tuple [atom "reply", atom "ok", next]

private theorem activeKey (observer active queue admission : Term) :
    Term.getMapKeys [.atom "active"] (state observer active queue admission) = [active] := rfl

private theorem queueKey (observer active queue admission : Term) :
    Term.getMapKeys [.atom "queue"] (state observer active queue admission) = [queue] := rfl

private theorem observerEffect (dispatch : Dispatcher) (observer active queue admission event : Term) :
    «observe/2» dispatch (state observer active queue admission) event =
      notify dispatch observer event := rfl

theorem admission (dispatch : Dispatcher) (observer active queue id originalFrom : Term)
    (input : Int) (nonzero : input ≠ 0) :
    «handle_call/3» dispatch (call id (.integer input)) originalFrom
      (state observer active queue (atom "open")) = (do
        let _ ← notify dispatch observer (tuple [atom "dispatched", id])
        let next ← «enter/2» dispatch (state observer active queue (atom "open"))
          (request id (.integer input) originalFrom)
        pure (continueWith next)) := by
  cases input with
  | ofNat n =>
    cases n with
    | zero => exact (nonzero rfl).elim
    | succ n => rfl
  | negSucc n => rfl

theorem openAdmission (dispatch : Dispatcher) (observer active queue item controller : Term) :
    «handle_call/3» dispatch (atom "open_admission") controller
      (state observer active queue (held item)) = (do
        let next ← «enter/2» dispatch (state observer active queue (atom "open")) item
        pure (controlReply next)) := by
  rfl

theorem release (dispatch : Dispatcher) (observer queue mode controller : Term) :
    «handle_call/3» dispatch (atom "release_initialization") controller
      (state observer (atom "initialization") queue mode) = (do
        let _ ← notify dispatch observer (tuple [atom "released", atom "initialization"])
        let next ← «grant_next/1» dispatch (state observer (atom "idle") queue mode)
        pure (controlReply next)) := by
  rfl

theorem grantHead (dispatch : Dispatcher) (observer queue mode id input originalFrom rest : Term)
    (dequeued : Erlang.queue.«out/1» queue =
      .ok (tuple [tuple [atom "value", request id input originalFrom], rest])) :
    «grant_next/1» dispatch (state observer (atom "idle") queue mode) = (do
      let _ ← notify dispatch observer (tuple [atom "granted", id])
      pure (state observer (request id input originalFrom) rest mode)) := by
  unfold «grant_next/1»
  simp only [activeKey, queueKey, pure, bind, Lynx.Result.bind]
  rw [dequeued]
  rfl

theorem emptyGrant (dispatch : Dispatcher) (observer queue mode : Term)
    (dequeued : Erlang.queue.«out/1» queue = .ok (tuple [atom "empty", queue])) :
    «grant_next/1» dispatch (state observer (atom "idle") queue mode) =
      pure (state observer (atom "idle") queue mode) := by
  unfold «grant_next/1»
  simp only [activeKey, queueKey, pure, bind, Lynx.Result.bind]
  rw [dequeued]
  rfl

theorem busyGrant (dispatch : Dispatcher) (observer queue mode : Term) :
    «grant_next/1» dispatch (state observer (atom "initialization") queue mode) =
      pure (state observer (atom "initialization") queue mode) := rfl

theorem runningGrant (dispatch : Dispatcher) (observer queue mode id input originalFrom : Term) :
    «grant_next/1» dispatch (state observer (request id input originalFrom) queue mode) =
      pure (state observer (request id input originalFrom) queue mode) := rfl

theorem complete (dispatch : Dispatcher) (observer queue mode id originalFrom controller : Term) (input : Int) :
    «handle_call/3» dispatch (tuple [atom "complete", id]) controller
      (state observer (request id (.integer input) originalFrom) queue mode) = (do
        let _ ← notify dispatch observer (tuple [atom "completed", id])
        let _ ← Elixir.GenServer.«reply/2» dispatch originalFrom (tuple [atom "ok", .integer (input * 2)])
        let next ← «grant_next/1» dispatch (state observer (atom "idle") queue mode)
        pure (controlReply next)) := by
  unfold «handle_call/3»
  change Lynx.Result.guard (Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» id id)) _ _ = _
  have same : Erlang.erlang.«=:=/2» id id = .ok Term.true := by
    simp [Erlang.erlang.«=:=/2»]
  rw [same]
  change (do
    let value ← Lynx.Result.ofExcept (Erlang.erlang.«*/2» (.integer input) (.integer 2))
    let _ ← notify dispatch observer (tuple [atom "completed", id])
    let _ ← Elixir.GenServer.«reply/2» dispatch originalFrom (tuple [atom "ok", value])
    let next ← «grant_next/1» dispatch (state observer (atom "idle") queue mode)
    pure (controlReply next)) = _
  rw [Erlang.erlang.«*/2_integers»]
  rfl

/-- The observation uses the pre-append queue. The appended element and the
argument passed on to grant-next are the whole incoming request. -/
theorem enter (dispatch : Dispatcher) (observer active queue mode id input originalFrom
    queued nextQueue shownHolder : Term)
    (snapshot : Erlang.queue.«to_list/1» queue = .ok queued)
    (enqueue : Erlang.queue.«in/2» (request id input originalFrom) queue = .ok nextQueue)
    (holder : «holder/1» active = .ok shownHolder) :
    «enter/2» dispatch (state observer active queue mode) (request id input originalFrom) = (do
      let ids ← Lynx.Result.ofExcept (Erlang.lists.«map/2» dispatch
        idMapper queued)
      let _ ← notify dispatch observer (tuple [atom "entered", id,
        .map [(atom "holder", shownHolder), (atom "queued", ids)]])
      «grant_next/1» dispatch (state observer active nextQueue mode)) := by
  unfold «enter/2»
  simp only [request, tuple, queueKey, activeKey, pure, bind, Lynx.Result.bind]
  rw [snapshot]
  simp only [Lynx.Result.ofExcept, Lynx.Result.bind]
  simp only [request, tuple] at enqueue
  rw [holder, enqueue]
  rfl

open Lynx.Servers.GenServer (Answer callAnswer)

/-- OTP first delivers a message to the caller's mailbox. Within that mailbox
the call loop selects normal replies by the original monitor reference. -/
theorem receivesReference (expected actual : List Nat) (payload : Term) :
    callAnswer (.reference expected) expected (tuple [.reference actual, payload]) =
      if actual = expected then some (Answer.reply payload) else none := by
  simp [callAnswer, tuple]


def fromTerm (destination : ReplyTo) : Term :=
  tuple [.pid [destination.caller], .reference [destination.reference]]

def requestTerm (encodeId : Nat → Term) (item : Request) : Term :=
  request (encodeId item.id) (.integer item.input) (fromTerm item.replyTo)

def slotTerm (encodeId : Nat → Term) : Slot → Term
  | .initializing => atom "initialization"
  | .idle => atom "idle"
  | .active item => requestTerm encodeId item

def holderTerm (encodeId : Nat → Term) : Slot → Term
  | .initializing => atom "initialization"
  | .idle => atom "idle"
  | .active item => tuple [atom "request", encodeId item.id]

theorem holderProjection (encodeId : Nat → Term) (slot : Slot) : «holder/1» (slotTerm encodeId slot) = .ok (holderTerm encodeId slot) := by
  cases slot <;> rfl

def queueView (encodeId : Nat → Term) (queue : Term) (requests : List Request) : Prop :=
  Erlang.queue.«to_list/1» queue = .ok (.list (requests.map (requestTerm encodeId)))

/-- Public OTP queue contract restricted to queues of supported requests.
The representation is abstract: compaction and reversal inside OTP may
change it without changing the ordered list of whole requests. -/
structure QueueContract (encodeId : Nat → Term) : Prop where
  push : ∀ {queue : Term} {pending : List Request} (item : Request), queueView encodeId queue pending →
    ∃ next, Erlang.queue.«in/2» (requestTerm encodeId item) queue = .ok next ∧
      queueView encodeId next (pending ++ [item])
  pop : ∀ {queue : Term} {item : Request} {pending : List Request}, queueView encodeId queue (item :: pending) →
    ∃ rest, Erlang.queue.«out/1» queue =
      .ok (tuple [tuple [atom "value", requestTerm encodeId item], rest]) ∧ queueView encodeId rest pending

/-- The translated entry callback enqueues the actual encoded request before
grant-next. Under the queue contract its intermediate state is precisely
the runtime entry state used by the trace theorem. -/
theorem entryRefinement {encodeId : Nat → Term} (contract : QueueContract encodeId) (dispatch : Dispatcher)
    (observer queue mode : Term) (snapshot : Snapshot) (item : Request) (call : Call)
    (view : queueView encodeId queue snapshot.queue) (identity : item.replyTo = call.replyTo)
    (valid : Admissible call snapshot.entry) :
    ∃ next,
      queueView encodeId next (snapshot.queue ++ [item]) ∧
      «enter/2» dispatch (state observer (slotTerm encodeId snapshot.slot) queue mode) (requestTerm encodeId item) =
        (do
          let ids ← Lynx.Result.ofExcept (Erlang.lists.«map/2» dispatch
            idMapper (.list (snapshot.queue.map (requestTerm encodeId))))
          let _ ← notify dispatch observer (tuple [atom "entered", encodeId item.id,
            .map [(atom "holder", holderTerm encodeId snapshot.slot), (atom "queued", ids)]])
          «grant_next/1» dispatch (state observer (slotTerm encodeId snapshot.slot) next mode)) ∧
      (atEntry snapshot item).project call.replyTo = entryPhase call snapshot.entry := by
  obtain ⟨next, pushed, projected⟩ := contract.push item view
  exact ⟨next, projected, enter dispatch observer _ queue mode _ _ _ _ next _
    view pushed (holderProjection encodeId snapshot.slot), projectEntry snapshot item call identity valid⟩

/-- The proof-only observation rewrite is restricted to the proper list of
whole requests in queueView and the translated ID projection. This premise
is not a theorem about arbitrary Enumerable implementations or dispatchers. -/
def ObservationContract (encodeId : Nat → Term) (dispatch : Dispatcher) : Prop :=
  ∀ pending : List Request,
    Erlang.lists.«map/2» dispatch idMapper (.list (pending.map (requestTerm encodeId))) =
      .ok (.list (pending.map (fun item => encodeId item.id)))

theorem observedEntryRefinement {encodeId : Nat → Term} (contract : QueueContract encodeId)
    (dispatch : Dispatcher) (observation : ObservationContract encodeId dispatch)
    (observer queue mode : Term) (snapshot : Snapshot) (item : Request) (call : Call)
    (view : queueView encodeId queue snapshot.queue) (identity : item.replyTo = call.replyTo)
    (valid : Admissible call snapshot.entry) :
    ∃ next,
      queueView encodeId next (snapshot.queue ++ [item]) ∧
      «enter/2» dispatch (state observer (slotTerm encodeId snapshot.slot) queue mode) (requestTerm encodeId item) =
        (do
          let ids ← Lynx.Result.ofExcept (.ok (.list (snapshot.queue.map (fun queued => encodeId queued.id))))
          let _ ← notify dispatch observer (tuple [atom "entered", encodeId item.id,
            .map [(atom "holder", holderTerm encodeId snapshot.slot), (atom "queued", ids)]])
          «grant_next/1» dispatch (state observer (slotTerm encodeId snapshot.slot) next mode)) ∧
      (atEntry snapshot item).project call.replyTo = entryPhase call snapshot.entry := by
  obtain ⟨next, pushed, equation, projected⟩ :=
    entryRefinement contract dispatch observer queue mode snapshot item call view identity valid
  rw [observation snapshot.queue] at equation
  exact ⟨next, pushed, equation, projected⟩

theorem grantRefinement {encodeId : Nat → Term} (contract : QueueContract encodeId) (dispatch : Dispatcher)
    (observer queue mode : Term) (item : Request) (pending : List Request)
    (view : queueView encodeId queue (item :: pending)) (target : ReplyTo) (multiplier : Int) :
    ∃ rest, queueView encodeId rest pending ∧
      «grant_next/1» dispatch (state observer (slotTerm encodeId .idle) queue mode) = (do
        let _ ← notify dispatch observer (tuple [atom "granted", encodeId item.id])
        pure (state observer (requestTerm encodeId item) rest mode)) ∧
      Transition target multiplier (.queued .idle (item :: pending)) (.grant item)
        (.queued (.active item) pending) := by
  obtain ⟨rest, popped, projected⟩ := contract.pop view
  exact ⟨rest, projected, grantHead dispatch observer queue mode _ _ _ rest popped, .grant⟩

/-- The accepted completion body emits the active request's held reply pair.
The controller is arbitrary. Granting the next job runs after the send. -/
theorem completionRefinement (encodeId : Nat → Term) (dispatch : Dispatcher) (observer queue mode controller : Term)
    (item : Request) (pending : List Request) (target : ReplyTo) :
    «handle_call/3» dispatch (tuple [atom "complete", encodeId item.id]) controller
      (state observer (requestTerm encodeId item) queue mode) = (do
        let _ ← notify dispatch observer (tuple [atom "completed", encodeId item.id])
        let message := deferredReply 2 item
        let _ ← Elixir.GenServer.«reply/2» dispatch (fromTerm message.to)
          (tuple [atom "ok", .integer message.value])
        let next ← «grant_next/1» dispatch (state observer (atom "idle") queue mode)
        pure (controlReply next)) ∧
      Trace target 2 (.queued (.active item) pending)
        [.complete item, .send (deferredReply 2 item)]
        (if item.replyTo = target then .awaiting (deferredReply 2 item) else .queued .idle pending) := by
  constructor
  · exact complete dispatch observer queue mode (encodeId item.id) (fromTerm item.replyTo)
      controller item.input
  · by_cases same : item.replyTo = target
    · rw [ite_eq_left same]
      exact .cons .complete (.cons (.sendTarget same) .nil)
    · rw [ite_eq_right same]
      exact .cons .complete (.cons (.sendBefore same) .nil)

theorem releaseRefinement (encodeId : Nat → Term) (dispatch : Dispatcher) (observer queue mode controller : Term)
    (pending : List Request) (target : ReplyTo) (multiplier : Int) :
    «handle_call/3» dispatch (atom "release_initialization") controller
      (state observer (slotTerm encodeId .initializing) queue mode) = (do
        let _ ← notify dispatch observer (tuple [atom "released", atom "initialization"])
        let next ← «grant_next/1» dispatch (state observer (slotTerm encodeId .idle) queue mode)
        pure (controlReply next)) ∧
      Transition target multiplier (.queued .initializing pending) .release (.queued .idle pending) :=
  ⟨release dispatch observer queue mode controller, .release⟩

theorem sendsOriginalTag (dispatch : Dispatcher) (noHistory : dispatch.histories = false)
    (destination : ReplyTo) (payload : Term) :
    Elixir.GenServer.«reply/2» dispatch (fromTerm destination) payload =
      .send [destination.caller] (tuple [.reference [destination.reference], payload])
        (.ok (atom "ok")) := by
  simp only [Elixir.GenServer.«reply/2», Lynx.Servers.GenServer.respondRecorded, noHistory]
  rfl

theorem receivesMatchingReply (target : ReplyTo) (message : Reply) (payload : Term)
    (mailbox : message.to.caller = target.caller) :
    callAnswer (.reference [target.reference]) [target.reference]
      (tuple [.reference [message.to.reference], payload]) =
      if accepts target message then some (Answer.reply payload) else none := by
  rw [receivesReference]
  simp [accepts, mailbox]


theorem acceptedMessageRefines (target : ReplyTo) (reply : Reply) (payload : Term)
    (mailbox : reply.to.caller = target.caller)
    (selected : callAnswer (.reference [target.reference]) [target.reference]
      (tuple [.reference [reply.to.reference], payload]) = some (Answer.reply payload)) :
    Transition target multiplier (.awaiting reply) (.receive reply) (.returned reply) := by
  rw [receivesMatchingReply target reply payload mailbox] at selected
  split at selected
  next same => exact .receive same rfl
  next => contradiction


/-- This check ties the specialized map to the translated observation closure
and checks that it actually produces IDs on a nonempty queue. The event
payload does not affect admission. -/
theorem singletonObservation (encodeId : Nat → Term) (item : Request) :
    Erlang.lists.«map/2» (Dispatcher.ofTable Erlang.program.fun_table 10) idMapper
      (.list [requestTerm encodeId item]) = .ok (.list [encodeId item.id]) := by
  rfl


end ReductionBounds.ConditionalWait.OTP.Callbacks
