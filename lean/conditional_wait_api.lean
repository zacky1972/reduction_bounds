set_option warningAsError true

namespace ReductionBounds.ConditionalWait.API

open Lynx (Term)
open Elixir.ReductionBounds.ConditionalWait.Result

abbrev ReplyEncoding := ReplyTo → Term

def atom : String → Term := .atom
def pair (left right : Term) : Term := .tuple #[left, right]
def tagged (tag : String) (value : Term) : Term := pair (atom tag) value
def key (name : String) (value : Term) : Term × Term := (atom name, value)

def encodeHolder (encode : ReplyEncoding) : Holder → Term
  | .idle => atom "idle"
  | .initialization => atom "initialization"
  | .request job => tagged "request" (encode job)

def encodeEntry (encode : ReplyEncoding) (entry : Entry) : Term :=
  .map [key "holder" (encodeHolder encode entry.holder),
    key "queued" (.list (entry.queued.map encode))]

def encodeWait (encode : ReplyEncoding) : Wait → Term
  | .initializationRelease => tagged "released" (atom "initialization")
  | .predecessorCompletion job => tagged "completed" (encode job)
  | .matchingReply job => tagged "reply_received" (encode job)

def encodeCondition (encode : ReplyEncoding) : Condition → Term
  | .initializationHoldsSlot => atom "initialization_holds_slot"
  | .active job => tagged "active" (encode job)
  | .queued job => tagged "queued" (encode job)
  | .always => atom "always"

def encodeDependency (encode : ReplyEncoding) (dep : Dependency) : Term :=
  .map [key "condition" (encodeCondition encode dep.condition), key "event" (encodeWait encode dep.wait)]

private def queuedDependencies (call : Call) (queue : List ReplyTo) : List Dependency :=
  queue.map (fun job => ⟨.queued job, .predecessorCompletion job⟩) ++
    [⟨.always, .matchingReply call.replyTo⟩]

def admissionWaits (entry : Entry) : List Wait :=
  let queued := entry.queued.map Wait.predecessorCompletion
  match entry.holder with
  | .idle => queued
  | .initialization => .initializationRelease :: queued
  | .request job => .predecessorCompletion job :: queued

private theorem queueExact (encode : ReplyEncoding) (call : Call) (queue : List ReplyTo) :
    «queue_waits/2» (.list (queue.map encode)) (encode call.replyTo) =
      .ok (pair (.list (queue.map (fun job => encodeWait encode (.predecessorCompletion job))))
        (.list ((queuedDependencies call queue).map (encodeDependency encode)))) := by
  induction queue with
  | nil =>
      rw [«queue_waits/2».eq_def]
      rfl
  | cons job queue ih =>
      rw [«queue_waits/2».eq_def]
      simp only [List.map_cons, ih]
      rfl

def encodeCase (encode : ReplyEncoding) (call : Call) (entry : Entry) : Term :=
  .map [
    key "at_entry" (encodeEntry encode entry),
    key "admission_waits" (.list ((admissionWaits entry).map (encodeWait encode))),
    key "reply_wait" (encodeWait encode (.matchingReply call.replyTo)),
    key "dependencies" (.list ((dependenciesFor call entry).map (encodeDependency encode)))]

private theorem entryKeys (holder queue : Term) :
    Term.getMapKeys [.atom "holder", .atom "queued"]
      (.map [(.atom "holder", holder), (.atom "queued", queue)]) = [holder, queue] :=
  rfl

/-- This is the per-entry result constructed by the running Elixir API. The
reference encoding is shared by the holder, predecessor and reply fields. -/
theorem caseExact (encode : ReplyEncoding) (call : Call) (entry : Entry) :
    «waits_for/2» (encodeEntry encode entry) (encode call.replyTo) =
      .ok (encodeCase encode call entry) := by
  rcases entry with ⟨holder, queue⟩
  simp only [«waits_for/2», encodeEntry, key, atom, entryKeys]
  rw [queueExact]
  cases holder <;>
    simp [pair, encodeCase, encodeHolder, encodeEntry, admissionWaits, queuedDependencies,
      dependenciesFor, List.map_map, Function.comp_def, «holder_waits/3», atom, tagged,
      encodeWait, encodeDependency, encodeCondition, key] <;> rfl

def encodeInterval : Interval → Term
  | .queueEntryToReply => atom "queue_entry_to_reply"
  | .callSendToReply => atom "call_send_to_reply"

def requestTerm (encode : ReplyEncoding) (call : Call) (input : Term) : Term :=
  .tuple #[atom "check", encode call.replyTo, input]

def scopeFields : Interval → Term × Term × Term
  | .queueEntryToReply => (atom "complete", .nil, .nil)
  | .callSendToReply =>
      (atom "incomplete", .list [atom "delivery_and_dispatch", atom "dispatch_to_fifo_entry"],
        .list [atom "uncovered_pre_queue_interval"])

def encodeReport (encode : ReplyEncoding) (call : Call) (interval : Interval)
    (site server input cases deps assumptions timing : Term) : Term :=
  let (status, uncovered, diagnostics) := scopeFields interval
  .map [
    key "status" status,
    key "call_site" site,
    key "server" server,
    key "request" (requestTerm encode call input),
    key "reply" (.map [key "destination" (atom "original_from"), key "kind" (atom "deferred")]),
    key "requested_interval" (encodeInterval interval),
    key "covered_interval" (pair (tagged "entered" (encode call.replyTo))
      (encodeWait encode (.matchingReply call.replyTo))),
    key "uncovered_phases" uncovered,
    key "dependencies" deps,
    key "cases" cases,
    key "assumptions" assumptions,
    key "timing" timing,
    key "diagnostics" diagnostics]

theorem reportExact (encode : ReplyEncoding) (call : Call) (interval : Interval)
    (site server input cases deps assumptions timing : Term) :
    «finish/8» site server (requestTerm encode call input) (encodeInterval interval)
        cases deps assumptions timing =
      .ok (encodeReport encode call interval site server input cases deps assumptions timing) := by
  cases interval <;> rfl

def fields (record : Term) (names : List String) : List Term :=
  Term.getMapKeys (names.map atom) record

/-- Both intervals return the same scoped data. Only the requested scope and
its status, uncovered phases and diagnostic differ. -/
theorem reportBoundary (encode : ReplyEncoding) (call : Call)
    (site server input cases deps assumptions timing : Term) (interval : Interval) :
    fields (encodeReport encode call interval site server input cases deps assumptions timing)
      ["call_site", "server", "request", "covered_interval", "dependencies", "status",
       "uncovered_phases", "diagnostics"] =
      [site, server, requestTerm encode call input,
       pair (tagged "entered" (encode call.replyTo)) (encodeWait encode (.matchingReply call.replyTo)),
       deps, (scopeFields interval).1, (scopeFields interval).2.1, (scopeFields interval).2.2] := by
  cases interval <;> rfl

theorem reportStatusMatchesModel (encode : ReplyEncoding) (input : Input)
    (nonempty : input.feasibleEntries ≠ []) (interval : Interval)
    (site server payload cases deps assumptions timing : Term) :
    fields (encodeReport encode input.call interval site server payload cases deps assumptions timing)
      ["status"] =
      [if (analyze input interval).complete then atom "complete" else atom "incomplete"] := by
  cases interval with
  | callSendToReply => rfl
  | queueEntryToReply =>
      have complete : (analyze input .queueEntryToReply).complete = true := by
        simp [analyze, nonempty]
      rw [complete]
      rfl

/-- The two executions from #28 present exactly the same idle FIFO case,
even when the prefix before dispatch differs. -/
theorem matchedIdleCases (encode : ReplyEncoding) :
    ∃ (call : Call) (entry : Entry) (immediate delayed : Execution call entry),
      entry.holder = .idle ∧ immediate.beforeEntry ≠ delayed.beforeEntry ∧
      immediate.fifoEvents = delayed.fifoEvents ∧
      «waits_for/2» (encodeEntry encode entry) (encode call.replyTo) =
        .ok (encodeCase encode call entry) := by
  obtain ⟨call, entry, immediate, delayed, idle, different, equal⟩ :=
    Fixture.matchedIdleDispatchTraces
  exact ⟨call, entry, immediate, delayed, idle, different, equal, caseExact encode call entry⟩

def encodeRejection (interval : Interval) (site server request reply reason assumptions timing : Term) :
    Term :=
  let phases := match interval with
    | .queueEntryToReply => [.atom "fifo_entry_to_matching_reply"]
    | .callSendToReply =>
      [.atom "delivery_and_dispatch", .atom "dispatch_to_fifo_entry", .atom "fifo_entry_to_matching_reply"]
  .map [
    key "status" (atom "incomplete"),
    key "call_site" site,
    key "server" server,
    key "request" request,
    key "reply" reply,
    key "requested_interval" (encodeInterval interval),
    key "covered_interval" (atom "nil"),
    key "uncovered_phases" (.list phases),
    key "dependencies" .nil,
    key "cases" .nil,
    key "assumptions" assumptions,
    key "timing" timing,
    key "diagnostics" (.list [reason])]

theorem rejectionExact (interval : Interval) (site server request reply reason assumptions timing : Term) :
    «reject/6» site (.tuple #[server, request, reply]) (encodeInterval interval) reason assumptions timing =
      .ok (encodeRejection interval site server request reply reason assumptions timing) := by
  cases interval <;> rfl

theorem rejectionHasNoCoverage (interval : Interval) (site server request reply reason assumptions timing : Term) :
    fields (encodeRejection interval site server request reply reason assumptions timing)
      ["status", "covered_interval", "dependencies"] = [atom "incomplete", atom "nil", .nil] := by
  cases interval <;> rfl

/-- The report gate preserves independently supplied evidence; only the
checked and explicitly assumed classifications permit FIFO coverage. -/
def correspondence (status contract service sha id : Term) : Term :=
  .map [key "status" status, key "contract" contract, key "service" service,
    key "beam_sha256" sha, key "evidence_id" id]

def eligibleEvidence (checked : Bool) (service sha id : Term) : Term :=
  correspondence (atom (if checked then "checked" else "assumed"))
    (atom "one_slot_fifo_v1") service sha (if checked then id else atom "nil")

def missingEvidence (service sha : Term) : Term :=
  correspondence (atom "not_established") (atom "nil") service sha (atom "nil")

def evidenceAssumptions (values : List (Term × Term)) (evidence : Term) : Term :=
  .map (Term.mapPut (atom "service_correspondence") evidence values)

theorem certifyReportExact (encode : ReplyEncoding) (call : Call) (interval : Interval)
    (site server input cases deps timing sha id : Term) (values : List (Term × Term))
    (checked : Bool) :
    let evidence := eligibleEvidence checked server sha id
    «certify/2» (encodeReport encode call interval site server input cases deps (.map values) timing)
      evidence = .ok (encodeReport encode call interval site server input cases deps
        (evidenceAssumptions values evidence) timing) := by
  cases interval <;> cases checked <;> rfl

theorem certifyRejectionExact (interval : Interval) (site server request reply reason timing evidence : Term)
    (values : List (Term × Term)) :
    «certify/2» (encodeRejection interval site server request reply reason (.map values) timing)
      evidence = .ok (encodeRejection interval site server request reply reason
        (evidenceAssumptions values evidence) timing) := by
  cases interval <;> rfl

def timingRecord (fifo pre fifoBound requested : Term) : Term :=
  .map [key "unit" (atom "microsecond"), key "fifo_assumptions" fifo,
    key "pre_queue_allowance" pre, key "fifo_upper_bound" fifoBound,
    key "requested_upper_bound" requested]

theorem certifyMissingExact (encode : ReplyEncoding) (call : Call) (interval : Interval)
    (site server input cases deps sha fifo pre fifoBound requested : Term)
    (values : List (Term × Term)) :
    let evidence := missingEvidence server sha
    «certify/2» (encodeReport encode call interval site server input cases deps (.map values)
      (timingRecord fifo pre fifoBound requested)) evidence =
      .ok (encodeRejection interval site server (requestTerm encode call input)
        (.map [key "destination" (atom "original_from"), key "kind" (atom "deferred")])
        (atom "service_correspondence_not_established") (evidenceAssumptions values evidence)
        (timingRecord fifo pre (atom "nil") (atom "nil"))) := by
  cases interval <;> rfl

def assumed (amount : Nat) : Term := tagged "assumed_upper_bound" (.integer amount)

theorem fifoBoundPreserved (bound allowance : Term) :
    «requested_bound/3» (encodeInterval .queueEntryToReply) bound allowance = .ok bound := rfl

theorem empiricalIsNotComposed (fifo sample : Nat) :
    «requested_bound/3» (encodeInterval .callSendToReply) (assumed fifo)
      (tagged "empirical" (.integer sample)) = .ok (atom "nil") := rfl

theorem absentIsNotComposed (fifo : Nat) :
    «requested_bound/3» (encodeInterval .callSendToReply) (assumed fifo) (atom "nil") =
      .ok (atom "nil") := rfl

theorem assumedIsComposed (fifo pre : Nat) :
    «requested_bound/3» (encodeInterval .callSendToReply) (assumed fifo) (assumed pre) =
      .ok (assumed (fifo + pre)) := rfl

theorem fifoDurationExact (encode : ReplyEncoding) (holder : Holder)
    (queued initialization predecessor target overhead : Nat) :
    let residual := match holder with
      | .idle => 0
      | .initialization => initialization
      | .request _ => predecessor
    «fifo_duration/6» (encodeHolder encode holder) (.integer queued) (.integer initialization)
      (.integer predecessor) (.integer target) (.integer overhead) =
      .ok (.integer (residual + queued * predecessor + target + overhead : Nat)) := by
  cases holder <;> rfl

end ReductionBounds.ConditionalWait.API
