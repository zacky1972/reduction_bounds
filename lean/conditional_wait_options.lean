set_option warningAsError true

namespace ReductionBounds.ConditionalWait.OptionsProof

open Lynx (Term)
open API
open Elixir.ReductionBounds.ConditionalWait.Options

def ok (value : Term) : Term := tagged "ok" value
def invalid : Term := tagged "error" (atom "invalid_options")

def keywordTerm (items : List (String × Term)) : Term :=
  .list (items.map fun (name, value) => pair (atom name) value)

def allowed (name : String) (values seen : List (Term × Term)) : Bool :=
  (Term.mapLookup values (atom name)).isSome && (Term.mapLookup seen (atom name)).isNone

def collectSpec (values seen : List (Term × Term)) :
    List (String × Term) → Option (List (Term × Term))
  | [] => some values
  | (name, value) :: rest =>
    if allowed name values seen then
      collectSpec (Term.mapPut (atom name) value values)
        (Term.mapPut (atom name) (atom "true") seen) rest
    else none

theorem collectExact (items : List (String × Term)) (values seen : List (Term × Term)) :
    «collect/3» (keywordTerm items) (.map values) (.map seen) =
      .ok ((collectSpec values seen items).elim (atom "error") (fun entries => ok (.map entries))) := by
  induction items generalizing values seen with
  | nil =>
    rw [«collect/3».eq_def]
    rfl
  | cons item rest ih =>
    rcases item with ⟨name, value⟩
    rw [«collect/3».eq_def]
    change (do
      let test ← Lynx.Except.andAlso (Erlang.erlang.«is_map_key/2» (atom name) (.map values))
        (do let present ← Erlang.erlang.«is_map_key/2» (atom name) (.map seen)
            Erlang.erlang.«not/1» present) true
      Lynx.Except.guard (.ok (Term.isMember test [atom "false", atom "nil"]))
        (fun _ => pure (atom "error"))
        (fun _ => «collect/3» (keywordTerm rest)
          (.map (Term.mapPut (atom name) value values))
          (.map (Term.mapPut (atom name) (atom "true") seen)))) = _
    cases hv : Term.mapLookup values (atom name) <;>
      cases hs : Term.mapLookup seen (atom name) <;>
      simp only [Erlang.erlang.«is_map_key/2», hv, hs, Option.isSome, Option.isNone,
        collectSpec, allowed, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ite_true, ite_false] <;> first | rfl | exact ih _ _

/-- Collect only writes the exact key being consumed. Once a key was seen,
a later occurrence causes the collector to reject the entire input. -/
theorem seenFieldUnchanged (items : List (String × Term)) (name : String)
    (lookup : (Term.mapLookup seen (atom name)).isSome = true)
    (accepted : collectSpec values seen items = some normalized) :
    Term.mapLookup normalized (atom name) = Term.mapLookup values (atom name) := by
  induction items generalizing seen values with
  | nil =>
    cases Option.some.inj accepted
    rfl
  | cons head tail ih =>
    rcases head with ⟨other, value⟩
    unfold collectSpec at accepted
    split at accepted
    next pass =>
      have distinct : name ≠ other := by
        intro same
        subst other
        simp [allowed, lookup, ← Option.not_isSome] at pass
      have different : ¬ AdapterProof.Same (atom name) (atom other) := by
        simpa [atom] using distinct
      rw [ih (by simpa [Term.mapLookup_mapPut, different] using lookup) accepted]
      simp [Term.mapLookup_mapPut, different]
    next => contradiction

theorem suppliedFieldPreserved (items : List (String × Term)) (name : String) (value : Term)
    (member : (name, value) ∈ items) (accepted : collectSpec values seen items = some normalized) :
    Term.mapLookup normalized (atom name) = some value := by
  induction items generalizing seen values with
  | nil => simp at member
  | cons item rest ih =>
    rcases item with ⟨other, payload⟩
    unfold collectSpec at accepted
    split at accepted
    next =>
      rcases List.mem_cons.mp member with eq | tail
      · cases eq
        have preserved := seenFieldUnchanged rest name
          (by simp [Term.mapLookup_mapPut]) accepted
        simpa [Term.mapLookup_mapPut] using preserved
      · exact ih tail accepted
    next => contradiction

def defaults : List (Term × Term) :=
  [key "arguments" (atom "nil"), key "beam_binaries" .nil, key "entry_states" .nil,
    key "interval" (encodeInterval .queueEntryToReply), key "service_correspondence" (atom "nil"),
    key "timing" .nil]

theorem normalizeCollected (items : List (String × Term)) :
    «normalize/1» (keywordTerm items) =
      (match collectSpec defaults [] items with
      | none => .ok invalid
      | some values => «validate_service/2» (.map values) (keywordTerm items)) := by
  unfold «normalize/1»
  have collected := collectExact items defaults []
  change (do
    let parsed ← «collect/3» (keywordTerm items) (.map defaults) (.map [])
    match parsed with
    | .tuple ⟨[.atom "ok", values]⟩ => «validate_service/2» values (keywordTerm items)
    | .atom "error" => pure invalid
    | other => .error (.error (.tuple #[atom "case_clause", other]))) = _
  rw [collected]
  cases collectSpec defaults [] items <;> rfl

/-- Validation rewrites the timing field only. Even with an alternate map
ordering, looking up the supplied entry list gives the identical term. -/
theorem validatedEntries (values : List (Term × Term)) (id input beams entries rawTiming timing : Term)
    (interval : Interval)
    (lookup : Term.getMapKeys ((["arguments", "beam_binaries", "entry_states", "interval", "timing"]).map atom)
      (.map values) = [.list [id, input], beams, entries, encodeInterval interval, rawTiming])
    (requestId : «request_id?/1» id = .ok (atom "true"))
    (integerInput : Erlang.erlang.«is_integer/1» input = .ok (atom "true"))
    (validBeams : «binaries?/1» beams = .ok (atom "true"))
    (validEntries : «entries?/2» entries id = .ok (atom "true"))
    (validTiming : «normalize_timing/1» rawTiming = .ok (ok timing)) :
    «validate/1» (.map values) =
      .ok (ok (.map (Term.mapPut (atom "timing") timing values))) ∧
    Term.mapLookup (Term.mapPut (atom "timing") timing values) (atom "entry_states") =
      Term.mapLookup values (atom "entry_states") := by
  have matched := Term.getMapKeys_eq_cons lookup
  obtain ⟨record, same, _, fields⟩ := matched
  injection same with eq
  subst record
  have found : Term.mapLookup values (atom "timing") = some rawTiming :=
    fields (atom "timing", rawTiming) (by simp)
  have update : Erlang.maps.«update/3» (atom "timing") timing (.map values) =
      .ok (.map (Term.mapPut (atom "timing") timing values)) := by
    apply Erlang.maps.update_of_getMapKeys (found := rawTiming)
    rw [Term.getMapKeys_single, found]
    rfl
  constructor
  · unfold «validate/1»
    simp only [List.map_cons, List.map_nil, atom, Term.list] at lookup
    simp only [lookup, requestId, integerInput, validBeams, validEntries, Lynx.Except.andAlso]
    cases interval <;> simp [encodeInterval, atom, validTiming, «with_timing/2», ok,
      tagged, pair] <;>
      (simp only [atom] at update; rw [update]; rfl)
  · rw [Term.mapLookup_mapPut]
    rfl

theorem normalizedSuppliedEntries (items : List (String × Term)) (raw valuesWithEntries : Term)
    (collected : collectSpec defaults [] items = some values)
    (supplied : ("entry_states", raw) ∈ items)
    (serviceValid : «service_option?/1» (keywordTerm items) = .ok (atom "true"))
    (id input beams rawTiming timing : Term) (interval : Interval)
    (lookup : Term.getMapKeys ((["arguments", "beam_binaries", "entry_states", "interval", "timing"]).map atom)
      (.map values) = [.list [id, input], beams, valuesWithEntries, encodeInterval interval, rawTiming])
    (requestId : «request_id?/1» id = .ok (atom "true"))
    (integerInput : Erlang.erlang.«is_integer/1» input = .ok (atom "true"))
    (validBeams : «binaries?/1» beams = .ok (atom "true"))
    (validEntries : «entries?/2» valuesWithEntries id = .ok (atom "true"))
    (validTiming : «normalize_timing/1» rawTiming = .ok (ok timing)) :
    ∃ normalized, «normalize/1» (keywordTerm items) = .ok (ok (.map normalized)) ∧
      Term.mapLookup normalized (atom "entry_states") = some raw := by
  obtain ⟨accept, unchanged⟩ := validatedEntries values id input beams valuesWithEntries
    rawTiming timing interval lookup requestId integerInput validBeams validEntries validTiming
  refine ⟨_, ?_, unchanged.trans (suppliedFieldPreserved items "entry_states" raw supplied collected)⟩
  rw [normalizeCollected, collected]
  unfold «validate_service/2»
  rw [serviceValid] <;> exact accept

theorem rejectsInvalidOptionsList (items : List (String × Term))
    (invalidKeys : collectSpec defaults [] items = none) :
    «normalize/1» (keywordTerm items) = .ok invalid := by
  rw [normalizeCollected, invalidKeys]

theorem rejectsNonKeyword (input : Int) :
    «normalize/1» (.integer input) = .ok invalid := by
  unfold «normalize/1»
  rw [«collect/3».eq_def]
  rfl

theorem acceptsEntries (entries : List Term) (target : Term)
    (valid : ∀ entry ∈ entries, «entry?/2» entry target = .ok (atom "true")) :
    «entries?/2» (.list entries) target = .ok (atom "true") := by
  induction entries with
  | nil =>
    rw [«entries?/2».eq_def]
    rfl
  | cons head tail ih =>
    rw [«entries?/2».eq_def]
    change Lynx.Except.andAlso («entry?/2» head target) («entries?/2» (.list tail) target) true = _
    rw [valid _ List.mem_cons_self]
    exact ih (fun value member => valid value (List.mem_cons_of_mem _ member))

theorem rejectsMalformedEntry (entries : List Term) (entry target : Term)
    (malformed : «entry?/2» entry target = .ok (atom "false")) :
    «entries?/2» (.list (entry :: entries)) target = .ok (atom "false") := by
  rw [«entries?/2».eq_def]
  change Lynx.Except.andAlso («entry?/2» entry target) («entries?/2» (.list entries) target) true = _
  rw [malformed]
  rfl

theorem rejectsIdleWithQueue (head : Term) (pending : List Term) (target : Term) :
    «entry?/2» (.map [key "holder" (atom "idle"), key "queued" (.list (head :: pending))]) target =
      .ok (atom "false") := rfl

theorem rejectsImproperQueue (head : Term) (tail : Int) (target : Term) :
    «predecessors?/3» (.integer tail) target (.list [head]) = .ok (atom "false") := by
  rw [«predecessors?/3».eq_def]
  rfl


def predecessorSpec (target : Term) (seen : List Term) : List Term → Bool
  | [] => true
  | id :: rest =>
    !(decide (AdapterProof.Same id target)) &&
      !(seen.any fun other => decide (AdapterProof.Same id other)) &&
      predecessorSpec target (id :: seen) rest

set_option linter.unusedSimpArgs false in
/-- For supported identifiers, the implementation checks the actual target
and previously seen predecessors using BEAM exact equality. The seen prefix
also contains the active request when there is one. -/
theorem predecessorExact (target : Term) (seen ids : List Term)
    (supported : ∀ id ∈ ids, «request_id?/1» id = .ok (atom "true")) :
    «predecessors?/3» (.list ids) target (.list seen) =
      .ok (if predecessorSpec target seen ids then atom "true" else atom "false") := by
  induction ids generalizing seen with
  | nil =>
    rw [«predecessors?/3».eq_def]
    rfl
  | cons head rest ih =>
    rw [«predecessors?/3».eq_def]
    change Lynx.Except.andAlso
      (Lynx.Except.andAlso
        (Lynx.Except.andAlso («request_id?/1» head) (Erlang.erlang.«=/=/2» head target) true)
        (do let present ← Elixir.ReductionBounds.ConditionalWait.Adapter.«member?/2» (.list seen) head
            Erlang.erlang.«not/1» present) true)
      («predecessors?/3» (.list rest) target (.list (head :: seen))) true = _
    have headValid := supported head List.mem_cons_self
    have tailValid := ih (head :: seen)
      (fun value member => supported value (List.mem_cons_of_mem _ member))
    rw [headValid, AdapterProof.memberExact, tailValid]
    by_cases same : AdapterProof.Same head target <;>
      by_cases duplicate : seen.any (fun other => decide (AdapterProof.Same head other)) <;>
      simp only [AdapterProof.Same] at same <;>
      simp [predecessorSpec, AdapterProof.Same, same, duplicate, Erlang.erlang.«=/=/2»,
        Lynx.Except.andAlso, Erlang.erlang.«not/1», Term.true, Term.false, atom] <;> rfl

theorem rejectsTargetPredecessor (target : Term) (seen rest : List Term)
    (supported : ∀ id ∈ target :: rest, «request_id?/1» id = .ok (atom "true")) :
    «predecessors?/3» (.list (target :: rest)) target (.list seen) = .ok (atom "false") := by
  rw [predecessorExact target seen (target :: rest) supported]
  simp [predecessorSpec, AdapterProof.Same]

theorem rejectsRepeatedPredecessor (target id : Term) (seen rest : List Term) (already : id ∈ seen)
    (supported : ∀ value ∈ id :: rest, «request_id?/1» value = .ok (atom "true")) :
    «predecessors?/3» (.list (id :: rest)) target (.list seen) = .ok (atom "false") := by
  rw [predecessorExact target seen (id :: rest) supported]
  have duplicate : seen.any (fun other => decide (AdapterProof.Same id other)) = true :=
    List.any_eq_true.mpr ⟨id, already, by simp [AdapterProof.Same]⟩
  simp [predecessorSpec, duplicate]

theorem rejectionOnInvalidEntries (values : List (Term × Term)) (id input beams entries interval timing : Term)
    (lookup : Term.getMapKeys ((["arguments", "beam_binaries", "entry_states", "interval", "timing"]).map atom)
      (.map values) = [.list [id, input], beams, entries, interval, timing])
    (requestId : «request_id?/1» id = .ok (atom "true"))
    (integerInput : Erlang.erlang.«is_integer/1» input = .ok (atom "true"))
    (validBeams : «binaries?/1» beams = .ok (atom "true"))
    (invalidEntries : «entries?/2» entries id = .ok (atom "false")) :
    «validate/1» (.map values) = .ok invalid := by
  unfold «validate/1»
  simp only [List.map_cons, List.map_nil, atom, Term.list] at lookup
  simp only [lookup, requestId, integerInput, validBeams, invalidEntries]
  rfl


private theorem predecessorsAdmissible (encode : ReplyEncoding)
    (canonical : ∀ job, Term.Canonical (encode job)) (injective : Function.Injective encode)
    (target : ReplyTo) (seen jobs : List ReplyTo) (distinct : jobs.Nodup)
    (fresh : target ∉ jobs) (noSeen : ∀ job ∈ jobs, job ∉ seen) :
    predecessorSpec (encode target) (seen.map encode) (jobs.map encode) = true := by
  induction jobs generalizing seen with
  | nil => rfl
  | cons head rest ih =>
    have newHead : head ≠ target := fun same => fresh (same ▸ List.mem_cons_self)
    have neq : ¬ AdapterProof.Same (encode head) (encode target) :=
      fun eq => newHead (injective (Term.eq_of_canonical (canonical _) (canonical _) eq))
    have noDuplicate : ((seen.map encode).any
        (fun other => decide (AdapterProof.Same (encode head) other))) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨value, member, eq⟩ := List.any_eq_true.mp hit
      obtain ⟨job, inSeen, rfl⟩ := List.mem_map.mp member
      have same := injective (Term.eq_of_canonical (canonical _) (canonical _)
        (of_decide_eq_true eq))
      exact noSeen head List.mem_cons_self (same.symm ▸ inSeen)
    have tail := ih (head :: seen) (List.nodup_cons.mp distinct).2
      (fun member => fresh (List.mem_cons_of_mem _ member)) (by
        intro job member seenMember
        rcases List.mem_cons.mp seenMember with rfl | old
        · exact (List.nodup_cons.mp distinct).1 member
        · exact noSeen job (List.mem_cons_of_mem _ member) old)
    simp [predecessorSpec, neq, noDuplicate] <;> exact tail

theorem admissibleEntryAccepted (encode : ReplyEncoding)
    (canonical : ∀ job, Term.Canonical (encode job)) (injective : Function.Injective encode)
    (supported : ∀ job, «request_id?/1» (encode job) = .ok (atom "true"))
    (valid : Admissible call entry) :
    «entry?/2» (encodeEntry encode entry) (encode call.replyTo) = .ok (atom "true") := by
  have predecessors :=
    predecessorExact (encode call.replyTo) [] (entry.predecessors.map encode)
      (by
        intro value member
        obtain ⟨job, _, rfl⟩ := List.mem_map.mp member
        exact supported job)
  have okPre := predecessorsAdmissible encode canonical injective call.replyTo [] entry.predecessors
    valid.distinct valid.fresh (by simp)
  simp only [List.map_nil] at okPre
  rw [okPre, ite_eq_left (by decide : true = true)] at predecessors
  rcases entry with ⟨holder, queue⟩
  cases holder with
  | idle =>
    obtain rfl := valid.eager rfl
    rfl
  | initialization =>
    change «predecessors?/3» (.list (queue.map encode)) (encode call.replyTo) .nil = _
    exact predecessors
  | request active =>
    change «predecessors?/3» (.list ((active :: queue).map encode)) (encode call.replyTo) .nil = _
    exact predecessors

theorem admissibleEntriesAccepted (encode : ReplyEncoding)
    (canonical : ∀ job, Term.Canonical (encode job)) (injective : Function.Injective encode)
    (supported : ∀ job, «request_id?/1» (encode job) = .ok (atom "true"))
    (valid : ∀ entry ∈ entries, Admissible call entry) :
    «entries?/2» (AdapterProof.rawEntries encode entries) (encode call.replyTo) = .ok (atom "true") := by
  apply acceptsEntries
  intro value member
  obtain ⟨entry, included, rfl⟩ := List.mem_map.mp member
  exact admissibleEntryAccepted encode canonical injective supported (valid entry included)

theorem rejectsDuplicateOption (value other : Term) :
    «normalize/1» (keywordTerm [("entry_states", value), ("entry_states", other)]) =
      .ok invalid := by
  apply rejectsInvalidOptionsList
  rfl

theorem rejectsUnknownOption (value : Term) :
    «normalize/1» (keywordTerm [("unsupported_key", value)]) = .ok invalid := by
  apply rejectsInvalidOptionsList
  rfl


/-- Explicit evidence labels do not pass the public option validator.
Absence and the sole opt-in are distinguished even though collection uses
a nil default. -/
theorem defaultServiceOption :
    «service_option?/1» .nil = .ok (atom "true") := by
  rw [«service_option?/1».eq_def] <;> rfl

theorem assumedServiceOption :
    «service_option?/1» (keywordTerm [("service_correspondence", atom "assume_one_slot_fifo_v1")]) =
      .ok (atom "true") := by
  rw [«service_option?/1».eq_def] <;> rfl

theorem nilServiceOptionRejected :
    «normalize/1» (keywordTerm [("service_correspondence", atom "nil")]) = .ok invalid := by
  rw [normalizeCollected]
  change «validate_service/2» _ (keywordTerm [("service_correspondence", atom "nil")]) = _
  unfold «validate_service/2»
  rw [«service_option?/1».eq_def] <;> rfl

theorem rejectedServiceOption (items : List (String × Term))
    (collected : collectSpec defaults [] items = some values)
    (invalidOption : «service_option?/1» (keywordTerm items) = .ok (atom "false")) :
    «normalize/1» (keywordTerm items) = .ok invalid := by
  rw [normalizeCollected, collected]
  unfold «validate_service/2»
  rw [invalidOption] <;> rfl

theorem duplicateServiceOptionRejected (left right : Term) :
    «normalize/1» (keywordTerm [("service_correspondence", left), ("service_correspondence", right)]) =
      .ok invalid := by
  apply rejectsInvalidOptionsList
  rfl

/-- The real public entry point passes this exact projection to the report
adapter after resolution. BEAM binaries and call arguments are consumed
earlier and are irrelevant to aggregation. -/
theorem publicReportInput (values : List (Term × Term)) (entries timing : Term) (interval : Interval)
    (lookup : Term.getMapKeys [atom "entry_states", atom "interval", atom "timing"] (.map values) =
      [entries, encodeInterval interval, timing]) :
    Elixir.ReductionBounds.ConditionalWait.«report_options/1» (.map values) =
      .ok (AdapterProof.optionsTerm timing interval entries) := by
  unfold Elixir.ReductionBounds.ConditionalWait.«report_options/1»
  simp only [atom] at lookup
  simp only [lookup]
  rfl


end ReductionBounds.ConditionalWait.OptionsProof
