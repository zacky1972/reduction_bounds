set_option warningAsError true

namespace ReductionBounds.ConditionalWait.AdapterProof

open Lynx (Term)
open API
open Elixir.ReductionBounds.ConditionalWait.Adapter

abbrev Same (left right : Term) : Prop :=
  Term.compareExact (Term.fuel left right) left right = .eq

def stable (encode : α → Term) (seen : List Term) : List α → List α
  | [] => []
  | item :: rest =>
    if seen.any (fun value => decide (Same (encode item) value)) then stable encode seen rest
    else item :: stable encode (encode item :: seen) rest

theorem memberExact (seen : List Term) (value : Term) :
    «member?/2» (.list seen) value =
      .ok (if seen.any (fun other => decide (Same value other)) then atom "true" else atom "false") := by
  induction seen with
  | nil =>
    rw [«member?/2».eq_def]
    rfl
  | cons head tail ih =>
    rw [«member?/2».eq_def]
    change Lynx.Except.guard (Erlang.erlang.«=:=/2» value head) _ _ = _
    by_cases equality : Same value head
    · have guard : Erlang.erlang.«=:=/2» value head = .ok (atom "true") := by
        simp [Erlang.erlang.«=:=/2», atom, Term.true, equality]
      rw [guard]
      simp [List.any_cons, equality, atom]
    · have guard : Erlang.erlang.«=:=/2» value head = .ok (atom "false") := by
        simp [Erlang.erlang.«=:=/2», atom, Term.false, equality]
      rw [guard]
      change «member?/2» (.list tail) value = _
      rw [ih]
      simp [List.any_cons, equality]

theorem uniqueExact (encode : α → Term) (values : List α) (seen : List Term) :
    «unique/2» (.list (values.map encode)) (.list seen) =
      .ok (.list ((stable encode seen values).map encode)) := by
  induction values generalizing seen with
  | nil =>
    rw [«unique/2».eq_def]
    rfl
  | cons head rest ih =>
    rw [«unique/2».eq_def]
    simp only [List.map_cons, Term.list, memberExact, stable]
    split
    next =>
      exact ih seen
    next =>
      change (do
        let tail ← «unique/2» (.list (rest.map encode)) (.list (encode head :: seen))
        pure (Term.cons (encode head) tail)) = _
      rw [ih]
      rfl

theorem stableSubset (encode : α → Term) (seen : List Term) (values : List α) :
    ∀ value ∈ stable encode seen values, value ∈ values := by
  induction values generalizing seen with
  | nil => simp [stable]
  | cons head rest ih =>
    unfold stable
    split
    · exact fun value member => List.mem_cons_of_mem _ (ih seen value member)
    · intro value member
      rcases List.mem_cons.mp member with same | tail
      · exact List.mem_cons.mpr (.inl same)
      · exact List.mem_cons_of_mem _ (ih (encode head :: seen) value tail)

/-- A discarded term has an exactly equal representative in the output
or in the previously emitted prefix. -/
theorem stableRepresents (encode : α → Term) (seen : List Term) (values : List α)
    (member : value ∈ values) :
    ∃ representative ∈ (stable encode seen values).map encode ++ seen,
      Same (encode value) representative := by
  induction values generalizing seen with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst head
      by_cases hit : seen.any (fun other => decide (Same (encode value) other))
      · obtain ⟨other, belongs, eq⟩ := List.any_eq_true.mp hit
        exact ⟨other, List.mem_append_right _ belongs, of_decide_eq_true eq⟩
      · exact ⟨encode value, by simp [stable, hit], Term.compareExact_self _⟩
    · by_cases hit : seen.any (fun other => decide (Same (encode head) other))
      · simpa [stable, hit] using ih seen tail
      · obtain ⟨other, belongs, eq⟩ := ih (encode head :: seen) tail
        rcases List.mem_append.mp belongs with emitted | old
        · exact ⟨other, by simp [stable, hit, emitted], eq⟩
        · rcases List.mem_cons.mp old with same | previous
          · exact ⟨other, by simp [stable, hit, same], eq⟩
          · exact ⟨other, List.mem_append_right _ previous, eq⟩

private theorem canonicalPair (left right : Term) (hl : Term.Canonical left) (hr : Term.Canonical right) :
    Term.Canonical (pair left right) := by
  apply Term.Canonical.tuple
  intro value member
  simp at member
  rcases member with rfl | rfl <;> assumption

private theorem canonicalList (values : List Term) (h : ∀ v ∈ values, Term.Canonical v) :
    Term.Canonical (.list values) := by
  induction values with
  | nil => exact .nil
  | cons head rest ih =>
    exact .cons _ _ (h head (by simp)) (ih (fun v member => h v (by simp [member])))

theorem canonicalEntry (encode : ReplyEncoding) (canonical : ∀ job, Term.Canonical (encode job))
    (entry : Entry) : Term.Canonical (encodeEntry encode entry) := by
  have holder : Term.Canonical (encodeHolder encode entry.holder) := by
    cases entry.holder with
    | idle => exact .atom _
    | initialization => exact .atom _
    | request job => exact canonicalPair _ _ (.atom _) (canonical job)
  have queue : Term.Canonical (.list (entry.queued.map encode)) := by
    apply canonicalList
    intro v member
    obtain ⟨job, _, rfl⟩ := List.mem_map.mp member
    exact canonical job
  apply Term.Canonical.map
  · apply List.Pairwise.cons
    · intro second member
      simp only [List.mem_singleton] at member
      subst second
      change Term.compareExact (Term.fuel (.atom "holder") (.atom "queued"))
        (.atom "holder") (.atom "queued") = .lt
      decide +kernel
    · exact .cons (by simp) .nil
  · intro k v member
    simp [key] at member
    rcases member with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact .atom _
  · intro k v member
    simp [key] at member
    rcases member with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption

private theorem listInjective : Function.Injective Term.list := by
  intro a b eq
  induction a generalizing b with
  | nil => cases b <;> simp_all [Term.list]
  | cons head tail ih =>
    cases b with
    | nil => simp [Term.list] at eq
    | cons other rest =>
      simp only [Term.list, Term.cons.injEq] at eq
      rw [eq.1, ih eq.2]

theorem encodeEntryInjective (encode : ReplyEncoding) (injective : Function.Injective encode) :
    Function.Injective (encodeEntry encode) := by
  intro a b eq
  have holderEq : encodeHolder encode a.holder = encodeHolder encode b.holder :=
    congrArg (fun t => (fields t ["holder"]).headD .nil) eq
  have queueEq : Term.list (a.queued.map encode) = Term.list (b.queued.map encode) :=
    congrArg (fun t => (fields t ["queued"]).headD .nil) eq
  have holderInjective : Function.Injective (encodeHolder encode) := by
    intro x y same
    cases x <;> cases y <;>
      simp_all [encodeHolder, tagged, pair, atom, Array.mk.injEq, injective.eq_iff]
  have holder := holderInjective holderEq
  have queue := (List.map_inj_right (f := encode) (fun _ _ equality => injective equality)).mp (listInjective queueEq)
  cases a; cases b
  simp_all


theorem retainedEntry (encode : ReplyEncoding) (canonical : ∀ job, Term.Canonical (encode job))
    (injective : Function.Injective encode) (member : entry ∈ entries) :
    entry ∈ stable (encodeEntry encode) [] entries := by
  obtain ⟨term, includes, eq⟩ := stableRepresents (encodeEntry encode) [] entries member
  simp only [List.append_nil] at includes
  obtain ⟨kept, belongs, rfl⟩ := List.mem_map.mp includes
  have equalTerm := Term.eq_of_canonical
    (canonicalEntry encode canonical entry) (canonicalEntry encode canonical kept) eq
  exact (encodeEntryInjective encode injective equalTerm).symm ▸ belongs

def rows (encode : ReplyEncoding) (call : Call) (entries : List Entry) : List Term :=
  entries.map (encodeCase encode call)

def allDeps (encode : ReplyEncoding) (call : Call) (entries : List Entry) : List Term :=
  entries.flatMap fun e => (dependenciesFor call e).map (encodeDependency encode)

private theorem appendList (left right : List Term) :
    Erlang.erlang.«++/2» (.list left) (.list right) = .ok (.list (left ++ right)) := by
  induction left with
  | nil => rfl
  | cons head rest ih =>
    change (do let tail ← Erlang.erlang.«++/2» (.list rest) (.list right)
               pure (Term.cons head tail)) = _
    rw [ih]
    rfl

private theorem dependenciesKey (encode : ReplyEncoding) (call : Call) (entry : Entry) :
    fields (encodeCase encode call entry) ["dependencies"] =
      [.list ((dependenciesFor call entry).map (encodeDependency encode))] := rfl

theorem casesExact (encode : ReplyEncoding) (call : Call) (entries : List Entry) :
    «cases/2» (.list (entries.map (encodeEntry encode))) (encode call.replyTo) =
      .ok (pair (.list (rows encode call entries)) (.list (allDeps encode call entries))) := by
  induction entries with
  | nil =>
    rw [«cases/2».eq_def]
    rfl
  | cons front rest ih =>
    rw [«cases/2».eq_def]
    simp only [List.map_cons, Term.list, caseExact]
    have keys := dependenciesKey encode call front
    simp only [fields, List.map_cons, List.map_nil, atom] at keys
    simp only [keys, ih, rows, allDeps, List.map_cons, List.flatMap_cons, Term.list, pair, pure, bind,
      Except.bind, Except.pure, appendList]

def kept (encode : ReplyEncoding) (entries : List Entry) : List Entry :=
  stable (encodeEntry encode) [] entries

def dependencies (encode : ReplyEncoding) (call : Call) (entries : List Entry) : List Term :=
  stable id [] (allDeps encode call (kept encode entries))

theorem aggregateExact (encode : ReplyEncoding) (call : Call) (entries : List Entry) :
    «aggregate/2» (.list (entries.map (encodeEntry encode))) (encode call.replyTo) =
      .ok (pair (.list (rows encode call (kept encode entries))) (.list (dependencies encode call entries))) := by
  unfold «aggregate/2»
  have selected := uniqueExact (encodeEntry encode) entries []
  simp only [Term.list] at selected
  rw [selected]
  change (do
    match ← «cases/2» (.list ((kept encode entries).map (encodeEntry encode))) (encode call.replyTo) with
    | .tuple ⟨[rows, deps]⟩ => do
      let deps ← «unique/2» deps .nil
      pure (pair rows deps)
    | other => .error (.error (.tuple #[atom "badmatch", other]))) = _
  rw [casesExact]
  change (do
    let deps ← «unique/2» (.list (allDeps encode call (kept encode entries))) .nil
    pure (pair (.list (rows encode call (kept encode entries))) deps)) = _
  have h := uniqueExact id (allDeps encode call (kept encode entries)) []
  simp only [List.map_id, Term.list] at h
  rw [h]
  rfl

/-- No membership-preservation premise on the adapter is needed. A retained
dependency is equivalent under BEAM exact equality, including map key order. -/
theorem necessaryDependency (encode : ReplyEncoding)
    (canonical : ∀ job, Term.Canonical (encode job)) (injective : Function.Injective encode)
    (execution : Execution call entry) (covered : entry ∈ entries)
    (required : wait ∈ observedWaits call.replyTo execution.fifoEvents ++
      remainingWaits call.replyTo execution.finish) :
    ∃ dependency, dependency.condition.Holds entry ∧ dependency.wait = wait ∧
      ∃ value ∈ dependencies encode call entries, Same (encodeDependency encode dependency) value := by
  let single : Input := ⟨call, [entry]⟩
  obtain ⟨dependency, belongs, applies, sameWait⟩ :=
    fifoCoverage (requested := .queueEntryToReply) execution
      (input := single) ⟨rfl, by simp [single]⟩ required
  have inEntry : dependency ∈ dependenciesFor call entry := by simpa [analyze, single] using belongs
  have inUnion : encodeDependency encode dependency ∈ allDeps encode call (kept encode entries) :=
    List.mem_flatMap.mpr ⟨entry, retainedEntry encode canonical injective covered,
      List.mem_map_of_mem inEntry⟩
  obtain ⟨value, represented, equivalent⟩ :=
    stableRepresents id [] (allDeps encode call (kept encode entries)) inUnion
  exact ⟨dependency, applies, sameWait, value,
    by simpa [dependencies] using represented, equivalent⟩


structure Durations where
  initialization : Nat
  predecessor : Nat
  target : Nat
  overhead : Nat

def duration (contract : Durations) (entry : Entry) : Nat :=
  let residual := match entry.holder with
    | .idle => 0
    | .initialization => contract.initialization
    | .request _ => contract.predecessor
  residual + entry.queued.length * contract.predecessor + contract.target + contract.overhead

def encodeContract (contract : Durations) : Term :=
  .map [key "initialization" (.integer contract.initialization),
    key "predecessor" (.integer contract.predecessor),
    key "target" (.integer contract.target),
    key "handoff_and_reply" (.integer contract.overhead)]

def maximum (contract : Durations) (entries : List Entry) : Nat :=
  (entries.map (duration contract)).foldr max 0

private theorem contractKeys (contract : Durations) :
    Term.getMapKeys (["initialization", "predecessor", "target", "handoff_and_reply"].map atom)
      (encodeContract contract) = [.integer contract.initialization, .integer contract.predecessor,
      .integer contract.target, .integer contract.overhead] := rfl

theorem maximumExact (encode : ReplyEncoding) (contract : Durations) (entries : List Entry) :
    «maximum_duration/2» (.list (entries.map (encodeEntry encode))) (encodeContract contract) =
      .ok (.integer (maximum contract entries)) := by
  induction entries with
  | nil =>
    rw [«maximum_duration/2».eq_def]
    rfl
  | cons front rest ih =>
    rw [«maximum_duration/2».eq_def]
    change (do
      let count ← Erlang.erlang.«length/1» (.list (front.queued.map encode))
      let amount ← Elixir.ReductionBounds.ConditionalWait.Result.«fifo_duration/6»
        (encodeHolder encode front.holder) count (.integer contract.initialization)
        (.integer contract.predecessor) (.integer contract.target) (.integer contract.overhead)
      let tail ← «maximum_duration/2» (.list (rest.map (encodeEntry encode))) (encodeContract contract)
      Erlang.erlang.«max/2» amount tail) = _
    have len : Erlang.erlang.«length/1» (.list (front.queued.map encode)) =
        .ok (.integer front.queued.length) := by
      simp [Erlang.erlang.«length/1_list»]
    rw [len]
    change (do
      let amount ← Elixir.ReductionBounds.ConditionalWait.Result.«fifo_duration/6»
        (encodeHolder encode front.holder) (.integer front.queued.length) (.integer contract.initialization)
        (.integer contract.predecessor) (.integer contract.target) (.integer contract.overhead)
      let tail ← «maximum_duration/2» (.list (rest.map (encodeEntry encode))) (encodeContract contract)
      Erlang.erlang.«max/2» amount tail) = _
    rw [fifoDurationExact, ih]
    change Erlang.erlang.«max/2» (.integer (duration contract front))
      (.integer (maximum contract rest)) = _
    rw [Erlang.erlang.«max/2_integers»]
    have eq : max (↑(duration contract front) : Int) (↑(maximum contract rest)) =
        ↑(max (duration contract front) (maximum contract rest)) := by omega
    rw [eq]
    rfl

theorem maximumBoundsEntry (contract : Durations) (member : entry ∈ entries)
    (validDuration : elapsed ≤ duration contract entry) : elapsed ≤ maximum contract entries := by
  have inList : duration contract entry ∈ entries.map (duration contract) :=
    List.mem_map_of_mem member
  unfold maximum
  generalize equal : entries.map (duration contract) = amounts at inList ⊢
  have bound (values : List Nat) (n : Nat) (present : n ∈ values) :
      n ≤ values.foldr max 0 := by
    induction values with
    | nil => simp at present
    | cons x xs ih =>
      rcases List.mem_cons.mp present with rfl | tail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)
  exact Nat.le_trans validDuration (bound amounts _ inList)

def rawEntries (encode : ReplyEncoding) (entries : List Entry) : Term :=
  .list (entries.map (encodeEntry encode))

def optionsTerm (options : Term) (interval : Interval) (entries : Term) : Term :=
  .map [key "entry_states" entries, key "interval" (encodeInterval interval), key "timing" options]

def assumptionsValues (entries : Term) : List (Term × Term) :=
  [key "entry_states" entries, key "entry_state_coverage" (atom "caller_assumption"),
    key "runtime" (atom "stable_local_registration_and_fresh_request_ids")]

def assumptionsTerm (entries : Term) : Term := .map (assumptionsValues entries)

def callTerm (site server request : Term) : Term :=
  .map [key "call_site" site, key "server" server, key "request" request]

theorem aggregateReportExact (encode : ReplyEncoding) (call : Call) (interval : Interval)
    (entry : Entry) (rest : List Entry) (site server input timingOptions timingReport : Term)
    (time : «timing/2» (rawEntries encode (entry :: rest))
      (optionsTerm timingOptions interval (rawEntries encode (entry :: rest))) = .ok timingReport) :
    let entries := entry :: rest
    let values := rawEntries encode entries
    let cases := .list (rows encode call (kept encode entries))
    let deps := .list (dependencies encode call entries)
    «report/2» (callTerm site server (requestTerm encode call input))
        (optionsTerm timingOptions interval values) =
      .ok (encodeReport encode call interval site server input cases deps
        (assumptionsTerm values) timingReport) := by
  dsimp only
  unfold «report/2»
  change (do
    match ← «aggregate/2» (rawEntries encode (entry :: rest)) (encode call.replyTo) with
    | .tuple ⟨[cases, deps]⟩ => do
      let timing ← «timing/2» (rawEntries encode (entry :: rest))
        (optionsTerm timingOptions interval (rawEntries encode (entry :: rest)))
      Elixir.ReductionBounds.ConditionalWait.Result.«finish/8» site server
        (requestTerm encode call input) (encodeInterval interval) cases deps
        (assumptionsTerm (rawEntries encode (entry :: rest))) timing
    | other => .error (.error (.tuple #[atom "badmatch", other]))) = _
  have aggregate := aggregateExact encode call (entry :: rest)
  change «aggregate/2» (rawEntries encode (entry :: rest)) (encode call.replyTo) = _ at aggregate
  rw [aggregate]
  simp only [pair, bind, Except.bind, time]
  exact reportExact encode call interval site server input _ _ _ _


inductive Allowance where
  | absent
  | empirical (amount : Nat)
  | justified (amount : Nat)

def encodeAllowance : Allowance → Term
  | .absent => atom "nil"
  | .empirical amount => tagged "empirical" (.integer amount)
  | .justified amount => assumed amount

def timingOptions (fifo allowance : Term) : Term :=
  .map [key "fifo" fifo, key "pre_queue" allowance]

def timingFields (fifo allowance fifoBound requested : Term) : Term :=
  .map [key "unit" (atom "microsecond"), key "fifo_assumptions" fifo,
    key "pre_queue_allowance" allowance, key "fifo_upper_bound" fifoBound,
    key "requested_upper_bound" requested]

def requestedMaximum (interval : Interval) (allowance : Allowance) (fifo : Nat) : Term :=
  match interval, allowance with
  | .queueEntryToReply, _ => assumed fifo
  | .callSendToReply, .justified amount => assumed (fifo + amount)
  | .callSendToReply, _ => atom "nil"

theorem timingExact (encode : ReplyEncoding) (entry : Entry) (rest : List Entry)
    (contract : Durations) (allowance : Allowance) (interval : Interval) :
    let entries := entry :: rest
    let fifo := encodeContract contract
    let pre := encodeAllowance allowance
    «timing/2» (rawEntries encode entries)
      (optionsTerm (timingOptions fifo pre) interval (rawEntries encode entries)) =
      .ok (timingFields fifo pre (assumed (maximum contract entries))
        (requestedMaximum interval allowance (maximum contract entries))) := by
  dsimp only
  unfold «timing/2»
  change (do
    let bound ← «fifo_bound/2» (rawEntries encode (entry :: rest)) (encodeContract contract)
    let requested ← Elixir.ReductionBounds.ConditionalWait.Result.«requested_bound/3»
      (encodeInterval interval) bound (encodeAllowance allowance)
    pure (timingFields (encodeContract contract) (encodeAllowance allowance) bound requested)) = _
  have fifo : «fifo_bound/2» (rawEntries encode (entry :: rest)) (encodeContract contract) =
      .ok (assumed (maximum contract (entry :: rest))) := by
    unfold «fifo_bound/2»
    change (do
      let amount ← «maximum_duration/2» (rawEntries encode (entry :: rest)) (encodeContract contract)
      pure (tagged "assumed_upper_bound" amount)) = _
    exact congrArg (fun x : Except Lynx.Exception Term => x >>= fun amount =>
      pure (tagged "assumed_upper_bound" amount)) (maximumExact encode contract (entry :: rest))
  rw [fifo]
  cases interval <;> cases allowance <;> rfl

theorem timingWithoutFifo (interval : Interval) (encode : ReplyEncoding)
    (entries : List Entry) (pre : Term) :
    «timing/2» (rawEntries encode entries)
      (optionsTerm (timingOptions (atom "nil") pre) interval (rawEntries encode entries)) =
      .ok (timingFields (atom "nil") pre (atom "nil") (atom "nil")) := by
  cases interval <;> cases entries <;> rfl

theorem wholeBoundSound (contract : Durations) (member : entry ∈ entries)
    (validFifo : elapsedFifo ≤ duration contract entry) (validPre : elapsedPre ≤ pre) :
    elapsedFifo + elapsedPre ≤ maximum contract entries + pre :=
  Nat.add_le_add (maximumBoundsEntry contract member validFifo) validPre

theorem rejectedAdapter (interval : Interval) (site server request reply reason entries fifo pre : Term) :
    «reject/4» site (.tuple #[server, request, reply]) reason
        (optionsTerm (timingOptions fifo pre) interval entries) =
      .ok (encodeRejection interval site server request reply reason
        (assumptionsTerm entries) (timingFields fifo pre (atom "nil") (atom "nil"))) := by
  cases interval <;> rfl

theorem missingEntries (interval : Interval) (site server request fifo pre : Term) :
    «report/2» (callTerm site server request) (optionsTerm (timingOptions fifo pre) interval .nil) =
      .ok (encodeRejection interval site server request
        (.map [key "destination" (atom "original_from"), key "kind" (atom "deferred")])
        (atom "missing_entry_states") (assumptionsTerm .nil)
        (timingFields fifo pre (atom "nil") (atom "nil"))) := by
  cases interval <;> rfl


theorem reportRetainsWait (encode : ReplyEncoding) (canonical : ∀ job, Term.Canonical (encode job))
    (injective : Function.Injective encode) (execution : Execution call entry)
    (first : Entry) (rest : List Entry) (covered : entry ∈ first :: rest)
    (required : wait ∈ observedWaits call.replyTo execution.fifoEvents ++
      remainingWaits call.replyTo execution.finish)
    (interval : Interval) (site server input pre fifo timingReport : Term)
    (time : «timing/2» (rawEntries encode (first :: rest))
      (optionsTerm (timingOptions fifo pre) interval (rawEntries encode (first :: rest))) =
        .ok timingReport) :
    ∃ (report : Term) (dependency : Dependency) (value : Term),
      «report/2» (callTerm site server (requestTerm encode call input))
        (optionsTerm (timingOptions fifo pre) interval (rawEntries encode (first :: rest))) = .ok report ∧
      dependency.condition.Holds entry ∧ dependency.wait = wait ∧
      Same (encodeDependency encode dependency) value ∧
      fields report ["call_site", "server", "request", "covered_interval", "dependencies",
        "status", "uncovered_phases", "diagnostics"] =
        [site, server, requestTerm encode call input,
          pair (tagged "entered" (encode call.replyTo)) (encodeWait encode (.matchingReply call.replyTo)),
          .list (dependencies encode call (first :: rest)), (scopeFields interval).1,
          (scopeFields interval).2.1, (scopeFields interval).2.2] ∧
      value ∈ dependencies encode call (first :: rest) := by
  obtain ⟨dep, applies, sameWait, value, listed, equal⟩ :=
    necessaryDependency encode canonical injective execution covered required
  exact ⟨_, dep, value,
    aggregateReportExact encode call interval first rest site server input _ timingReport time,
    applies, sameWait, equal,
    reportBoundary encode call site server input _ _ _ _ interval, listed⟩


end ReductionBounds.ConditionalWait.AdapterProof
