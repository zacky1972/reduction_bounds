set_option warningAsError true

namespace ReductionBounds.ConditionalWait.PublicProof.Guarantees

open Lynx (Dispatcher Term)
open API
open PublicProof
open Premises
open Composition
open Elixir.ReductionBounds.ConditionalWait.Options («normalize/1»)
open Elixir.ReductionBounds.ConditionalWait.Source («resolve_decoded_call/3»)

/-- A returned rejection keeps the original diagnostic and input timing
assumptions, but cannot publish a covered interval, waits or time bounds. -/
def NoCoverage (interval : Interval) (reason fifo pre report : Term) : Prop :=
  fields report ["status", "requested_interval", "covered_interval", "uncovered_phases",
    "dependencies", "cases", "diagnostics", "timing"] =
    [atom "incomplete", encodeInterval interval, atom "nil",
      .list (match interval with
        | .queueEntryToReply => [atom "fifo_entry_to_matching_reply"]
        | .callSendToReply => [atom "delivery_and_dispatch", atom "dispatch_to_fifo_entry",
            atom "fifo_entry_to_matching_reply"]),
      .nil, .nil, .list [reason], AdapterProof.timingFields fifo pre (atom "nil") (atom "nil")]

theorem rejectionNoCoverage (interval : Interval) (site server request reply reason assumptions fifo pre : Term) :
    NoCoverage interval reason fifo pre
      (encodeRejection interval site server request reply reason assumptions
        (AdapterProof.timingFields fifo pre (atom "nil") (atom "nil"))) := by
  cases interval <;> rfl

/-- The classifier is an external dispatcher boundary. For a rejected
source it inspects the identity, reply and diagnostic, not coverage or
bounds. Even eligible evidence on the missing-entry path cannot restore
coverage. The caller of this contract supplies the evidence meaning
independently of the public computation. -/
def RejectionClassifier (dispatcher : Dispatcher) (raw site server request reply reason evidence : Term) : Prop :=
  ∀ report, fields report ["call_site", "server", "request", "reply", "diagnostics"] =
    [site, server, request, reply, .list [reason]] →
    classifyEvidence dispatcher report raw = .ok evidence

/-- Given the provisional component result, compose the gate and prove
the exact no-coverage fields in the same final public report. -/
theorem preserveRejection (dispatcher : Dispatcher) (site raw : Term) (interval : Interval)
    (server request reply reason fifo pre evidence : Term) (values : List (Term × Term))
    (computed : analyze dispatcher site raw = .ok (ok
      (encodeRejection interval site server request reply reason (.map values)
        (AdapterProof.timingFields fifo pre (atom "nil") (atom "nil")))))
    (classifier : RejectionClassifier dispatcher raw site server request reply reason evidence) :
    ∃ report, analyzeCertified dispatcher site raw = .ok (ok report) ∧
      NoCoverage interval reason fifo pre report ∧
      fields report ["assumptions"] = [evidenceAssumptions values evidence] := by
  have classified : classifyEvidence dispatcher
      (encodeRejection interval site server request reply reason (.map values)
        (AdapterProof.timingFields fifo pre (atom "nil") (atom "nil"))) raw = .ok evidence := by
    apply classifier
    cases interval <;> rfl
  refine ⟨_, certifiedRejection dispatcher site raw interval server request reply reason
    (AdapterProof.timingFields fifo pre (atom "nil") (atom "nil")) evidence values computed classified,
    rejectionNoCoverage interval site server request reply reason (evidenceAssumptions values evidence)
      fifo pre, ?_⟩
  cases interval <;> rfl

/-- Invalid options are rejected before the source or evidence dispatcher
is consulted. The normalizer equation is supplied by its checked lemmas. -/
theorem publicInvalidOptions (dispatcher : Dispatcher) {caller name : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil") (raw : Term)
    (normalized : «normalize/1» raw = .ok OptionsProof.invalid) :
    analyzeCertified dispatcher (siteTerm caller name) raw = .ok OptionsProof.invalid :=
  invalidCertifiedOptions dispatcher _ raw
    (invalidOptions dispatcher siteModule siteFunction raw normalized)

/-- Reject the first failed independently specified indexing or definition
operation (including unreadable/duplicate modules and absent/debug-info
failures), or the checked caller resolver. -/
inductive DecodedFailure (decoder : DecoderMeaning) (beams : List Term) (arguments : Term)
    (caller name : String) (reason : Term) : Prop where
  | index (failed : index decoder beams = .error reason)
  | read {modules : List (Term × Term)}
      (indexed : index decoder beams = .ok modules)
      (failed : readDefinitions decoder modules caller "unresolved_caller" = .error reason)
  | caller {modules definitions : List (Term × Term)}
      (indexed : index decoder beams = .ok modules)
      (decoded : readDefinitions decoder modules caller "unresolved_caller" = .ok definitions)
      (failed : «resolve_decoded_call/3» (.map definitions) (siteTerm caller name) arguments =
        .ok (error reason))

theorem sourceFailureOf {dispatcher : Dispatcher} {decoder : DecoderMeaning} {matcher : ReplyMeaning}
    (boundary : SourceBoundary dispatcher decoder matcher) {beams : List Term}
    (admitted : boundary.admitted beams) {arguments : Term} {caller name : String} {reason : Term}
    (failure : DecodedFailure decoder beams arguments caller name reason) :
    SourceFailure dispatcher (.list beams) arguments caller name reason := by
  cases failure with
  | index failed =>
    apply SourceFailure.index
    simpa only [failed, mapResult] using boundary.read beams admitted
  | read indexed failed =>
    rename_i modules
    refine SourceFailure.read (modules := .map modules) ?_ ?_
    · simpa only [indexed, mapResult] using boundary.read beams admitted
    · simpa only [failed, mapResult] using boundary.caller beams modules caller admitted indexed
  | caller indexed decoded failed =>
    rename_i modules definitions
    refine SourceFailure.caller (modules := .map modules) (definitions := .map definitions) ?_ ?_ failed
    · simpa only [indexed, mapResult] using boundary.read beams admitted
    · simpa only [decoded, mapResult] using boundary.caller beams modules caller admitted indexed

theorem publicSourceFailure
    {dispatcher : Dispatcher} {decoder : DecoderMeaning} {matcher : ReplyMeaning}
    (boundary : SourceBoundary dispatcher decoder matcher) {beams : List Term}
    (admitted : boundary.admitted beams) {caller name : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    {raw arguments reason entries fifo pre : Term} {values : List (Term × Term)} {interval : Interval}
    (options : AcceptedOptions raw values (.list beams) arguments)
    (failure : DecodedFailure decoder beams arguments caller name reason)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [entries, encodeInterval interval, AdapterProof.timingOptions fifo pre])
    (classifier : RejectionClassifier dispatcher raw (siteTerm caller name)
      (atom "nil") (atom "nil") (atom "nil") reason (missingEvidence (atom "nil") (atom "nil"))) :
    ∃ report, analyzeCertified dispatcher (siteTerm caller name) raw = .ok (ok report) ∧
      NoCoverage interval reason fifo pre report ∧
      fields report ["assumptions"] =
        [evidenceAssumptions (AdapterProof.assumptionsValues entries) (missingEvidence (atom "nil") (atom "nil"))] :=
  preserveRejection dispatcher (siteTerm caller name) raw interval
    (atom "nil") (atom "nil") (atom "nil") reason fifo pre (missingEvidence (atom "nil") (atom "nil"))
    (AdapterProof.assumptionsValues entries)
    (rejectedSource dispatcher siteModule siteFunction options
      (sourceFailureOf boundary admitted failure) lookup) classifier

/-- Link #45's unlicensed classifier alternatives to the same indexed
service and original rejection. The explicit option cannot override
a syntactically rejected service path. -/
inductive ReplyFailureEvidence (ctx : EvidenceContext) (modules : List (Term × Term))
    (server : String) (reason : Term) (assumed : Bool) : Term → Prop where
  | unavailable (missing : Term.mapLookup modules (atom server) = none) :
      ReplyFailureEvidence ctx modules server reason assumed (missingEvidence (atom server) (atom "nil"))
  | inspected (beam evidence : Term)
      (present : Term.mapLookup modules (atom server) = some beam)
      (basis : UnlicensedBasis ctx (.inspected server beam (.rejected reason) assumed) evidence) :
      ReplyFailureEvidence ctx modules server reason assumed evidence

theorem publicReplyFailure
    {dispatcher : Dispatcher} {decoder : DecoderMeaning} {matcher : ReplyMeaning}
    (boundary : SourceBoundary dispatcher decoder matcher) {beams : List Term}
    (admitted : boundary.admitted beams) {caller name server : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    {raw arguments request reason entries fifo pre evidence : Term}
    {values modules definitions : List (Term × Term)} {interval : Interval}
    {ctx : EvidenceContext} {assumed : Bool}
    (options : AcceptedOptions raw values (.list beams) arguments)
    (indexed : index decoder beams = .ok modules)
    (decoded : readDefinitions decoder modules caller "unresolved_caller" = .ok definitions)
    (resolved : «resolve_decoded_call/3» (.map definitions) (siteTerm caller name) arguments =
      .ok (ok (decodedCall (siteTerm caller name) (atom server) request)))
    (failed : replyResult decoder matcher modules server request = error reason)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [entries, encodeInterval interval, AdapterProof.timingOptions fifo pre])
    (basis : ReplyFailureEvidence ctx modules server reason assumed evidence)
    (classifier : RejectionClassifier dispatcher raw (siteTerm caller name)
      (atom server) request (atom "nil") reason evidence) :
    ∃ report, analyzeCertified dispatcher (siteTerm caller name) raw = .ok (ok report) ∧
      NoCoverage interval reason fifo pre report ∧
      fields report ["assumptions"] = [evidenceAssumptions (AdapterProof.assumptionsValues entries) evidence] ∧
      ReplyFailureEvidence ctx modules server reason assumed evidence := by
  have readIndex : readModules dispatcher (.list beams) = .ok (ok (.map modules)) := by
    simpa only [indexed, mapResult] using boundary.read beams admitted
  have readCaller : callerDefinitions dispatcher (.map modules) caller = .ok (ok (.map definitions)) := by
    simpa only [decoded, mapResult] using boundary.caller beams modules caller admitted indexed
  have rejected : resolveReply dispatcher (.map modules)
      (decodedCall (siteTerm caller name) (atom server) request) = .ok (error reason) := by
    simpa only [failed] using boundary.reply beams modules (siteTerm caller name) server request admitted indexed
  obtain ⟨report, result, noCoverage, assumptions⟩ :=
    preserveRejection dispatcher (siteTerm caller name) raw interval (atom server) request
      (atom "nil") reason fifo pre evidence (AdapterProof.assumptionsValues entries)
      (rejectedReply dispatcher siteModule siteFunction options readIndex readCaller resolved rejected lookup)
      classifier
  exact ⟨report, result, noCoverage, assumptions, basis⟩

/-- No entry assumptions means no coverage, even with a recognized path
and checked or assumed evidence. Preserve whichever evidence was selected. -/
theorem publicMissingEntries (dispatcher : Dispatcher) {caller name server : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams (.list [encode call.replyTo, .integer input]))
    (source : AcceptedSource dispatcher deployment beams caller name server encode call input)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [.nil, encodeInterval interval, AdapterProof.timingOptions fifo pre])
    (classifier : RejectionClassifier dispatcher raw (siteTerm caller name) (atom server)
      (requestTerm encode call (.integer input))
      (.map [key "destination" (atom "original_from"), key "kind" (atom "deferred")])
      (atom "missing_entry_states") evidence) :
    ∃ report, analyzeCertified dispatcher (siteTerm caller name) raw = .ok (ok report) ∧
      NoCoverage interval (atom "missing_entry_states") fifo pre report ∧
      fields report ["assumptions"] = [evidenceAssumptions (AdapterProof.assumptionsValues .nil) evidence] :=
  preserveRejection dispatcher (siteTerm caller name) raw interval (atom server)
    (requestTerm encode call (.integer input))
    (.map [key "destination" (atom "original_from"), key "kind" (atom "deferred")])
    (atom "missing_entry_states") fifo pre evidence (AdapterProof.assumptionsValues .nil)
    (missingEntries dispatcher siteModule siteFunction options source lookup) classifier

/-- A recognized path with no applicable reference and no opt-in. Only
the identity and deferred reply fields constrain the external classifier. -/
structure MissingClassification (dispatcher : Dispatcher) (ctx : EvidenceContext)
    (raw site : Term) (values : List (Term × Term)) (server : String) (beam request : Term) : Prop where
  noRecord : NoApplicable ctx server beam
  noOptIn : fields (.map values) ["service_correspondence"] = [atom "nil"]
  result : ∀ report, fields report ["call_site", "server", "request", "reply"] =
    [site, atom server, request,
      .map [key "destination" (atom "original_from"), key "kind" (atom "deferred")]] →
    classifyEvidence dispatcher report raw = .ok (missingEvidence (atom server) (ctx.digest beam))

/-- The provisional result is computed by the checked aggregation, not
assumed. Even when it contains timing bounds and dependency witnesses,
missing evidence removes them in the actual public result. -/
theorem publicMissingCorrespondence (dispatcher : Dispatcher) {caller name server : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams (.list [encode call.replyTo, .integer input]))
    (source : AcceptedSource dispatcher deployment beams caller name server encode call input)
    (first : Entry) (rest : List Entry) (interval : Interval)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [AdapterProof.rawEntries encode (first :: rest), encodeInterval interval,
        AdapterProof.timingOptions fifo pre])
    (time : Elixir.ReductionBounds.ConditionalWait.Adapter.«timing/2»
      (AdapterProof.rawEntries encode (first :: rest))
      (AdapterProof.optionsTerm (AdapterProof.timingOptions fifo pre) interval
        (AdapterProof.rawEntries encode (first :: rest))) = .ok (timingRecord fifo pre fifoBound requested))
    (beam : Term) (selected : fields source.modules [server] = [beam])
    (classifier : MissingClassification dispatcher ctx raw (siteTerm caller name) values server beam
      (requestTerm encode call (.integer input))) :
    ∃ report, analyzeCertified dispatcher (siteTerm caller name) raw = .ok (ok report) ∧
      NoCoverage interval (atom "service_correspondence_not_established") fifo pre report ∧
      fields report ["assumptions"] =
        [evidenceAssumptions (AdapterProof.assumptionsValues (AdapterProof.rawEntries encode (first :: rest)))
          (missingEvidence (atom server) (ctx.digest beam))] ∧
      fields source.modules [server] = [beam] ∧
      fields (.map values) ["service_correspondence"] = [atom "nil"] ∧
      UnlicensedBasis ctx (.inspected server beam .deferred false) (missingEvidence (atom server) (ctx.digest beam)) := by
  let rows : Term := .list (AdapterProof.rows encode call (AdapterProof.kept encode (first :: rest)))
  let deps : Term := .list (AdapterProof.dependencies encode call (first :: rest))
  let assumptions := AdapterProof.assumptionsValues (AdapterProof.rawEntries encode (first :: rest))
  have computed := publicReport dispatcher siteModule siteFunction options source first rest interval lookup time
  have classified : classifyEvidence dispatcher
      (encodeReport encode call interval (siteTerm caller name) (atom server) (.integer input)
        rows deps (.map assumptions) (timingRecord fifo pre fifoBound requested)) raw =
      .ok (missingEvidence (atom server) (ctx.digest beam)) := by
    apply classifier.result
    cases interval <;> rfl
  have certified := certifiedMissingCorrespondence dispatcher (siteTerm caller name) raw encode call interval
    (atom server) (.integer input) rows deps (ctx.digest beam) fifo pre fifoBound requested assumptions computed classified
  refine ⟨_, certified, ?_, ?_, selected, classifier.noOptIn, UnlicensedBasis.missing _ _ classifier.noRecord⟩
  · cases interval <;> rfl
  · cases interval <;> rfl

/-- Discharge the timing equation for both accepted normalized forms.
The absence of service correspondence erases any computed upper bound. -/
theorem publicMissingCorrespondenceNormalized (dispatcher : Dispatcher) {caller name server : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams (.list [encode call.replyTo, .integer input]))
    (source : AcceptedSource dispatcher deployment beams caller name server encode call input)
    (first : Entry) (rest : List Entry) (interval : Interval)
    (fifo : Option AdapterProof.Durations) (allowance : AdapterProof.Allowance)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [AdapterProof.rawEntries encode (first :: rest), encodeInterval interval, normalizedTiming fifo allowance])
    (beam : Term) (selected : fields source.modules [server] = [beam])
    (classifier : MissingClassification dispatcher ctx raw (siteTerm caller name) values server beam
      (requestTerm encode call (.integer input))) :
    ∃ report, analyzeCertified dispatcher (siteTerm caller name) raw = .ok (ok report) ∧
      NoCoverage interval (atom "service_correspondence_not_established")
        (match fifo with | none => atom "nil" | some contract => AdapterProof.encodeContract contract)
        (AdapterProof.encodeAllowance allowance) report := by
  cases fifo with
  | none =>
    obtain ⟨report, computed, noCoverage, _⟩ :=
      publicMissingCorrespondence dispatcher siteModule siteFunction options source first rest interval
        (fifo := atom "nil") (pre := AdapterProof.encodeAllowance allowance)
        (fifoBound := atom "nil") (requested := atom "nil")
        lookup (AdapterProof.timingWithoutFifo interval encode (first :: rest)
          (AdapterProof.encodeAllowance allowance)) beam selected classifier
    exact ⟨report, computed, noCoverage⟩
  | some contract =>
    obtain ⟨report, computed, noCoverage, _⟩ :=
      publicMissingCorrespondence dispatcher siteModule siteFunction options source first rest interval
        (fifo := AdapterProof.encodeContract contract) (pre := AdapterProof.encodeAllowance allowance)
        (fifoBound := assumed (AdapterProof.maximum contract (first :: rest)))
        (requested := AdapterProof.requestedMaximum interval allowance (AdapterProof.maximum contract (first :: rest)))
        lookup (AdapterProof.timingExact encode first rest contract allowance interval) beam selected classifier
    exact ⟨report, computed, noCoverage⟩

/-- The requested interval and the covered interval are distinct. A
whole-call request remains incomplete regardless of the timing record. -/
def ScopedReport (encode : ReplyEncoding) (call : Call) (interval : Interval) (report : Term) : Prop :=
  fields report ["status", "requested_interval", "covered_interval", "uncovered_phases", "diagnostics"] =
    [(scopeFields interval).1, encodeInterval interval,
      pair (tagged "entered" (encode call.replyTo)) (encodeWait encode (.matchingReply call.replyTo)),
      (scopeFields interval).2.1, (scopeFields interval).2.2]

theorem wholeCallIncomplete (encode : ReplyEncoding) (call : Call) (report : Term)
    (scopeProof : ScopedReport encode call .callSendToReply report) :
    fields report ["status", "requested_interval", "covered_interval", "uncovered_phases", "diagnostics"] =
      [atom "incomplete", atom "call_send_to_reply",
        pair (tagged "entered" (encode call.replyTo)) (encodeWait encode (.matchingReply call.replyTo)),
        .list [atom "delivery_and_dispatch", atom "dispatch_to_fifo_entry"],
        .list [atom "uncovered_pre_queue_interval"]] :=
  scopeProof

/-- Interpret the requested upper bound, not an empirical sample. For a
whole-call claim the inequality is conditional on independent validity
of the pre-FIFO allowance; absent and empirical allowances give no bound. -/
def RequestedGuarantee (interval : Interval) (allowance : AdapterProof.Allowance)
    (fifo elapsedFifo elapsedPre : Nat) (requested : Term) : Prop :=
  match interval, allowance with
  | .queueEntryToReply, _ => requested = assumed fifo ∧ elapsedFifo ≤ fifo
  | .callSendToReply, .justified pre =>
      requested = assumed (fifo + pre) ∧ (elapsedPre ≤ pre → elapsedFifo + elapsedPre ≤ fifo + pre)
  | .callSendToReply, _ => requested = atom "nil"

theorem requestedGuaranteeExact (interval : Interval) (allowance : AdapterProof.Allowance)
    (fifo elapsedFifo elapsedPre : Nat) (validFifo : elapsedFifo ≤ fifo) :
    RequestedGuarantee interval allowance fifo elapsedFifo elapsedPre
      (AdapterProof.requestedMaximum interval allowance fifo) := by
  cases interval with
  | queueEntryToReply =>
    cases allowance <;> exact ⟨rfl, validFifo⟩
  | callSendToReply =>
    cases allowance with
    | absent => rfl
    | empirical amount => rfl
    | justified pre => exact ⟨rfl, fun validPre => Nat.add_le_add validFifo validPre⟩

section Positive

variable {dispatcher : Dispatcher} {decoder : DecoderMeaning} {matcher : ReplyMeaning}
variable {boundary : SourceBoundary dispatcher decoder matcher}
variable {ctx : EvidenceContext} {view : DeploymentView} {inv : Invocation}
variable {beams : List Term} {callerBeam serviceBeam raw : Term}
variable {modules : List (Term × Term)} {definitions : Definitions} {values : List (Term × Term)}
variable {encode : ReplyEncoding} {encodeId : Nat → Term}
variable {first : Entry} {rest : List Entry} {interval : Interval}
variable {checked : Bool} {id : Term} {multiplier : Int}

/-- Both timing forms and evidence paths preserve the FIFO guarantee and
exact requested/covered interval fields of the same certified report. -/
theorem publicScopeAndTiming (fifo : Option AdapterProof.Durations) (allowance : AdapterProof.Allowance)
    (premises : InvocationPremises boundary ctx view inv beams callerBeam serviceBeam raw
      modules definitions values encode encodeId first rest interval (normalizedTiming fifo allowance)
      checked id multiplier) :
    ∃ report, analyzeCertified dispatcher inv.site raw = .ok (ok report) ∧
      CoversInvocation encode inv report ∧ MatchingReturn inv multiplier ∧
      ScopedReport encode inv.call interval report ∧
      fields report ["timing"] = [computedTiming (first :: rest) interval fifo allowance] := by
  have composed := invocationComposition premises (normalizedTimingExact encode first rest interval fifo allowance)
  refine ⟨_, composed.1, composed.2.2.2.1, composed.2.2.2.2.2, ?_, ?_⟩
  · cases interval <;> rfl
  · cases interval <;> rfl

/-- A completed invocation's durations are supplied independently of the
report. validFifo bounds the actual FIFO-entry-to-matching-receipt time
by the actual entry's contract; the pre-FIFO time is separately justified.
No time bound is inferred from the operational wait trace alone. -/
theorem publicConditionalTiming (contract : AdapterProof.Durations) (allowance : AdapterProof.Allowance)
    (premises : InvocationPremises boundary ctx view inv beams callerBeam serviceBeam raw
      modules definitions values encode encodeId first rest interval (normalizedTiming (some contract) allowance)
      checked id multiplier)
    (reply : OTP.Reply) (returned : inv.after = .returned reply)
    (elapsedFifo elapsedPre : Nat)
    (validFifo : elapsedFifo ≤ AdapterProof.duration contract inv.snapshot.entry) :
    ∃ report, analyzeCertified dispatcher inv.site raw = .ok (ok report) ∧
      CoversInvocation encode inv report ∧ MatchingReturn inv multiplier ∧
      ScopedReport encode inv.call interval report ∧
      fields report ["timing"] =
        [AdapterProof.timingFields (AdapterProof.encodeContract contract) (AdapterProof.encodeAllowance allowance)
          (assumed (AdapterProof.maximum contract (first :: rest)))
          (AdapterProof.requestedMaximum interval allowance (AdapterProof.maximum contract (first :: rest)))] ∧
      (inv.actions.map OTP.Action.event).getLast? = some (.receivedReply inv.call.replyTo) ∧
      elapsedFifo ≤ AdapterProof.maximum contract (first :: rest) ∧
      RequestedGuarantee interval allowance (AdapterProof.maximum contract (first :: rest))
        elapsedFifo elapsedPre
        (AdapterProof.requestedMaximum interval allowance (AdapterProof.maximum contract (first :: rest))) := by
  obtain ⟨report, computed, coverage, matching, scopeProof, timing⟩ :=
    publicScopeAndTiming (some contract) allowance premises
  have valid := AdapterProof.maximumBoundsEntry contract premises.entry.covered validFifo
  exact ⟨report, computed, coverage, matching, scopeProof, timing, (matching reply returned).1,
    valid, requestedGuaranteeExact interval allowance _ elapsedFifo elapsedPre valid⟩

end Positive

end ReductionBounds.ConditionalWait.PublicProof.Guarantees
