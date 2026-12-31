set_option warningAsError true

namespace ReductionBounds.ConditionalWait.PublicProof.Composition

open Lynx (Dispatcher Term)
open API
open PublicProof
open Premises

/-- The obligation is defined by the actual finite operational trace, not
by the API's dependency list. Include both observed and pending waits. -/
def requiredWaits (inv : Invocation) : List Wait :=
  observedWaits inv.call.replyTo (.entered inv.call :: inv.actions.map OTP.Action.event) ++
    remainingWaits inv.call.replyTo (inv.after.project inv.call.replyTo)

/-- Coverage is a property of the returned report itself. The witness is
a retained value in its dependency field, with the condition applicable
to the actual entry, even when aggregation removes duplicate terms. -/
def CoversInvocation (encode : ReplyEncoding) (inv : Invocation) (report : Term) : Prop :=
  ∃ deps : List Term, fields report ["dependencies"] = [.list deps] ∧
    ∀ wait ∈ requiredWaits inv,
      ∃ dependency, dependency.condition.Holds inv.snapshot.entry ∧
        dependency.wait = wait ∧
        ∃ value ∈ deps, AdapterProof.Same (encodeDependency encode dependency) value

/-- Return implies matching receipt of the original deferred reply. This
does not require a pending finite trace to make progress. -/
def MatchingReturn (inv : Invocation) (multiplier : Int) : Prop :=
  ∀ reply, inv.after = .returned reply →
    (inv.actions.map OTP.Action.event).getLast? = some (.receivedReply inv.call.replyTo) ∧
      reply = OTP.deferredReply multiplier inv.request ∧
      inv.originalFrom = pair (.pid [reply.to.caller]) (.reference [reply.to.reference])

/-- The independently witnessed trace retains the original request and,
if it returns, the matching reply. The proof applies to the reference
realization and the explicitly assumed correspondence alike. -/
theorem invocationEndpoint {inv : Invocation} {entries : List Entry} {multiplier : Int}
    {encode : ReplyEncoding} {encodeId : Nat → Term}
    (labels : InvocationLabels inv encode encodeId)
    (entry : EntryWitness inv entries) (runtime : RuntimeWitness inv multiplier) :
    OTP.carries inv.request multiplier inv.after ∧ MatchingReturn inv multiplier := by
  refine ⟨OTP.traceCarriesOriginal runtime.trace entry.admissible.fresh, ?_⟩
  intro reply returned
  have trace : OTP.Trace inv.call.replyTo multiplier (OTP.atEntry inv.snapshot inv.request)
      inv.actions (.returned reply) := by
    rw [← returned]
    exact runtime.trace
  have result := publicEndpoint trace rfl entry.admissible
  refine ⟨result.1, result.2, ?_⟩
  rw [result.2]
  exact labels.fromPair

/-- Exact identity of the final gated report. Evidence is tied to the
same service artifact as the decoded call and the operational witness. -/
def finalReport (ctx : EvidenceContext) (inv : Invocation) (encode : ReplyEncoding)
    (entries : List Entry) (interval : Interval) (timingReport serviceBeam : Term)
    (checked : Bool) (id : Term) : Term :=
  encodeReport encode inv.call interval inv.site (atom inv.serverModule)
    (.integer inv.request.input)
    (.list (AdapterProof.rows encode inv.call (AdapterProof.kept encode entries)))
    (.list (AdapterProof.dependencies encode inv.call entries))
    (evidenceAssumptions (AdapterProof.assumptionsValues (AdapterProof.rawEntries encode entries))
      (eligibleEvidence checked (atom inv.serverModule) (ctx.digest serviceBeam) id)) timingReport

/-- Positive public composition. The only computation equation beyond
InvocationPremises is the adapter timing component, discharged below for
the normalized options. Neither a final API result nor its wait coverage
is a premise. All conclusions concern one and the same returned report. -/
theorem invocationComposition
    {dispatcher : Dispatcher} {decoder : DecoderMeaning} {matcher : ReplyMeaning}
    {boundary : SourceBoundary dispatcher decoder matcher}
    {ctx : EvidenceContext} {view : DeploymentView} {inv : Invocation}
    {beams : List Term} {callerBeam serviceBeam raw : Term}
    {modules : List (Term × Term)} {definitions : Definitions} {values : List (Term × Term)}
    {encode : ReplyEncoding} {encodeId : Nat → Term}
    {first : Entry} {rest : List Entry} {interval : Interval} {timing timingReport : Term}
    {checked : Bool} {id : Term} {multiplier : Int}
    (premises : InvocationPremises boundary ctx view inv beams callerBeam serviceBeam raw
      modules definitions values encode encodeId first rest interval timing checked id multiplier)
    (time : Elixir.ReductionBounds.ConditionalWait.Adapter.«timing/2»
      (AdapterProof.rawEntries encode (first :: rest))
      (AdapterProof.optionsTerm timing interval (AdapterProof.rawEntries encode (first :: rest))) =
        .ok timingReport) :
    let report := finalReport ctx inv encode (first :: rest) interval timingReport serviceBeam checked id
    analyzeCertified dispatcher inv.site raw = .ok (ok report) ∧
    fields report ["call_site", "server", "request", "reply"] =
      [inv.site, atom inv.serverModule, inv.sentRequest,
        .map [key "destination" (atom "original_from"), key "kind" (atom "deferred")]] ∧
    fields report ["assumptions", "covered_interval", "dependencies"] =
      [evidenceAssumptions (AdapterProof.assumptionsValues (AdapterProof.rawEntries encode (first :: rest)))
        (eligibleEvidence checked (atom inv.serverModule) (ctx.digest serviceBeam) id),
        pair (tagged "entered" (encode inv.call.replyTo)) (encodeWait encode (.matchingReply inv.call.replyTo)),
        .list (AdapterProof.dependencies encode inv.call (first :: rest))] ∧
    CoversInvocation encode inv report ∧
    OTP.carries inv.request multiplier inv.after ∧ MatchingReturn inv multiplier := by
  dsimp only
  have source := acceptedSourceOf boundary premises.admitted premises.resolved
    premises.service.deployment premises.labels
  have options := acceptedOptionsOf premises.labels premises.options
  have classified := classifierOnReport premises.labels premises.classifier interval
    (.list (AdapterProof.rows encode inv.call (AdapterProof.kept encode (first :: rest))))
    (.list (AdapterProof.dependencies encode inv.call (first :: rest)))
    (AdapterProof.assumptionsTerm (AdapterProof.rawEntries encode (first :: rest))) timingReport
  have certified := certifiedPublicReport dispatcher premises.resolved.callerNamed
    premises.resolved.functionNamed options source first rest interval premises.optionFields time
    checked (ctx.digest serviceBeam) id classified
  have label : inv.argumentId = encode inv.call.replyTo :=
    premises.labels.argument.trans premises.labels.target
  have requestEq : API.requestTerm encode inv.call (.integer inv.request.input) = inv.sentRequest := by
    rw [premises.labels.sent, Invocation.requestTerm, API.requestTerm, label, premises.labels.input]
  have endpoint := invocationEndpoint premises.labels premises.entry premises.service.execution
  refine ⟨certified.1, ?_, ?_, ?_, endpoint.1, endpoint.2⟩
  · cases interval <;> change
      [inv.site, atom inv.serverModule, API.requestTerm encode inv.call (.integer inv.request.input),
        .map [key "destination" (atom "original_from"), key "kind" (atom "deferred")]] = _
      <;> rw [requestEq]
  · cases interval <;> rfl
  · refine ⟨AdapterProof.dependencies encode inv.call (first :: rest), ?_, ?_⟩
    · cases interval <;> rfl
    · let execution : Execution inv.call inv.snapshot.entry :=
        ⟨premises.entry.admissible, inv.beforeEntry, inv.actions.map OTP.Action.event,
          inv.after.project inv.call.replyTo, premises.service.execution.prefixTrace,
          OTP.traceFromEntry premises.service.execution.trace rfl premises.entry.admissible⟩
      intro wait required
      exact AdapterProof.necessaryDependency encode premises.labels.canonical premises.labels.injective
        execution premises.entry.covered required

/-- No dependence on a supplied timing result is needed for either
normalized timing form. This is computation, not an elapsed-time claim. -/
def normalizedTiming (fifo : Option AdapterProof.Durations) (allowance : AdapterProof.Allowance) : Term :=
  AdapterProof.timingOptions
    (match fifo with | none => atom "nil" | some contract => AdapterProof.encodeContract contract)
    (AdapterProof.encodeAllowance allowance)

def computedTiming (entries : List Entry) (interval : Interval)
    (fifo : Option AdapterProof.Durations) (allowance : AdapterProof.Allowance) : Term :=
  match fifo with
  | none => AdapterProof.timingFields (atom "nil") (AdapterProof.encodeAllowance allowance)
      (atom "nil") (atom "nil")
  | some contract => AdapterProof.timingFields (AdapterProof.encodeContract contract)
      (AdapterProof.encodeAllowance allowance) (assumed (AdapterProof.maximum contract entries))
      (AdapterProof.requestedMaximum interval allowance (AdapterProof.maximum contract entries))

theorem normalizedTimingExact (encode : ReplyEncoding) (first : Entry) (rest : List Entry)
    (interval : Interval) (fifo : Option AdapterProof.Durations) (allowance : AdapterProof.Allowance) :
    Elixir.ReductionBounds.ConditionalWait.Adapter.«timing/2»
      (AdapterProof.rawEntries encode (first :: rest))
      (AdapterProof.optionsTerm (normalizedTiming fifo allowance) interval
        (AdapterProof.rawEntries encode (first :: rest))) =
      .ok (computedTiming (first :: rest) interval fifo allowance) := by
  cases fifo with
  | none =>
    exact AdapterProof.timingWithoutFifo interval encode (first :: rest)
      (AdapterProof.encodeAllowance allowance)
  | some contract =>
    exact AdapterProof.timingExact encode first rest contract allowance interval

/-- For either eligible evidence path and either normalized timing form,
the actual public result contains every wait required by the invocation.
Since the public computation is fixed by dispatcher, site and raw options,
the guarantee applies to that same result for every admitted invocation
and every finite prefix satisfying the independent premises. -/
theorem publicConditionalWaitCoverage
    {dispatcher : Dispatcher} {decoder : DecoderMeaning} {matcher : ReplyMeaning}
    {boundary : SourceBoundary dispatcher decoder matcher}
    {ctx : EvidenceContext} {view : DeploymentView} {inv : Invocation}
    {beams : List Term} {callerBeam serviceBeam raw : Term}
    {modules : List (Term × Term)} {definitions : Definitions} {values : List (Term × Term)}
    {encode : ReplyEncoding} {encodeId : Nat → Term}
    {first : Entry} {rest : List Entry} {interval : Interval}
    {checked : Bool} {id : Term} {multiplier : Int}
    (fifo : Option AdapterProof.Durations) (allowance : AdapterProof.Allowance)
    (premises : InvocationPremises boundary ctx view inv beams callerBeam serviceBeam raw
      modules definitions values encode encodeId first rest interval (normalizedTiming fifo allowance)
      checked id multiplier) :
    ∃ report, analyzeCertified dispatcher inv.site raw = .ok (ok report) ∧
      CoversInvocation encode inv report ∧
      OTP.carries inv.request multiplier inv.after ∧ MatchingReturn inv multiplier ∧
      (checked = true → multiplier = 2) := by
  have composed := invocationComposition premises (normalizedTimingExact encode first rest interval fifo allowance)
  exact ⟨_, composed.1, composed.2.2.2.1, composed.2.2.2.2.1,
    composed.2.2.2.2.2, premises.service.referenceMultiplier⟩

/-- The coverage statement can be used with a report returned previously
for the same public input, rather than selecting a fresh existential
report for each finite operational trace. -/
theorem coverageOfReturnedReport
    {dispatcher : Dispatcher} {decoder : DecoderMeaning} {matcher : ReplyMeaning}
    {boundary : SourceBoundary dispatcher decoder matcher}
    {ctx : EvidenceContext} {view : DeploymentView} {inv : Invocation}
    {beams : List Term} {callerBeam serviceBeam raw : Term}
    {modules : List (Term × Term)} {definitions : Definitions} {values : List (Term × Term)}
    {encode : ReplyEncoding} {encodeId : Nat → Term}
    {first : Entry} {rest : List Entry} {interval : Interval}
    {checked : Bool} {id : Term} {multiplier : Int}
    (fifo : Option AdapterProof.Durations) (allowance : AdapterProof.Allowance)
    (premises : InvocationPremises boundary ctx view inv beams callerBeam serviceBeam raw
      modules definitions values encode encodeId first rest interval (normalizedTiming fifo allowance)
      checked id multiplier)
    (report : Term) (returned : analyzeCertified dispatcher inv.site raw = .ok (ok report)) :
    CoversInvocation encode inv report := by
  obtain ⟨actual, computed, coverage, _⟩ := publicConditionalWaitCoverage fifo allowance premises
  rw [returned] at computed
  have same : report = actual := by
    have equal : ok report = ok actual := Except.ok.inj computed
    simpa [OptionsProof.ok, tagged, pair] using equal
  rw [same]
  exact coverage

end ReductionBounds.ConditionalWait.PublicProof.Composition
