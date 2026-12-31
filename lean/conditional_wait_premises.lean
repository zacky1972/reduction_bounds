set_option warningAsError true

namespace ReductionBounds.ConditionalWait.PublicProof.Premises

open Lynx (Dispatcher Term)
open API
open PublicProof

abbrev Definitions := List (Term × Term)

/-! The interfaces below specify independent inputs to the composition. The
existing AcceptedSource/publicCoverage are component-level interfaces. Neither
a report, its coverage status, nor membership in its dependency set defines
one of the witnesses below. -/

inductive AtomEncoding where
  | latin1
  | utf8

/-- The supported raw scanner's view, not a decoded executable or an OTP
debug-backend result. The first atom's bytes and the optional Dbgi payload
are retained verbatim. -/
structure Frame where
  encoding : AtomEncoding
  firstName : Term
  debug : Option Term

/-- External semantic boundary. These functions must independently describe
the supported formats and codec success/error behavior, not be defined by
calling the analyzer. In particular, externalTerm accepts exactly one ETF
term consuming the entire payload; definitions validates its compiler
records, preserving their keys, kinds, metadata and ordered clauses.
See the premise inventory for the raw format, rejection and trust limits. -/
structure DecoderMeaning where
  isGzip : Term → Bool
  gunzip : Term → Option Term
  rawFrame : Term → Option Frame
  atomName : AtomEncoding → Term → Option String
  externalTerm : Term → Option Term
  definitions : Term → String → Option Definitions

def frame (meaning : DecoderMeaning) (beam : Term) : Option Frame :=
  if meaning.isGzip beam then
    (meaning.gunzip beam).bind meaning.rawFrame
  else meaning.rawFrame beam

def moduleName (meaning : DecoderMeaning) (beam : Term) : Option String := do
  let view ← frame meaning beam
  meaning.atomName view.encoding view.firstName

def definitionsOf (meaning : DecoderMeaning) (beam : Term) (name : String) :
    Option Definitions := do
  let view ← frame meaning beam
  let actual ← meaning.atomName view.encoding view.firstName
  if actual = name then
    let payload ← view.debug
    let decoded ← meaning.externalTerm payload
    meaning.definitions decoded name
  else none

/-- Fold over the supplied list in order, retaining the exact input binary
(including a gzip envelope). Stop at the first unreadable/duplicate module.
Term.mapPut uses the same map representation as the translated components. -/
def indexFrom (meaning : DecoderMeaning) : List Term → List String →
    List (Term × Term) → Except Term (List (Term × Term))
  | [], _, entries => .ok entries
  | beam :: rest, seen, entries =>
    match moduleName meaning beam with
    | none => .error (atom "unreadable_beam")
    | some name =>
      if name ∈ seen then .error (tagged "duplicate_module" (atom name))
      else indexFrom meaning rest (name :: seen) (Term.mapPut (atom name) beam entries)

def index (meaning : DecoderMeaning) (beams : List Term) :
    Except Term (List (Term × Term)) :=
  indexFrom meaning beams [] []

theorem indexUnreadable (meaning : DecoderMeaning) (beam : Term) (rest : List Term)
    (seen : List String) (entries : List (Term × Term))
    (invalid : moduleName meaning beam = none) :
    indexFrom meaning (beam :: rest) seen entries = .error (atom "unreadable_beam") := by
  simp [indexFrom, invalid]

theorem indexDuplicate (meaning : DecoderMeaning) (beam : Term) (rest : List Term)
    (seen : List String) (entries : List (Term × Term)) (name : String)
    (decoded : moduleName meaning beam = some name) (duplicate : name ∈ seen) :
    indexFrom meaning (beam :: rest) seen entries = .error (tagged "duplicate_module" (atom name)) := by
  simp [indexFrom, decoded, duplicate]

def readDefinitions (meaning : DecoderMeaning) (modules : List (Term × Term))
    (name missing : String) : Except Term Definitions :=
  match Term.mapLookup modules (atom name) with
  | none => .error (tagged missing (atom name))
  | some beam =>
    match definitionsOf meaning beam name with
    | some definitions => .ok definitions
    | none => .error (tagged "debug_info_unavailable" (atom name))

theorem definitionsMissing (meaning : DecoderMeaning) (modules : List (Term × Term))
    (name missing : String) (absent : Term.mapLookup modules (atom name) = none) :
    readDefinitions meaning modules name missing = .error (tagged missing (atom name)) := by
  simp [readDefinitions, absent]

theorem definitionsUnavailable (meaning : DecoderMeaning) (modules : List (Term × Term))
    (name missing : String) (beam : Term)
    (present : Term.mapLookup modules (atom name) = some beam)
    (invalid : definitionsOf meaning beam name = none) :
    readDefinitions meaning modules name missing =
      .error (tagged "debug_info_unavailable" (atom name)) := by
  simp [readDefinitions, present, invalid]

def mapResult (result : Except Term (List (Term × Term))) : Term :=
  match result with
  | .ok entries => PublicProof.ok (.map entries)
  | .error reason => PublicProof.error reason

/-- Recognition of the deferred path is a syntactic check of the actual
ordered definitions, including request shape, participating helpers and
default callbacks. It does not establish a runtime trace. -/
structure ReplyMeaning where
  check : Definitions → String → Term → Except Term Unit

def replyResult (decoder : DecoderMeaning) (matcher : ReplyMeaning)
    (modules : List (Term × Term)) (server : String) (request : Term) : Term :=
  match readDefinitions decoder modules server "unresolved_server" with
  | .error reason => PublicProof.error reason
  | .ok definitions =>
    match matcher.check definitions server request with
    | .error reason => PublicProof.error reason
    | .ok () => atom "ok"

/-- Dispatcher correspondence at the three source boundaries. The equations
describe independently specified operation results, including rejections.
The admitted list domain is the proper binary-list/normal resource domain;
it is not restricted to successful indexing. No report appears here. -/
structure SourceBoundary (dispatcher : Dispatcher) (decoder : DecoderMeaning)
    (matcher : ReplyMeaning) where
  admitted : List Term → Prop
  read : ∀ beams, admitted beams →
    readModules dispatcher (.list beams) = .ok (mapResult (index decoder beams))
  caller : ∀ beams modules name, admitted beams → index decoder beams = .ok modules →
    callerDefinitions dispatcher (.map modules) name =
      .ok (mapResult (readDefinitions decoder modules name "unresolved_caller"))
  reply : ∀ beams modules site server request, admitted beams →
    index decoder beams = .ok modules →
    resolveReply dispatcher (.map modules) (decodedCall site (atom server) request) =
      .ok (replyResult decoder matcher modules server request)

/-- The actual invocation and pre-append observation are supplied by a
deployment/runtime witness, not constructed from AcceptedSource. The model
call is derived from the same original request (including both components
of its from pair). The action list represents its observed operational
microsteps, not the report's dependency list. -/
structure Invocation where
  callerModule : String
  callerFunction : String
  callerPid : Nat
  callerNode : Nat
  serverNode : Nat
  timeout : Term
  sentRequest : Term
  originalFrom : Term
  siteId : Nat
  serverModule : String
  serverPid : Nat
  argumentId : Term
  argumentInput : Int
  request : OTP.Request
  snapshot : OTP.Snapshot
  entryQueue : List OTP.Request
  observedHolder : Term
  observedQueueIds : List Term
  beforeEntry : List Event
  actions : List OTP.Action
  after : OTP.State

def Invocation.call (inv : Invocation) : Call :=
  ⟨inv.siteId, inv.serverPid, inv.request.replyTo⟩

def Invocation.site (inv : Invocation) : Term :=
  siteTerm inv.callerModule inv.callerFunction

def Invocation.requestTerm (inv : Invocation) : Term :=
  .tuple #[atom "check", inv.argumentId, .integer inv.argumentInput]

def Invocation.predecessors (inv : Invocation) : List OTP.Request :=
  match inv.snapshot.slot with
  | .active item => item :: inv.snapshot.queue
  | _ => inv.snapshot.queue

/-- Observations along this invocation: index 0 is its send, and the
functions are restricted to its modeled lifetime. The code/configuration
identities refer to deployed artifacts, not the analysis host. -/
structure DeploymentView where
  callerBeam : Nat → Nat → String → Option Term
  serviceBeam : Nat → Nat → Option Term
  registration : Nat → String → Option Nat
  siteName : Nat → Option (String × String)
  configuration : Nat → Option Term

structure DeployedInvocation (view : DeploymentView) (inv : Invocation)
    (callerBeam serviceBeam configuration : Term) : Prop where
  site : view.siteName inv.siteId = some (inv.callerModule, inv.callerFunction)
  callerCode : ∀ step, view.callerBeam step inv.callerPid inv.callerModule = some callerBeam
  serviceCode : ∀ step, view.serviceBeam step inv.serverPid = some serviceBeam
  registration : ∀ step, view.registration step inv.serverModule = some inv.serverPid
  configurationAgrees : ∀ step, view.configuration step = some configuration
  originalCaller : inv.request.replyTo.caller = inv.callerPid
  localCall : inv.callerNode = inv.serverNode
  infiniteTimeout : inv.timeout = atom "infinity"

/-- The model uses Nat request IDs and ReplyTo pairs. The actual API argument
and each actual relevant request ID (including a predecessor's ID) must be
encoded into the same report labels. Freshness of the original pair does
not in itself establish this label correspondence. -/
structure InvocationLabels (inv : Invocation) (encode : ReplyEncoding)
    (encodeId : Nat → Term) : Prop where
  canonical : ∀ id, Term.Canonical (encode id)
  injective : Function.Injective encode
  input : inv.argumentInput = inv.request.input
  sent : inv.sentRequest = inv.requestTerm
  fromPair : inv.originalFrom = pair (.pid [inv.request.replyTo.caller])
    (.reference [inv.request.replyTo.reference])
  argument : inv.argumentId = encodeId inv.request.id
  target : encodeId inv.request.id = encode inv.request.replyTo
  predecessors : ∀ item ∈ inv.predecessors, encodeId item.id = encode item.replyTo
  holderProjection : inv.observedHolder = encodeHolder encode inv.snapshot.entry.holder
  queueProjection : inv.observedQueueIds = inv.snapshot.queue.map (fun item => encodeId item.id)

/-- The caller supplies an independent reachable-entry analysis/contract.
Membership concerns the actual pre-append snapshot, not a snapshot selected
by the public API. Universal coverage is required by supplying this witness
for every feasible invocation. -/
structure EntryWitness (inv : Invocation) (entries : List Entry) : Prop where
  admissible : Admissible inv.call inv.snapshot.entry
  covered : inv.snapshot.entry ∈ entries

/-- Operational correspondence of this deployed invocation. These predicates
refer to concrete behavior (see guide); the trace is the projection of its
actual callbacks/receipts onto the existing model, including finite pending
prefixes. No liveness or elapsed-time property is asserted. -/
structure RuntimeWitness (inv : Invocation) (multiplier : Int) : Prop where
  prefixTrace : Prefix inv.call .awaitingAdmission inv.beforeEntry
  appended : inv.entryQueue = inv.snapshot.queue ++ [inv.request]
  trace : OTP.Trace inv.call.replyTo multiplier
    (OTP.atEntry inv.snapshot inv.request) inv.actions inv.after

/-- Reference proof metadata, separately provisioned by the application.
The external trust predicates below must justify provenance and verification,
not infer either from the digest or self-reported status flags. -/
structure ReferenceRecord where
  server : String
  beam : Term
  configuration : Term
  contract : Term
  sha : Term
  id : Term
  declaredStatus : Term
  declaredAudit : Term
  completeRecord : Term

structure EvidenceContext where
  records : List ReferenceRecord
  configuration : Term
  digest : Term → Term
  identifier : Term → Term
  provenance : ReferenceRecord → Prop
  verifiedReference : ReferenceRecord → Prop

/-- The projected record fields describe the exact record supplied to the
integrity check, not a separately chosen digest/verification status. -/
def RecordView (record : ReferenceRecord) : Prop :=
  fields record.completeRecord ["service", "beam", "configuration", "contract", "beam_sha256", "evidence_id"] =
    [atom record.server, record.beam, record.configuration, record.contract, record.sha, record.id] ∧
  ∃ verification, fields record.completeRecord ["verification"] = [verification] ∧
    fields verification ["status", "axiom_audit"] = [record.declaredStatus, record.declaredAudit]

def ApplicableRecord (ctx : EvidenceContext) (server : String) (beam : Term)
    (record : ReferenceRecord) : Prop :=
  RecordView record ∧ record.server = server ∧ record.beam = beam ∧
    record.configuration = ctx.configuration ∧
    record.contract = atom "one_slot_fifo_v1" ∧ record.sha = ctx.digest beam ∧
    record.declaredStatus = atom "ok" ∧ record.declaredAudit = atom "ok" ∧
    record.id = ctx.identifier record.completeRecord

/-- Match the first record passing the production applicability checks.
Provenance and verification are external obligations, not additional
checks performed by ServiceEvidence.lookup/5. -/
def FirstApplicable (ctx : EvidenceContext) (server : String) (beam : Term)
    (record : ReferenceRecord) : Prop :=
  ∃ before rest, ctx.records = before ++ record :: rest ∧
    ApplicableRecord ctx server beam record ∧
    (∀ earlier ∈ before, ¬ ApplicableRecord ctx server beam earlier)

def NoApplicable (ctx : EvidenceContext) (server : String) (beam : Term) : Prop :=
  ∀ record ∈ ctx.records, ¬ ApplicableRecord ctx server beam record

theorem firstApplicableExcludesNone {ctx : EvidenceContext} {server : String}
    {beam : Term} {record : ReferenceRecord}
    (first : FirstApplicable ctx server beam record) (none : NoApplicable ctx server beam) : False := by
  obtain ⟨before, rest, records, applicable, _⟩ := first
  have member : record ∈ ctx.records := by
    rw [records]
    simp
  exact none record member applicable

/-- Classification means a lookup over the resolved code and a separate
administrator-provisioned configuration. This does not itself establish any
service execution. Checked evidence takes precedence over an explicit
assumption; a missing record cannot authorize checked evidence. -/
inductive EligibleBasis (ctx : EvidenceContext) (server : String) (beam : Term) :
    Bool → Term → Prop where
  | checked (record : ReferenceRecord)
      (first : FirstApplicable ctx server beam record)
      (trusted : ctx.provenance record)
      (verified : ctx.verifiedReference record) :
      EligibleBasis ctx server beam true record.id
  | assumed (none : NoApplicable ctx server beam) :
      EligibleBasis ctx server beam false (atom "nil")

/-- Accepted-path dispatcher contract for evidence classification. It is
parameterized by the independently licensed basis and only the identity and
reply fields that the classifier consumes, not the analyzer's coverage,
dependency or timing result. The normalized option must declare the
assumption in the non-checked case; AcceptedOptions connects it to the
original proper keyword list passed to classify/2. -/
structure ClassifierBoundary (dispatcher : Dispatcher) (ctx : EvidenceContext)
    (inv : Invocation) (beam raw : Term) (values : List (Term × Term))
    (checked : Bool) (id : Term) : Prop where
  basis : EligibleBasis ctx inv.serverModule beam checked id
  option : checked = false →
    fields (.map values) ["service_correspondence"] = [atom "assume_one_slot_fifo_v1"]
  result : ∀ report,
    fields report ["call_site", "server", "request", "reply"] =
      [inv.site, atom inv.serverModule, inv.requestTerm,
        .map [key "destination" (atom "original_from"), key "kind" (atom "deferred")]] →
    classifyEvidence dispatcher report raw =
      .ok (eligibleEvidence checked (atom inv.serverModule) (ctx.digest beam) id)

/-- Independent inputs to the classifier's failure cases. A known server
may fail re-indexing, have a rejected or unresolved path, or have a recognized
deferred path but lack applicable evidence. An option cannot rescue source
rejection. These are observations of resolution/lookup, not coverage status. -/
inductive ClassifierPath where
  | rejected (reason : Term)
  | unresolved
  | deferred

inductive ClassifierInput where
  | unknownServer
  | unavailableBeam (server : String)
  | inspected (server : String) (beam : Term) (path : ClassifierPath) (assumed : Bool)

def unsupportedReason (reason : Term) : Prop :=
  reason = atom "unsupported_fifo_service" ∨ reason = atom "unsupported_reply_path"

/-- Meaning of an unlicensed classification, including both explicit-option
settings for rejected paths. The missing-evidence constructor applies only
to a recognized path without an applicable record or an explicit contract.
The final dispatcher-to-rejection composition is #47. -/
inductive UnlicensedBasis (ctx : EvidenceContext) : ClassifierInput → Term → Prop where
  | unknownServer :
      UnlicensedBasis ctx .unknownServer (missingEvidence (atom "nil") (atom "nil"))
  | unavailableBeam (server : String) :
      UnlicensedBasis ctx (.unavailableBeam server) (missingEvidence (atom server) (atom "nil"))
  | unsupported (server : String) (beam reason : Term) (assumed : Bool)
      (rejected : unsupportedReason reason) :
      UnlicensedBasis ctx (.inspected server beam (.rejected reason) assumed)
        (correspondence (atom "unsupported") (atom "nil")
          (atom server) (ctx.digest beam) (atom "nil"))
  | otherRejection (server : String) (beam reason : Term) (assumed : Bool)
      (other : ¬ unsupportedReason reason) :
      UnlicensedBasis ctx (.inspected server beam (.rejected reason) assumed)
        (missingEvidence (atom server) (ctx.digest beam))
  | unresolved (server : String) (beam : Term) (assumed : Bool) :
      UnlicensedBasis ctx (.inspected server beam .unresolved assumed)
        (missingEvidence (atom server) (ctx.digest beam))
  | missing (server : String) (beam : Term) (none : NoApplicable ctx server beam) :
      UnlicensedBasis ctx (.inspected server beam .deferred false)
        (missingEvidence (atom server) (ctx.digest beam))

/-- Explicit deployment applicability for the selected service proof. The
checked path is the concrete reference realization (multiplier 2); the
assumed path must supply the independently justified implementation-to-
operational-model relation instead. RuntimeWitness is required for both.
The application must establish the actual proper-list ID projection and
noninterference of the observation, not just the singleton proof example. -/
structure ServiceInvocation (ctx : EvidenceContext) (inv : Invocation)
    (view : DeploymentView) (callerBeam serviceBeam : Term)
    (checked : Bool) (id : Term) (multiplier : Int) : Prop where
  deployment : DeployedInvocation view inv callerBeam serviceBeam ctx.configuration
  basis : EligibleBasis ctx inv.serverModule serviceBeam checked id
  referenceMultiplier : checked = true → multiplier = 2
  execution : RuntimeWitness inv multiplier

/-- The existing provisional composition expects a compact Deployment.
Construct it from independent code observations, using step 0 for the
caller/service identity (the stronger witness requires stable identities at
all steps of the invocation). -/
def deployed (meaning : DecoderMeaning) (view : DeploymentView) (inv : Invocation) :
    Deployment where
  callerDefinitions := fun name =>
    (view.callerBeam 0 inv.callerPid name).bind (fun beam => definitionsOf meaning beam name)
  serviceBeam := view.serviceBeam 0
  registration := view.registration

/-- Successful source operands are facts about the independently specified
format and recognizer, not successful public analysis. Failures are
specified by SourceBoundary and are carried through the public proof in
the separate rejection obligation. -/
structure ResolvedInput (decoder : DecoderMeaning) (matcher : ReplyMeaning)
    (inv : Invocation) (beams : List Term) (callerBeam serviceBeam : Term)
    (modules : List (Term × Term)) (definitions : Definitions) : Prop where
  indexed : index decoder beams = .ok modules
  callerBytes : Term.mapLookup modules (atom inv.callerModule) = some callerBeam
  serviceLookup : Term.mapLookup modules (atom inv.serverModule) = some serviceBeam
  serviceBytes : fields (.map modules) [inv.serverModule] = [serviceBeam]
  callerDefinitions : definitionsOf decoder callerBeam inv.callerModule = some definitions
  callerNamed : inv.callerModule ≠ "nil"
  functionNamed : inv.callerFunction ≠ "nil"
  named : inv.serverModule ≠ "nil"
  shape : SupportedCaller definitions inv.callerFunction inv.serverModule inv.argumentInput
  reply : replyResult decoder matcher modules inv.serverModule inv.requestTerm = atom "ok"

/-- Bridge to #37's existing caller and aggregation theorems. The source
equations are consequences of the dispatcher/format/recognizer contracts;
deployment identity is independently witnessed. This lemma does not
construct a report or prove any wait coverage. -/
def acceptedSourceOf
    {dispatcher : Dispatcher} {decoder : DecoderMeaning} {matcher : ReplyMeaning}
    {view : DeploymentView} {inv : Invocation} {beams : List Term}
    {callerBeam serviceBeam configuration : Term}
    {modules : List (Term × Term)} {definitions : Definitions}
    {encode : ReplyEncoding} {encodeId : Nat → Term}
    (boundary : SourceBoundary dispatcher decoder matcher)
    (admitted : boundary.admitted beams)
    (resolved : ResolvedInput decoder matcher inv beams callerBeam serviceBeam modules definitions)
    (deployment : DeployedInvocation view inv callerBeam serviceBeam configuration)
    (labels : InvocationLabels inv encode encodeId) :
    AcceptedSource dispatcher (deployed decoder view inv) (.list beams)
      inv.callerModule inv.callerFunction inv.serverModule encode inv.call inv.request.input := by
  have callerRead : readDefinitions decoder modules inv.callerModule "unresolved_caller" =
      .ok definitions := by
    simp [readDefinitions, resolved.callerBytes, resolved.callerDefinitions]
  have argumentId : inv.argumentId = encode inv.call.replyTo :=
    labels.argument.trans labels.target
  have requestTermEq : inv.requestTerm = requestTerm encode inv.call (.integer inv.request.input) := by
    rw [Invocation.requestTerm, API.requestTerm, argumentId, labels.input]
  refine {
    modules := .map modules
    definitions := definitions
    indexed := ?_
    decoded := ?_
    deployedCaller := ?_
    deployedService := ?_
    stableLocalRegistration := ?_
    named := resolved.named
    shape := ?_
    reply := ?_ }
  · simpa [resolved.indexed, mapResult] using boundary.read beams admitted
  · simpa [callerRead, mapResult] using
      boundary.caller beams modules inv.callerModule admitted resolved.indexed
  · simp [deployed, deployment.callerCode 0, resolved.callerDefinitions]
  · exact ⟨serviceBeam, resolved.serviceBytes, deployment.serviceCode 0⟩
  · exact deployment.registration
  · simpa only [labels.input] using resolved.shape
  · rw [← requestTermEq]
    simpa [Invocation.site, resolved.reply] using
      boundary.reply beams modules inv.site inv.serverModule inv.requestTerm admitted resolved.indexed

/-- The public request arguments are the same encoded original request
used by the component proof, not a second independently selected input. -/
theorem acceptedOptionsOf {inv : Invocation} {encode : ReplyEncoding} {encodeId : Nat → Term}
    {raw : Term} {values : List (Term × Term)} {beams : Term}
    (labels : InvocationLabels inv encode encodeId)
    (options : AcceptedOptions raw values beams (.list [inv.argumentId, .integer inv.argumentInput])) :
    AcceptedOptions raw values beams (.list [encode inv.call.replyTo, .integer inv.request.input]) := by
  have id : inv.argumentId = encode inv.call.replyTo := labels.argument.trans labels.target
  simpa only [id, labels.input] using options

/-- Entry coverage is not inferred from normalization of the supplied
options. This exposes the independent witness to #46. -/
theorem actualEntryCovered {inv : Invocation} {entries : List Entry}
    (witness : EntryWitness inv entries) :
    Admissible inv.call inv.snapshot.entry ∧ inv.snapshot.entry ∈ entries :=
  ⟨witness.admissible, witness.covered⟩

/-- Handoff interface for the positive end-to-end composition. All witnesses
refer to the same invocation, same selected code, same raw options and
same caller-supplied entries. The classifier equation still describes
external behavior, but is restricted by independently licensed evidence
rather than by a presumed final analyzer result. -/
structure InvocationPremises {dispatcher : Dispatcher} {decoder : DecoderMeaning}
    {matcher : ReplyMeaning} (boundary : SourceBoundary dispatcher decoder matcher)
    (ctx : EvidenceContext) (view : DeploymentView) (inv : Invocation)
    (beams : List Term) (callerBeam serviceBeam raw : Term)
    (modules : List (Term × Term)) (definitions : Definitions) (values : List (Term × Term))
    (encode : ReplyEncoding) (encodeId : Nat → Term)
    (first : Entry) (rest : List Entry) (interval : Interval) (timing : Term)
    (checked : Bool) (id : Term) (multiplier : Int) : Prop where
  admitted : boundary.admitted beams
  resolved : ResolvedInput decoder matcher inv beams callerBeam serviceBeam modules definitions
  labels : InvocationLabels inv encode encodeId
  service : ServiceInvocation ctx inv view callerBeam serviceBeam checked id multiplier
  options : AcceptedOptions raw values (.list beams) (.list [inv.argumentId, .integer inv.argumentInput])
  entry : EntryWitness inv (first :: rest)
  optionFields : fields (.map values) ["entry_states", "interval", "timing"] =
    [AdapterProof.rawEntries encode (first :: rest), encodeInterval interval, timing]
  classifier : ClassifierBoundary dispatcher ctx inv serviceBeam raw values checked id

/-- The checked public gate can consume the independent classification
equation for a provisional report built by the existing report theorem.
This is just the identity/reply-field bridge: no coverage theorem occurs
in its premises or conclusion. -/
theorem classifierOnReport {dispatcher : Dispatcher} {ctx : EvidenceContext}
    {inv : Invocation} {beam raw : Term} {values : List (Term × Term)}
    {checked : Bool} {id : Term} {encode : ReplyEncoding} {encodeId : Nat → Term}
    (labels : InvocationLabels inv encode encodeId)
    (classifier : ClassifierBoundary dispatcher ctx inv beam raw values checked id)
    (interval : Interval) (cases deps assumptions timing : Term) :
    classifyEvidence dispatcher
      (encodeReport encode inv.call interval inv.site (atom inv.serverModule)
        (.integer inv.request.input) cases deps assumptions timing) raw =
      .ok (eligibleEvidence checked (atom inv.serverModule) (ctx.digest beam) id) := by
  have requestEq : requestTerm encode inv.call (.integer inv.request.input) = inv.requestTerm := by
    have label : inv.argumentId = encode inv.call.replyTo := labels.argument.trans labels.target
    rw [Invocation.requestTerm, API.requestTerm, label, labels.input]
  apply classifier.result
  cases interval <;> change
    [inv.site, atom inv.serverModule, requestTerm encode inv.call (.integer inv.request.input),
      .map [key "destination" (atom "original_from"), key "kind" (atom "deferred")]] = _
    <;> rw [requestEq]

end ReductionBounds.ConditionalWait.PublicProof.Premises
