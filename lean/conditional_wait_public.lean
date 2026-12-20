set_option warningAsError true

namespace ReductionBounds.ConditionalWait.PublicProof

open Lynx (Dispatcher Term)
open API
open Elixir.ReductionBounds.ConditionalWait («analyze_with/5» «analyze_call/4»)
open Elixir.ReductionBounds.ConditionalWait.Options («normalize/1»)
open Elixir.ReductionBounds.ConditionalWait.Source («resolve_decoded_call/3»)

def siteTerm (caller name : String) : Term := .tuple #[atom caller, atom name, .integer 2]

/-- The three function values supplied by `ConditionalWait.analyze/2`.
The equations below specify their returned values at the BEAM/service boundary. -/
def sourceFunction (name : String) (arity : Nat) : Term :=
  .function true "Elixir.ReductionBounds.ConditionalWait.Source" name arity #[]

def analyze (dispatcher : Dispatcher) (site options : Term) : Except Lynx.Exception Term :=
  «analyze_with/5» dispatcher site options (sourceFunction "read_modules" 1)
    (sourceFunction "caller_definitions" 2) (sourceFunction "resolve_reply" 2)

abbrev decodedCall := AdapterProof.callTerm

abbrev ok := OptionsProof.ok

def error (reason : Term) : Term := tagged "error" reason

theorem invalidOptions (dispatcher : Dispatcher) {caller name : String} (siteModule : caller ≠ "nil")
    (siteFunction : name ≠ "nil") (raw : Term)
    (normalized : «normalize/1» raw = .ok OptionsProof.invalid) :
    analyze dispatcher (siteTerm caller name) raw = .ok OptionsProof.invalid := by
  unfold analyze «analyze_with/5»
  simp [siteTerm, atom, siteModule, siteFunction, Lynx.Except.andAlso,
    Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1»,
    OptionsProof.invalid, tagged, pair, normalized]

/-- On accepted options, the two BEAM operations precede the actual decoded
caller resolver. Each operation uses the same index and site as the public API. -/
def readModules (dispatcher : Dispatcher) (beams : Term) : Except Lynx.Exception Term :=
  dispatcher.pure (sourceFunction "read_modules" 1) #[beams]

def callerDefinitions (dispatcher : Dispatcher) (modules : Term) (caller : String) :
    Except Lynx.Exception Term :=
  dispatcher.pure (sourceFunction "caller_definitions" 2) #[modules, atom caller]

def resolveReply (dispatcher : Dispatcher) (modules call : Term) : Except Lynx.Exception Term :=
  dispatcher.pure (sourceFunction "resolve_reply" 2) #[modules, call]

structure AcceptedOptions (raw : Term) (values : List (Term × Term))
    (beams arguments : Term) : Prop where
  normalize : «normalize/1» raw = .ok (ok (.map values))
  sourceFields : fields (.map values) ["arguments", "beam_binaries"] = [arguments, beams]

theorem resolvedPath (dispatcher : Dispatcher) {caller name : String} (siteModule : caller ≠ "nil")
    (siteFunction : name ≠ "nil") (options : AcceptedOptions raw values beams arguments)
    (indexed : readModules dispatcher beams = .ok (ok modules))
    (decoded : callerDefinitions dispatcher modules caller = .ok (ok definitions))
    (resolved : «resolve_decoded_call/3» definitions (siteTerm caller name) arguments =
      .ok (ok call)) :
    analyze dispatcher (siteTerm caller name) raw = (do
      let report ← «analyze_call/4» dispatcher modules call (.map values)
        (sourceFunction "resolve_reply" 2)
      pure (ok report)) := by
  unfold analyze «analyze_with/5»
  have ⟨normalized, sourceFields⟩ := options
  simp only [fields, List.map_cons, List.map_nil, atom] at sourceFields
  simp [siteTerm, atom, siteModule, siteFunction, Lynx.Except.andAlso,
    Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1»,
    normalized, OptionsProof.ok, tagged, pair, sourceFields]
  unfold readModules at indexed
  unfold callerDefinitions at decoded
  simp only [atom] at decoded
  simp only [siteTerm, atom] at resolved
  rw [indexed]
  simp only [bind, Except.bind, OptionsProof.ok, tagged, pair, atom]
  rw [decoded]
  simp only [OptionsProof.ok, tagged, pair, atom]
  erw [resolved]
  rfl

/-- Successful service/reply resolution sends the same normalized report input
and the original call identity to the proved adapter. -/
theorem acceptedReply (dispatcher : Dispatcher) (site server request : Term)
    (reply : resolveReply dispatcher modules (decodedCall site server request) = .ok (atom "ok"))
    (projection : Elixir.ReductionBounds.ConditionalWait.«report_options/1» (.map values) =
      .ok reportOptions) :
    «analyze_call/4» dispatcher modules (decodedCall site server request) (.map values)
      (sourceFunction "resolve_reply" 2) =
    Elixir.ReductionBounds.ConditionalWait.Adapter.«report/2» (decodedCall site server request)
      reportOptions := by
  unfold «analyze_call/4»
  simp only [decodedCall, AdapterProof.callTerm, key, atom] at reply ⊢
  unfold resolveReply at reply
  have lookup : Term.getMapKeys [atom "call_site", atom "request", atom "server"]
      (decodedCall site server request) = [site, request, server] := rfl
  simp only [decodedCall, AdapterProof.callTerm, key, atom] at lookup
  rw [lookup, reply]
  simp [projection]

/-- The #34 caller shapes, expressed at the output of the #33 decoder. -/
inductive SupportedCaller (definitions : List (Term × Term)) (name server : String)
    (input : Int) : Prop where
  | direct {raw : Term}
      (lookup : Term.getMapKeys [Caller.tuple [atom name, .integer 2]] (.map definitions) =
        [Caller.tuple [atom "def", .nil, raw]])
      (normalized : Elixir.ReductionBounds.ConditionalWait.Source.«normalize_clauses/1» raw =
        .ok (.list [Caller.directClause (Caller.normalizedBody (atom server) (atom "infinity"))]))
  | guarded {raw : Term} {reason : String}
      (lookup : Term.getMapKeys [Caller.tuple [atom name, .integer 2]] (.map definitions) =
        [Caller.tuple [atom "def", .nil, raw]])
      (normalized : Elixir.ReductionBounds.ConditionalWait.Source.«normalize_clauses/1» raw =
        .ok (.list [Caller.guardedClause (Caller.normalizedBody (atom server) (atom "infinity")),
          Caller.fallbackClause reason]))
      (guardHolds : 0 ≤ input)

theorem resolvesSupported (named : server ≠ "nil")
    (shape : SupportedCaller definitions name server input) (caller : String) (id : Term) :
    «resolve_decoded_call/3» (.map definitions) (siteTerm caller name) (.list [id, .integer input]) =
      .ok (ok (decodedCall (siteTerm caller name) (atom server)
        (.tuple #[atom "check", id, .integer input]))) := by
  cases shape with
  | direct lookup normalized =>
    exact Caller.resolveDirect named lookup normalized
  | guarded lookup normalized guardHolds =>
    have resolved := Caller.resolveGuarded (caller := caller) (id := id) (input := input)
      named lookup normalized
    rw [ite_eq_left guardHolds] at resolved
    exact resolved

/-- The deployed definitions and service code, with registration observed
throughout the invocation being analyzed. -/
structure Deployment where
  callerDefinitions : String → Option (List (Term × Term))
  serviceBeam : Nat → Option Term
  registration : Nat → String → Option Nat

/-- The #33 decoder must supply the indexed binaries and definitions. These
must agree with the deployment, and the registered process must stay the
same throughout the modeled invocation. The independent service/reply
check must accept that same call in that same module index. -/
structure AcceptedSource (dispatcher : Dispatcher) (deployment : Deployment)
    (beams : Term) (caller name server : String)
    (encode : ReplyEncoding) (call : Call) (input : Int) where
  modules : Term
  definitions : List (Term × Term)
  indexed : readModules dispatcher beams = .ok (ok modules)
  decoded : callerDefinitions dispatcher modules caller = .ok (ok (.map definitions))
  deployedCaller : deployment.callerDefinitions caller = some definitions
  deployedService : ∃ beam, fields modules [server] = [beam] ∧
    deployment.serviceBeam call.server = some beam
  stableLocalRegistration : ∀ step, deployment.registration step server = some call.server
  named : server ≠ "nil"
  shape : SupportedCaller definitions name server input
  reply : resolveReply dispatcher modules
    (decodedCall (siteTerm caller name) (atom server) (requestTerm encode call (.integer input))) =
      .ok (atom "ok")

theorem acceptedPath (dispatcher : Dispatcher) {caller name server : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams (.list [encode call.replyTo, .integer input]))
    (source : AcceptedSource dispatcher deployment beams caller name server encode call input)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [entries, encodeInterval interval, timing])
    (report : Elixir.ReductionBounds.ConditionalWait.Adapter.«report/2»
      (decodedCall (siteTerm caller name) (atom server) (requestTerm encode call (.integer input)))
      (AdapterProof.optionsTerm timing interval entries) = .ok result) :
    analyze dispatcher (siteTerm caller name) raw = .ok (ok result) := by
  rw [resolvedPath dispatcher siteModule siteFunction options source.indexed source.decoded
    (resolvesSupported source.named source.shape caller (encode call.replyTo))]
  erw [acceptedReply dispatcher _ _ _ source.reply
    (OptionsProof.publicReportInput values entries timing interval lookup), report]
  rfl

/-- The concrete report after resolution is the checked #36 aggregation.
The same report is used for every trace starting at a supplied entry. -/
theorem publicReport (dispatcher : Dispatcher) {caller name server : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams (.list [encode call.replyTo, .integer input]))
    (source : AcceptedSource dispatcher deployment beams caller name server encode call input)
    (first : Entry) (rest : List Entry) (interval : Interval)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [AdapterProof.rawEntries encode (first :: rest), encodeInterval interval, timing])
    (time : Elixir.ReductionBounds.ConditionalWait.Adapter.«timing/2»
      (AdapterProof.rawEntries encode (first :: rest))
      (AdapterProof.optionsTerm timing interval (AdapterProof.rawEntries encode (first :: rest))) =
        .ok timingReport) :
    analyze dispatcher (siteTerm caller name) raw = .ok (ok
      (encodeReport encode call interval (siteTerm caller name) (atom server) (.integer input)
        (.list (AdapterProof.rows encode call (AdapterProof.kept encode (first :: rest))))
        (.list (AdapterProof.dependencies encode call (first :: rest)))
        (AdapterProof.assumptionsTerm (AdapterProof.rawEntries encode (first :: rest))) timingReport)) :=
  acceptedPath dispatcher siteModule siteFunction options source lookup
    (AdapterProof.aggregateReportExact encode call interval first rest
      (siteTerm caller name) (atom server) (.integer input) timing timingReport time)

/-- The observed invocation must execute the resolved caller and the same
registered FIFO service throughout the trace. The caller's public request
ID is represented by `encode call.replyTo` for the original runtime `from`.
Admissibility supplies freshness, and membership supplies entry coverage.
The remaining runtime assumptions are those of #35's `OTP.Trace`. -/
theorem publicCoverage (dispatcher : Dispatcher) {caller name server : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams (.list [encode call.replyTo, .integer request.input]))
    (source : AcceptedSource dispatcher deployment beams caller name server encode call request.input)
    (first : Entry) (rest : List Entry) (interval : Interval)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [AdapterProof.rawEntries encode (first :: rest), encodeInterval interval, timing])
    (time : Elixir.ReductionBounds.ConditionalWait.Adapter.«timing/2»
      (AdapterProof.rawEntries encode (first :: rest))
      (AdapterProof.optionsTerm timing interval (AdapterProof.rawEntries encode (first :: rest))) =
        .ok timingReport)
    (canonical : ∀ id, Term.Canonical (encode id)) (injective : Function.Injective encode)
    (prefixTrace : Prefix call .awaitingAdmission beforeEntry)
    (trace : OTP.Trace call.replyTo multiplier (OTP.atEntry snapshot request) actions after)
    (identity : request.replyTo = call.replyTo) (admissible : Admissible call snapshot.entry)
    (covered : snapshot.entry ∈ first :: rest) :
    ∃ report, analyze dispatcher (siteTerm caller name) raw = .ok (ok report) ∧
      fields report ["covered_interval", "dependencies", "status", "uncovered_phases", "diagnostics"] =
        [pair (tagged "entered" (encode call.replyTo)) (encodeWait encode (.matchingReply call.replyTo)),
          .list (AdapterProof.dependencies encode call (first :: rest)),
          (scopeFields interval).1, (scopeFields interval).2.1, (scopeFields interval).2.2] ∧
      ∀ wait ∈ observedWaits call.replyTo (.entered call :: actions.map OTP.Action.event) ++
          remainingWaits call.replyTo (after.project call.replyTo),
        ∃ dependency, dependency.condition.Holds snapshot.entry ∧ dependency.wait = wait ∧
          ∃ value ∈ AdapterProof.dependencies encode call (first :: rest),
            AdapterProof.Same (encodeDependency encode dependency) value := by
  refine ⟨_, publicReport dispatcher siteModule siteFunction options source first rest interval
    lookup time, ?_, ?_⟩
  · cases interval <;> rfl
  · let execution : Execution call snapshot.entry :=
      ⟨admissible, beforeEntry, actions.map OTP.Action.event, after.project call.replyTo,
        prefixTrace, OTP.traceFromEntry trace identity admissible⟩
    intro wait required
    exact AdapterProof.necessaryDependency encode canonical injective execution covered required

/-- The public timing field uses the maximum over the same supplied entries.
The upper-bound conclusion requires valid elapsed-time premises for the
actual FIFO entry and, for a whole-call bound, its pre-FIFO prefix. -/
theorem publicTiming (dispatcher : Dispatcher) {caller name server : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams (.list [encode call.replyTo, .integer input]))
    (source : AcceptedSource dispatcher deployment beams caller name server encode call input)
    (first : Entry) (rest : List Entry) (interval : Interval)
    (contract : AdapterProof.Durations) (allowance : AdapterProof.Allowance)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [AdapterProof.rawEntries encode (first :: rest), encodeInterval interval,
        AdapterProof.timingOptions (AdapterProof.encodeContract contract)
          (AdapterProof.encodeAllowance allowance)])
    (covered : actual ∈ first :: rest)
    (validFifo : elapsedFifo ≤ AdapterProof.duration contract actual) :
    let fifo := AdapterProof.maximum contract (first :: rest)
    let requested := AdapterProof.requestedMaximum interval allowance fifo
    ∃ report, analyze dispatcher (siteTerm caller name) raw = .ok (ok report) ∧
      fields report ["timing"] = [AdapterProof.timingFields (AdapterProof.encodeContract contract)
        (AdapterProof.encodeAllowance allowance) (assumed fifo) requested] ∧
      elapsedFifo ≤ fifo ∧
      (∀ pre, allowance = .justified pre → elapsedPre ≤ pre → elapsedFifo + elapsedPre ≤ fifo + pre) := by
  refine ⟨_, publicReport dispatcher siteModule siteFunction options source first rest interval lookup
    (AdapterProof.timingExact encode first rest contract allowance interval), ?_, ?_, ?_⟩
  · cases interval <;> rfl
  · exact AdapterProof.maximumBoundsEntry contract covered validFifo
  · intro pre _ validPre
    exact AdapterProof.wholeBoundSound contract covered validFifo validPre

/-- The end of a returning trace is the receipt of the original deferred
reply. A send and a receipt addressed to another request cannot substitute. -/
theorem publicEndpoint
    (trace : OTP.Trace call.replyTo multiplier (OTP.atEntry snapshot request) actions (.returned reply))
    (identity : request.replyTo = call.replyTo) (admissible : Admissible call snapshot.entry) :
    (actions.map OTP.Action.event).getLast? = some (.receivedReply call.replyTo) ∧
      reply = OTP.deferredReply multiplier request := by
  refine ⟨OTP.returnedTraceEndsWithMatchingReply trace identity admissible, ?_⟩
  rw [← identity] at trace
  exact OTP.originalReplyOnReturn trace (identity ▸ admissible.fresh)


def rejection (interval : Interval) (site server request reason entries fifo pre : Term) : Term :=
  encodeRejection interval site server request (atom "nil") reason
    (AdapterProof.assumptionsTerm entries) (AdapterProof.timingFields fifo pre (atom "nil") (atom "nil"))

theorem rejectionFields (interval : Interval) (site server request reason entries fifo pre : Term) :
    fields (rejection interval site server request reason entries fifo pre)
      ["status", "covered_interval", "dependencies", "diagnostics"] =
      [atom "incomplete", atom "nil", .nil, .list [reason]] := by
  cases interval <;> rfl

private theorem rejectionExact (values : List (Term × Term)) (interval : Interval)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [entries, encodeInterval interval, AdapterProof.timingOptions fifo pre]) :
    Elixir.ReductionBounds.ConditionalWait.«reject/4» site
      (.tuple #[server, request, atom "nil"]) reason (.map values) =
      .ok (rejection interval site server request reason entries fifo pre) := by
  unfold Elixir.ReductionBounds.ConditionalWait.«reject/4»
  rw [OptionsProof.publicReportInput _ _ _ _ lookup]
  exact AdapterProof.rejectedAdapter interval site server request (atom "nil") reason entries fifo pre

/-- These are the three short circuits before service/reply verification,
including a #34 rejection such as a dynamic target or a failed caller guard. -/
inductive SourceFailure (dispatcher : Dispatcher) (beams arguments : Term)
    (caller name : String) (reason : Term) : Prop where
  | index (failed : readModules dispatcher beams = .ok (error reason))
  | read {modules : Term}
      (indexed : readModules dispatcher beams = .ok (ok modules))
      (failed : callerDefinitions dispatcher modules caller = .ok (error reason))
  | caller {modules definitions : Term}
      (indexed : readModules dispatcher beams = .ok (ok modules))
      (decoded : callerDefinitions dispatcher modules caller = .ok (ok definitions))
      (failed : «resolve_decoded_call/3» definitions (siteTerm caller name) arguments =
        .ok (error reason))

theorem rejectedSource (dispatcher : Dispatcher) {caller name : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams arguments)
    (failure : SourceFailure dispatcher beams arguments caller name reason)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [entries, encodeInterval interval, AdapterProof.timingOptions fifo pre]) :
    analyze dispatcher (siteTerm caller name) raw = .ok (ok
      (rejection interval (siteTerm caller name) (atom "nil") (atom "nil") reason entries fifo pre)) := by
  have finish : (do
      let report ← Elixir.ReductionBounds.ConditionalWait.«reject/4» (siteTerm caller name)
        (.tuple #[atom "nil", atom "nil", atom "nil"]) reason (.map values)
      pure (ok report)) = .ok (ok
        (rejection interval (siteTerm caller name) (atom "nil") (atom "nil") reason entries fifo pre)) := by
    rw [rejectionExact values interval lookup]
    rfl
  unfold analyze «analyze_with/5»
  have ⟨normalized, sourceFields⟩ := options
  simp only [fields, List.map_cons, List.map_nil, atom] at sourceFields
  simp [siteTerm, atom, siteModule, siteFunction, Lynx.Except.andAlso,
    Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1»,
    normalized, OptionsProof.ok, tagged, pair, sourceFields]
  cases failure with
  | index failed =>
    unfold readModules at failed
    rw [failed]
    exact finish
  | read indexed failed =>
    unfold readModules at indexed
    simp only [callerDefinitions, atom] at failed
    rw [indexed]
    simp only [OptionsProof.ok, tagged, pair, atom, bind, Except.bind]
    rw [failed]
    exact finish
  | caller indexed decoded failed =>
    unfold readModules at indexed
    simp only [callerDefinitions, atom] at decoded
    simp only [siteTerm, atom] at failed
    rw [indexed]
    simp only [OptionsProof.ok, tagged, pair, atom, bind, Except.bind]
    rw [decoded]
    simp only [OptionsProof.ok, tagged, pair, atom]
    erw [failed]
    exact finish

theorem rejectedReply (dispatcher : Dispatcher) {caller name : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams arguments)
    (indexed : readModules dispatcher beams = .ok (ok modules))
    (decoded : callerDefinitions dispatcher modules caller = .ok (ok definitions))
    (resolved : «resolve_decoded_call/3» definitions (siteTerm caller name) arguments =
      .ok (ok (decodedCall (siteTerm caller name) server request)))
    (failure : resolveReply dispatcher modules (decodedCall (siteTerm caller name) server request) =
      .ok (error reason))
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [entries, encodeInterval interval, AdapterProof.timingOptions fifo pre]) :
    analyze dispatcher (siteTerm caller name) raw = .ok (ok
      (rejection interval (siteTerm caller name) server request reason entries fifo pre)) := by
  rw [resolvedPath dispatcher siteModule siteFunction options indexed decoded resolved]
  have rejected := rejectionExact (site := siteTerm caller name) (server := server)
    (request := request) (reason := reason) values interval lookup
  unfold «analyze_call/4»
  have callFields : Term.getMapKeys [atom "call_site", atom "request", atom "server"]
      (decodedCall (siteTerm caller name) server request) =
      [siteTerm caller name, request, server] := rfl
  simp only [decodedCall, AdapterProof.callTerm, key, atom] at callFields failure ⊢
  unfold resolveReply at failure
  rw [callFields, failure]
  simp only [error, tagged, pair, atom, bind, Except.bind]
  erw [rejected]
  rfl

theorem missingEntries (dispatcher : Dispatcher) {caller name server : String}
    (siteModule : caller ≠ "nil") (siteFunction : name ≠ "nil")
    (options : AcceptedOptions raw values beams (.list [encode call.replyTo, .integer input]))
    (source : AcceptedSource dispatcher deployment beams caller name server encode call input)
    (lookup : fields (.map values) ["entry_states", "interval", "timing"] =
      [.nil, encodeInterval interval, AdapterProof.timingOptions fifo pre]) :
    analyze dispatcher (siteTerm caller name) raw = .ok (ok
      (encodeRejection interval (siteTerm caller name) (atom server)
        (requestTerm encode call (.integer input))
        (.map [key "destination" (atom "original_from"), key "kind" (atom "deferred")])
        (atom "missing_entry_states") (AdapterProof.assumptionsTerm .nil)
        (AdapterProof.timingFields fifo pre (atom "nil") (atom "nil")))) :=
  acceptedPath dispatcher siteModule siteFunction options source lookup
    (AdapterProof.missingEntries interval (siteTerm caller name) (atom server) _ fifo pre)

end ReductionBounds.ConditionalWait.PublicProof
