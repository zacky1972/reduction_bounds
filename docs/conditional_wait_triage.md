# Lynx coverage of input and call resolution

Issue [#30](https://github.com/zacky1972/reduction_bounds/issues/30)
tests ReductionBounds at
`456984c971d185b30657d406cb0698d1699a39ef` (#27 on `dev`) with the
#30 probes and tests in this change. The checked Linux toolchain is
Elixir 1.20.0, Erlang/OTP 27.3.4.1, Lynx 0.4.0 from `mix.lock`, and
Lean 4.36.0. Translation uses the BEAM from the current build and the
protocol implementations available in this project.

```sh
MIX_ENV=test mix run --no-start scripts/conditional_wait_lynx_triage.exs
mix test test/reduction_bounds/conditional_wait_test.exs test/reduction_bounds/one_slot_fifo_test.exs
mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs
```

The script prints the OTP result and asserts the expected value for each
small reproduction. It then prints the Lynx translation status and any
compiler diagnostic. A reported translation failure is an observation,
so the script continues to the other probes. The Lean test separately
checks propositions about the translated definitions with the
ReductionBounds axiom audit and with caching disabled.

The original #30 results are recorded in the public API path and minimal
failure tables below. The [decoded caller proof
in the verification guide](conditional_wait_verification.md#caller-proof-over-decoded-definitions)
records the #34 follow-up. That follow-up replaces the Enumerable traversal
on the caller path and checks the compiled resolver starting at the decoded
definition map.

The [OTP service refinement](conditional_wait_verification.md#otp-service-refinement-from-fifo-entry)
records the #35 follow-up, including the checked callback and receipt
equations, their assumptions, and the remaining service grammar boundary.

The [public normalization and aggregation proof](conditional_wait_verification.md#public-option-normalization-and-aggregation)
records the #36 follow-up. It checks the new adapter used by the API
before and after the source-resolution boundary.

## Issue #33 rerun on the pinned Lynx revision

After #37, the dependency points to Lynx commit
[`8cc881a7ad25836c5201a5960a05cea61b85e5c1`](https://github.com/josevalim/lynx/commit/8cc881a7ad25836c5201a5960a05cea61b85e5c1)
with the [Lynx #103](https://github.com/josevalim/lynx/issues/103) fix. The
application version still reports 0.4.0. The rerun used Linux x86-64,
Elixir 1.21.0-rc.0, OTP 28.3.3 and Lean 4.36.0.

```sh
mix deps.get
git -C deps/lynx rev-parse HEAD
MIX_ENV=test mix run --no-start scripts/conditional_wait_lynx_triage.exs \
  binary beam_info debug_info \
  ReductionBounds.ConditionalWait.Source.read_modules/1 \
  ReductionBounds.ConditionalWait.Source.read_definitions/2 \
  ReductionBounds.ConditionalWait.Source.caller_definitions/2 \
  ReductionBounds.ConditionalWait.Source.resolve_reply/2 \
  ReductionBounds.analyze_conditional_wait/2
```

| Probe | OTP or translation result |
| --- | --- |
| `binary` | OTP returns `"ABC"` and Lynx assembles one Lean module. |
| `beam_info` | OTP returns the snippet's module identity. Lynx stops at `:file.native_name_encoding/0` through `:filename.rootname/2`. |
| `debug_info` | OTP returns Elixir debug info with the expected module and a definition list. Lynx stops at the same BIF. |
| `Source.read_modules/1` and `ReductionBounds.analyze_conditional_wait/2` | Translation reaches the same BIF through the production `:beam_lib.info/1` call. |
| `Source.read_definitions/2`, `Source.caller_definitions/2` and `Source.resolve_reply/2` | Translation reaches the same BIF through the production `:beam_lib.chunks/2` call. |

The new first diagnostic is at `filename.erl:1110`. The static call graph
includes the filename clauses of `beam_lib:beam_filename/1` at
`beam_lib.erl:1335`. In the checked OTP source, the binary clause returns
its input directly. This is evidence for a binary-only reachability
argument. The public proof would need to carry the binary invariant from
option validation through the module index and definition lookup for all
admitted inputs, including malformed binaries. The rerun used no cutoffs
and stopped before Lean elaboration for the blocked reader probes.
Further BEAM-path barriers beyond this diagnostic remain unmeasured.
The unfiltered rerun also reproduces the independent Enumerable cycle
in `FIFO.check/3` via `Enum.map/2` and the Range/IO/Enum cycle in
`FIFO.completion?/1`. Those affect the service matcher after decoding.

### Decoding contract and remaining obligations

- **Module index.** For a successful read of supplied BEAM binaries, each
  index key must be the module identity decoded from its bytes, and the
  value must be that same binary. Duplicate identities and unreadable
  binaries must yield the analyzer's existing diagnostics.
- **Definitions.** For an indexed module, the `Dbgi` chunk must yield
  `debug_info_v1` with backend `:elixir_erl` and an `:elixir_v1`
  definition list bearing the same module identity. The definition map
  must preserve each compiler key and its kind, metadata and ordered
  clauses. A missing module, absent chunk or mismatched format must fail
  closed. OTP regressions cover the accepted caller and server fixture,
  duplicate and unreadable input, missing modules, and stripped caller and
  server debug info. The public report for these failures has no covered
  interval or wait dependencies.
- **Proof.** Check the byte-to-identity and byte-to-definitions equations
  against OTP on the supported input fragment, including the malformed
  inputs covered by the contract. The OTP implementation also contains
  container decompression and external term decoding paths whose
  correspondence must be established wherever the fragment uses them.
  A separately justified binary decoder can satisfy the same contract.
- **Deployment.** Supply a separate witness that the binaries describe
  the running caller and the registered service. A correct decoder
  establishes what the supplied bytes contain. The deployment and
  registration premises belong to the public composition in
  [#37](conditional_wait_verification.md#composition-at-the-public-api-boundary).
  That composition retains #28's scope from FIFO entry through receipt
  of the matching reply.

Issue #33 remains open pending the decoder correspondence.

## Public API path

| Stage | Operations and evidence |
| --- | --- |
| `ReductionBounds.analyze_conditional_wait/2` → `ConditionalWait.analyze/2` → `normalize_options/1` | Checks option keys and applies defaults, then validates request ID, BEAM binaries, feasible-entry inputs, interval and timing assumptions. Translation of the public entry and of normalization stops in the `Keyword.keys/1` inspection path at a module cycle. Public tests exercise accepted options and malformed input. No general normalization or entry-coverage proof. |
| `Source.read_modules/1` and `read_definitions/2` | `:beam_lib.info/1` indexes supplied binaries by module and rejects duplicate modules. `:beam_lib.chunks/2` requires a matching module and Elixir debug info with definitions. Both stop in translation at the same unsupported BIF, including when the OTP probes use binary inputs. Runtime tests cover duplicate or unreadable beams, missing modules, and stripped server debug info. |
| `Source.resolve_call/3` → `caller_call/2` → `normalize_clause/1` | Looks up the supplied caller and function, normalizes compiler variable identity (name, context, version and counter), and preserves the clause/guard shape. Translation of the full resolver first stops at BEAM decoding. Isolated normalization and caller selection stop at the `Enum.map_reduce/3` cycle. Public regressions cover a renamed static module, a dynamic target, and a guard that prevents sending. |
| `Source.extract_call/3` and `guarded_call/2` | Both translate and elaborate. Lean checks the production extractor on the normalized `GenServer.call` shape: a literal atom target with infinite timeout returns the same target, request ID and integer argument. A variable target and a finite timeout are rejected in the tested examples. The target and normalized representation are inputs to the proof; compiler normalization, guard selection as a whole, and runtime registration are separate obligations. |
| `Source.resolve_reply/2` → `FIFO.check/3` | Reads the target's debug info and checks the one-slot server grammar, callback order, queue/admission operations and preservation of the original `from` into the deferred reply. Translation of the resolver stops at the BIF. Isolated `FIFO.check/3` stops through `Enum.map/2`, and `completion?/1` stops at the range-construction cycle. Analyzer tests reject a reply sent to the control caller and changed queue/callback behavior. The OTP reference test below supplies separate evidence for correlation. |
| `ConditionalWait.finish_result/3` → `Result.waits_for/2`, `finish/8`, `reject/6` | The adapter deduplicates entries and dependencies, aggregates per-entry cases and chooses the timing bound. Translation of the adapter reaches the `Enum.uniq/1` cycle. #27's checked production kernel still covers per-entry waits and report construction, including rejection and #28 interval reporting. Aggregation uses the stated membership-preservation contract. See [the #27 verification guide](conditional_wait_verification.md). |

## FIFO evidence on the #23 fixture

| Case | Analyzer evidence | Runtime and model evidence |
| --- | --- | --- |
| Initialization holds the slot | Complete for the assumed entry state. Admission depends on initialization release, then on the target's matching reply. | The running fixture records FIFO entry before release and grant after release. The #25 model separately proves the corresponding trace and waits. |
| Idle at entry | Complete for FIFO entry through the matching reply. No admission wait. | The running fixture returns the original caller's result. Immediate admission and the held gate have the same idle entry. A whole-call report still lists delivery/dispatch and dispatch-to-entry as uncovered (#28). |
| Unresolved server | Incomplete with `{:unresolved_server, server}` and no FIFO coverage when only the caller BEAM is supplied. | The fixture is the analyzer's code input, so absence from the supplied inputs does not establish absence from the runtime registry. |
| Wrong reply identity | The source variant using the control caller's `from` returns `:unsupported_reply_path` with no covered interval. | Two OTP `:gen_server.send_request/2` requests from the same process obtain distinct request IDs. The first reply is available to the first request while `:gen_server.wait_response/2` for the second still times out on a zero-time poll. Completing the second request delivers its own reply. In #25, a reply with the same caller and a different reference cannot take the target from awaiting to returned. |

OTP calls in the reference test observe reply selection independently
of the supported caller syntax, which is still `GenServer.call/3`.
The test orders events through fixture notifications and synchronous
control calls. Lynx 0.4.0 also provides a GenServer model for `server_law`. A separate
Lean check of its `Lynx.Servers.GenServer.callAnswer` verifies that it
ignores a different reference and accepts the matching one for the
tested tags and an arbitrary payload. The script also attempts to
translate the actual #23 `Service.init/1` and `Service.handle_call/3`.
They hit the `Enumerable` cycle through `Keyword.fetch!/2` and
`Enum.map/2` respectively. Model checking the unmodified fixture would
require those callbacks to translate. The OTP test, the Lynx runtime-model
lemmas, and the #25 traces remain separate pieces of evidence; there is
still no general refinement proof from OTP execution to a #25 trace.

## Minimal translation failures

To select a row, pass its name after the script path. For example:

```sh
MIX_ENV=test mix run --no-start scripts/conditional_wait_lynx_triage.exs binary beam_info debug_info
MIX_ENV=test mix run --no-start scripts/conditional_wait_lynx_triage.exs keyword map_reduce uniq range
```

Each reduced function's argument stays a variable in its compiled body.
The expected capability is translation of that operation with semantics
consistent with the recorded OTP result. All failures below occur before
Lean elaboration.

| Probe | OTP result | Lynx 0.4.0 and impact |
| --- | --- | --- |
| `binary` | `:erlang.list_to_binary([65, [66], <<67>>])` returns `"ABC"`. | Unsupported built-in. This operation also blocks translation of both BEAM entry points below. |
| `beam_info` | A compiled in-memory binary yields the snippet's module identity. | The translator inspects the OTP path through `:filename.rootname/2` and stops on the BIF. The module-indexing path cannot yet be checked. |
| `debug_info` | The same BEAM yields Elixir debug info with a matching module and a definition list. | The same BIF stops translation of `:beam_lib.chunks/2`, leaving extraction of caller and server definitions outside the proof. |
| `keyword` | `Keyword.validate([], count: 0)` returns `{:ok, [count: 0]}`. | Its inspection path enters an `Enum → Enumerable → Enumerable.CircularBuffer → Enum` cycle. `Keyword.keys/1` triggers the same family of cycle on the actual public path. |
| `map_reduce` | A two-element list returns `{[1, 2], 3}`. | The same `Enumerable` cycle blocks the normalization path independently of BEAM reading. The reported protocol implementation is available in this project even though the runtime input is a list. |
| `uniq` | `Enum.uniq([2, 1, 2])` returns `[2, 1]`. | The same cycle blocks translation of the production aggregation path. |
| `range` | `0..(3 - 1)` with variable count returns `0..2`. | `Range → IO → Enum → Range` via `IO.warn_once/3` blocks the isolated reply-template check. |

The OTP filename and warning branches appear in the static translation
graph. These diagnostics alone do not show those branches execute for
the checked binary inputs or positive range count. The probes used no
cutoffs. A future cutoff would need evidence that the omitted call is
unreachable over the admitted inputs, including any error case covered by
the claim. The observations identify translation limitations. No
generated Lean behavior disagreed with OTP in the checked cases, no
ReductionBounds failure was reproduced, and no proof-resource limit was
encountered.

## Upstream and remaining proof obligations

- [Lynx #103](https://github.com/josevalim/lynx/issues/103) tracked
  the missing BIF on the #30 baseline. The pinned-revision rerun above
  records the next translation diagnostic.
- [Lynx #17](https://github.com/josevalim/lynx/issues/17),
  [#51](https://github.com/josevalim/lynx/issues/51), and
  [#63](https://github.com/josevalim/lynx/issues/63) are prior reports
  on these families of stdlib or protocol translation cycles. The
  documented module-cycle restriction explains these rejections. #63
  was resolved for `Enum.zip/2` in Elixir. The supported-fragment
  question for the paths observed here is drafted below. Keep it separate from the BIF request.
- Prove that accepted BEAM input yields the definitions of the deployed
  caller and server, or expose the decoding contract explicitly. Show
  that normalization preserves variable binding, clause order and guards
  and that successful extraction denotes the call and request actually
  issued to the deployed locally registered service.
- Show that an accepted FIFO server implements the modeled transitions
  from FIFO entry onward. In particular, the queued and active payloads
  must retain the original OTP `from`, and only receipt of its matching
  reply may discharge the target wait. Compose this with the decoded
  caller and server identity and the feasible entry snapshots.
- Prove that public normalization and aggregation retain a representative
  for every feasible entry and every necessary wait. A conservative
  superset of waits is sufficient for sound coverage given the stated
  correspondence and valid duration bounds. Exactness beyond the
  per-entry theorem is a separate precision property.

Until those obligations are discharged, use the #27 result under its
correspondence premises: supplied BEAM corresponds to the deployment,
local registration is stable, request IDs are fresh and consistently
encode reply identities, and the supplied FIFO entry snapshots cover all
feasible entries. The bound also requires valid timing inputs. #28
continues to leave the phases before FIFO entry uncovered.

### Draft upstream documentation or feature request

**Document the supported fragment for list-only calls that reach module
cycles during translation**

On Lynx 0.4.0 with Elixir 1.20.0, OTP 27.3.4.1 and Lean 4.36.0,
ReductionBounds #30 reduces a caller-alpha-normalization blocker to
`Enum.map_reduce/3` on a proper list and a reply-template blocker to
range construction with a positive integer. Run the `map_reduce` and
`range` probes from the #30 script. OTP returns `{[1, 2], 3}` and
`0..2` respectively. Lynx reports the above protocol cycle and
`Range → IO → Enum → Range` before Lean elaboration. These cases are
related to #17, #51 and #63.

Is there a supported way to restrict protocol dispatch to the proven list
input and establish removal of an unreachable warning branch without
excluding any reachable behavior? If so, please document it with a
list-only example and its obligations. Otherwise, a focused candidate
would be support for just one of these paths, with a regression that
loads the competing protocol implementation or preserves the range
error/warning behavior outside the restricted domain. The regression
should check the translation and a Lean law for the intended input
fragment. The observed rejection alone gives no evidence of a semantic
defect in a translated program.
