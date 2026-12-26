# Verification of conditional FIFO wait analysis

Run the development-time check from the repository root.

```sh
mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs
mix test test/reduction_bounds/conditional_wait_test.exs
```

The first command translates the compiled BEAM of
`ReductionBounds.ConditionalWait.Result` with Lynx. The public Elixir API
calls those same functions to compute per-entry waits and construct the
returned report. The test loads the #25 Lean model from
`lean/conditional_wait.lean` and checks the bridge in
`lean/conditional_wait_api.lean` in the same Lean module as the postlude.
The check uses the ReductionBounds axiom audit and bypasses the
persistent verification cache.

## Claims and assumptions by stage

| Stage | Evidence |
| --- | --- |
| Elixir option normalization and BEAM decoding | The #36 proof checks that normalization preserves supplied snapshots. The #33 correspondence still assumes the BEAM debug data describes the deployed modules. |
| Static call-site and server resolution, deferred reply correlation | The resolver checks the caller and one-slot server shapes. Regressions cover a changed static target, a reply to the wrong caller, a changed queue, and unresolved input. The Lean theorem takes the #25 correspondence relation as a premise. That relation requires the same call site, server and original reply identity, a feasible entry snapshot, and an execution following the supported FIFO transitions. |
| Per-entry waits | Lynx translates the production calculation. Lean proves the ordered admission dependencies and matching reply agree with #25 for an arbitrary finite queue, with the same identity encoding throughout. |
| Public conversion and interval status | Lynx translates the production report constructors. The proof checks the reported call, server, request, covered interval, dependencies and status. The complete case is scoped to FIFO entry through the matching reply. A whole-call request retains FIFO coverage and marks delivery/dispatch and admission as uncovered. Unresolved results report incomplete status and no covered interval. |
| Aggregation across feasible entries | The #36 proof checks the production adapter's stable deduplication and dependency union. Public regressions check overlapping predecessors and duplicate entry states. |
| Elapsed-time assumptions | Lean checks the arithmetic for a FIFO entry and preservation of a scoped bound. The timing conversion adds a whole-call allowance only in the assumed-bound branch. The reduction of several feasible cases uses the maximum of the per-entry bounds; each chosen bound must be valid for the actual interval. Deployment measurements and timing assumptions belong to #29. |

## Pre-admission regression (#28)

The theorem `matchedIdleDispatchTraces` in `lean/conditional_wait.lean`
provides immediate and pre-dispatch-wait traces for the same call and
idle FIFO-entry state, with identical FIFO event suffixes. Additional
Lean examples check that both witnesses return with receipt of the
matching reply as their last FIFO event, and instantiate the scoped
coverage theorem for the delayed witness as well as the immediate one.
The Lynx bridge uses the same per-entry case theorem for both; it does
not establish coverage before FIFO entry.

The public API regression in `test/reduction_bounds/conditional_wait_test.exs`
exercises three scenarios using the actual fixture caller and service:

- Immediate admission (no intentionally imposed pre-entry gate).
- A call sent before handler dispatch: suspend the idle service with
  `:sys.suspend/1`, trace the actual caller's `$gen_call` send, and resume
  only after observing that send while the service is still suspended.
  This checks a delivery/dispatch wait without assuming that the signal
  has already reached the mailbox at the point of the send observation.
- Admission held after dispatch, using the fixture gate before FIFO entry.

Each scenario observes the same idle and empty FIFO-entry snapshot,
slot grant and completion, checks that the active request retains the
original traced `from`, and awaits the caller's matching reply. The
regression compares the entire public report for each requested
interval across all three scenarios. FIFO-entry results are complete
and include the required matching-reply dependency; whole-call results
retain that FIFO coverage but remain incomplete with
`:delivery_and_dispatch` and `:dispatch_to_fifo_entry` uncovered. No
whole-call elapsed-time upper bound is inferred without timing inputs.

The regression uses explicit synchronization, not elapsed-time sleeps or
a presumed scheduler order. Assertion timeouts are test watchdogs only.
The suspension and send trace are test instrumentation, not deployment
timing evidence; the analyzer does not analyze the suspension itself
or statically bound the latency of OTP delivery or dispatch. The
Elixir analyzer runs independently of the development-time Lean check.

To check the regression, the model examples, and the compiled result
and public API bridges, run:

```sh
mix test test/reduction_bounds/conditional_wait_test.exs
mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs
mix test
mix test.lean
```

The full source-to-public-result correspondence remains subject to
the independent contracts tracked in #37. Runtime timing calibration
and validation remain in #29.

## Reproduction and toolchain

The baseline is ReductionBounds commit
`f397ca47b49a7a1f205c87c15e525e4be604be02` with the #27 patch. The
checked toolchain is Elixir 1.20.0, Erlang/OTP 27.3.4.1, Lynx 0.4.0 and
Lean 4.36.0. The checked `lib/reduction_bounds/conditional_wait/result.ex`
has SHA-256
`80252da00f868d26a8021eb6df00bcc49b4882a2e2b9f508eb0f37b0ea903020`.
The test translates the current build's BEAM on each run. Rerun the checks
after source, optimizer, runtime or translator changes.

Full source-to-model correspondence remains a separate proof obligation.
On the #27 baseline, a direct translation probe of the BEAM reader
reaches an unsupported OTP conversion via `:beam_lib.info/1` and
`:filename.rootname/2`. To repeat the translation probe:

```sh
MIX_ENV=test mix run --no-start -e '
  Lynx.Translation.new()
  |> Lynx.Translation.translate(ReductionBounds.ConditionalWait.Source, read_modules: 1)
  |> Lynx.Translation.assemble()
'
```

With Lynx 0.4.0 on OTP 27.3.4.1 the probe reports unsupported
`:erlang.list_to_binary/1`. The older 0.2.0 translator also stopped on
`:erlang.atom_to_list/1` when translating the whole entry point. This
earlier primitive has a model in 0.4.0. The translated core still relies
on Lynx's translation and runtime semantics. The source boundary and
possible further translation work are tracked in #30. See the
[Lynx coverage investigation](conditional_wait_triage.md) for the
production probes, the normalized call matcher proof, and the remaining
OTP correspondence obligations.

## Caller proof over decoded definitions

The caller follow-up in #34 starts at the decoded definition map.
`Source.resolve_call/3` reads BEAM and then calls
`Source.resolve_decoded_call/3`. The Lean test translates the latter
function and its actual normalization and extraction code with Lynx.
The traversal uses direct recursion over compiler AST lists and reads
variable metadata without Enumerable protocol dispatch or cutoffs.

`lean/conditional_wait_caller.lean` checks the following properties.

- Metadata lookup selects the first value for a compiler keyword key.
  Variable normalization uses the name, context, version and counter.
  Repeated references to the same key reuse its ordinal, and a map update
  preserves the bindings for distinct keys. Clause normalization traverses
  the clause list in order and starts with a fresh binding environment for
  each clause.
- For a decoded definition whose ordered normalized clauses have the
  supported direct or guarded shape, resolution preserves the call site,
  the literal target atom, and the original request ID and integer input.
  The interval argument of the matched `GenServer.call/3` is
  `:infinity`. For the supported guarded shape the call is only issued
  on nonnegative integers. Lean also checks rejection of a missing
  definition, a dynamic target and a fallback ordered before the guard.
- End-to-end examples at the decoded AST boundary connect real normalization
  to both call shapes. They quantify over the literal server and request
  arguments, and exercise the distinction between two versions of the
  same compiler variable and the irrelevance of line metadata. The general
  direct and guarded normalization lemmas permit arbitrary compiler
  identities under explicit binding witnesses. The extraction theorems
  apply once the ordered normalized shape has been established.

The target must name the intended service under stable local registration.
The supplied decoded definitions must describe the deployed caller.
BEAM decoding and the deployment correspondence belong to #33.
Runtime FIFO service and reply correspondence belong to #35. A resolved
caller alone supplies no FIFO coverage. The public API still checks the
server and its deferred reply path before reporting a complete result.

## OTP service refinement from FIFO entry

The #35 check starts with resolved service definitions, a feasible FIFO
entry snapshot and a stable local registration. The test requires the
unchanged compiled #23 fixture to pass the production service and reply
matcher. It then translates the fixture's Core `handle_call/3` and its
reachable helper code with Lynx. The proof uses that code to establish the
following correspondence.

| Service behavior | Checked correspondence |
| --- | --- |
| Open admission or release a held request | The callback passes the whole request, including its original `from`, to `enter/2`. Entry observes the pre-append snapshot and appends that same request before attempting to grant the slot. |
| Initialization holds the slot, the slot is idle, or a job is already active | Grant-next leaves a busy slot alone. When idle with queued work, grant-next takes the head and installs that exact request in the active slot. Releasing initialization makes the slot available and invokes grant-next. |
| Completion of the active request | The callback sends the deferred reply using the `from` stored in that active request, independently of the controller's `from`. The send precedes granting the next slot. The local normal-reply model sends the original reference tag to the original caller's mailbox. |
| Receipt | The Lynx GenServer selector accepts an ordinary reply in that mailbox only when its tag is the awaited reference. The trace theorem distinguishes send from receipt. |

The proof runner replaces the single observation-only `Enum.map/2` in
`enter/2` with `:lists.map/2` over the proper list from `:queue.to_list/1`,
with the function argument moved to the Erlang position. It checks the
translated projection on a singleton queue. The OTP queue calls and both
observer and deferred reply sends remain in the translated equations.
The runtime fixture BEAM is unchanged, and the proof uses no cutoffs.
The callback equations cover this accepted fixture with its actual observer
tag and multiplier. The trace refinement is independent of the observer
tag and is parameterized by the multiplier. There is no universal Lean
proof of the analyzer's service grammar for arbitrary decoded modules.

The bridge treats `:queue` as an opaque queue with its public FIFO
contract. Insertion appends the entire encoded request, and removal of
the head returns that request and the queue of remaining requests.
`QueueContract` records those assumptions using `:queue.to_list/1` as
the view. The callback lemmas and that contract connect the encoded
callbacks to the runtime transitions. The trace proof assumes serialized
callback state changes, fresh reply identities, and normal local
infinite-timeout calls. It does not establish liveness, handle server
crashes or forged replies, or justify the decoder's correspondence to
deployed code (#33). The same-caller regression uses OTP request IDs to
exercise reply selection and observes the original `from` in both the
pending queue and the active slot. A separate analyzer regression rejects
a service that substitutes the control caller's reply destination.

For every finite admitted runtime trace, `traceFromEntry` produces a
#25 FIFO run. `traceWaitOrder` accounts for both observed waits and waits
still outstanding. `traceCarriesOriginal` keeps the entire original
request through queueing and activation and relates the sent reply to that
request. `returnedTraceEndsWithMatchingReply` requires the matching
receipt as the last event of a returning trace. Later admissions only
append and cannot overtake the target. The proof begins at FIFO entry
and leaves both #28 pre-FIFO phases uncovered. Deployment timing and
schedule regression work remain in #29 and #31.

```sh
mix test.lean test/reduction_bounds/conditional_wait_otp_proof_test.exs
mix test test/reduction_bounds/conditional_wait_test.exs test/reduction_bounds/one_slot_fifo_test.exs
```

## Public option normalization and aggregation

The #36 check in `mix test.lean` translates the production
`ConditionalWait.Options` and `ConditionalWait.Adapter` modules with
Lynx. The API passes the normalized snapshots, interval, and timing
contract to this adapter. BEAM loading and resolution supply the call
identity separately. The proof uses the ReductionBounds axiom audit and
runs without translation cutoffs.

- The collector admits each recognized keyword once and preserves its
  value exactly. Validation updates the timing field and preserves the
  supplied entry list. The Lean checks cover decoding of proper keyword
  lists, duplicate and unknown keys, supported predecessor and snapshot
  validation, and rejection of invalid entry lists. Public regressions
  also cover malformed and improper inputs.
- The compiled adapter retains the first representative of each distinct
  entry and builds the #27 per-entry reports for those representatives.
  Every necessary modeled wait for a supplied feasible entry is present
  in the returned dependency union with an applicable condition. The
  proof uses BEAM exact equality for deduplication, including equality
  of maps regardless of key order. The encoding of request identities
  is injective and canonical, and the caller must supply a snapshot
  for every feasible entry state.
- The compiled report retains the #28 FIFO interval and both uncovered
  pre-FIFO phases on whole-call requests. Missing entry states and
  unresolved call or reply paths return an incomplete report with no
  covered interval. Maxima over all supplied entries preserve the
  upper-bound direction. Whole-call composition adds a pre-FIFO
  allowance only when it is supplied as an assumed upper bound.
  The validity of the input duration bounds belongs to #29.

The adapter uses explicit traversals to keep the proof independent of
the Enumerable and keyword translation cycles seen in #30. Its
deduplication and predecessor membership searches are quadratic in the
worst case. This check leaves BEAM-to-deployment correspondence to #33
and public API composition to #37.

## Composition at the public API boundary

The #37 proof in `lean/conditional_wait_public.lean` runs in
`mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs`.
It checks the compiled `ConditionalWait.analyze_with/5` reached by
`ReductionBounds.analyze_conditional_wait/2`. The public wrapper supplies
`Source.read_modules/1`, `Source.caller_definitions/2`, and
`Source.resolve_reply/2`. The Lean function applies the translated
analysis to those same function identities and states their results as
dispatcher premises. The translation includes the production normalizer,
decoded caller resolver, branch selection, report construction, and
aggregation. It uses the axiom audit without translation cutoffs.

| Stage | Obligation used by the composition |
| --- | --- |
| #33 BEAM indexing and decoding | Accepted binaries must map to their module identities and the actual decoded definitions used by resolution. Those definitions must describe the deployed caller and server. The decoder and deployed-code correspondence remain premises. |
| #34 caller and destination | For the supported direct caller or a supported guarded caller whose guard holds, the checked resolver preserves the site, literal local service name, original request ID and integer input. The literal name must keep resolving to the server that executes the trace. |
| #35 OTP execution | The matched service/reply check must succeed and the runtime execution must follow the checked FIFO transitions, with fresh reply identities and the original `from`. The callback correspondence is for the accepted #23 fixture under the OTP FIFO queue contract, serialized callback updates, and normal local infinite-timeout calls. For other service code, the API proof requires the same trace correspondence. |
| #36 public result | Accepted normalization feeds the supplied snapshots and timing contract to the adapter. Each feasible entry must be represented among the caller's snapshots. The identity encoding is canonical and injective. Deduplication and aggregation keep an applicable dependency for every required modeled wait of the actual FIFO trace. |

`publicCoverage` relates the returned dependency union to all waits
observed or still pending in the FIFO trace. `publicEndpoint` proves that
a returning trace ends in receipt of the original matching reply.
The covered interval begins at FIFO entry. A request for
`:call_send_to_reply` returns incomplete status and lists both
`:delivery_and_dispatch` and `:dispatch_to_fifo_entry` as uncovered,
while retaining the FIFO guarantee from #28. A whole-call timing bound
uses the maximum of valid per-entry FIFO bounds plus a separate valid
assumed upper bound on the pre-FIFO interval. The result still shows
both uncovered pre-FIFO phases. Absent and empirical allowances give no
whole-call upper bound. Deployment timing is tracked in #29.

The proof checks that invalid options return `{:error, :invalid_options}`
and that errors from indexing, definition lookup, caller resolution or
reply resolution produce incomplete reports with the corresponding
diagnostic and no covered interval. A resolved call with no entry
snapshots likewise returns an incomplete report. Public regressions
exercise these paths with OTP and the supplied BEAM binaries.

The public analyzer uses the
[independent binary decoder](conditional_wait_triage.md#independent-binary-decoder-for-issue-33)
for its module index and definition lookup. The decoder separates raw
chunk and payload checks from the OTP gzip, atom and ETF codecs, with
the latter at the runtime boundary. The #37 theorem still assumes
correspondence of those results to the supplied code and separately
requires the supplied code to describe the deployed caller and service.

The [#33 probe history](conditional_wait_triage.md#issue-33-rerun-on-the-pinned-lynx-revision)
records the earlier OTP reader on the Lynx revision that implements `:erlang.list_to_binary/1` for
[#103](https://github.com/josevalim/lynx/issues/103). On OTP 28.3.3, the
pinned translator reaches `:file.native_name_encoding/0` when traversing
the OTP filename path. The [binary-input probe](conditional_wait_triage.md#next-translation-obstacle)
specializes the unreachable input-name call site and exposes the next
barrier in `:zlib.gunzip/1`. Encrypted-debug-info key lookup can still use
filename processing when invoked through the earlier OTP reader.
