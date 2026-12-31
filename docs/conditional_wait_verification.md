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

## Issue #39: immutable scoped artifact and acceptance record

### Frozen implementation and reproduction status

The implementation input for the milestone #2 artifact is the immutable
[ReductionBounds revision 30856c3a](https://github.com/zacky1972/reduction_bounds/tree/30856c3aa2b2d142d05ec2f33e524719bf6f895c).
This is the committed #47 result following the #45 and #46 composition.
The five #47 files at this revision were compared with the final files
used for the reported successful #47 validation. The previous local
validation record is
`_build/conditional_wait_public_validation/20261231T020824Z-34998/`;
all nine listed commands were reported successful. The earlier report
is not an independent reproduction of the immutable commit, and its
configuration file and raw service evidence have not been inspected here.

| Input | Fixed value or evidence |
| --- | --- |
| ReductionBounds implementation | `30856c3aa2b2d142d05ec2f33e524719bf6f895c` (not the moving dev branch) |
| Lynx | `8cc881a7ad25836c5201a5960a05cea61b85e5c1` in the immutable `mix.lock` |
| Lean | `leanprover/lean4:v4.36.0` in both the pinned repository and Lynx toolchain files |
| Elixir and Mix | 1.21.0-rc.0; Mix commit `81a9e09` (compiled with Erlang/OTP 29) |
| Erlang/OTP and ERTS | OTP 29.2.1, OTP release 29, ERTS 17.1.4 |
| Lean executable | Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release, `arm64-apple-darwin24.6.0` |
| Lake | 5.0.0-src+611c117 (Lean 4.36.0) |
| Host and architecture | Darwin 27.3.0 arm64; recorded architecture `aarch64-apple-darwin` |
| Static-check runtime | Bun 1.3.0; staged executable version and SHA-256 recorded in the run logs |
| Fixture and checked compiler inputs | `test/fixtures/one_slot_fifo.ex`, `test/test_helper.exs` and the reference record's actual compiler options, BEAM compile information, source and proof input fingerprints; recorded fixture SHA-256 `3a447e77266c9ccdd2af2fb2472aaa12dca987541a97a9ed762e53556f99f785` |
| Test settings | Seed 0, 16 maximum concurrent test cases for ordinary and Lean suites, integration alias with two cases; independent proof checks explicitly use `cache: false` |
| Other configurations | Historical decoder comparisons and kernel checks in this guide are component evidence only; another full configuration is outside this artifact unless reproduced and recorded separately |

The #39 harness and this acceptance guide are separate from the frozen
implementation revision. No checked production code, proof or existing
test assertion is changed by the harness. Changes after the frozen
revision must not silently become part of its proof evidence. A newly
compiled reference BEAM may differ from another build due to compiler
settings or source paths; the exact bytes of each successful build must
have their own applicable checked record.

### Reproduce and retain the artifact

Install Git, the pinned Elixir/OTP environment, Elan with the Lean
toolchain above, Mix/Hex, and the repository's normal static-check
dependencies. The first reproduction records the exact Elixir and OTP
configuration actually used; the configuration then becomes the
comparison input for reproducing that claimed configuration. Use the
existing dependency lock, not dependency updates.

From the dev checkout containing the #39 harness:

```sh
bash scripts/freeze_conditional_wait_artifact.sh
```

The script creates a fresh detached Git worktree at the fixed revision,
fetches the locked Mix dependencies, checks the exact Lynx and Lean
pins, and runs the following focused and full checks. The existing
normal proof-cache policy is retained for the full suite; the compiled
public, decoder and reference checks still explicitly bypass it. The
worktree has independent build products rather than reusing the prior
checkout's local build. No retry is performed.

If the static check cannot download Bun due to a network or certificate
error, install the official Bun runtime, version 1.3.0, separately using
normal certificate verification. Supply its absolute executable path:

```sh
REDUCTION_BOUNDS_ARTIFACT_BUN=/absolute/path/to/bun \
  bash scripts/freeze_conditional_wait_artifact.sh
```

The harness stages only this executable in the new worktree, checks the
version before use, and records the actual version and SHA-256 digest
used by the static check. It does not copy existing project build
products, change the frozen source or dependency lock, bypass TLS
verification, or omit any check. Retain failed run records separately.

```sh
mix deps.get
mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs --seed 0 --max-cases 16
mix test.lean test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/conditional_wait_otp_proof_test.exs --seed 0 --max-cases 16
mix test test/reduction_bounds/conditional_wait_test.exs test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/one_slot_fifo_test.exs --seed 0 --max-cases 16
git diff --check HEAD
mix check
mix docs --warnings-as-errors
mix test --seed 0 --max-cases 16
mix test.lean --seed 0 --max-cases 16
mix test.integration --seed 0
```

After the fresh focused reference run, before the full Lean suite can
create further evidence, the harness retains the unique locally
generated reference and variant ETF records. The companion checker
`scripts/check_conditional_wait_artifact.exs` checks their linkage,
exact BEAM digest and record identifier, committed source input hashes,
actual compiler/configuration information, reference reports, audit
and cache fields, observation-rewrite scope, and all 12 variant rows
with the four interval/assumption combinations. It also retains the
original reference BEAM and readable summaries. It is an integrity
check of the evidence produced by the run, not an independent proof
or a verifier for untrusted ETF files.

The output is under
`_build/conditional_wait_artifact/<revision>-<UTC timestamp>-<process id>/`:

- `source.tar.gz`, `source-revision.txt`, `source-tree.txt` and the
  pinned lock/toolchain inputs identify the immutable source.
- `environment.txt`, `reproduction-configuration.txt` and the
  corresponding ETF record specify the actual checked configuration,
  including compiler options and fixture fingerprint. Preserve this
  actual configuration for reproduction; do not substitute a historical
  toolchain from another experiment.
- `service-evidence/`, `reference-service.beam` and the reference and
  variant evidence summaries identify the exact checked reference and
  the observed behavior of separately compiled variants. The summaries
  are not proof-records for those variants.
- `results.tsv`, individual command logs and final source/Lynx status
  reports capture the outcomes and clean input checks. A failure or
  missing record leaves the acceptance run incomplete; the script does
  not fabricate results or suppress failures.
- `acceptance-guide.md`, the two harness inputs, `status.txt`, and
  `SHA256SUMS` accompany the artifact. The manifest records integrity,
  not authentication; retain the directory in an immutable store.

For a repeat on the same configuration, supply the first successful
run's locally generated configuration ETF as the argument:

```sh
bash scripts/freeze_conditional_wait_artifact.sh /path/to/reproduction-configuration.etf
```

The new reference configuration, architecture, compiler options, test
settings, relevant recorded runtime settings and fixture fingerprint
must agree. The new checked BEAM/evidence pair is
retained separately because exact compiled bytes need not be identical
between builds. Verify the retained manifest from inside its directory
with `shasum -a 256 -c SHA256SUMS`. Run `mix check` and
`mix docs --warnings-as-errors` again on the dev checkout after the
#39 guide and example changes; the immutable worktree checks alone do
not validate those newly added documents.

### Recorded successful reproduction

The maintainer reported a successful fresh detached worktree run on
2026-12-31, with the environment recorded at 03:46:39 UTC. The retained
run directory is:

```text
_build/conditional_wait_artifact/30856c3aa2b2d142d05ec2f33e524719bf6f895c-20261231T034638Z-40511/
```

The preceding fixed values are taken from the reported
`reproduction-configuration.txt`, `environment.txt` and
`mix_version.log` for this run. The full compiler options are retained
in both the text and ETF configuration records, including enabled
debug information and documentation, relative source paths, column
information and the actual compiler defaults. The proof mode was
`shared`, with the normal proof cache setting `on`; the focused
uncached checks retain their explicit cache bypass. The recorded proof-related runtime overrides other than proof mode and
cache were unset; Bun was provided separately. The test seed and
concurrency settings were 0, 16 and 2 as specified above.

| Gate | Reported result |
| --- | --- |
| Detached worktree, locked dependencies and toolchain version commands | All successful |
| Focused public proof and decoder/reference proof checks | All successful |
| Reference and variant evidence checker | Successful |
| Focused ordinary OTP regressions and source diff check | Both successful |
| Bun staging and version checks, static checks and executable digest | All successful; `mix check` completed, including Dialyzer |
| Documentation generation | Successful with warnings treated as errors |
| Full ordinary, Lean and integration suites | All successful |
| Complete command record | 19 of 19 rows in `results.tsv` exited with status 0 |
| Final harness status | `PASS`, including the pinned source and Lynx clean-input gates |
| Manifest verification | All 42 listed files reported `OK` in the subsequent `shasum -a 256 -c SHA256SUMS` check |

The reported reference evidence record and matching variant record are
named using the following identifier:

`66100be2daf199f89880ba425ae157ee572cc95f243ae761fad3235058826483`.

The original reference BEAM, both ETF records, configuration,
source archive, logs and manifest remain in the retained run directory.
The identifier is a record identifier, not a substitute for the
separately checked BEAM digest or deployment provenance. The evidence
checker and manifest success are reported by the maintainer; this
retrospective guide does not independently inspect those binary files
or authenticate the bundle.

The earlier failed run used a separate run directory. Its static check was
blocked by TLS certificate validation while downloading Bun; the
successful run staged the version-checked executable without weakening
TLS validation or proof checks. It is the successful run, not the
earlier failed or development run, that establishes this scoped
artifact. Preserve its original manifest and acceptance guide unchanged;
this updated guide records the outcome retrospectively.

### Claim-to-evidence matrix

All paths and theorem names below refer to the frozen implementation.

| Paper claim | Evidence kind and location | Limit |
| --- | --- | --- |
| Required waits include observed and pending obligations | General model lemmas `fifoCoverage`, `completeCoverage` in `lean/conditional_wait.lean` | Admissible model execution, covering entry states; coverage rather than exactness or liveness |
| FIFO scope and pre-FIFO wait | General coverage and concrete `matchedIdleDispatchTraces` in the same model; deterministic public immediate, pre-dispatch and held-admission regressions | Same FIFO suffix does not bound earlier latency |
| Timing example of eight/four ticks and six-tick deadline | `firstRunCompletion`, `laterRunCompletion`, `firstRunMissesSix`, `laterRunMeetsSix` in `lean/first_run_timeout.lean`; `serviceBound` and `operationBound` are general model lemmas | Unit-rate model, immediate grant and receipt; not measured deployed response time |
| Decoded caller and static target | Compiled `resolveRawDirect`, `resolveRawGuarded`, `reorderedGuardRejected`, `dynamicTargetRejected` in `lean/conditional_wait_caller.lean` | Supported direct/guarded forms and decoded-binding contract, not arbitrary concurrent Elixir |
| Binary extraction | Compiled general `atomNameIsExactPrefix`, `definitionMapExact`, payload/duplicate lemmas and concrete container examples in `lean/conditional_wait_beam_decoder.lean`; raw/gzip OTP comparisons | No general byte decoder equivalence, executable validation or trusted codec proof |
| Reference FIFO and original reply identity | Compiled reference `observedEntryRefinement`, `grantRefinement`, `completionRefinement`, `sendsOriginalTag` and `receivesMatchingReply` in `lean/conditional_wait_otp_callbacks.lean`; `referenceServiceTrace`, `referenceServiceReturn` in `lean/conditional_wait_otp.lean` | Reference exact BEAM, checked callback scope, explicit queue/observation/runtime contracts; other variants are not checked by this proof |
| Aggregation and interval report | Compiled normalization and `necessaryDependency`, `reportRetainsWait` in `lean/conditional_wait_adapter.lean`; `certifyReportExact` and `certifyRejectionExact` in `lean/conditional_wait_api.lean` | Canonical injective labels and feasible-entry coverage; duplicate removal does not imply exact waits |
| Actual positive public API result | `InvocationPremises` in `lean/conditional_wait_premises.lean`; `invocationComposition`, `publicConditionalWaitCoverage`, `coverageOfReturnedReport` in `lean/conditional_wait_composition.lean` | Compiled `analyze_with_evidence/6` boundary, classifier and source dispatcher contracts, same invocation, both eligible evidence paths |
| Incomplete and rejected public results | `publicInvalidOptions`, `publicSourceFailure`, `publicReplyFailure`, `publicMissingEntries`, `publicMissingCorrespondenceNormalized`, `NoCoverage` in `lean/conditional_wait_guarantees.lean` | Declared normal success/error domain, not arbitrary exceptions |
| Scope and conditional duration at the final gate | `publicScopeAndTiming`, `wholeCallIncomplete`, `publicConditionalTiming`, `RequestedGuarantee` in the same file | Independent valid elapsed inputs, maximum over entries, justified addition only; no runtime worst-case, no progress claim |
| Operational examples and service scope | Deterministic ordinary OTP and reference test's 12 independent variant rows for both intervals and both assumption settings | Regression evidence; not a grammar-wide refinement or exhaustive scheduler search |

The direct Lean models and the compiled-code theorems are distinct
evidence. The focused reference and public proof tests require
successful reports and include the ReductionBounds axiom audit in
the postlude. The audit permits only `propext`, `Classical.choice`
and `Quot.sound` among collected axioms of the new declarations.
Translation, elaboration, proof and audit failures must make
validation fail; no `sorryAx` is accepted. Recursive translated
definitions use the recorded `partial_fixpoint` termination suffixes,
not new axioms or blanket translation cutoffs.
The compiled public composition, compiled reference callback check and
binary scanner check use no translation cutoffs. The separate
binary-filename regression in the public proof test cuts off
`:filename.rootname/2` and `:erlang.list_to_atom/1` only in unreachable
alternatives of its aligned binary input domain; this is not a general
BEAM-reader or filename proof. The historical zlib probe is not a
proof of the reachable gzip codec. The reference callback's proof-only
observation-map specialization and its domain are recorded in the
reference evidence as described below.

### Premise and trust inventory

| Premise or trusted boundary | Independent meaning and applicability evidence |
| --- | --- |
| Lean kernel, Lynx translation and runtime models | Pin exact source/toolchain; run compiled checks and audit. The artifact trusts the supported Core translation and built-in OTP models, not an independently proved general BEAM semantics. |
| OTP FIFO queue, serialized callback and normal local call | Whole requests append in order, oldest grant, no out-of-band mutation, fresh original reply tags and infinite timeout. Check runtime/deployment contracts and fixture transitions, not analyzer success. |
| Observation specialization | The proof only rewrites the observation call in `enter/2` to `:lists.map/2` with the same projected request IDs. The singleton checked bridge plus `ObservationContract` and actual observation equivalence/noninterference are required for every proper list encountered. |
| Binary extraction and codecs | #33 extraction theorems and raw/gzip comparison tests are evidence about the supported byte structures. Exact gzip expansion, atom conversion and ETF success/error correspondence to decoded definitions are independently trusted OTP/decoder contracts. |
| Supplied-code/deployed-code correspondence and registration | Source witnesses tie actual module/function/site, exact bytes, process and configuration to the invocation. Provision and verify deployment identities and stable local registration; byte or digest equality alone does not prove the running code or provenance. |
| Evidence selection and service relation | Exact applicable trusted record for the reference, or independently justified operational correspondence with explicit assumption for another recognized service. A matcher, label or self-reported audit is not a runtime witness. |
| Request/reply identities and entry coverage | Original OTP caller/reference, canonical injective report labels, request/argument agreement and actual pre-append holder/queue projection; all feasible entry states must be covered by the supplied set. These require the independent invocation/entry witnesses in #45. |
| Actual duration inputs | Valid bounds for the actual entry's residual, predecessor, target and handoff/reply work and separate valid pre-FIFO elapsed allowance on the same invocation. Measurement/calibration and supply assurance are external; empirical allowance and observed maxima are not guarantees. |

### API, verification guide and manuscript reconciliation

The public type and API documentation in `lib/reduction_bounds.ex`
separate status, service correspondence, requested and covered
intervals, cases, dependencies, diagnostics and timing.
The [public example](examples/conditional_wait.md) explicitly declares
the independent service assumption for its positive example and
describes trusted checked record provisioning. Its rejected caller
example illustrates that even assumed service correspondence does not
restore coverage. For eligible whole-call reports both pre-FIFO phases
remain uncovered. The scoped artifact therefore agrees with the API
contract; no production behavior change is proposed in #39.

The manuscript initially supplied for review was
`02PRO_realtime(7).tex` with `02PRO_realtime(7).bib`, titled
*Compositional Response-Time Analysis for Elixir Request--Response
Programs*. SHA-256 of the originally supplied TeX:
`85264fcd38bfcd0347f578665aa07e1f90002561eb464a53492fae8c84fc4ca6`;
of the originally supplied bibliography:
`96fdaa7011e4fd86e9f654d7146a145c10b0e2e887087cade6627b019360f157`.
These hashes identify the review inputs, not the revised paper.
The maintainer confirmed on 2026-12-31 that the revised manuscript and
bibliography were applied, its PDF was generated and its contents were
reviewed. The paper source remains in the separate paper repository.

| Manuscript location | Final reconciliation |
| --- | --- |
| Abstract and Introduction | The restricted fragment, finite-prefix coverage, independent conditions and eight/four-tick model agree with the checked scope and the successful #39 run. |
| Implemented conditional wait analysis and verification; bibliography entry | The revision is pinned to 30856c3a, with the earlier 177369f1 development revision retained as historical evidence and the #39 acceptance procedure cited. |
| Executable reference and public interface | The example explicitly assumes `service_correspondence: :assume_one_slot_fifo_v1`; the rejected negative-input example has no covered interval, dependencies or timing bound. The checked reference evidence must be independently provisioned. |
| Coverage theorem and interval boundary | Eligible reports retain FIFO-entry-to-matching-receipt coverage under the stated premises; whole-call requests retain both uncovered pre-FIFO phases. Rejected paths have no coverage. |
| Correspondence of compiled components | The reference observation bridge, original reply and aggregation match the checked scope. Syntactically recognized variants require applicable checked evidence or explicit, independently justified operational correspondence. |
| Conditional composition at the public boundary | The revised paper identifies `analyze_with_evidence/6`, the independent classifier contract, and the final #45--#47 coverage, rejection, scope and conditional timing results. |
| Binary decoding and trusted codecs | Scoped extraction and external codec assumptions are explicit. No claim of general decoder equivalence is made. |
| Reproduction and current evidence | The actual successful full reproduction records the pinned configuration and the 19 command and 42 manifest results. Historical component checks are not additional full configurations. |
| Lean verification of the introductory example and timing discussion | The eight/four-tick and six-tick results remain unit-rate model results, not measured deployment deadlines. |
| Scoped public guarantee and future work | #38, #28, #37 and #39 have completed their scoped tasks; broader decoder/service, Eta and deployment timing work remains outside the required milestone. |

### Closeout assessment and acceptance gates

Final technical acceptance was assessed on 2026-12-31. The maintainer
reported successful dev checks after the acceptance-record update:
`git diff --check`, `mix check` (76 source files checked by Credo,
145 files checked by CSpell, and zero Dialyzer errors or skips), and
`mix docs --warnings-as-errors`. The revised PDF was also generated
and reviewed successfully. The reported checks are not an independent
rerun by the author of this retrospective documentation update.

| Issue | Evidence permitting scoped closure |
| --- | --- |
| [#38](https://github.com/zacky1972/reduction_bounds/issues/38) | Closed: exact reference service scope, independent runtime contract, evidence policy, reference and variant checks. The successful #39 run reproduced and checked the reference and variant records. |
| [#28](https://github.com/zacky1972/reduction_bounds/issues/28) | Closed: matched-trace theorem and deterministic immediate, suspended-before-dispatch and held-admission OTP tests; both pre-FIFO phases remain uncovered even with conditional timing allowance. |
| [#37](https://github.com/zacky1972/reduction_bounds/issues/37) | Closed: #45 independent premises, #46 actual returned-report coverage and matching endpoint, #47 rejected paths, interval and conditional timing composition. All nine #47 validation commands were reported passing. |
| [#39](https://github.com/zacky1972/reduction_bounds/issues/39) | Closed: immutable reproduction, configuration, evidence bundle, 19 successful commands and 42 verified manifest entries, followed by the dev quality checks and revised paper review. See the [final acceptance comment](https://github.com/zacky1972/reduction_bounds/issues/39#issuecomment-8246569057). |
| [#24](https://github.com/zacky1972/reduction_bounds/issues/24) | Accepted: documented external Elixir API, compiled implementation coverage, three entry scenarios, deterministic OTP regressions, changed or unresolved paths, scope and conditional timing policy, and final #39 evidence. Recommend closure before its parent tracker. |
| [#22](https://github.com/zacky1972/reduction_bounds/issues/22) | Accepted: fixture and matching deferred reply, admission versus reply waits, initialization and idle entry states, changed and rejected service paths, usage example, and #24 implementation and certification result. Recommend closure after #24. |
| [Milestone #2](https://github.com/zacky1972/reduction_bounds/milestone/2) | All scoped technical acceptance criteria are satisfied. #44 is outside this milestone; the administrative closeout order is #24, #22, then the milestone itself. |

**Current #39 acceptance status: complete and closed.** The successful
immutable reproduction, exact checked configuration, record identifier
and manifest results are recorded above. The revised manuscript and
dev quality checks have been confirmed by the maintainer. The previous
nine successful statuses remain historical evidence, not results of
the new run. No additional implementation or proof change is required.

**Final milestone #2 technical acceptance: PASS (2026-12-31).**
The API implementation and certification (#24) and parent research
tracker (#22) satisfy their scoped acceptance criteria. The frozen
implementation and proof inputs are unchanged. This retrospective
editorial update records the acceptance; it does not modify the
original retained artifact or its manifest. It is not a claim that
the external premises hold in an arbitrary deployment. Public
distribution of the local evidence bundle has not been established.

Milestones #3 through #6 remain extension work: general decoder
correspondence (#33), broader service/protocol grammar and refinement,
Eta schedule exploration (#31), and deployment timing calibration and
validation (#29). No upstream response, general filesystem or zlib
model, or new deployment timing campaign is required for the scoped
claim. None of that work is presented as completed.

The remaining sections retain the historical development record
and the detailed proof and independent-premise inventory. Use the
frozen revision and actual #39 run rather than historical version
numbers or prospective issue wording when citing the final artifact.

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

## Certified service scope and independent contracts (#40)

This section is the design decision for milestone #2 at the baseline
`213c27abc061f619be03b4c0fb6e374c98b8ec52`. It specifies the required
behavior for #41 through #43 and #37. It is not a claim that the new
evidence classification or the corresponding API options are implemented
at this baseline. The existing examples and proof results described
elsewhere in this guide are evidence for the existing implementation.

### Recognized and checked service fragments

The production matcher in `ConditionalWait.FIFO.check/3` and the
caller resolver in `ConditionalWait.Source` define a recognized fragment:

- A two-argument caller issues a local `GenServer.call/3` at a literal
  module name with `{:check, id, input}` and `:infinity`. Its expanded
  definition is the supported direct form or the supported integer and
  nonnegative guard with error fallback. The selected path must issue
  the call. The service's zero-input rejection is not the deferred path.
- The service starts under its module name, initializes one occupied
  slot, an empty OTP queue, an observer and an admission gate that is
  open or configured to hold a request. Its recognized `handle_call/3` clauses occur in the expected
  order, including admission, opening the gate, initialization release,
  completion and failed control operations. The helpers for entry,
  grant, holder projection and observation must match.
- Admission retains the entire `{id, input, from}` request; entry
  appends it with `:queue.in/2`; a free slot takes the head with
  `:queue.out/1`. Completion replies using the stored original `from`
  and then attempts the next grant. The observation tag may be an atom
  and completion may multiply the input by an integer other than 2.
  The normalizer permits changes to module and variable names within
  these checks.
- `handle_continue/2` is excluded; `handle_info/2`, `handle_cast/2`
  and `code_change/3` must be absent or match the captured compiler/OTP
  defaults. Successful matching of the participating definitions is a
  syntactic result, not a proof of arbitrary behavior of a deployed
  module. Extra definitions cannot be used to bypass the runtime
  contracts below.

The **checked service subset** is initially restricted to the concrete
compiled #23 reference service for which #35 checks the actual callback
equations. Its observer tag is `:one_slot_fifo` and its multiplier is 2.
The source normalization proof for the caller (#34), general FIFO trace
lemmas (#35), and report aggregation proof (#36) can be reused, but do not
certify other service binaries simply because their normalized
definitions match. In particular, a parameter in the trace model does
not prove that the compiled completion callback implements that
parameter.

Milestone #2 deliberately does not require a proof of refinement for
every accepted module. Other recognized realizations are eligible for
conditional analysis only with the explicit service contract below.
Additional checked implementations may be admitted later by the same
evidence rule, without enlarging the recognized grammar or claiming a
universal correspondence theorem.

### Meaning and binding of service evidence

The versioned contract is named `:one_slot_fifo_v1`. A checked evidence
record is a result of development-time verification, not a claim supplied
as a normal analysis argument. #41 must provide the record and its
applicability check for the selected reference implementation; #42 must
preserve the result of that check in the production report.

The record must identify all of the following:

- The module identity and exact service BEAM bytes from the successful
  matcher and callback verification. Record SHA-256 for those bytes and
  retain an immutable reference to them. A trusted comparison by exact
  bytes is sufficient; a digest-only comparison additionally relies on
  the stated digest identity assumption. A module name, source text hash,
  normalized definitions or matching debug information alone is not
  identity of the compiled artifact.
- The ReductionBounds and Lynx revisions, Lean, Elixir and OTP versions,
  compiler inputs/settings, checked callback and helper definitions,
  proof artifact or theorem identifiers, successful check result and
  axiom audit. Record the proof-only Core observation-map rewrite and
  its scope as described in the preceding section; retain the original
  unmodified BEAM as the verified input.
- The independent premises under `:one_slot_fifo_v1`, the applicable
  caller/reply encoding and OTP behavior assumed by the checked
  refinement, and the toolchain configurations for which that record
  is valid. A successful check of one build cannot certify a different
  build or unspecified OTP behavior.

At analysis time, resolve the service module and the corresponding
supplied BEAM, check the recognized path, and look up an applicable
record from a trusted verification source (for example a pinned record
installed from the successful verification build). Match the checked
input identity and the record's contract and configuration scope. The
record identifies the verified input and its applicable configuration;
agreement of the actual deployment with that configuration remains an
independent premise rather than a fact inferred from the analysis host.
The lookup must not trust a freely supplied label, digest or claim that
a proof passed. The storage and lookup mechanism is an implementation
choice for #41/#42; its trust source and failure behavior are part of
the required evidence. The normal analyzer must not run Lean or Lynx.
A missing, stale, mismatched or inapplicable record cannot yield checked
evidence; this applies to a newly compiled reference fixture as well as
to a renamed variant. Compressed or rebuilt binaries require their own
checked identity unless an independently established byte
correspondence is added later.

The record concerns the supplied implementation, not a measurement of
the executing process. Decoder correctness, agreement of supplied and
deployed code, and applicability of the runtime premises remain separate
facts. Even a matched checked record is not unconditional certification
of a deployed invocation.

### Reference implementation check (#41)

From the repository root, run:

```sh
mix test.lean test/reduction_bounds/conditional_wait_otp_proof_test.exs
```

The test resolves the fixture caller with the production decoder and matcher,
then obtains Core from the **same** original service BEAM. It translates
`handle_call/3` and its reachable helpers without cutoffs or the persistent
cache, uses the runner's ReductionBounds axiom audit (including the
postlude) and requires successful uncached reports before exporting evidence.

The original #35 equations for admission and opening the held gate, release,
grant, completion, original tag send and matching receipt remain the basis
of the check. The additional lemmas are:

- `OTP.Callbacks.observedEntryRefinement`: with `QueueContract` and
  `ObservationContract`, entry projects the pre-append queue to its ordered
  IDs, appends the **whole** request (including its original reply identity),
  and enters the model at the accepted FIFO snapshot.
- `OTP.referenceServiceTrace`: for the reference multiplier 2, every valid
  finite post-entry trace preserves the ordered observed and remaining waits
  and carries the original request or its reply.
- `OTP.referenceServiceReturn`: a returned trace ends in matching receipt,
  and its reply is the reference result addressed to the original caller
  and tag, not the completion controller.

No progress assumption turns a finite pending trace into a return. The
interval starts at FIFO entry as in #28, not at the earlier call send or
server dispatch. These lemmas compose existing callback equations and
abstract transitions under the independent contracts; they are not a
general operational semantics for arbitrary BEAM code.

The production matcher checks the precise source shape of the observation
(`Enum.map(:queue.to_list(state.queue), &elem(&1, 0))`). The Core rewrite
changes just one call within `enter/2`, preserving both argument expressions.
The original and rewritten Core inputs are fingerprinted and the existing
`singletonObservation` checks the translated closure on a singleton.
For arbitrary finite queues, the independent observation premise requires
that the actual `Enum.map/2` on the proper request list and the specialized
`:lists.map/2` with that closure both succeed with exactly the ordered IDs;
the dispatcher must support that projection. `ObservationContract` makes
the specialized side of this premise explicit in the checked entry equation.
No general Enum equivalence, arbitrary dispatcher behavior, or fixed
maximum queue length is established by the singleton check. The observation
send must also succeed without changing service state or reply selection,
as required by the independent runtime contract.

After verification and its applicability regressions succeed, the test
writes a record to `_build/test/service_evidence/<evidence_id>.etf` (relative
to the configured Mix build path). The record retains the original BEAM
bytes, SHA-256, compiler options and compile information, source revision
and working-tree status, source fingerprints, exact toolchain versions and
clean tracked Lynx revision, proof inputs fingerprint, theorem identifiers,
reports, audit result and the observation rewrite scope. The ID covers the
record contents. A dirty ReductionBounds tree is identified by its base
revision, status and input fingerprints, not represented as an unchanged
commit. The original service BEAM is not modified.

`ServiceEvidence.lookup/5` accepts only a separately provisioned trusted
record collection and a selected checked configuration. It re-resolves the
caller site and arguments, rechecks the service matcher, and requires exact
service module, BEAM bytes, contract and configuration equality as well as
record integrity. Missing or mismatched evidence yields
`:not_established`. The tests include a different valid BEAM with identical
decoded definitions and module name. There is no implicit search of a
writable build directory, or acceptance of evidence flags from normal API
options. A record digest provides integrity, not authentication; only
records retained from successful, trusted verification builds may be
provisioned. The normal analyzer does not run Lean or read these files.
The report classification and trusted record provisioning interface are
implemented by #42, as described below. Runtime agreement with the selected configuration and
all independent premises below are still required.

### Independent service and deployment contracts

The following is the meaning of `:one_slot_fifo_v1`. It is required of
both checked and assumed service correspondence; the difference is the
evidence for the implementation portion, not a different model of waits.
For the checked case, #41 must relate the checked callback equations to
these operational rules under the external premises. For the assumed
case, the application owner explicitly supplies that relation for this
recognized implementation, using independent implementation or runtime
evidence. Neither a successful matcher nor an analyzer report establishes
these external premises.

Let a concrete request be the triple `(id, input, from)`, where
`from` is the actual original OTP reply destination and tag. The
concrete service view consists of the active slot, the ordered list
of whole pending requests and the admission gate. Relate that view
to the modeled `OTP.Snapshot`, `OTP.Request` and `OTP.State` as follows:
the initializing and idle slots have those same meanings, an active slot
keeps the whole request, and the ordered list view equals the modeled
queue in order and identity. The projection of the slot and list to
request labels yields exactly the supplied entry snapshot for the
invocation; it is not inferred from a successful analysis. Use a
canonical, injective encoding relating relevant distinct request and
reply identities to report labels, as required by #36 and #37.

The supported execution relation is specified by concrete operations,
not by equality of wait sets or by a complete analyzer result.

| Operation | Required correspondence |
| --- | --- |
| Initialization and admission | Start with the initial slot, empty queue and the recognized gate. Preserve the original request through admission. A held call is not yet in the FIFO; opening the held admission passes that same request to entry. Reject the zero-input direct reply from the deferred fragment. |
| FIFO entry | At actual insertion into the application's admission order, observe the slot and pre-append queue. Append the whole incoming request once, in tail position, before trying to grant the slot. The observed pre-append event is evidence for that snapshot only when it is related to this successful entry in the same serialized callback. It is not a wall-clock observation of call send or mailbox receipt. |
| Grant and release | No existing active request or initialization is displaced by a grant attempt. Releasing initialization frees its slot. An idle slot with a nonempty queue takes exactly the head; the same whole request becomes active and the remaining queue retains order. An empty queue leaves the slot idle. Later admissions cannot overtake earlier queued requests. |
| Completion | Complete only the selected active request. Compute the recognized integer payload and send the reply to its stored original `from`, not the controller. Send precedes freeing the slot and any next grant. Failed control calls do not change the queue or slot. |
| Receipt | The calling invocation receives the normal matching reply with its original identity. Sending a reply, notification of completion or receipt of another request's reply is not the matching receipt. |
| Other behavior | Unrelated steps preserve the projection onto the target and preceding requests. Observation sends and extraction of queued IDs do not change admission, grant, request identity or reply destination; their successful evaluation and absence of interference are part of the scope. No transition outside these rules may replace or reorder the target or its predecessors. |

One concrete serialized callback may correspond to several model steps
(for example entry followed by grant, or completion followed by reply
send and next grant). The connection preserves that order, the whole
request and its matching receipt, including intermediate states of a
finite prefix. It need not establish that a further step is eventually
taken. It must not infer any finite elapsed duration from these
operations. #41 supplies the checked implementation-to-operation
relation; #37 will combine it with the caller, deployment and public
report premises. The #35 trace lemmas take this operational behavior
to the #25 FIFO model without assuming the desired dependency inclusion.

The other contracts are independent of that refinement and of the
reported coverage:

| Premise | Independent meaning and source of evidence |
| --- | --- |
| Decoder and supplied code | The supplied BEAM bytes identify the decoded modules and expanded definitions used in resolution, with correct success/error behavior of external gzip, atom and ETF codecs. #33 supplies checked extraction facts; general byte-to-definition correspondence remains an input contract. Compare supplied code to the actual deployed caller and service artifacts using build/deployment identity evidence. |
| Caller and local registration | The matched caller actually issues the resolved local infinite-timeout call with those arguments, to the registered process that executes the selected service, and that registration and code identity remain stable throughout the invocation. The caller resolver is checked within #34; deployment, process identity, and stable name/code binding are independently supplied by the application. No remote calls, restarts or hot code changes within the interval are modeled. |
| OTP queue | The queue's `:queue.to_list/1` view is a proper ordered list of whole requests. Successful `:queue.in/2` appends the request and `:queue.out/1` removes the first request and returns the remaining queue in order (taking from an empty queue leaves it empty). OTP's documented FIFO semantics supply this contract; #35's `QueueContract` uses this abstract view rather than the internal representation. |
| Serialized callbacks and state integrity | The service applies one recognized callback at a time; no external state replacement, custom callback, hidden helper effect or other path may change the modeled slot, queue, gate or original reply identity outside the supported operations. Application configuration and execution discipline supply the restriction, supported by code checks and state-transition observations. This excludes out-of-band state changes such as `:sys.replace_state/2`, not observational tracing or the #28 controlled suspension. |
| Original identity and normal replies | The original caller and unique reply tag are preserved for each modeled request, and the report label identifies that invocation rather than merely its caller PID. The relationship is injective over relevant requests, including active and queued predecessors and the target. No forged replies or failures interrupt the supported normal path. Local infinite-timeout OTP semantics, original `from` retention and matching-reply observations supply evidence; #35 establishes the corresponding modeled reply selection, not validity of an arbitrary external encoding. |
| Feasible-entry coverage | The caller's list of snapshots contains the actual pre-append slot and ordered queue labels for every feasible target entry. The snapshots have distinct relevant labels and satisfy the model's admissibility conditions. Supply this list from application constraints or separate reachable-state analysis; the API validates its shape and #36 verifies preservation/aggregation, not that the snapshots exhaust the application behavior. |
| Duration inputs (only for a time bound) | Each supplied FIFO duration bound is valid for its own covered work/handoff/reply interval, and a whole-call bound also has an independently justified pre-FIFO upper bound. #29 addresses runtime evidence and validity. An empirical allowance is not a justified upper bound. |

The application contracts do not assert that all waits are reported or
that the API returns `:complete`; those conclusions belong to the
checked model and aggregation, and to the final composition in #37.
Liveness, crashes, forged messages, arbitrary OTP internals, general
decoder equivalence and deployed worst-case elapsed time are not proved
by this service contract.

### Public report contract (#42)

Keep coverage status separate from service correspondence evidence.
The analyzer includes a service correspondence entry in `report.assumptions` as
`service_correspondence`, with the following semantic fields. The
field and value names are the implemented interface:

| Field | Meaning |
| --- | --- |
| `status` | One of `:checked`, `:assumed`, `:not_established`, or `:unsupported`. |
| `contract` | `:one_slot_fifo_v1` when checked or explicitly assumed; otherwise nil. |
| `service` | Resolved service module, or nil if resolution failed. |
| `beam_sha256` | SHA-256 of the inspected service BEAM when available, otherwise nil. It identifies input bytes, not proof success. |
| `evidence_id` | Trusted checked record identifier only for `:checked`; otherwise nil. |

Use the same entry on incomplete results, retaining known identity and
evidence where resolution established them. A checked record is not
lost merely because entry snapshots are absent or the requested
interval extends outside the FIFO.

The explicit analysis option is
`service_correspondence: :assume_one_slot_fifo_v1` to request conditional
treatment of a recognized service whose checked record is unavailable.
The default (option omitted) does not assume service correspondence.
This option declares that the application supplies the independent
operational relation and external contracts above; it is not permission
to bypass the matcher, self-certify an artifact or assume coverage.
An applicable trusted checked record takes precedence over the option.
An absent record alone is not an error when an explicit contract is
declared. Wrong option values remain invalid options. Extend
normalization with the same duplicate/unknown-key rejection policy as
#36, and do not accept arbitrary evidence labels as option values.

Use the following result policy after the existing source/option checks.
An accepted/checked or explicitly assumed service also needs valid
nonempty entry snapshots before a coverage result is produced.

| Service correspondence | FIFO-entry request | Whole-call request |
| --- | --- | --- |
| `:checked` (recognized path and applicable trusted record) | `:complete` under stated external premises; report FIFO interval and dependencies. | `:incomplete`; same FIFO interval and dependencies, both pre-FIFO phases uncovered. |
| `:assumed` (recognized path and explicit service contract, without an applicable checked record) | `:complete` conditional on the explicit correspondence and other premises; do not present a checked implementation claim. | `:incomplete`; same conditional FIFO interval and dependencies, both pre-FIFO phases uncovered. |
| `:not_established` (recognized path without checked or assumed correspondence) | `:incomplete`, no covered interval, no guaranteed cases/dependencies, diagnostic `:service_correspondence_not_established`. | `:incomplete`, no covered interval or guaranteed cases/dependencies, the same diagnostic. |
| `:unsupported` (matcher explicitly rejects the service or deferred path) | `:incomplete` with the existing rejection reason and no covered interval. | The same rejection, also uncovering the pre-FIFO phases. |

Apply rejection checks in this order: malformed options, source and path
resolution, missing entry states, then missing service correspondence.
For unresolved caller/server or decoding failures retain the existing
reason, no coverage and `:not_established` when no correspondence can
be assessed. Malformed API input remains `{:error, :invalid_options}`.
For a recognized path without feasible entry snapshots retain
`:missing_entry_states` and no coverage, preserving the evidence
classification if it can already be determined. For all no-coverage
results the uncovered phases include `:fifo_entry_to_matching_reply`
and, for whole-call requests, both `:delivery_and_dispatch` and
`:dispatch_to_fifo_entry`. No-coverage results have no guaranteed
FIFO or requested timing upper bound even if duration inputs were
supplied. Retain these inputs as assumptions rather than deriving a
bound from absent correspondence. Preserve existing rejection
diagnostics for existing paths; service scope must not mask a source
rejection or incorrectly certify a direct reply.

For accepted coverage, keep exactly the FIFO interval from entry to
matching receipt, the dependency union, and #36 case/timing semantics.
A finite execution prefix may have required waits still pending.
`:complete` refers to coverage of the reported interval under the
identified premises, not a proof of immediate completion, exact
dependency minimality, liveness or deployed duration. A valid pre-FIFO
duration input may extend the conditional timing bound without extending
the wait coverage or changing the incomplete whole-call status.

### Production report gate and proof interface (#42)

The existing compiled `analyze_with/5` kernel computes a provisional
report using the #36 aggregation and existing source resolution. It is
not returned by the public API directly. The new
`analyze_with_evidence/6` wrapper receives the same three source
functions plus `ServiceEvidence.classify/2`. The latter classifies the
resolved identity and recognized or rejected path recorded by the kernel.
It re-indexes the same validated input binaries for exact BEAM identity
checking through #41's `ServiceEvidence.lookup/5`. This extra indexing
is an intentional separation from the translated aggregation kernel.
No checked label is granted from a caller-supplied option.

The trusted application configuration key
`:conditional_wait_service_evidence` contains a map with `records` and
`configuration` fields. These must be provisioned by the application's
trusted administrator from independently retained successful verification
records and the selected verified configuration. No file is loaded
automatically. The [example](examples/conditional_wait.md#provisioning-checked-evidence)
shows the explicit provisioning procedure. The implementation checks
record integrity and exact BEAM bytes, not record authenticity or actual
deployment identity.

The compiled `Result.certify/2` gate is applied before returning any
successful API result. It preserves all earlier rejection diagnostics,
including missing entries, and the evidence if known. Only eligible
correspondence retains the provisional interval, cases, dependency union
and timing. Otherwise the gate returns no coverage or timing bound and
retains the supplied timing contracts as assumptions. The classifier is
an independent boundary in the Lean proof, not an axiom that a successful
matcher proves refinement.

The existing #27 and #36 kernel theorems remain in place. The additional
compiled equations `certifyReportExact`, `certifyRejectionExact`, and
`certifyMissingExact` check the gate for both intervals. The
`certifiedExact` wrapper equation composes the existing provisional
analysis with the classified evidence and the gate; `certifiedPublicReport`
and `certifiedDependency` preserve the applicable dependency union and
scope under checked or assumed correspondence. `certifiedRejection` and
`certifiedMissingCorrespondence` retain earlier errors or remove coverage,
respectively. The option proof checks the duplicate-key rule and rejects
an explicit nil service option; only the declared assumption is accepted
when the option is present. The checker still relies on its explicit
source-boundary premises, including the independently provisioned
classification; it does not prove provenance of application configuration
or universal service refinement. The final deployment composition remains
the work of #37.

### Service variant and evidence matrix (#43)

The reference service is the only implementation for which this project
produces checked callback correspondence evidence. The tests compile the
variants independently from the #23 fixture. Except for the module-name
case, each variant keeps the same service module name and the exact
original caller BEAM; only the selected service source is changed.
The fixture's original code is restored after each compilation. The
ordinary regression runs without a trusted record; the compiled-service
Lean regression repeats the same classification checks with the actual
successful #41 reference record provisioned. The table describes the
assertions, not a claim that a new verification run has already passed.

| Variant | Matcher outcome | No applicable record or assumption | Explicit contract | Applicable reference record |
| --- | --- | --- | --- | --- |
| Exact reference service | Accepted | Not established | Assumed | Checked |
| Static module name only | Accepted | Not established | Assumed | Does not apply |
| Service variable name only | Accepted | Not established | Assumed | Does not apply |
| Observer tag only | Accepted | Not established | Assumed | Does not apply |
| Integer multiplier only | Accepted | Not established | Assumed | Does not apply |
| Queue insertion at the head or removal from the tail | Rejected | Unsupported | Unsupported | Does not apply |
| Changed holder or observation helper | Rejected | Unsupported | Unsupported | Does not apply |
| Custom information, cast, continuation or code-change callback | Rejected | Unsupported | Unsupported | Does not apply |
| Reply to the control caller or zero-input direct reply | Rejected | Unsupported | Unsupported | Does not apply |
| Unresolved or malformed decoded inputs | Resolution fails | Not established | Not established | Does not apply |
| Reference with missing record, wrong configuration, invalid record identifier or different BEAM | Accepted when the recognized path is unchanged | Not established | Assumed | Does not apply |

The expected rejection diagnostics are unchanged:
`:unsupported_fifo_service` for changed queue/helper/callback structure,
`:unsupported_reply_path` for the changed reply or direct rejection, and
the original source resolution errors for unavailable inputs. A valid
explicit assumption never overrides a rejected source path. The
service-variant regressions use both requested intervals and both
assumption settings. Accepted variants preserve the original request
identity, the ordered cases, dependency union and conditional timing
of the reference report whenever coverage is licensed. The reference
entry list includes a duplicate to exercise #36 deduplication.
Whole-call requests retain both uncovered pre-FIFO phases even with a
valid pre-FIFO duration allowance; no-coverage results have neither
FIFO nor whole-call upper bounds. The existing #28 immediate,
pre-dispatch and held-admission cases and matching-reply OTP regressions
remain in the suite.

#### Reproducible validation and acceptance record

Run the affected checks from the repository root:

```sh
mix test test/reduction_bounds/conditional_wait_test.exs
mix test.lean test/reduction_bounds/conditional_wait_otp_proof_test.exs test/reduction_bounds/conditional_wait_proof_test.exs
mix check
mix docs --warnings-as-errors
mix test
mix test.lean
mix test.integration
```

Alternatively run `bash scripts/check_conditional_wait_service_variants.sh`
to retain the individual full-suite command logs and exit statuses,
revision, dirty-tree delta, untracked input fingerprints and toolchain
information in `_build/service_variant_validation/`. The script does not
change the existing test tags or imply success when a command fails.
The compiled-service test emits its reference record only after the
uncached proof and applicability regressions succeed. It also writes
`<evidence_id>.variants.etf` in the same evidence directory, containing
the independently compiled variant hashes and observed report
classifications for both intervals and assumption settings, together
with the corresponding reference evidence identifier, source and
configuration. These are observed regression results, not checked
correspondence records for the variants. Retain the record from the
actual run together with its logs; old files in the evidence directory
are not evidence that the current run succeeded.

#### Parent issue #38 assessment

| #38 criterion | Evidence and remaining boundary |
| --- | --- |
| Certified fragment and traceable relation | #40 narrows the checked implementation to an exact applicable record; #41 binds the verified BEAM and configuration. |
| Coverage status and independent contract | #42 reports checked, assumed, unestablished and unsupported separately; only eligible evidence permits coverage. |
| Independent runtime contracts | The contracts above separately state FIFO behavior, serialization, original reply identity, local calls, registration, observation, deployment and entry coverage. They are premises, not conclusions of the analyzer. |
| Source-to-model correspondence | #41 checks the reference equations and trace lemmas with the queue and observation contracts, including the singleton map projection. It does not prove arbitrary map equivalence. |
| Positive and negative regressions | The #43 matrix and the retained OTP tests cover the reference and the independently changed accepted/rejected variants. Actual results must be retained from the run. |
| Public aggregation and interval | #42 preserves #36 and #28 through the evidence gate; the #43 tests repeat both intervals, deduplication and timing. |
| Lean, OTP and repository checks | Run the commands above and retain the actual results and reference evidence. Completion is contingent on successful execution. |

The handoff to #37 is the `:one_slot_fifo_v1` independent contract,
`ServiceEvidence.lookup/5`, the reference callback and trace lemmas
including `observedEntryRefinement`, `referenceServiceTrace` and
`referenceServiceReturn`, and the public gate lemmas
`certifiedPublicReport`, `certifiedDependency`,
`certifiedRejection` and `certifiedMissingCorrespondence`. A successful
matcher is not itself a refinement proof. The remaining decoder and
deployment correspondence, stable registration and fresh identity,
valid entry coverage and duration contracts are independent premises.
General decoder equivalence (#33), arbitrary service refinement and
deployed timing (#29) remain outside this scope; #39 is the subsequent
paper artifact assessment.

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

## Independent premises for the public composition (#45)

The existing `PublicProof.AcceptedOptions` and `SupportedCaller` describe
the accepted normalized options and the supported decoded caller shape.
`AcceptedSource` records successful dispatcher equations, deployed caller
definitions, a service binary and stable registration. These are useful
inputs to the existing provisional proof, but do not by themselves establish
the decoder's failure behavior, exact deployed caller bytes, the connection
between the registered process and the original OTP `from` of the
invocation, or the independent meaning of an eligible service evidence
classification. `publicCoverage` additionally takes an operational trace
and feasible entry membership; `certifiedPublicReport` takes a classifier
equation about the provisional report. Do not read these as a proof that
successful matching or a classifier label establishes the actual execution.

The interface in `lean/conditional_wait_premises.lean`
(`ReductionBounds.ConditionalWait.PublicProof.Premises`) separates these
obligations. It supplements the existing component interfaces; it does not
replace their proofs or define an analyzer in terms of coverage. Production
API behavior is unchanged. The positive end-to-end theorem over these
premises is the subsequent #46 obligation; the final failure, interval and
timing composition is #47.

### Source dispatcher contract

The production `analyze_conditional_wait/2` delegates to
`ConditionalWait.analyze/2`, which passes the three source functions and
`ServiceEvidence.classify/2` to `analyze_with_evidence/6`.
`analyze_with/5` normalizes the original keyword options, reads the supplied
binaries, reads the caller definitions, invokes the compiled decoded caller
resolver and resolves the service/reply path. Only then does it construct a
provisional report. The wrapper classifies this report using the same
original options before invoking the compiled `Result.certify/2` gate.

| Boundary | Independent required behavior | Existing checked evidence and remaining obligation |
| --- | --- | --- |
| `Source.read_modules/1` | Process the supplied proper list of binaries in order. Index the first atom identity to the *same original bytes* (including a gzip envelope). Stop at the first unreadable binary or repeated module identity with `:unreadable_beam` or `{:duplicate_module, module}`. | #33's checked scanner/extraction facts and ordinary decoder/index regressions. Full correspondence of the independent index specification to the external decoder and dispatcher remains a premise. |
| `Source.caller_definitions/2` | Fetch that exact indexed caller binary; decode the supported debug payload bearing the same module identity. Return the definition map preserving compiler keys, kinds, metadata and ordered clauses, or the original `{:unresolved_caller, module}` / `{:debug_info_unavailable, module}` diagnostic. | #33 checks parts of payload and map extraction; #34 checks the production resolver from decoded definitions. The dispatcher byte-to-definition correspondence remains external. |
| `Source.resolve_reply/2` | Fetch the exact indexed server's definitions (missing module gives `{:unresolved_server, module}`; unavailable debug info retains its diagnostic), and apply the recognized callback/helper/deferred-reply shape check to the selected request. Retain `:unsupported_fifo_service` and `:unsupported_reply_path` rather than interpreting success as execution refinement. | Production matcher, #35 and #38 reference callback/trace proof and supported/rejected OTP regressions. The syntactic result correspondence and any service realization outside the exact checked artifact are distinct obligations. |
| `ServiceEvidence.classify/2` | Inspect the resolved identity and deferred path recorded by the provisional report, re-index the original supplied bytes, and select evidence from the independently provisioned records/configuration. Classify as checked, assumed, not established or unsupported as below. This operation does not inspect the report's dependency set, timing bound or coverage conclusion. | #41/#42 exact-byte lookup and report gate; #43 evidence applicability and variant regressions. The classifier itself is a dispatcher boundary, not translated by the public proof. Record provenance and correspondence of its result to the specified lookup/option behavior remain independent premises. |
| Options, decoded caller resolution, provisional aggregation, report gate | Preserve the actual options and resolved identities, reject invalid or unresolved paths, construct and gate the report. | Translated production normalizer, #34 caller resolver, #36 aggregate and #42 gate equations. Their results are composed over the boundary contracts, not assumed as external coverage facts. |

`DecoderMeaning` describes the supported *format* and codec semantics
independently of the analyzed report. Its `Frame` is the raw scanner's
view: a complete FOR1/BEAM frame of its declared size, in-bounds chunks
and alignment padding, one supported Atom/AtU8 table and at most one
Dbgi chunk. The first atom's bytes use the documented positive-count
length or the supported negative-count UTF-8 compact lengths; truncated
or malformed selected data/duplicate chunks reject. Unknown chunks
are skipped. This interface intentionally does not validate arbitrary
executable chunks or invoke a debug backend. For a gzip signature the
external gunzip result must be exactly the expanded frame bytes; codec
failure yields rejection. Atom conversion must either yield the atom
represented by the selected Latin-1/UTF-8 bytes or fail, including a
handled system limit. The ETF contract requires a valid external term
with the 131 prefix and consumption of **all** payload bytes (including
supported ETF compression), or a failure. Definition validation admits
only the matching `:debug_info_v1` / `:elixir_erl` / `:elixir_v1` payload
with the matching module identity and proper definition list, allowed
kinds/arity, proper metadata and clause lists, and distinct keys;
it preserves each original kind, metadata and ordered clause list.
Encrypted, missing, malformed, wrong-identity, wrong-backend and trailing
data cases do not produce definitions.

These semantic functions are external specification inputs: the Lean
structures do not purport to implement raw BEAM or native codec semantics.
`indexFrom`, `index`, `readDefinitions`, and `replyResult` specify
the surrounding left-to-right index, identity/definition lookup and
first-failure routing independently using those meanings. The
`indexUnreadable`, `indexDuplicate`, `definitionsMissing` and
`definitionsUnavailable` lemmas expose those specification branches.
`SourceBoundary` relates the actual dispatcher outcomes to the
specifications on the admitted normal-resource binary-list domain,
**including failing inputs**. This is an explicit correspondence premise,
not a proof of universal codec correctness. Limit the admitted domain
by independently stated representation/resource conditions, not by
successful analysis; an unmodeled exception or resource exhaustion is
not asserted to be a structured incomplete report. The map representation
in the equations is the one used by the Lynx term/production-component
proofs; any needed representation correspondence remains part of the
dispatcher witness. See the [decoder investigation](conditional_wait_triage.md#independent-binary-decoder-for-issue-33)
for the checked extraction facts versus residual codec obligations.

### Invocation, artifact and service witnesses

| Premise/interface | Independent meaning and way to establish applicability |
| --- | --- |
| `Invocation`, `DeploymentView`, `DeployedInvocation` | An invocation starts from the actual caller/site, PID, local registered name and destination process, actual sent payload and original reply destination; its code/site observations identify the same invocation through the covered lifetime. Compare the supplied *caller* and service bytes to actual build/deployment artifacts, not only definitions or module names. Stable registration and process/code/configuration identity over this invocation require deployment discipline or observations. The local node and infinite timeout must agree with the actual call. Time-indexed observations are restricted to this invocation's modeled lifetime, not all future system activity. |
| `InvocationLabels` | The original OTP caller PID and reference both occur in the recorded `from`; the actual sent request/argument ID and integer input are those of the whole modeled request. The model call is derived from that request's original reply pair. Each active/queued predecessor's ID and the target ID must agree with the same canonical injective encoding of their reply identities. Establish these relations using actual admission/request observations and application label allocation, not by comparing only caller PIDs or selecting a convenient report label. The Nat request IDs and PID/reference lists are the model's representations, not claims about native bit layouts. |
| `EntryWitness` | The actual pre-append slot and ordered queue are projected to the supplied snapshots; the target is fresh, predecessor identities distinct, and idle entry has no prior queue. The entry must occur in the caller-supplied feasible set. This witness must be supplied for every feasible invocation, e.g. by independent reachable-state reasoning. AcceptedOptions/normalization checks shape, not completeness of the reachable set. |
| `RuntimeWitness`, `ServiceInvocation` | The supplied prefix and operational microsteps are the projection of this very invocation: actual sent/dispatch/admission, entry of the original request appended at the tail, grant, completion, reply-send to original from and receipt of the matching reference. Supply the #38 serialized callback, no out-of-band mutation, normal local infinite-timeout behavior, fresh identities, queue, observation and noninterference contracts; use the reference callback lemmas with the applicable checked artifact, or independently justify the concrete implementation-to-operation relation for an assumed variant. The witness is a trace in the operational model, including finite prefixes; it is not an assumption that the reported dependencies cover it. In particular the concrete pre-append observation (holder and ordered request labels) must correspond to the actual insertion, and later admissions must not overtake the target. A successful source match or an arbitrary unrelated model trace is not such evidence. |
| `EvidenceContext`, `ReferenceRecord`, `ApplicableRecord`, `FirstApplicable` | Represent the actual administrator-provisioned list and selected configuration, including the complete record used by the identifier check; malformed/nonmatching records cannot become applicable. Check exact service module/BEAM bytes, versioned contract and selected configuration, successful verification/audit flags, digest and identifier integrity (the latter is the deterministic ETF of the record with its identifier removed, hashed as in production). Use independent successful verification-build provenance and record retention for the exact artifact, toolchain, compiler/proof inputs and theorem identifiers. The production lookup chooses the first matching record; hash equality and a successful status flag do not authenticate it. `verifiedReference` is an external witness to the checked reference implementation/contract, not a property inferred from a classifier result. Configuration equality of records is separate from agreement with the actual deployment. |
| `EligibleBasis`, `ClassifierBoundary` | The checked case uses that first applicable, trusted reference record. The assumed case has no applicable record and requires the explicit `:assume_one_slot_fifo_v1` option; #36/#42 normalized options connect that declaration to the original keyword input used by the classifier. The dispatcher result is constrained using only the identity, request and deferred-reply fields, not the coverage fields. Checked correspondence uses reference multiplier 2; an explicitly assumed realization requires the same operational relation for its actual multiplier. Both require the independent runtime witness. |

The classifier's negative cases are also separate from the coverage
conclusion. With no resolved server it reports not established with nil
service/digest. A known server whose re-index/lookup of the supplied beam
fails reports not established with nil digest. With an inspected beam,
a nil reply and `:unsupported_fifo_service` or
`:unsupported_reply_path` is unsupported; other unresolved nil-reply
paths are not established. For a recognized path with no applicable
record and no explicit assumption it reports not established with the
beam digest. None has a checked evidence identifier, and an explicit
assumption cannot override a rejected path. For accepted paths without
entry snapshots the classifier can still determine service correspondence
without claiming a covered interval. `UnlicensedBasis` records the
unlicensed evidence shapes; #47 connects those failure shapes to the
final wrapper under the independent dispatcher contracts below.

The observation bridge's assumption is not arbitrary map equivalence:
the runtime `Enum.map/2` and proof-only `:lists.map/2` specialization
must both successfully project the proper ordered list of whole requests
to their actual ID labels, and observation must not change slot/queue or
reply selection. The concrete singleton projection and translated
`ObservationContract` remain scoped as in #41. The actual request,
pre-append queue/holder and appending operation are linked by the invocation
labels and runtime witnesses; no new claim about arbitrary dispatchers or
native runtime implementations is made.

### Interface handoff and validation

`ResolvedInput` relates the independent indexing/definition and
recognition success to the same caller/service bytes. `acceptedSourceOf`
constructs the existing `AcceptedSource` input from the source-boundary
equations, independent deployment observations and invocation labels.
`acceptedOptionsOf` connects the supplied caller arguments to the
original modeled request, `actualEntryCovered` exposes the entry
witness, and `classifierOnReport` exposes the classifier equation for
the independently licensed input using only the provisional report's
identity and deferred-reply fields. `InvocationPremises` binds these
interfaces to the same invocation, exact supplied bytes, original
options, actual pre-append state, selected evidence, encoded labels and
operational trace. The #46 composition uses this bundle and its projections rather than
introducing a premise that restates the final dependency-coverage theorem. #47 must use the failure correspondence
and preserve the existing no-coverage and timing behavior.

The new file is included after the existing public proof in the same
compiled-code Lean postlude (no new axioms, cutoffs, or runner/cache
policy changes). Request the affected check and existing regressions:

```sh
mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs
mix test.lean test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/conditional_wait_otp_proof_test.exs
mix test test/reduction_bounds/conditional_wait_test.exs test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/one_slot_fifo_test.exs
mix check
mix docs --warnings-as-errors
```

This section records the #45 source audit and checked interface.
The original #38 evidence alone could not validate the new postlude.
The maintainer subsequently reported successful #45 checks and closed
the issue; the final composed proof was checked again in the successful
#47 and #39 runs recorded above.

## Issue #46: positive end-to-end conditional wait coverage

The composition in `lean/conditional_wait_composition.lean` connects the
independent witnesses of #45 to the translated public analysis and its
evidence gate. In particular, it concerns the result of
`analyzeCertified dispatcher inv.site raw`, not merely a hypothetical
successful adapter report or the result of matching the service code.

- `invocationComposition` constructs the accepted source and options
  operands from `InvocationPremises`, obtains the classifier result for
  the same decoded service artifact, and applies `certifiedPublicReport`.
  It identifies the final returned report, its actual sent request,
  original deferred-reply destination, evidence assumptions and covered
  FIFO interval.
- `CoversInvocation` requires a dependency value in that very report's
  dependency field for every wait observed or still pending in the
  actual finite trace. Its condition holds at the actual pre-append
  entry snapshot. The witness is equivalent to the retained encoded
  dependency under the existing term equality relation used by the
  aggregation proof, including deduplication. It is not a claim about
  every condition in the union being true.
- `invocationEndpoint` preserves the original request and proves that a
  returned execution ends in receipt of its original matching reply
  with the corresponding deferred payload. No return or progress is
  required of a pending execution.
- `normalizedTimingExact` computes the timing record for both absent
  and supplied FIFO contracts, with absent, empirical or justified
  pre-queue allowances. `publicConditionalWaitCoverage` uses this
  calculation rather than assuming successful computation of the final
  report. The theorem is uniform in the evidence flag: checked
  correspondence uses the reference multiplier, while assumed
  correspondence requires the separate service/runtime witness.
- `coverageOfReturnedReport` can be applied to any finite invocation
  satisfying the premises for the same dispatcher, public site and
  original options, using an already returned report. Thus selecting
  another feasible entry or finite trace cannot select another report
  for a fixed public computation.

The premises still require independently justified decoder and codec
meaning and dispatcher correspondence, deployed caller/service identity,
stable local registration and configuration, admissible and covered
pre-append entry snapshots, semantic correspondence of the actual OTP
execution, canonical and injective request labels, and applicable proof
evidence or an explicit assumed service contract. Successful matching,
a digest, or a classification flag alone does not establish runtime
correspondence. The result is conditional on these premises for each
feasible invocation and finite trace, with the normalized timing form
described above. It neither establishes coverage before FIFO entry nor
asserts liveness or an elapsed-time upper bound by itself. Rejection
paths and the consistency and soundness of timing and interval claims
were addressed by #47; the final verification artifact is recorded
under #39 above.

The new file is loaded after the #45 premises in the same compiled-code
postlude, under the existing axiom audit and without new cutoffs. Run:

```sh
mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs
```

The maintainer reported successful validation in the project toolchain
and closed #46. The successful #47 and #39 runs also check the final
composition.

## Issue #47: certified rejection, scope and conditional duration

`lean/conditional_wait_guarantees.lean` composes the checked #34--#36
components and #42 gate over the same public boundary as #46
(`analyzeCertified`, the translated `analyze_with_evidence/6` reached by
`ReductionBounds.analyze_conditional_wait/2`). It does not assume the
final result or modify the production API.

| Public path | Composed theorem and independent inputs |
| --- | --- |
| Invalid options at a valid public site | `publicInvalidOptions` composes the checked normalizer rejection with the gate short circuit. No source or evidence result is required. |
| Unreadable or duplicate BEAM, absent/debug-info-unavailable caller, rejected caller shape or guard | `DecodedFailure`, `sourceFailureOf` and `publicSourceFailure` derive the provisional rejection from the independent `SourceBoundary` index/definition equations and the translated caller resolver; the unknown-server classifier contract supplies missing evidence. |
| Missing/undecodable server or rejected reply/service path | `publicReplyFailure` uses the same index, definitions and resolved call, plus the independent `replyResult` failure. `ReplyFailureEvidence` ties #45's unlicensed evidence to the selected module or its absence and the actual diagnostic. The classifier contract is restricted to the identity, rejected reply and diagnostic; either explicit-option setting leaves the rejection intact. |
| Recognized path with no entry snapshots | `publicMissingEntries` uses the existing accepted-source and normalized-options component proofs; even eligible evidence cannot replace the missing entries or erase the diagnostic. |
| Recognized, nonempty path without applicable correspondence | `publicMissingCorrespondenceNormalized` computes the provisional report for either normalized timing form and composes the failing gate. `MissingClassification` fixes the same selected service beam, absence of an applicable reference, absence of opt-in, and identity/deferred-reply classifier equation. No coverage or timing result appears in the classifier premise. |
| Eligible checked or explicitly assumed path | `publicScopeAndTiming` uses #46's `InvocationPremises`, computed timing and matching endpoint to identify the same certified result, applicable wait coverage, interval fields and timing record. `publicConditionalTiming` adds the independent elapsed-duration validity condition and proves the maximum and requested-bound arithmetic for a completed invocation. |

`NoCoverage` requires incomplete status, the original diagnostic,
no covered interval, empty cases and dependencies, no FIFO or requested
upper bound, and all phases of the requested interval uncovered.
`preserveRejection` establishes these fields on the actual gated
report while preserving the selected evidence and timing assumptions.
It does not require a failed report to be a valid operational invocation.
All external classifier equations are still trusted dispatcher contracts;
the checked gate cannot independently establish the production decoder,
classifier or native-code semantics. The theorem about source failures
is scoped to normal success/error returns on admitted inputs, not
arbitrary exceptions.

For eligible evidence, `ScopedReport` and `wholeCallIncomplete` fix
the covered interval from FIFO entry to the original matching receipt.
For a whole-call request, both `:delivery_and_dispatch` and
`:dispatch_to_fifo_entry` remain uncovered, even if the timing field
includes an assumed whole-call duration. A complete FIFO result does
not imply a complete whole-call result or an exact wait set.

For a supplied FIFO contract, let the independently observed
FIFO-entry-to-matching-receipt duration be bounded by the sum of the
actual entry's initial holder residual, queued predecessor bounds,
target bound and handoff/reply overhead (`AdapterProof.duration`).
The feasible-entry witness puts that actual entry in the supplied list.
`maximumBoundsEntry` then bounds the actual elapsed time by the maximum
over that list, including duplicates. If the requested interval is the
whole call and the separate actual pre-FIFO duration does not exceed
the justified allowance, the two upper bounds can be added.
`RequestedGuarantee` distinguishes the FIFO-only case, the conditional
addition case, and the absent/empirical allowance (no whole-call bound).
Without a FIFO contract, `computedTiming` reports neither upper bound.
Elapsed inputs are in microseconds and must refer to the same completed
invocation and its respective intervals; their measurement, validity
and deployment worst-case calibration are external obligations, not
deduced from the wait trace, successful service matcher or evidence
flag. No liveness claim is made.

### Parent #37 acceptance and #39 handoff

| Parent obligation | Evidence to retain |
| --- | --- |
| Independent premises, same invocation and certified fragment | #45 premise inventory, #46 `invocationComposition`, `coverageOfReturnedReport`; reference artifact or explicit assumed contract with operational witness. |
| Observed and pending wait coverage in the returned report | #46 coverage proof and #47 `publicScopeAndTiming`; actual feasible entry and deduplicated dependency witness. |
| Failure behavior and exact scoped interval | #47 public failure theorems, `NoCoverage`, `ScopedReport` and matching-return proof; both pre-FIFO phases remain uncovered for whole-call requests. |
| Conditional duration arithmetic | #47 `publicConditionalTiming` and `RequestedGuarantee`; retain the independent timing validity assumptions, not a deployed worst-case claim. |
| Reproducibility and checked boundary | Retain the successful composed and affected Lean/OTP logs, exact revision/delta and toolchain/configuration, existing axiom audit and uncached compiled public check. |

The compiled-code proof test includes the new file after #46, without
new translation cutoffs or axioms. The ordinary regression adds a
matrix over both requested intervals, absent/supplied FIFO contract,
all three pre-queue allowance forms, overlapping and duplicate entries;
existing checked, assumed, mismatched and unsupported artifact tests
and actual matching/wrong-reply and outstanding-wait tests are retained.

Use the following command from the repository root after applying the
changes. It runs each check once, captures logs and exit statuses, and
records the revision, working-tree inputs and toolchain. No automatic
retry is performed.

```sh
bash scripts/check_conditional_wait_public.sh
```

The script runs these commands:

```sh
mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs
mix test.lean test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/conditional_wait_otp_proof_test.exs
mix test test/reduction_bounds/conditional_wait_test.exs test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/one_slot_fifo_test.exs
git diff --check
mix check
mix docs --warnings-as-errors
mix test
mix test.lean
mix test.integration
```

The results under `_build/conditional_wait_public_validation/` are the
local validation record for #47. Assess any unexpected failure before
rerunning. The maintainer reported all nine commands successful for
#47 before closing it and its parent #37. The successful immutable
verification artifact and paper acceptance are recorded under #39
above; residual decoder/codec correspondence and deployment timing
validation remain #33 and #29.

## Composition at the public API boundary

The existing provisional composition and the #42 evidence gate in
`lean/conditional_wait_public.lean` run in
`mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs`.
It checks the compiled `ConditionalWait.analyze_with/5` kernel and
`analyze_with_evidence/6` wrapper reached by
`ReductionBounds.analyze_conditional_wait/2`. The public wrapper supplies
`Source.read_modules/1`, `Source.caller_definitions/2`,
`Source.resolve_reply/2` and `ServiceEvidence.classify/2`. The Lean function applies the translated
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

`publicCoverage` relates the provisional dependency union to all waits
observed or still pending in the FIFO trace. `certifiedPublicReport` and `certifiedDependency` carry that guarantee
through the public gate for eligible correspondence.
`publicEndpoint` proves that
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
