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
| Elixir option normalization and BEAM decoding | Public API regression tests. The correspondence assumes the supplied BEAM debug data describes the deployed modules and the normalized input retains the feasible entry states. |
| Static call-site and server resolution, deferred reply correlation | The resolver checks the caller and one-slot server shapes. Regressions cover a changed static target, a reply to the wrong caller, a changed queue, and unresolved input. The Lean theorem takes the #25 correspondence relation as a premise. That relation requires the same call site, server and original reply identity, a feasible entry snapshot, and an execution following the supported FIFO transitions. |
| Per-entry waits | Lynx translates the production calculation. Lean proves the ordered admission dependencies and matching reply agree with #25 for an arbitrary finite queue, with the same identity encoding throughout. |
| Public conversion and interval status | Lynx translates the production report constructors. The proof checks the reported call, server, request, covered interval, dependencies and status. The complete case is scoped to FIFO entry through the matching reply. A whole-call request retains FIFO coverage and marks delivery/dispatch and admission as uncovered. Unresolved results report incomplete status and no covered interval. |
| Aggregation across feasible entries | The aggregate theorem uses the membership-preservation contract for the adapter's Elixir list operations. A public regression checks overlapping predecessors and duplicate entry states. The implementation uses stable deduplication and the union of the translated cases. |
| Elapsed-time assumptions | Lean checks the arithmetic for a FIFO entry and preservation of a scoped bound. The timing conversion adds a whole-call allowance only in the assumed-bound branch. The reduction of several feasible cases uses the maximum of the per-entry bounds; each chosen bound must be valid for the actual interval. Deployment measurements and timing assumptions belong to #29. |

The #28 theorem provides immediate and pre-dispatch-wait traces with the
same idle FIFO entry and the same suffix. The Lynx bridge applies the
same case theorem to both. The runtime regression exercises the gate
after dispatch and before FIFO entry and compares it with immediate
admission. The report retains both pre-queue phases as uncovered for a
whole-call request. The Elixir analyzer runs independently of the
development-time Lean check.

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
In the locked toolchain, a direct translation probe of the BEAM reader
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
BEAM decoding and that input correspondence belong to #33 and Lynx #103.
Runtime FIFO service and reply correspondence belong to #35. A resolved
caller alone supplies no FIFO coverage. The public API still checks the
server and its deferred reply path before reporting a complete result.
