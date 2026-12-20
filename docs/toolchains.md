# Maintaining Lean and Lynx toolchains

The resolved Lynx dependency's `lean-toolchain` file specifies the required Lean version.
Updating Elan and installing a Lean toolchain are separate operations.

## Release compatibility

The initial experimental release targets Mix projects. Verification uses the
active Mix project's dependency paths and requires `lake` on `PATH`.

The release check uses Linux x86-64, Elixir 1.20.5, OTP 29.1.2, Lynx 0.2.0 and
Lean 4.36.0. The Mix version constraint admits other Elixir 1.x releases from
1.20 onward. Consult the release checks for the combinations actually tested.
Standalone BEAM releases are outside the supported execution context.

The repository pins Lynx to the Git revision used by the #33 BEAM reader
probes. Install the Lean version named in that checkout's
`lean-toolchain`. Hex packages require a published Hex dependency, so a
ReductionBounds Hex release requires switching the Git pin to a published
Lynx version and rerunning the release checks.

## Updating Elan

If Elan was installed with the official installer:

```sh
elan self update
elan --version
```

For a package-manager installation, update through that package manager.
See the [Elan toolchain documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/).

## Updating Lynx and its Lean toolchain

When you choose to update Lynx, run the following commands from your
project's root. Re-read `lean-toolchain` after updating the dependency,
because the required Lean version may have changed.

```sh
mix deps.update lynx
export ELAN_TOOLCHAIN="$(cat deps/lynx/lean-toolchain)"
elan toolchain install "$ELAN_TOOLCHAIN"
lean --version
lake --version
mix compile
mix test
```

When working in the ReductionBounds repository itself, use `mix test.all`
instead to run all three test categories.

Review and commit the resulting `mix.lock` changes after checking
compatibility with your project. Installing a newer Lean toolchain alone
does not update Lynx or verify compatibility with ReductionBounds.

The Lynx revision recorded in `mix.lock` is integrated through
the translation adapter, which uses Lynx's Core translation and module
assembly interfaces. The runner adapter uses the Lynx Lake executable and
its JSON verification protocol. Public report types reference
[`Lynx.report/0`](https://hexdocs.pm/lynx/0.4.0/Lynx.html#t:report/0).
Recheck these interfaces before widening the dependency constraint. This keeps ReductionBounds proof blocks separate
from Lynx's Core translation state. The runner adapter sends source modules
without caller-supplied cache keys, retains the original diagnostic locations,
and audits their axioms before accepting them. Persistent keys are computed by
Lynx. For `cache: :shared`, cached shared modules and uncached consumers run in
separate requests, exchanging compiled artifacts in a temporary directory.
That directory is passed through the child process environment, without
changing the parent VM's `LEAN_PATH`. Lynx verifies independent ready modules in
parallel inside each request; the adapter still uses fresh processes and does
not integrate reusable sessions. See [shared proof modules](shared_proofs.md)
for the current protocol and [the optimization review](runner_optimization_review.md)
for the scope of historical measurements.

## Working in this repository

The tracked `lean-toolchain` file selects the project toolchain when
`ELAN_TOOLCHAIN` is unset. After fetching dependencies, check that it agrees
with Lynx:

```sh
cmp lean-toolchain deps/lynx/lean-toolchain
elan toolchain install "$(cat lean-toolchain)"
```

When intentionally updating Lynx in this repository, synchronize the
tracked toolchain file after checking compatibility, and commit it with
the corresponding lockfile change. The environment-variable commands
above remain useful in consuming projects without a matching project
file, and an explicit `ELAN_TOOLCHAIN` takes precedence over that file.

## First-run timeout model

Run `mix test.lean` from the repository root to check the first-run
timeout example alongside the other Lean checks. This example invokes
the `lean` executable on `lean/first_run_timeout.lean` directly.
The same check can be run on its own:

```sh
lean lean/first_run_timeout.lean
```

The model's clock starts at the beginning of the local check and stops
when the reply arrives. It assumes a single FIFO slot, continuous
execution at one work unit per tick, and immediate slot release, handoff,
and reply delivery. The two checks each take two ticks. The first call
finds four ticks of initialization work remaining. A later call in the
same session finds the slot idle. The proofs give completion times of
eight and four ticks and verify the two outcomes at a six-tick deadline.
The numerical example uses one tick per second. The deadline is checked
against modeled completion and does not cancel the service request.

### Elixir one-slot FIFO fixture

Run the fixture regression with `mix test test/reduction_bounds/one_slot_fifo_test.exs`.
The call site is `ReductionBounds.Fixtures.OneSlotFIFO.Caller.check/2`.
After a local nonnegative-integer check, it calls the server registered as
`ReductionBounds.Fixtures.OneSlotFIFO.Service`. All three FIFO cases use
the same target call and arguments, `check(:target, 7)`.

`OneSlotFIFO.expectation/1` records the slot holder and FIFO predecessors
at entry, the ordered events required before granting the slot, and receipt
of the target's own reply. With initialization active, grant requires its
release. With the slot idle and the queue empty, grant occurs at entry.
With an active request and two queued predecessors, grant follows all
three completions in FIFO order. The service retains each call's original
`from` and uses `GenServer.reply/2` after completing that request's work.
The request ID labels trace events. The retained `from` identifies where
the reply goes. The tests give concurrent callers distinct results and
collect each result from the caller that made the corresponding request.
Zero exercises a direct service reply, and an absent registration
exercises the unresolved runtime target.

The observed prefix starts with `{:dispatched, id}` in the server callback,
which establishes that the call has been sent and dispatched. The held
admission case pauses there before inserting the request into the
application FIFO. The driver explicitly opens admission while the slot
is idle. The immediate and held cases then have the same entry state
and events from FIFO entry to the matching reply. The trace does not
observe transport or dispatch delays before the callback. The driver
releases initialization and completes work through explicit commands,
with no sleeps or elapsed-time assumptions. The expectations describe
these executions.

### Conditional wait-coverage model

`lean/conditional_wait.lean` models the deferred FIFO path of the fixture.
The Lean-tagged test checks it directly through `mix test.lean`.
Use `mix test.lean test/reduction_bounds/first_run_timeout_test.exs` to check
both one-slot models, or run `lean lean/conditional_wait.lean` directly.

The model separates call send, callback dispatch, application FIFO entry,
slot grant, completion, reply send, and receipt of the matching reply.
The coverage interval starts at application FIFO entry and ends when the
caller receives that reply. An idle slot and an empty queue make the target
eligible for grant at entry. The model projects the queue onto the active
holder, the target, and requests ahead of it. Later arrivals cannot
overtake the target. Unrelated steps leave that projection unchanged.

`runWaits` accounts for the waits observed in any finite FIFO prefix and
the obligations still pending at the end of that prefix. `entryWaitOrder`
relates that ordered sequence to the conditions and dependencies for the
entry state. `completeCoverage` proves that a complete result contains an
applicable dependency for each such wait. The result may include
conservative alternatives from other feasible entry states. The fixtures
exercise initialization release, immediate grant, queued predecessors in
FIFO order, and rejection of a reply with the wrong reference.

Two matched idle traces compare immediate admission with a delay before
callback dispatch. A third trace uses the fixture's gate after dispatch
and before FIFO entry. All three have the same entry state and FIFO
suffix. For a request covering the whole call, the result exposes the
FIFO interval, marks the earlier prefix as uncovered, and reports
incomplete coverage. A prefix wait is an event without an assigned
duration.

The public API correspondence in #26 and #27 must preserve the resolved
call site, server and original OTP `from` pair, and cover every feasible
entry state. It must establish that the supported program path follows
the modeled transitions. Entry identities are distinct and fresh for
the target. A call that fails local validation, a direct service
rejection, or unresolved server/reply resolution lies outside the
modeled deferred FIFO path. The API also needs to preserve the reported
interval and incomplete status when it converts the result.

The event model shares the single-slot, FIFO and no-overtaking rules of
#21. The timing model in #21 uses continuous work supply and immediate
handoff and reply delivery. The conditional wait analysis supplies
event dependencies. Timing bounds require separate contracts for
eligible work, handoff, reply delivery, and any pre-queue delay covered
by an end-to-end claim. Lean checks addition of bounds for adjacent
intervals and a maximum over mutually exclusive feasible targets whose
bounds apply to the same interval.
