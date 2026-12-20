# Conditional FIFO wait analysis

`ReductionBounds.analyze_conditional_wait/2` inspects Elixir BEAM debug
information for one synchronous call. The result is a conditional set of
wait dependencies for the FIFO interval in the [Lean model](../toolchains.md#conditional-wait-coverage-model).
The analysis runs entirely in Elixir over the supplied BEAM data.

## Example

In `iex -S mix` at the repository root, compile the one-slot fixture from
Issue #23 and pass the resulting BEAM binaries to the analyzer.

```elixir
beams =
  "test/fixtures/one_slot_fifo.ex"
  |> Code.compile_file()
  |> Enum.map(&elem(&1, 1))

site = {ReductionBounds.Fixtures.OneSlotFIFO.Caller, :check, 2}

{:ok, report} =
  ReductionBounds.analyze_conditional_wait(site,
    beam_binaries: beams,
    arguments: [:target, 7],
    entry_states: [
      %{holder: :initialization, queued: []},
      %{holder: :idle, queued: []},
      %{holder: {:request, :active}, queued: [:first, :second]}
    ]
  )

:complete = report.status
{{:entered, :target}, {:reply_received, :target}} = report.covered_interval
%{kind: :deferred, destination: :original_from} = report.reply

# Use an entry case to read the ordered admission waits and matching reply.
Enum.map(report.cases, &{&1.at_entry, &1.admission_waits, &1.reply_wait})
```

The MFA selects the single direct call site in a recognized two-argument
function. Supply one trusted BEAM with Elixir debug information for the
caller and the same for the service. The
caller must supply concrete arguments and a list of entry states covering
every feasible execution at the selected call. Active and queued request
IDs must be distinct from one another and from the target. At runtime,
these labels must identify distinct requests and their original OTP
`from` pairs. The result records the supplied entry states as assumptions.

## Recognized source and status

The initial source fragment recognizes the callback structure of the
one-slot fixture. The caller directly invokes `GenServer.call/3` with an
infinite timeout, a literal module name, and `{:check, id, input}`. The
fixture's local nonnegative-integer guard and error fallback are supported.
The service registers itself under its module name, uses the fixture's
one-time initialization and admission gate, inserts requests with
`:queue.in/2` and grants them using `:queue.out/1`. The complete
callback must take the original `from` stored with the active request,
send its reply, and free the slot for the next request. The analyzer
matches the participating expanded definitions, including the reply
path and the helper functions that alter or observe the queue. Module
names, variable names, and the integer payload multiplier may vary.
The reported identity is symbolic. An actual OTP reply is matched using
the original `from` pair.

The source correspondence assumes the supplied BEAM debug information
describes the executing caller and server, stable registration on the
local node, the default OTP behavior for the recognized callbacks,
and the absence of out-of-band state replacement. The result describes
waits during supported executions. Progress, deployment timing, and a
development-time proof of correspondence for this Elixir implementation
are separate. #27 tracks the implementation proof.

Use `report.dependencies` for the union of conditional dependencies and
`report.cases` for the ordered dependencies at each supplied entry
state. A `:complete` result covers every required wait in its reported
interval under the stated assumptions. It may retain alternatives that
do not apply to a particular run. An unresolved caller or target, a
changed queue or reply path outside the supported shape, the direct
server rejection, and absent entry states report `:incomplete` with
diagnostics. Malformed API options return `{:error, :invalid_options}`.

## FIFO entry and timing

The default `interval: :queue_entry_to_reply` covers waits beginning at
application FIFO entry and ending at receipt of the matching reply.
With `interval: :call_send_to_reply`, the report retains the same
`covered_interval` and FIFO dependencies. It reports `:incomplete` and
lists `:delivery_and_dispatch` and `:dispatch_to_fifo_entry` as
uncovered phases. An idle slot can coexist with a pending call before
FIFO entry.

The optional timing contracts are expressed in microseconds. For example:

```elixir
timing = [
  fifo: %{initialization: 30, predecessor: 12, target: 10, handoff_and_reply: 5},
  pre_queue: {:empirical, 9}
]
```

The FIFO amounts are caller-supplied upper bounds. They cover the
remaining initialization work if active, each active or queued
predecessor, the target's own work, and all remaining time inside the
interval such as inter-job handoff, scheduling, and reply delivery.
The report takes the maximum over the supplied entry states. A known
idle state needs neither an initialization allowance nor a predecessor
allowance. A FIFO contract yields an assumed `timing.fifo_upper_bound`.
For the whole call, a supplied `{:assumed_upper_bound, amount}` for the
pre-queue interval composes with the FIFO bound by addition. An
empirical or absent pre-queue allowance leaves the FIFO bound available
and the whole-call bound unset. Dependency coverage and conditional
timing are reported independently.
