# Conditional FIFO wait analysis

`ReductionBounds.analyze_conditional_wait/2` inspects Elixir BEAM debug
information for one synchronous call. The result is a conditional set of
wait dependencies for the FIFO interval in the [Lean model](../toolchains.md#conditional-wait-coverage-model).
The analysis runs entirely in Elixir over the supplied BEAM data.

## Example

This example explicitly assumes the service correspondence contract.
A `:complete` report is conditional on that contract and the independent
runtime assumptions; it does not indicate that the compiled service
artifact has a checked correspondence record.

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
    service_correspondence: :assume_one_slot_fifo_v1,
    entry_states: [
      %{holder: :initialization, queued: []},
      %{holder: :idle, queued: []},
      %{holder: {:request, :active}, queued: [:first, :second]}
    ]
  )

:complete = report.status
{{:entered, :target}, {:reply_received, :target}} = report.covered_interval
%{kind: :deferred, destination: :original_from} = report.reply
true = report.assumptions.service_correspondence.status in [:assumed, :checked]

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
waits during supported executions. The
[verification boundary](../conditional_wait_verification.md) explains
the development-time Lynx proof and the source and timing assumptions.

Use `report.dependencies` for the union of conditional dependencies and
`report.cases` for the ordered dependencies at each supplied entry
state. A `:complete` result covers every required wait in its reported
interval under the stated assumptions. It may retain alternatives that
do not apply to a particular run. An unresolved caller or target, a
changed queue or reply path outside the supported shape, the direct
server rejection, and absent entry states report `:incomplete` with
diagnostics. Malformed API options return `{:error, :invalid_options}`.

## Rejected call example

Using the same compiled binaries and site as above, the reference caller's
nonnegative-input guard prevents a negative input from issuing a call.
Even an explicitly assumed service contract cannot license coverage of
this rejected caller path:

```elixir
{:ok, rejected} =
  ReductionBounds.analyze_conditional_wait(site,
    beam_binaries: beams,
    arguments: [:target, -1],
    service_correspondence: :assume_one_slot_fifo_v1,
    entry_states: [%{holder: :idle, queued: []}],
    interval: :call_send_to_reply
  )

:incomplete = rejected.status
nil = rejected.covered_interval
[] = rejected.dependencies
[:caller_does_not_issue_call] = rejected.diagnostics
nil = rejected.timing.fifo_upper_bound
nil = rejected.timing.requested_upper_bound
```

Both pre-FIFO phases and the FIFO interval are uncovered in this rejection.
This is different from an eligible whole-call result, which retains its
FIFO covered interval and dependencies.

## Service correspondence policy (#40–#42)

The milestone #2 scope decision is specified in the
[certified service scope and independent contracts](../conditional_wait_verification.md#certified-service-scope-and-independent-contracts-40).
The implemented policy distinguishes recognition from checked or explicitly
assumed correspondence and from interval coverage.

The reference #23 compiled service is the initial checked subset. A
successful match of an implementation with changed module/variable names,
observer tag or integer multiplier is not checked service correspondence.
To be checked, the supplied service BEAM must match an applicable
trusted verification record for that exact implementation and contract.
Normal analysis does not launch Lean or Lynx. Binding supplied code to
the deployed process and satisfying the runtime premises remain separate
responsibilities, even for checked service evidence.

The report records `report.assumptions.service_correspondence`
with status, contract, resolved service, input BEAM SHA-256 (if known) and
checked evidence identifier (only for a checked record). Coverage status
is independent:

| Evidence status | Meaning | Coverage of a FIFO-entry request with valid entry states |
| --- | --- | --- |
| `:checked` | An applicable trusted checked implementation record matches the supplied service and contract. | Complete conditional on the independent runtime and input premises. |
| `:assumed` | The service is recognized and the application explicitly declares the independent service correspondence contract. | Complete conditional on that correspondence and other premises, not checked service refinement. |
| `:not_established` | No applicable checked record and no explicit service correspondence (or resolution failed). | Incomplete with no covered interval or guaranteed dependencies. |
| `:unsupported` | The recognized service/deferred path check fails. | Incomplete with the existing rejection diagnostic; a contract cannot override the rejection. |

The optional keyword is
`service_correspondence: :assume_one_slot_fifo_v1`. It declares the
operational contract, not proof success. Without that option or an
applicable checked record, a recognized service without established
correspondence yields `:incomplete` with diagnostic
`:service_correspondence_not_established`.
A newly compiled reference fixture is not automatically checked because
of its name. A previously cited checked record must apply to the actual
supplied artifact and configuration; an unavailable or mismatched record
does not yield checked status.

For either eligible evidence class, the requested whole-call interval
retains only justified FIFO coverage and remains incomplete, with
`:delivery_and_dispatch` and `:dispatch_to_fifo_entry` uncovered. No
coverage or timing bound is inferred when the service correspondence is
not established and not explicitly assumed. A finite timing bound is a
separate conditional claim requiring valid duration inputs.

The application supplies independent facts about the matching deployed
caller/service, stable local registration, the OTP FIFO and normal local
infinite-timeout call behavior, serialized callbacks with no state
replacement, preservation of original request/reply identity,
observation that does not interfere with service state, and the full set
of feasible FIFO entry states.
For recognized services lacking a checked record, declaring the option
also requires independent justification of the concrete
service-to-FIFO transition relation. A successful matcher or a complete
analysis result is not such justification.

The detailed variant matrix, independent operational rules, evidence
identity and failure policy are in the linked verification guide.
#41 establishes the checked implementation evidence, #42 implements
the report contract, and #43 exercises the reference, renamed and other
recognized or rejected service variants independently.

### Provisioning checked evidence

A trusted application administrator can provision a record retained from
the successful #41 verification run, separately from the analysis call.
For example, after independently verifying provenance and selecting the
applicable checked configuration, load the local trusted record:

```elixir
record = path |> File.read!() |> :erlang.binary_to_term()

Application.put_env(:reduction_bounds, :conditional_wait_service_evidence, %{
  records: [record],
  configuration: record.configuration
})
```

Use this example only for an independently trusted local file produced
by the verification build; do not decode external or untrusted records.
The application environment is a trusted administration boundary, not
a public analysis argument. The selected configuration must describe
the verified build and the application must independently establish
deployment agreement. A digest is not authentication. The checked
record has precedence over the explicit assumption when applicable.
No record directory is searched automatically, and the analyzer does
not invoke Lean. A supplied BEAM must be byte-identical to the verified
record, not merely compiled from the same source.

### Service variant regressions

The reference artifact is checked only when its exact BEAM and verified
configuration match a trusted record. Renaming the static module,
renaming a service variable, changing the observation tag or changing
the integer multiplier does not transfer that evidence, even when the
matcher accepts the variant. Without the explicit contract the result
is incomplete with no coverage; with the contract it has conditional
FIFO coverage. Changing the queue order, recognized helper behavior or
default callback behavior instead rejects the path, regardless of
the assumption option.

The [verification matrix](../conditional_wait_verification.md#service-variant-and-evidence-matrix-43)
lists the independent variants, rejection diagnostics, validation
commands and evidence needed for the checked reference. The tests
compare FIFO and whole-call reports, including conditional timing and
dependency deduplication. The actual successful verification run,
rather than a syntactic match or a regression expectation, is the source
of the checked reference record.

## FIFO entry and timing

The default `interval: :queue_entry_to_reply` covers waits beginning at
application FIFO entry and ending at receipt of the matching reply.
When correspondence is established and the entry states are nonempty,
with `interval: :call_send_to_reply`, the report retains the same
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
