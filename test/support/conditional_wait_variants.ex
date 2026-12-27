defmodule ReductionBounds.ConditionalWaitVariants do
  @moduledoc false

  import ExUnit.Assertions

  alias ReductionBounds.ConditionalWait.{ServiceEvidence, Source}
  alias ReductionBounds.Fixtures.OneSlotFIFO
  alias ReductionBounds.Fixtures.OneSlotFIFO.{Caller, Service}

  @fixture Path.expand("../fixtures/one_slot_fifo.ex", __DIR__)
  @arguments [:target, 7]
  @intervals [:queue_entry_to_reply, :call_send_to_reply]
  @pre_queue [:delivery_and_dispatch, :dispatch_to_fifo_entry]
  @fifo %{initialization: 30, predecessor: 12, target: 10, handoff_and_reply: 5}
  @timing [fifo: @fifo, pre_queue: {:assumed_upper_bound, 9}]

  # Non-name mutations keep the exact caller and the service module identity.
  # Compile only the service and restore its original BEAM immediately.
  # Use these helpers only from non-async tests.
  def variants(beams, renamed) do
    source = File.read!(@fixture)
    assert {:ok, modules} = Source.read_modules(beams)
    original = Map.fetch!(modules, Service)

    renamed_beams =
      source
      |> String.replace("ReductionBounds.Fixtures.OneSlotFIFO", inspect(renamed))
      |> Code.compile_string(@fixture)
      |> Enum.map(&elem(&1, 1))

    renamed_variant = %{
      name: :renamed_module,
      site: {Module.concat(renamed, "Caller"), :check, 2},
      server: Module.concat(renamed, "Service"),
      beams: renamed_beams,
      reason: nil
    }

    [renamed_variant | Enum.map(mutations(), &compile_mutation(&1, source, beams, original))]
  end

  defp mutations do
    [
      {:renamed_variable, &String.replace(&1, ~r/\binput\b/, "payload"), nil},
      {:observer_tag, &replace_once!(&1, "{:one_slot_fifo, event}", "{:other_fifo, event}"), nil},
      {:multiplier, &replace_once!(&1, "input * 2", "input * 3"), nil},
      {:queue_insert_head, &replace_once!(&1, ":queue.in(request,", ":queue.in_r(request,"),
       :unsupported_fifo_service},
      {:queue_remove_tail,
       &replace_once!(&1, ":queue.out(state.queue)", ":queue.out_r(state.queue)"),
       :unsupported_fifo_service},
      {:holder_helper, &replace_once!(&1, "do: {:request, id}", "do: {:request, {:other, id}}"),
       :unsupported_fifo_service},
      {:observer_helper,
       &replace_once!(&1, "{:one_slot_fifo, event}", "{:one_slot_fifo, {:other, event}}"),
       :unsupported_fifo_service}
    ] ++
      Enum.map(
        [
          {:handle_info,
           "def handle_info(:reset, state), do: {:noreply, %{state | queue: :queue.new()}}"},
          {:handle_cast,
           "def handle_cast(:reset, state), do: {:noreply, %{state | queue: :queue.new()}}"},
          {:handle_continue,
           "def handle_continue(:reset, state), do: {:noreply, %{state | queue: :queue.new()}}"},
          {:code_change,
           "def code_change(_old, state, _extra), do: {:ok, %{state | queue: :queue.new()}}"}
        ],
        fn {name, callback} ->
          {name, &add_callback(&1, callback), :unsupported_fifo_service}
        end
      )
  end

  defp compile_mutation({name, change, reason}, source, beams, original) do
    changed = change.(source)
    assert changed != source
    {:__block__, _, definitions} = Code.string_to_quoted!(changed, file: @fixture)
    service = List.last(definitions)
    previous = Code.compiler_options()[:ignore_module_conflict]
    assert :code.soft_purge(Service)
    Code.compiler_options(ignore_module_conflict: true)

    binary =
      try do
        assert [{Service, variant_beam}] = Code.compile_quoted(service, @fixture)
        assert variant_beam != original
        variant_beam
      after
        Code.compiler_options(ignore_module_conflict: previous)
        assert :code.soft_purge(Service)

        assert {:module, Service} =
                 :code.load_binary(Service, String.to_charlist(@fixture), original)

        assert :code.soft_purge(Service)
      end

    %{
      name: name,
      site: {Caller, :check, 2},
      server: Service,
      beams: Enum.map(beams, fn beam -> if beam == original, do: binary, else: beam end),
      reason: reason
    }
  end

  defp replace_once!(source, from, to) do
    assert length(:binary.matches(source, from)) == 1
    String.replace(source, from, to)
  end

  defp add_callback(source, callback) do
    replace_once!(
      source,
      "  defp observe(state, event)",
      "  @impl GenServer\n  #{callback}\n\n  defp observe(state, event)"
    )
  end

  def entries do
    states = Enum.map([:initializing, :idle, :queued], &OneSlotFIFO.expectation(&1).at_entry)
    states ++ [hd(states)]
  end

  def options(beams, interval) do
    [
      beam_binaries: beams,
      arguments: @arguments,
      entry_states: entries(),
      interval: interval,
      timing: @timing
    ]
  end

  def with_trusted(trusted, fun) do
    key = :conditional_wait_service_evidence
    previous = Application.fetch_env(:reduction_bounds, key)

    try do
      Application.put_env(:reduction_bounds, key, trusted)
      fun.()
    after
      case previous do
        {:ok, value} -> Application.put_env(:reduction_bounds, key, value)
        :error -> Application.delete_env(:reduction_bounds, key)
      end
    end
  end

  def assert_variants(beams, renamed, expected_status) do
    reference =
      Map.new(@intervals, fn interval ->
        opts =
          Keyword.put(options(beams, interval), :service_correspondence, :assume_one_slot_fifo_v1)

        assert {:ok, report} = ReductionBounds.analyze_conditional_wait({Caller, :check, 2}, opts)
        assert report.assumptions.service_correspondence.status == expected_status
        assert_coverage(report, interval)
        {interval, report}
      end)

    Enum.map(variants(beams, renamed), &assert_variant(&1, reference))
  end

  defp assert_variant(variant, reference) do
    assert {:ok, modules} = Source.read_modules(variant.beams)
    assert {:ok, call} = Source.resolve_call(modules, variant.site, @arguments)
    assert call.server == variant.server

    expected = if variant.reason, do: {:error, variant.reason}, else: :ok
    assert Source.resolve_reply(modules, call) == expected
    sha = ServiceEvidence.digest(Map.fetch!(modules, variant.server))

    results =
      for interval <- @intervals, assumed <- [false, true] do
        opts = options(variant.beams, interval)

        opts =
          if assumed,
            do: Keyword.put(opts, :service_correspondence, :assume_one_slot_fifo_v1),
            else: opts

        assert {:ok, report} = ReductionBounds.analyze_conditional_wait(variant.site, opts)
        assert report.call_site == variant.site
        assert report.server == variant.server
        assert report.request == {:check, :target, 7}
        assert report.assumptions.entry_states == entries()
        assert report.timing.fifo_assumptions == @fifo
        assert report.timing.pre_queue_allowance == {:assumed_upper_bound, 9}

        status = assert_classification(report, variant, interval, assumed, reference)
        contract = if status == :assumed, do: :one_slot_fifo_v1, else: nil

        assert report.assumptions.service_correspondence == %{
                 status: status,
                 contract: contract,
                 service: variant.server,
                 beam_sha256: sha,
                 evidence_id: nil
               }

        %{
          interval: interval,
          explicit_assumption: assumed,
          evidence: status,
          coverage: report.status,
          diagnostics: report.diagnostics
        }
      end

    %{variant: variant.name, service: variant.server, beam_sha256: sha, results: results}
  end

  defp assert_classification(report, %{reason: reason}, interval, _, _) when not is_nil(reason) do
    assert_no_coverage(report, interval, reason)
    assert report.reply == nil
    :unsupported
  end

  defp assert_classification(report, _, interval, false, _) do
    assert_no_coverage(report, interval, :service_correspondence_not_established)
    assert report.reply.destination == :original_from
    :not_established
  end

  defp assert_classification(report, _, interval, true, reference) do
    assert_coverage(report, interval)

    fields = [
      :status,
      :requested_interval,
      :covered_interval,
      :uncovered_phases,
      :reply,
      :dependencies,
      :cases,
      :timing,
      :diagnostics
    ]

    assert Map.take(report, fields) == Map.take(Map.fetch!(reference, interval), fields)
    :assumed
  end

  def assert_no_coverage(report, interval, reason) do
    assert report.status == :incomplete
    assert report.requested_interval == interval
    assert report.covered_interval == nil
    assert report.cases == []
    assert report.dependencies == []
    assert report.diagnostics == [reason]
    assert report.timing.fifo_upper_bound == nil
    assert report.timing.requested_upper_bound == nil

    phases = if interval == :call_send_to_reply, do: @pre_queue, else: []
    assert report.uncovered_phases == phases ++ [:fifo_entry_to_matching_reply]
  end

  def assert_coverage(report, interval) do
    assert report.requested_interval == interval
    assert report.covered_interval == {{:entered, :target}, {:reply_received, :target}}
    assert report.reply == %{kind: :deferred, destination: :original_from}
    assert Enum.map(report.cases, & &1.at_entry) == Enum.uniq(entries())
    assert report.timing.fifo_upper_bound == {:assumed_upper_bound, 51}
    assert Enum.count(report.dependencies, &(&1.event == {:reply_received, :target})) == 1

    if interval == :call_send_to_reply do
      assert report.status == :incomplete
      assert report.uncovered_phases == @pre_queue
      assert report.diagnostics == [:uncovered_pre_queue_interval]
      assert report.timing.requested_upper_bound == {:assumed_upper_bound, 60}
    else
      assert report.status == :complete
      assert report.uncovered_phases == []
      assert report.diagnostics == []
      assert report.timing.requested_upper_bound == {:assumed_upper_bound, 51}
    end
  end
end
