defmodule ReductionBounds.ConditionalWaitTest do
  use ExUnit.Case, async: false

  alias ReductionBounds.ConditionalWait.{ServiceEvidence, Source}
  alias ReductionBounds.Fixtures.OneSlotFIFO
  alias ReductionBounds.Fixtures.OneSlotFIFO.{Caller, Service}
  alias ReductionBounds.{ConditionalWaitVariants, TestFixtures}

  @site {Caller, :check, 2}
  @fixture Path.expand("../fixtures/one_slot_fifo.ex", __DIR__)

  test "matches the fixture's busy, idle, and queued expectations and the deferred reply" do
    for scenario <- [:initializing, :idle, :queued] do
      expected = OneSlotFIFO.expectation(scenario)

      assert {:ok, result} = analyze(entry_states: [expected.at_entry])
      assert result.status == :complete

      assert %{status: :assumed, contract: :one_slot_fifo_v1, evidence_id: nil} =
               result.assumptions.service_correspondence

      assert result.call_site == expected.call_site
      assert result.server == expected.server
      assert result.request == {:check, :target, 7}
      assert result.reply == %{kind: :deferred, destination: :original_from}
      assert result.covered_interval == expected.interval
      assert result.uncovered_phases == []
      assert result.diagnostics == []
      assert [entry] = result.cases

      assert Map.take(entry, [:at_entry, :admission_waits, :reply_wait]) ==
               Map.take(expected, [:at_entry, :admission_waits, :reply_wait])

      assert List.last(entry.dependencies) == %{condition: :always, event: expected.reply_wait}
    end
  end

  test "without evidence or opt-in a recognized service has no public coverage" do
    beams = TestFixtures.one_slot_fifo_beams()
    assert {:ok, modules} = Source.read_modules(beams)
    sha = ServiceEvidence.digest(Map.fetch!(modules, Service))
    idle = OneSlotFIFO.expectation(:idle).at_entry
    fifo = %{initialization: 3, predecessor: 4, target: 5, handoff_and_reply: 6}

    for interval <- [:queue_entry_to_reply, :call_send_to_reply] do
      assert {:ok, result} =
               ReductionBounds.analyze_conditional_wait(@site,
                 beam_binaries: beams,
                 arguments: [:target, 7],
                 entry_states: [idle],
                 interval: interval,
                 timing: [fifo: fifo, pre_queue: {:assumed_upper_bound, 9}]
               )

      assert result.status == :incomplete
      assert result.covered_interval == nil
      assert result.dependencies == []
      assert result.cases == []
      assert result.reply.destination == :original_from
      assert result.request == {:check, :target, 7}
      assert result.diagnostics == [:service_correspondence_not_established]
      assert :fifo_entry_to_matching_reply in result.uncovered_phases
      assert result.timing.fifo_assumptions == fifo
      assert result.timing.pre_queue_allowance == {:assumed_upper_bound, 9}
      assert result.timing.fifo_upper_bound == nil
      assert result.timing.requested_upper_bound == nil

      assert result.assumptions.service_correspondence == %{
               status: :not_established,
               contract: nil,
               service: Service,
               beam_sha256: sha,
               evidence_id: nil
             }

      if interval == :call_send_to_reply do
        assert result.uncovered_phases == [
                 :delivery_and_dispatch,
                 :dispatch_to_fifo_entry,
                 :fifo_entry_to_matching_reply
               ]
      else
        assert result.uncovered_phases == [:fifo_entry_to_matching_reply]
      end
    end

    assert {:ok, missing} =
             ReductionBounds.analyze_conditional_wait(@site,
               beam_binaries: beams,
               arguments: [:target, 7]
             )

    assert missing.diagnostics == [:missing_entry_states]
    assert missing.assumptions.service_correspondence.status == :not_established
  end

  test "retains every feasible predecessor and states the condition for each wait" do
    states = Enum.map([:initializing, :idle, :queued], &OneSlotFIFO.expectation(&1).at_entry)
    assert {:ok, result} = analyze(entry_states: states)
    assert result.status == :complete

    assert result.dependencies == [
             %{condition: :initialization_holds_slot, event: {:released, :initialization}},
             %{condition: :always, event: {:reply_received, :target}},
             %{condition: {:active, :active}, event: {:completed, :active}},
             %{condition: {:queued, :first}, event: {:completed, :first}},
             %{condition: {:queued, :second}, event: {:completed, :second}}
           ]

    assert Enum.map(result.cases, & &1.at_entry) == states
  end

  test "immediate, pre-dispatch and held admission give the same scoped FIFO guarantee" do
    idle = OneSlotFIFO.expectation(:idle)
    immediate = observed_idle_entry(:immediate)
    assert immediate == idle.at_entry

    assert {:ok, fifo} = analyze(entry_states: [immediate])
    assert fifo.status == :complete
    assert fifo.covered_interval == idle.interval
    assert fifo.uncovered_phases == []
    assert fifo.diagnostics == []
    assert fifo.dependencies == [%{condition: :always, event: idle.reply_wait}]
    assert fifo.reply == %{kind: :deferred, destination: :original_from}

    assert {:ok, whole} = analyze(entry_states: [immediate], interval: :call_send_to_reply)
    assert whole.status == :incomplete
    assert whole.diagnostics == [:uncovered_pre_queue_interval]
    assert whole.uncovered_phases == [:delivery_and_dispatch, :dispatch_to_fifo_entry]
    assert whole.covered_interval == fifo.covered_interval
    assert whole.dependencies == fifo.dependencies
    assert whole.cases == fifo.cases
    assert whole.reply == fifo.reply
    assert whole.timing.requested_upper_bound == nil

    for scenario <- [:before_dispatch, :after_dispatch] do
      entry = observed_idle_entry(scenario)
      assert entry == immediate

      assert {:ok, ^fifo} = analyze(entry_states: [entry])
      assert {:ok, ^whole} = analyze(entry_states: [entry], interval: :call_send_to_reply)
    end
  end

  test "a reply to another request from the same process cannot complete the waiting request" do
    service = start_supervised!({Service, observer: self()})
    assert :ok = Service.release_initialization(service)
    assert_receive {:one_slot_fifo, {:released, :initialization}}, 1_000

    first = :gen_server.send_request(Service, {:check, :first, 11})
    assert_receive {:one_slot_fifo, {:granted, :first}}, 1_000

    second = :gen_server.send_request(Service, {:check, :second, 12})
    assert_receive {:one_slot_fifo, {:entered, :second, %{holder: {:request, :first}}}}, 1_000

    assert %{active: {:first, 11, first_from}, queue: queue} = :sys.get_state(service)
    assert [{:second, 12, second_from}] = :queue.to_list(queue)
    assert {caller, _first_tag} = first_from
    assert {^caller, _second_tag} = second_from
    assert caller == self()
    refute first_from == second_from

    assert :ok = Service.complete(service, :first)
    assert_receive {:one_slot_fifo, {:granted, :second}}, 1_000
    assert %{active: {:second, 12, ^second_from}} = :sys.get_state(service)
    assert :gen_server.wait_response(second, 0) == :timeout
    assert :gen_server.wait_response(first, 1_000) == {:reply, {:ok, 22}}

    assert :ok = Service.complete(service, :second)
    assert :gen_server.wait_response(second, 1_000) == {:reply, {:ok, 24}}
  end

  test "independent service variants require explicit correspondence or fail closed" do
    ConditionalWaitVariants.with_trusted(nil, fn ->
      rows =
        ConditionalWaitVariants.assert_variants(
          TestFixtures.one_slot_fifo_beams(),
          __MODULE__.IndependentRename,
          :assumed
        )

      assert length(rows) == 12
    end)
  end

  test "resolves a different statically registered target from its supplied code" do
    renamed = ReductionBounds.ConditionalWaitTest.Renamed

    beams =
      compile_variant(renamed, fn source ->
        source
        |> String.replace("input * 2", "input * 3")
        |> String.replace(~r/\binput\b/, "payload")
      end)

    caller = Module.concat(renamed, "Caller")
    server = Module.concat(renamed, "Service")
    idle = OneSlotFIFO.expectation(:idle).at_entry

    assert {:ok, result} =
             analyze({caller, :check, 2}, beam_binaries: beams, entry_states: [idle])

    assert result.status == :complete
    assert result.server == server
    assert result.reply.destination == :original_from
    assert result.assumptions.service_correspondence.status == :assumed
  end

  test "marks a changed reply destination and a changed queue operation incomplete" do
    wrong_reply = ReductionBounds.ConditionalWaitTest.WrongReply
    changed_queue = ReductionBounds.ConditionalWaitTest.ChangedQueue
    idle = OneSlotFIFO.expectation(:idle).at_entry

    wrong_reply_beams =
      compile_variant(wrong_reply, fn source ->
        source
        |> String.replace(
          "handle_call({:complete, id}, _from, %{active: {id, input, caller}}",
          "handle_call({:complete, id}, control_from, %{active: {id, input, _caller}}"
        )
        |> String.replace("GenServer.reply(caller,", "GenServer.reply(control_from,")
      end)

    [
      {:unsupported_reply_path, wrong_reply, wrong_reply_beams},
      {:unsupported_fifo_service, changed_queue,
       compile_variant(changed_queue, &String.replace(&1, ":queue.in(", ":queue.in_r("))}
    ]
    |> Enum.each(fn {reason, variant, beams} ->
      site = {Module.concat(variant, "Caller"), :check, 2}

      for interval <- [:queue_entry_to_reply, :call_send_to_reply], assumed <- [false, true] do
        opts =
          Keyword.put(ConditionalWaitVariants.options(beams, interval), :entry_states, [idle])

        opts =
          if assumed,
            do: Keyword.put(opts, :service_correspondence, :assume_one_slot_fifo_v1),
            else: opts

        assert {:ok, result} = ReductionBounds.analyze_conditional_wait(site, opts)
        ConditionalWaitVariants.assert_no_coverage(result, interval, reason)
        assert result.reply == nil
        assert result.assumptions.service_correspondence.status == :unsupported
        assert result.assumptions.service_correspondence.contract == nil
        assert result.assumptions.service_correspondence.evidence_id == nil
      end
    end)
  end

  test "fails closed for unresolved input, direct replies, and failing caller guards" do
    [_, caller_beam, server_beam] = TestFixtures.one_slot_fifo_beams()
    {:ok, {Caller, stripped_caller}} = :beam_lib.strip(caller_beam)
    {:ok, {Service, stripped_server}} = :beam_lib.strip(server_beam)
    idle = OneSlotFIFO.expectation(:idle).at_entry

    for {options, diagnostic} <- [
          {[beam_binaries: [caller_beam]], {:unresolved_server, Service}},
          {[beam_binaries: [server_beam]], {:unresolved_caller, Caller}},
          {[beam_binaries: [stripped_caller, server_beam]], {:debug_info_unavailable, Caller}},
          {[beam_binaries: [caller_beam, stripped_server]], {:debug_info_unavailable, Service}},
          {[arguments: [:target, 0]], :unsupported_reply_path},
          {[arguments: [:target, -1]], :caller_does_not_issue_call},
          {[beam_binaries: [caller_beam, caller_beam]], {:duplicate_module, Caller}},
          {[beam_binaries: [<<0>>]], :unreadable_beam}
        ] do
      for interval <- [:queue_entry_to_reply, :call_send_to_reply], assumed <- [false, true] do
        defaults =
          TestFixtures.one_slot_fifo_beams()
          |> ConditionalWaitVariants.options(interval)
          |> Keyword.put(:entry_states, [idle])

        opts = Keyword.merge(defaults, options)

        opts =
          if assumed,
            do: Keyword.put(opts, :service_correspondence, :assume_one_slot_fifo_v1),
            else: opts

        assert {:ok, result} = ReductionBounds.analyze_conditional_wait(@site, opts)
        ConditionalWaitVariants.assert_no_coverage(result, interval, diagnostic)

        evidence = result.assumptions.service_correspondence

        expected =
          if diagnostic == :unsupported_reply_path, do: :unsupported, else: :not_established

        assert evidence.status == expected
        assert evidence.evidence_id == nil
        assert evidence.contract == nil
      end
    end

    assert {:ok, result} = analyze([])
    assert result.diagnostics == [:missing_entry_states]
    assert result.status == :incomplete
    assert result.assumptions.service_correspondence.status == :assumed
  end

  test "a custom callback that can reset the queue defeats coverage for the service" do
    name = ReductionBounds.ConditionalWaitTest.ResetsQueue

    beams =
      compile_variant(name, fn source ->
        String.replace(
          source,
          "  defp observe(state, event)",
          "  @impl GenServer\n" <>
            "  def handle_info(:reset, state), do: {:noreply, %{state | queue: :queue.new()}}\n\n" <>
            "  defp observe(state, event)"
        )
      end)

    assert {:ok, result} =
             analyze({Module.concat(name, "Caller"), :check, 2},
               beam_binaries: beams,
               entry_states: [OneSlotFIFO.expectation(:queued).at_entry]
             )

    assert result.status == :incomplete
    assert result.diagnostics == [:unsupported_fifo_service]
    assert result.covered_interval == nil
  end

  test "a dynamic target cannot receive a complete result even when its value is supplied" do
    name = ReductionBounds.ConditionalWaitTest.Dynamic

    [{^name, caller}] =
      Code.compile_string("""
      defmodule #{inspect(name)} do
        @compile :debug_info
        def check(server, input), do: GenServer.call(server, {:check, :target, input}, :infinity)
      end
      """)

    assert {:ok, result} =
             analyze({name, :check, 2},
               beam_binaries: [caller | TestFixtures.one_slot_fifo_beams()],
               arguments: [Service, 7],
               entry_states: [OneSlotFIFO.expectation(:idle).at_entry]
             )

    assert result.status == :incomplete
    assert result.diagnostics == [:dynamic_server]
  end

  test "the decoded caller path preserves the guard and rejects reordered clauses" do
    [_, caller_beam, _] = TestFixtures.one_slot_fifo_beams()

    assert {:ok, {Caller, [debug_info: {:debug_info_v1, :elixir_erl, {:elixir_v1, data, _}}]}} =
             :beam_lib.chunks(caller_beam, [:debug_info])

    assert {{:check, 2}, :def, meta, [guarded, fallback]} =
             List.keyfind(data.definitions, {:check, 2}, 0)

    decoded = %{{:check, 2} => {:def, meta, [guarded, fallback]}}

    assert Source.resolve_decoded_call(decoded, @site, [:target, 7]) ==
             {:ok, %{call_site: @site, server: Service, request: {:check, :target, 7}}}

    assert Source.resolve_decoded_call(decoded, @site, [:target, -1]) ==
             {:error, :caller_does_not_issue_call}

    reordered = %{{:check, 2} => {:def, meta, [fallback, guarded]}}

    assert Source.resolve_decoded_call(reordered, @site, [:target, 7]) ==
             {:error, :unsupported_call_site}

    assert Source.resolve_decoded_call(%{}, @site, [:target, 7]) ==
             {:error, :call_site_not_found}

    assert {:ok, result} =
             analyze({Caller, :missing, 2},
               entry_states: [OneSlotFIFO.expectation(:idle).at_entry]
             )

    assert result.status == :incomplete
    assert result.covered_interval == nil
    assert result.diagnostics == [:call_site_not_found]
  end

  test "keeps scoped timing for absent or empirical pre-queue allowances and composes assumed bounds" do
    states = Enum.map([:initializing, :idle, :queued], &OneSlotFIFO.expectation(&1).at_entry)
    fifo = %{initialization: 30, predecessor: 12, target: 10, handoff_and_reply: 5}

    for pre <- [nil, {:empirical, 9}, {:assumed_upper_bound, 9}] do
      assert {:ok, result} =
               analyze(
                 entry_states: states,
                 interval: :call_send_to_reply,
                 timing: [fifo: fifo, pre_queue: pre]
               )

      assert result.status == :incomplete
      assert result.timing.fifo_upper_bound == {:assumed_upper_bound, 51}
      assert result.timing.fifo_assumptions == fifo
      assert result.timing.pre_queue_allowance == pre

      assert result.timing.requested_upper_bound ==
               if(pre == {:assumed_upper_bound, 9}, do: {:assumed_upper_bound, 60}, else: nil)
    end

    assert {:ok, idle} = analyze(entry_states: [Enum.at(states, 1)], timing: [fifo: fifo])
    assert idle.timing.requested_upper_bound == {:assumed_upper_bound, 15}
  end

  test "timing options do not change certified coverage or manufacture bounds" do
    entries = [
      %{holder: :idle, queued: []},
      %{holder: :initialization, queued: [:shared]},
      %{holder: {:request, :active}, queued: [:shared, :second]},
      %{holder: :initialization, queued: [:shared]}
    ]

    fifo = %{initialization: 30, predecessor: 12, target: 10, handoff_and_reply: 5}
    assert {:ok, baseline} = analyze(entry_states: entries)

    for interval <- [:queue_entry_to_reply, :call_send_to_reply],
        contract <- [nil, fifo],
        pre <- [nil, {:empirical, 9}, {:assumed_upper_bound, 9}] do
      assert {:ok, result} =
               analyze(
                 entry_states: entries,
                 interval: interval,
                 timing: [fifo: contract, pre_queue: pre]
               )

      assert result.assumptions.service_correspondence.status == :assumed
      assert result.covered_interval == baseline.covered_interval
      assert result.dependencies == baseline.dependencies
      assert result.cases == baseline.cases
      assert result.requested_interval == interval
      assert result.timing.fifo_assumptions == contract
      assert result.timing.pre_queue_allowance == pre

      assert result.timing.fifo_upper_bound ==
               if(contract == nil, do: nil, else: {:assumed_upper_bound, 57})

      expected =
        case {interval, contract, pre} do
          {_, nil, _} -> nil
          {:queue_entry_to_reply, _, _} -> {:assumed_upper_bound, 57}
          {:call_send_to_reply, _, {:assumed_upper_bound, 9}} -> {:assumed_upper_bound, 66}
          _ -> nil
        end

      assert result.timing.requested_upper_bound == expected

      if interval == :queue_entry_to_reply do
        assert result.status == :complete
        assert result.uncovered_phases == []
        assert result.diagnostics == []
      else
        assert result.status == :incomplete
        assert result.uncovered_phases == [:delivery_and_dispatch, :dispatch_to_fifo_entry]
        assert result.diagnostics == [:uncovered_pre_queue_interval]
      end
    end
  end

  test "unresolved replies and missing entries leave the whole call uncovered" do
    for {options, reason} <- [
          {[arguments: [:target, 0], entry_states: [%{holder: :idle, queued: []}]],
           :unsupported_reply_path},
          {[], :missing_entry_states}
        ] do
      assert {:ok, result} = analyze(Keyword.put(options, :interval, :call_send_to_reply))
      assert result.status == :incomplete
      assert result.call_site == @site
      assert result.server == Service
      assert result.covered_interval == nil

      assert result.uncovered_phases == [
               :delivery_and_dispatch,
               :dispatch_to_fifo_entry,
               :fifo_entry_to_matching_reply
             ]

      assert result.dependencies == []
      assert result.cases == []
      assert result.diagnostics == [reason]
    end
  end

  test "missing entry assumptions erase bounds despite explicit service correspondence" do
    fifo = %{initialization: 30, predecessor: 12, target: 10, handoff_and_reply: 5}

    for interval <- [:queue_entry_to_reply, :call_send_to_reply] do
      assert {:ok, result} =
               analyze(
                 entry_states: [],
                 interval: interval,
                 timing: [fifo: fifo, pre_queue: {:assumed_upper_bound, 9}]
               )

      ConditionalWaitVariants.assert_no_coverage(result, interval, :missing_entry_states)
      assert result.assumptions.service_correspondence.status == :assumed
      assert result.timing.fifo_assumptions == fifo
      assert result.timing.pre_queue_allowance == {:assumed_upper_bound, 9}
      assert result.timing.fifo_upper_bound == nil
      assert result.timing.requested_upper_bound == nil
    end
  end

  test "the public dependency union retains the waits of each distinct entry" do
    entries = [
      %{holder: :initialization, queued: [:shared]},
      %{holder: {:request, :active}, queued: [:shared, :second]},
      %{holder: :initialization, queued: [:shared]}
    ]

    assert {:ok, result} = analyze(entry_states: entries)
    assert result.status == :complete
    assert Enum.map(result.cases, & &1.at_entry) == Enum.take(entries, 2)

    assert Enum.all?(result.cases, fn row ->
             Enum.all?(row.dependencies, &Enum.member?(result.dependencies, &1))
           end)

    assert Enum.count(result.dependencies, &(&1.event == {:completed, :shared})) == 1
    assert Enum.count(result.dependencies, &(&1.event == {:reply_received, :target})) == 1

    assert {:ok, whole_call} = analyze(entry_states: entries, interval: :call_send_to_reply)
    assert whole_call.dependencies == result.dependencies
    assert whole_call.cases == result.cases
    assert whole_call.assumptions.entry_states == entries
    assert whole_call.status == :incomplete
    assert whole_call.covered_interval == result.covered_interval
    assert whole_call.uncovered_phases == [:delivery_and_dispatch, :dispatch_to_fifo_entry]
    assert whole_call.diagnostics == [:uncovered_pre_queue_interval]
  end

  test "rejects malformed entry assumptions and timing options" do
    for options <- [
          [entry_states: [%{holder: :idle, queued: [:first]}]],
          [entry_states: [%{holder: :initialization, queued: [:first, :first]}]],
          [entry_states: [%{holder: {:request, :target}, queued: []}]],
          [entry_states: [%{holder: {:request, :first}, queued: [:first]}]],
          [entry_states: [%{holder: :initialization, queued: [:first | :rest]}]],
          [entry_states: [%{holder: :idle, queued: []} | :rest]],
          [beam_binaries: [<<0>> | :rest]],
          [interval: :unknown],
          [timing: [pre_queue: {:empirical, -1}]]
        ] do
      assert {:error, :invalid_options} = analyze(options)
    end
  end

  test "public normalization rejects duplicate keys and non-keyword input before BEAM analysis" do
    for options <- [
          %{arguments: [:target, 7]},
          [{:arguments, [:target, 7]} | :bad_tail],
          [arguments: [:target, 7], arguments: [:target, 8]],
          [arguments: [:target, 7], unknown: true],
          [arguments: [:target, 7], timing: [fifo: nil, fifo: nil]],
          [arguments: [:target, 7], timing: [unknown: true]],
          [arguments: [:target, 7], service_correspondence: nil],
          [arguments: [:target, 7], service_correspondence: :checked],
          [arguments: [:target, 7], service_correspondence: :assumed],
          [arguments: [:target, 7], service_correspondence: %{status: :checked}],
          [
            arguments: [:target, 7],
            service_correspondence: :assume_one_slot_fifo_v1,
            service_correspondence: :assume_one_slot_fifo_v1
          ]
        ] do
      assert {:error, :invalid_options} = ReductionBounds.analyze_conditional_wait(@site, options)
    end
  end

  defp analyze(options), do: analyze(@site, options)

  defp analyze(site, options) do
    ReductionBounds.analyze_conditional_wait(
      site,
      Keyword.merge(
        [
          beam_binaries: TestFixtures.one_slot_fifo_beams(),
          arguments: [:target, 7],
          service_correspondence: :assume_one_slot_fifo_v1
        ],
        options
      )
    )
  end

  defp compile_variant(name, change) do
    @fixture
    |> File.read!()
    |> String.replace("ReductionBounds.Fixtures.OneSlotFIFO", inspect(name))
    |> change.()
    |> Code.compile_string()
    |> Enum.map(&elem(&1, 1))
  end

  defp observed_idle_entry(scenario) do
    admission = if scenario == :after_dispatch, do: {:hold, :target}, else: :open
    service = start_supervised!({Service, observer: self(), admission: admission})
    assert :ok = Service.release_initialization(service)
    assert_receive {:one_slot_fifo, {:released, :initialization}}, 1_000
    assert %{active: :idle, queue: queue} = :sys.get_state(service)
    assert :queue.is_empty(queue)

    {caller, from} =
      if scenario == :before_dispatch do
        # A suspended GenServer cannot dispatch an application call. Wait for
        # the actual call send, not a notification preceding GenServer.call.
        assert :ok = :sys.suspend(service)

        try do
          call = start_traced_call(service)
          refute_received {:one_slot_fifo, {:dispatched, :target}}
          refute_received {:one_slot_fifo, {:entered, :target, _}}
          call
        after
          :ok = :sys.resume(service)
        end
      else
        start_traced_call(service)
      end

    assert_receive {:one_slot_fifo, {:dispatched, :target}}, 1_000

    if scenario == :after_dispatch do
      assert Service.complete(service, :target) == {:error, :not_active}
      refute_received {:one_slot_fifo, {:entered, :target, _}}
      assert :ok = Service.open_admission(service)
    end

    assert_receive {:one_slot_fifo, {:entered, :target, entry}}, 1_000
    assert_receive {:one_slot_fifo, {:granted, :target}}, 1_000
    assert %{active: {:target, 7, ^from}} = :sys.get_state(service)
    assert :ok = Service.complete(service, :target)
    assert_receive {:one_slot_fifo, {:completed, :target}}, 1_000
    assert Task.await(caller) == {:ok, 14}
    assert :ok = stop_supervised(Service)
    entry
  end

  defp start_traced_call(service) do
    start = make_ref()

    caller =
      Task.async(fn ->
        receive do
          ^start -> Caller.check(:target, 7)
        end
      end)

    pid = caller.pid
    assert :erlang.trace(pid, true, [:send, {:tracer, self()}]) == 1

    try do
      send(pid, start)

      assert_receive {:trace, ^pid, :send,
                      {:"$gen_call", {^pid, _tag} = from, {:check, :target, 7}}, destination},
                     1_000

      assert destination in [service, Service, {Service, node()}]
      {caller, from}
    after
      :erlang.trace(pid, false, [:send])
    end
  end
end
