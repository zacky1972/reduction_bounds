Code.require_file("../fixtures/first_run_timeout_service.ex", __DIR__)
Code.require_file("../fixtures/first_run_timeout_expected_waits.ex", __DIR__)

defmodule ReductionBounds.FirstRunTimeoutServiceTest do
  use ExUnit.Case, async: false

  alias ReductionBounds.Fixtures.FirstRunTimeoutClient, as: Client
  alias ReductionBounds.Fixtures.FirstRunTimeoutExpectedWaits, as: ExpectedWaits
  alias ReductionBounds.Fixtures.FirstRunTimeoutService, as: Service

  setup do
    start_supervised!({Service, self()})
    :ok
  end

  test "the same call waits for initialization only on the first run" do
    %{first_run: first_run, later_run: later_run} = ExpectedWaits.scenarios()

    first = submit(:target)
    assert_event({:queued, :target})
    assert_admission(first_run.waits)
    assert_reply(first, first_run.waits)

    later = submit(:target)
    assert_admission(later_run.waits)
    assert_reply(later, later_run.waits)
  end

  test "a queued target is admitted after both preceding requests complete in FIFO order" do
    %{queued_run: scenario} = ExpectedWaits.scenarios()

    predecessors =
      for request <- scenario.arrival.queued_ahead do
        task = submit(request)
        assert_event({:queued, request})
        {request, task}
      end

    target = submit(:target)
    assert_event({:queued, :target})

    admitted_in_order = scenario.arrival.queued_ahead ++ [:target]
    releases_in_order = admission_events(scenario.waits)
    assert length(admitted_in_order) == length(releases_in_order)

    for {release, admitted} <- Enum.zip(releases_in_order, admitted_in_order) do
      assert :ok = Service.finish_active()
      assert_event(release)
      assert_event({:admitted, admitted})
    end

    for {request, task} <- predecessors do
      assert Task.await(task) == {:checked, request}
    end

    assert_reply(target, scenario.waits)
  end

  test "a deferred caller receives its reply only when its own work finishes" do
    reply_tag = make_ref()
    caller = {self(), reply_tag}
    {:ok, busy} = Service.init(self())

    assert {:noreply, queued} = Service.handle_call({:check, :target}, caller, busy)
    refute_received {^reply_tag, _}

    assert {:reply, :ok, admitted} = Service.handle_call(:finish_active, caller, queued)
    refute_received {^reply_tag, _}

    assert {:reply, :ok, _idle} = Service.handle_call(:finish_active, caller, admitted)
    assert_received {^reply_tag, {:checked, :target}}
  end

  defp submit(request), do: Task.async(fn -> Client.run(request) end)

  defp assert_admission(waits) do
    for event <- admission_events(waits) do
      assert :ok = Service.finish_active()
      assert_event(event)
    end

    assert_event({:admitted, :target})
  end

  defp admission_events(waits) do
    for {:admission, _condition, event} <- waits, do: event
  end

  defp assert_reply(task, waits) do
    assert [{:reply, :normal_return, {:reply_received, request}}] =
             Enum.filter(waits, &match?({:reply, _, _}, &1))

    assert :ok = Service.finish_active()
    assert_event({:request_completed, request})
    assert Task.await(task) == {:checked, request}
  end

  defp assert_event(expected) do
    assert_receive {Service, actual}, 1_000
    assert actual == expected
  end
end
