defmodule ReductionBounds.OneSlotFIFOTest do
  use ExUnit.Case, async: false

  alias ReductionBounds.Fixtures.OneSlotFIFO
  alias ReductionBounds.Fixtures.OneSlotFIFO.{Caller, Service}

  test "a call entering during initialization waits for slot release and its own reply" do
    service = start_supervised!({Service, observer: self()})
    expected = OneSlotFIFO.expectation(:initializing)
    target = start_target(expected)
    expect_entry(expected)
    assert Service.complete(service, :target) == {:error, :not_active}

    assert :ok = Service.release_initialization(service)
    Enum.each(expected.admission_waits, &expect_event/1)
    expect_event({:granted, :target})
    expect_target_reply(service, target, expected)
    assert Service.release_initialization(service) == {:error, :initialization_released}
  end

  test "an idle slot and empty queue allow immediate grant for the same call and input" do
    service = start_supervised!({Service, observer: self()})
    assert :ok = Service.release_initialization(service)
    expect_event({:released, :initialization})

    expected = OneSlotFIFO.expectation(:idle)
    target = start_target(expected)
    expect_entry(expected)
    assert expected.admission_waits == []
    expect_event({:granted, :target})
    expect_target_reply(service, target, expected)
  end

  test "the active request and both queued predecessors complete before the target is granted" do
    service = start_supervised!({Service, observer: self()})
    assert :ok = Service.release_initialization(service)
    expect_event({:released, :initialization})

    active = start_request(:active, 11, :idle, [])
    expect_event({:granted, :active})
    first = start_request(:first, 12, {:request, :active}, [])
    second = start_request(:second, 13, {:request, :active}, [:first])

    expected = OneSlotFIFO.expectation(:queued)
    target = start_target(expected)
    expect_entry(expected)
    assert Service.complete(service, :target) == {:error, :not_active}
    assert Service.complete(service, :second) == {:error, :not_active}

    predecessors = [
      {:active, active, 22, :first},
      {:first, first, 24, :second},
      {:second, second, 26, :target}
    ]

    waits =
      Enum.map(predecessors, fn {id, caller, value, next} ->
        assert :ok = Service.complete(service, id)
        wait = next_event()
        expect_event({:granted, next})
        assert Task.await(caller) == {:ok, value}
        wait
      end)

    assert waits == expected.admission_waits
    expect_target_reply(service, target, expected)
  end

  test "holding admission while idle leaves the same queue-entry state and FIFO waits" do
    service = start_supervised!({Service, observer: self(), admission: {:hold, :target}})
    assert :ok = Service.release_initialization(service)
    expect_event({:released, :initialization})

    expected = OneSlotFIFO.expectation(:idle)
    target = start_target(expected)
    assert Service.complete(service, :target) == {:error, :not_active}
    refute_received {:one_slot_fifo, _event}

    assert :ok = Service.open_admission(service)
    expect_entry(expected)
    assert expected.admission_waits == []
    expect_event({:granted, :target})
    expect_target_reply(service, target, expected)
  end

  test "the local check and a missing server have distinguishable outcomes" do
    assert Caller.check(:target, -1) == {:error, :invalid_input}
    assert {:noproc, _call} = catch_exit(Caller.check(:target, 7))
  end

  test "a service rejection uses the immediate reply path without entering the FIFO" do
    service = start_supervised!({Service, observer: self()})
    assert Caller.check(:target, 0) == {:error, :zero_input}
    expect_event({:rejected, :target})
    assert Service.complete(service, :target) == {:error, :not_active}
    refute_received {:one_slot_fifo, _event}
  end

  defp start_target(%{call_site: {module, function, 2}, arguments: [id, input]}) do
    caller = Task.async(fn -> apply(module, function, [id, input]) end)
    expect_event({:dispatched, id})
    caller
  end

  defp start_request(id, input, holder, queued) do
    caller = Task.async(fn -> Caller.check(id, input) end)
    expect_event({:dispatched, id})
    expect_event({:entered, id, %{holder: holder, queued: queued}})
    caller
  end

  defp expect_entry(%{interval: {{:entered, id}, _end}, at_entry: at_entry}) do
    expect_event({:entered, id, at_entry})
  end

  defp expect_target_reply(service, target, %{reply_wait: {:reply_received, id}}) do
    assert :ok = Service.complete(service, id)
    expect_event({:completed, id})
    assert Task.await(target) == {:ok, 14}
  end

  defp expect_event(expected) do
    assert next_event() == expected
  end

  defp next_event() do
    assert_receive {:one_slot_fifo, event}, 1_000
    event
  end
end
