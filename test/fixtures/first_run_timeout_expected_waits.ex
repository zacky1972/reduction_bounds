defmodule ReductionBounds.Fixtures.FirstRunTimeoutExpectedWaits do
  @moduledoc """
  Expected dependencies for the client's `run(:target)` call.

  Each dependency records a phase, the condition that enables the wait, and
  the event needed for progress. Within the admission phase, the events are
  listed in the order required by the occupied slot and FIFO queue. The
  names in the events identify work in each fixture state.
  """

  def scenarios do
    reply = {:reply, :normal_return, {:reply_received, :target}}
    initialization = {:admission, :slot_occupied, {:slot_released, :initialization}}

    %{
      first_run: %{
        arrival: %{holder: :initialization, queued_ahead: []},
        waits: [initialization, reply]
      },
      later_run: %{
        arrival: %{holder: nil, queued_ahead: []},
        waits: [reply]
      },
      queued_run: %{
        arrival: %{holder: :initialization, queued_ahead: [:first, :second]},
        waits: [
          initialization,
          {:admission, {:queued_ahead, :first}, {:request_completed, :first}},
          {:admission, {:queued_ahead, :second}, {:request_completed, :second}},
          reply
        ]
      }
    }
  end
end
