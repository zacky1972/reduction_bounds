defmodule ReductionBounds.Fixtures.FirstRunTimeoutService do
  @moduledoc """
  A one-slot FIFO service whose work completes at explicit test events.

  The slot starts occupied by one-time initialization. Each call to
  `finish_active/0` finishes the current holder and admits the next request,
  if any. This represents event order without assigning elapsed times.
  """
  use GenServer

  def start_link(observer) do
    GenServer.start_link(__MODULE__, observer, name: __MODULE__)
  end

  def finish_active do
    GenServer.call(__MODULE__, :finish_active)
  end

  @impl true
  def init(observer) do
    {:ok, %{active: :initialization, queued: [], observer: observer}}
  end

  @impl true
  def handle_call({:check, request}, from, %{active: nil, queued: []} = state) do
    {:noreply, admit(state, {request, from})}
  end

  def handle_call({:check, request}, from, state) do
    send(state.observer, {__MODULE__, {:queued, request}})
    {:noreply, %{state | queued: state.queued ++ [{request, from}]}}
  end

  def handle_call(:finish_active, _from, %{active: :initialization} = state) do
    send(state.observer, {__MODULE__, {:slot_released, :initialization}})
    {:reply, :ok, admit_next(state)}
  end

  def handle_call(:finish_active, _from, %{active: {:request, request, caller}} = state) do
    GenServer.reply(caller, {:checked, request})
    send(state.observer, {__MODULE__, {:request_completed, request}})
    {:reply, :ok, admit_next(state)}
  end

  def handle_call(:finish_active, _from, %{active: nil} = state) do
    {:reply, :idle, state}
  end

  defp admit_next(%{queued: []} = state), do: %{state | active: nil}

  defp admit_next(%{queued: [next | rest]} = state) do
    admit(%{state | queued: rest}, next)
  end

  defp admit(state, {request, from}) do
    send(state.observer, {__MODULE__, {:admitted, request}})
    %{state | active: {:request, request, from}}
  end
end

defmodule ReductionBounds.Fixtures.FirstRunTimeoutClient do
  @moduledoc false

  alias ReductionBounds.Fixtures.FirstRunTimeoutService

  def run(request) do
    :ok = local_check(request)
    GenServer.call(FirstRunTimeoutService, {:check, request}, :infinity)
  end

  defp local_check(request) when is_atom(request), do: :ok
end
