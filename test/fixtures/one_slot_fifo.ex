defmodule ReductionBounds.Fixtures.OneSlotFIFO do
  @moduledoc false

  alias __MODULE__.Caller
  alias __MODULE__.Service

  # Concrete expectations shared by the fixture tests and future analyzer tests.
  @spec expectation(:initializing | :idle | :queued) :: map()
  def expectation(:initializing) do
    expected(:initialization, [], [{:released, :initialization}])
  end

  def expectation(:idle) do
    expected(:idle, [], [])
  end

  def expectation(:queued) do
    expected({:request, :active}, [:first, :second], [
      {:completed, :active},
      {:completed, :first},
      {:completed, :second}
    ])
  end

  defp expected(holder, queued, admission_waits) do
    %{
      call_site: {Caller, :check, 2},
      server: Service,
      arguments: [:target, 7],
      interval: {{:entered, :target}, {:reply_received, :target}},
      at_entry: %{holder: holder, queued: queued},
      admission_waits: admission_waits,
      reply_wait: {:reply_received, :target}
    }
  end
end

defmodule ReductionBounds.Fixtures.OneSlotFIFO.Caller do
  @moduledoc false
  @compile :debug_info

  alias ReductionBounds.Fixtures.OneSlotFIFO.Service

  @spec check(term(), term()) :: {:ok, non_neg_integer()} | {:error, atom()}
  def check(id, input) when is_integer(input) and input >= 0 do
    GenServer.call(Service, {:check, id, input}, :infinity)
  end

  def check(_id, _input), do: {:error, :invalid_input}
end

defmodule ReductionBounds.Fixtures.OneSlotFIFO.Service do
  @moduledoc false
  @compile :debug_info

  use GenServer

  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts), do: GenServer.start_link(__MODULE__, opts, name: __MODULE__)

  @spec release_initialization(GenServer.server()) :: :ok | {:error, :initialization_released}
  def release_initialization(server), do: GenServer.call(server, :release_initialization)

  @spec open_admission(GenServer.server()) :: :ok | {:error, :no_held_call}
  def open_admission(server), do: GenServer.call(server, :open_admission)

  @spec complete(GenServer.server(), term()) :: :ok | {:error, :not_active}
  def complete(server, id), do: GenServer.call(server, {:complete, id})

  @impl GenServer
  def init(opts) do
    {:ok,
     %{
       observer: Keyword.fetch!(opts, :observer),
       active: :initialization,
       queue: :queue.new(),
       admission: Keyword.get(opts, :admission, :open)
     }}
  end

  @impl GenServer
  def handle_call({:check, id, 0}, _from, state) do
    observe(state, {:rejected, id})
    {:reply, {:error, :zero_input}, state}
  end

  def handle_call({:check, id, input}, from, state) do
    observe(state, {:dispatched, id})
    request = {id, input, from}

    case state.admission do
      {:hold, ^id} ->
        {:noreply, %{state | admission: {:held, request}}}

      _ ->
        {:noreply, enter(state, request)}
    end
  end

  def handle_call(:open_admission, _from, %{admission: {:held, request}} = state) do
    {:reply, :ok, enter(%{state | admission: :open}, request)}
  end

  def handle_call(:release_initialization, _from, %{active: :initialization} = state) do
    observe(state, {:released, :initialization})
    {:reply, :ok, grant_next(%{state | active: :idle})}
  end

  def handle_call({:complete, id}, _from, %{active: {id, input, caller}} = state) do
    result = input * 2
    observe(state, {:completed, id})
    GenServer.reply(caller, {:ok, result})
    {:reply, :ok, grant_next(%{state | active: :idle})}
  end

  def handle_call({:complete, _id}, _from, state), do: {:reply, {:error, :not_active}, state}
  def handle_call(:open_admission, _from, state), do: {:reply, {:error, :no_held_call}, state}

  def handle_call(:release_initialization, _from, state),
    do: {:reply, {:error, :initialization_released}, state}

  defp enter(state, {id, _input, _from} = request) do
    queued = Enum.map(:queue.to_list(state.queue), &elem(&1, 0))
    observe(state, {:entered, id, %{holder: holder(state.active), queued: queued}})
    grant_next(%{state | queue: :queue.in(request, state.queue)})
  end

  defp holder({id, _input, _from}), do: {:request, id}
  defp holder(slot), do: slot

  defp grant_next(%{active: :idle} = state) do
    case :queue.out(state.queue) do
      {{:value, {id, _input, _from} = request}, queue} ->
        observe(state, {:granted, id})
        %{state | active: request, queue: queue}

      {:empty, _queue} ->
        state
    end
  end

  defp grant_next(state), do: state

  defp observe(state, event), do: send(state.observer, {:one_slot_fifo, event})
end
