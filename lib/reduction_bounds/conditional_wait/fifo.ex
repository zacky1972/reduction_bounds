defmodule ReductionBounds.ConditionalWait.FIFO do
  @moduledoc false

  alias ReductionBounds.ConditionalWait.FIFO.DefaultCallbacks
  alias ReductionBounds.ConditionalWait.Source

  # This grammar recognizes the deferred one-slot protocol as a whole. In
  # particular, matching just a GenServer.reply/2 occurrence would miss
  # shadowing clauses, a changed queue, or a reply to the control caller.
  @spec check(Source.definitions(), module(), {:check, term(), integer()}) ::
          :ok | {:error, :unsupported_fifo_service | :unsupported_reply_path}
  def check(definitions, server, {:check, _id, input}) do
    with :ok <- check_server(definitions, server),
         true <- check_handlers(Source.clauses(definitions, {:handle_call, 3}, :def)) do
      if input == 0, do: {:error, :unsupported_reply_path}, else: :ok
    else
      false -> {:error, :unsupported_reply_path}
      {:error, _} = error -> error
    end
  end

  defp check_server(definitions, server) do
    expected = [
      {{:start_link, 1}, :def, [start_link(server)]},
      {{:init, 1}, :def, [init()]},
      {{:enter, 2}, :defp, [enter()]},
      {{:grant_next, 1}, :defp, [grant_next(), {[var(0)], [], var(0)}]},
      {{:holder, 1}, :defp, [holder(), {[var(0)], [], var(0)}]}
    ]

    if Enum.all?(expected, fn {key, kind, clauses} ->
         Source.clauses(definitions, key, kind) == clauses
       end) and observer?(definitions) and default_callbacks?(definitions, server) do
      :ok
    else
      {:error, :unsupported_fifo_service}
    end
  end

  defp observer?(definitions) do
    case Source.clauses(definitions, {:observe, 2}, :defp) do
      [
        {[{:var, 0}, {:var, 1}], [],
         {:remote, :erlang, :send,
          [{:remote, {:var, 0}, :observer, []}, {:tuple, [tag, {:var, 1}]}]}}
      ]
      when is_atom(tag) ->
        true

      _ ->
        false
    end
  end

  defp default_callbacks?(definitions, server) do
    not Map.has_key?(definitions, {:handle_continue, 2}) and
      Enum.all?(DefaultCallbacks.definitions(), fn {key, default} ->
        not Map.has_key?(definitions, key) or
          Source.clauses(definitions, key, :def) == instantiate_default(default, server)
      end)
  end

  defp instantiate_default(DefaultCallbacks, server), do: server

  defp instantiate_default(tuple, server) when is_tuple(tuple) do
    tuple |> Tuple.to_list() |> instantiate_default(server) |> List.to_tuple()
  end

  defp instantiate_default(list, server) when is_list(list),
    do: Enum.map(list, &instantiate_default(&1, server))

  defp instantiate_default(value, _server), do: value

  defp check_handlers([reject, enqueue, open, release, complete | fallbacks]) do
    reject == reject_zero() and enqueue == enqueue() and open == open_gate() and
      release == release_initialization() and completion?(complete) and
      fallbacks == failed_controls()
  end

  defp check_handlers(_clauses), do: false

  defp completion?({_args, _, {:form, :__block__, [{:form, :=, [_, calculation]} | _]}} = clause) do
    case calculation do
      {:remote, :erlang, :*, [{:var, 2}, multiplier]} when is_integer(multiplier) ->
        clause == complete(multiplier)

      _ ->
        false
    end
  end

  defp completion?(_clause), do: false

  defp start_link(server) do
    opts = var(0)
    {[opts], [], remote(GenServer, :start_link, [server, opts, [tuple([:name, server])]])}
  end

  defp init() do
    opts = var(0)

    state =
      fields(
        observer: remote(Keyword, :fetch!, [opts, :observer]),
        active: :initialization,
        queue: remote(:queue, :new, []),
        admission: remote(Keyword, :get, [opts, :admission, :open])
      )

    {[opts], [], tuple([:ok, state])}
  end

  defp reject_zero() do
    [id, from, state] = vars(3)

    {[tuple([:check, id, 0]), from, state], [],
     block([observe(state, tuple([:rejected, id])), reply(tuple([:error, :zero_input]), state)])}
  end

  defp enqueue() do
    [id, input, from, state, request, ignored] = vars(6)

    hold =
      branch(
        tuple([:hold, form(:^, [id])]),
        noreply(update(state, admission: tuple([:held, request])))
      )

    enter = branch(ignored, noreply(form(:enter, [state, request])))

    {[tuple([:check, id, input]), from, state], [],
     block([
       observe(state, tuple([:dispatched, id])),
       bind(request, tuple([id, input, from])),
       case_of(field(state, :admission), [hold, enter])
     ])}
  end

  defp open_gate() do
    [from, request, state] = vars(3)
    pattern = bind(fields(admission: tuple([:held, request])), state)

    {[:open_admission, from, pattern], [],
     reply(:ok, form(:enter, [update(state, admission: :open), request]))}
  end

  defp release_initialization() do
    [from, state] = vars(2)
    pattern = bind(fields(active: :initialization), state)

    {[:release_initialization, from, pattern], [],
     block([observe(state, tuple([:released, :initialization])), reply(:ok, free_slot(state))])}
  end

  defp complete(multiplier) do
    [id, control_from, input, original_from, state, result] = vars(6)
    pattern = bind(fields(active: tuple([id, input, original_from])), state)

    {[tuple([:complete, id]), control_from, pattern], [],
     block([
       bind(result, remote(:erlang, :*, [input, multiplier])),
       observe(state, tuple([:completed, id])),
       remote(GenServer, :reply, [original_from, tuple([:ok, result])]),
       reply(:ok, free_slot(state))
     ])}
  end

  defp failed_controls() do
    [first, second, state] = vars(3)

    [
      {[tuple([:complete, first]), second, state], [],
       reply(tuple([:error, :not_active]), state)},
      {[:open_admission, first, second], [], reply(tuple([:error, :no_held_call]), second)},
      {[:release_initialization, first, second], [],
       reply(tuple([:error, :initialization_released]), second)}
    ]
  end

  defp enter() do
    [state, id, input, from, request, predecessor_ids, queued] = vars(7)
    queue = field(state, :queue)

    ids =
      remote(Enum, :map, [
        remote(:queue, :to_list, [queue]),
        form(:fn, [branch(queued, remote(Kernel, :elem, [queued, 0]))])
      ])

    snapshot = fields(holder: form(:holder, [field(state, :active)]), queued: predecessor_ids)

    {[state, bind(tuple([id, input, from]), request)], [],
     block([
       bind(predecessor_ids, ids),
       observe(state, tuple([:entered, id, snapshot])),
       form(:grant_next, [update(state, queue: remote(:queue, :in, [request, queue]))])
     ])}
  end

  defp grant_next() do
    [state, id, input, from, request, rest, empty] = vars(7)
    head = tuple([tuple([:value, bind(tuple([id, input, from]), request)]), rest])

    grant =
      block([observe(state, tuple([:granted, id])), update(state, active: request, queue: rest)])

    {[bind(fields(active: :idle), state)], [],
     case_of(
       remote(:queue, :out, [field(state, :queue)]),
       [branch(head, grant), branch(tuple([:empty, empty]), state)]
     )}
  end

  defp holder() do
    [id, input, from] = vars(3)
    {[tuple([id, input, from])], [], tuple([:request, id])}
  end

  defp var(index), do: {:var, index}
  defp vars(count), do: Enum.map(0..(count - 1), &var/1)
  defp tuple(values), do: {:tuple, values}
  defp form(name, args), do: {:form, name, args}
  defp remote(module, name, args), do: {:remote, module, name, args}
  defp field(state, name), do: remote(state, name, [])
  defp pairs(entries), do: Enum.map(entries, fn {key, value} -> tuple([key, value]) end)
  defp fields(entries), do: form(:%{}, pairs(entries))
  defp update(state, entries), do: form(:%{}, [form(:|, [state, pairs(entries)])])
  defp bind(left, right), do: form(:=, [left, right])
  defp block(expressions), do: form(:__block__, expressions)
  defp branch(pattern, body), do: form(:->, [[pattern], body])
  defp case_of(expression, branches), do: form(:case, [expression, [tuple([:do, branches])]])
  defp observe(state, event), do: form(:observe, [state, event])
  defp free_slot(state), do: form(:grant_next, [update(state, active: :idle)])
  defp reply(result, state), do: tuple([:reply, result, state])
  defp noreply(state), do: tuple([:noreply, state])
end

defmodule ReductionBounds.ConditionalWait.FIFO.DefaultCallbacks do
  @moduledoc false

  # Capture the defaults at build time using the same AST representation as
  # an analyzed service. This also rejects custom state-changing callbacks.
  use GenServer
  @before_compile ReductionBounds.ConditionalWait.Source

  @impl GenServer
  def init(state), do: {:ok, state}
end
