defmodule ReductionBounds.ConditionalWait do
  @moduledoc false

  alias ReductionBounds.ConditionalWait.{Result, Source}

  @type interval :: :queue_entry_to_reply | :call_send_to_reply
  @type request_id :: atom() | integer() | binary()
  @type entry :: %{
          holder: :initialization | :idle | {:request, request_id()},
          queued: [request_id()]
        }
  @type result :: %{
          status: :complete | :incomplete,
          call_site: mfa(),
          server: module() | nil,
          request: {:check, request_id(), integer()} | nil,
          reply: %{kind: :deferred, destination: :original_from} | nil,
          requested_interval: interval(),
          covered_interval: {{:entered, request_id()}, {:reply_received, request_id()}} | nil,
          uncovered_phases: [atom()],
          dependencies: [map()],
          cases: [map()],
          assumptions: map(),
          timing: map(),
          diagnostics: [term()]
        }

  @spec analyze({module(), atom(), 2}, keyword()) :: {:ok, result()} | {:error, :invalid_options}
  def analyze({module, function, 2} = site, options)
      when is_atom(module) and not is_nil(module) and is_atom(function) and not is_nil(function) do
    with {:ok, options} <- normalize_options(options) do
      report =
        with {:ok, modules} <- Source.read_modules(options[:beam_binaries]),
             {:ok, call} <- Source.resolve_call(modules, site, options[:arguments]) do
          analyze_call(modules, call, options)
        else
          {:error, reason} -> reject(site, {nil, nil, nil}, reason, options)
        end

      {:ok, report}
    end
  end

  def analyze(_site, _options), do: {:error, :invalid_options}

  defp normalize_options(options) do
    with true <- unique_keyword?(options),
         {:ok, options} <-
           Keyword.validate(options,
             beam_binaries: [],
             arguments: nil,
             entry_states: [],
             interval: :queue_entry_to_reply,
             timing: []
           ),
         true <- all_in_list?(options[:beam_binaries], &is_binary/1),
         [id, input] <- options[:arguments],
         true <- request_id?(id) and is_integer(input),
         true <- all_in_list?(options[:entry_states], &entry?(&1, id)),
         true <- options[:interval] in [:queue_entry_to_reply, :call_send_to_reply],
         {:ok, timing} <- normalize_timing(options[:timing]) do
      {:ok, Keyword.put(options, :timing, timing)}
    else
      _ -> {:error, :invalid_options}
    end
  end

  defp unique_keyword?(options) do
    Keyword.keyword?(options) and
      length(Keyword.keys(options)) == length(Enum.uniq_by(options, &elem(&1, 0)))
  end

  defp all_in_list?([], _predicate), do: true

  defp all_in_list?([head | tail], predicate),
    do: predicate.(head) and all_in_list?(tail, predicate)

  defp all_in_list?(_value, _predicate), do: false

  defp request_id?(value),
    do: (is_atom(value) and not is_nil(value)) or is_integer(value) or is_binary(value)

  defp entry?(%{holder: :idle, queued: []} = entry, _id), do: map_size(entry) == 2

  defp entry?(%{holder: :initialization, queued: queued} = entry, id),
    do: map_size(entry) == 2 and predecessors?(queued, id)

  defp entry?(%{holder: {:request, active}, queued: queued} = entry, id) when is_list(queued),
    do: map_size(entry) == 2 and predecessors?([active | queued], id)

  defp entry?(_entry, _id), do: false

  defp predecessors?(ids, target) when is_list(ids) do
    all_in_list?(ids, &(request_id?(&1) and &1 !== target)) and
      length(ids) == length(Enum.uniq(ids))
  end

  defp predecessors?(_ids, _target), do: false

  defp assumptions(options) do
    %{
      entry_states: options[:entry_states],
      entry_state_coverage: :caller_assumption,
      runtime: :stable_local_registration_and_fresh_request_ids
    }
  end

  defp analyze_call(modules, call, options) do
    case Source.resolve_reply(modules, call) do
      :ok ->
        analyze_entries(call, options)

      {:error, reason} ->
        reject(call.call_site, {call.server, call.request, nil}, reason, options)
    end
  end

  defp analyze_entries(call, options) do
    case options[:entry_states] do
      [] ->
        identity = {call.server, call.request, %{kind: :deferred, destination: :original_from}}
        reject(call.call_site, identity, :missing_entry_states, options)

      entries ->
        finish_result(call, options, entries)
    end
  end

  defp reject(site, identity, reason, options) do
    Result.reject(
      site,
      identity,
      options[:interval],
      reason,
      assumptions(options),
      timing_result([], options)
    )
  end

  defp finish_result(%{request: {:check, id, _input}} = call, options, entries) do
    cases = entries |> Enum.uniq() |> Enum.map(&Result.waits_for(&1, id))
    dependencies = cases |> Enum.flat_map(& &1.dependencies) |> Enum.uniq()

    Result.finish(
      call.call_site,
      call.server,
      call.request,
      options[:interval],
      cases,
      dependencies,
      assumptions(options),
      timing_result(entries, options)
    )
  end

  defp normalize_timing(timing) do
    with true <- unique_keyword?(timing),
         {:ok, timing} <- Keyword.validate(timing, fifo: nil, pre_queue: nil),
         true <- fifo_contract?(timing[:fifo]),
         true <- pre_queue_contract?(timing[:pre_queue]) do
      {:ok, timing}
    end
  end

  defp fifo_contract?(nil), do: true

  defp fifo_contract?(
         %{
           initialization: init,
           predecessor: predecessor,
           target: target,
           handoff_and_reply: overhead
         } = contract
       )
       when map_size(contract) == 4 do
    Enum.all?([init, predecessor, target, overhead], &nonnegative_integer?/1)
  end

  defp fifo_contract?(_contract), do: false

  defp pre_queue_contract?(nil), do: true

  defp pre_queue_contract?({status, amount}) when status in [:assumed_upper_bound, :empirical],
    do: nonnegative_integer?(amount)

  defp pre_queue_contract?(_contract), do: false

  defp nonnegative_integer?(x), do: is_integer(x) and x >= 0

  defp timing_result(entries, options) do
    fifo = options[:timing][:fifo]
    pre_queue = options[:timing][:pre_queue]
    bound = fifo_bound(entries, fifo)

    %{
      unit: :microsecond,
      fifo_assumptions: fifo,
      pre_queue_allowance: pre_queue,
      fifo_upper_bound: bound,
      requested_upper_bound: Result.requested_bound(options[:interval], bound, pre_queue)
    }
  end

  defp fifo_bound([], _contract), do: nil
  defp fifo_bound(_entries, nil), do: nil

  defp fifo_bound(entries, contract) do
    amount = Enum.max(Enum.map(entries, &fifo_duration(&1, contract)))
    {:assumed_upper_bound, amount}
  end

  defp fifo_duration(%{holder: holder, queued: queued}, contract) do
    Result.fifo_duration(
      holder,
      length(queued),
      contract.initialization,
      contract.predecessor,
      contract.target,
      contract.handoff_and_reply
    )
  end
end
