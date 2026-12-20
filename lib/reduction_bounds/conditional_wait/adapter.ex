defmodule ReductionBounds.ConditionalWait.Adapter do
  @moduledoc false

  alias ReductionBounds.ConditionalWait.{Options, Result, Source}

  @typep identity :: {module() | nil, tuple() | nil, map() | nil}

  @spec report(Source.call(), Options.report_options()) ::
          ReductionBounds.conditional_wait_result()
  def report(%{call_site: site, server: server, request: request}, %{entry_states: []} = options) do
    identity = {server, request, %{kind: :deferred, destination: :original_from}}
    reject(site, identity, :missing_entry_states, options)
  end

  def report(
        %{call_site: site, server: server, request: {:check, id, _} = request},
        %{entry_states: entries, interval: interval} = options
      ) do
    {cases, dependencies} = aggregate(entries, id)

    Result.finish(
      site,
      server,
      request,
      interval,
      cases,
      dependencies,
      assumptions(options),
      timing(entries, options)
    )
  end

  @spec reject(mfa(), identity(), Source.reason(), Options.report_options()) ::
          ReductionBounds.conditional_wait_result()
  def reject(site, identity, reason, %{interval: interval} = options) do
    Result.reject(site, identity, interval, reason, assumptions(options), timing([], options))
  end

  defp assumptions(%{entry_states: entries}) do
    %{
      entry_states: entries,
      entry_state_coverage: :caller_assumption,
      runtime: :stable_local_registration_and_fresh_request_ids
    }
  end

  defp aggregate(entries, id) do
    {rows, dependencies} = cases(unique(entries, []), id)
    {rows, unique(dependencies, [])}
  end

  defp cases([], _id), do: {[], []}

  defp cases([entry | rest], id) do
    %{dependencies: dependencies} = row = Result.waits_for(entry, id)
    {rows, remaining} = cases(rest, id)
    {[row | rows], dependencies ++ remaining}
  end

  defp unique([], _seen), do: []

  defp unique([value | rest], seen) do
    if member?(seen, value),
      do: unique(rest, seen),
      else: [value | unique(rest, [value | seen])]
  end

  @spec member?([term()], term()) :: boolean()
  def member?([], _value), do: false
  def member?([value | _rest], value), do: true
  def member?([_other | rest], value), do: member?(rest, value)

  defp timing(entries, %{interval: interval, timing: %{fifo: fifo, pre_queue: allowance}}) do
    bound = fifo_bound(entries, fifo)

    %{
      unit: :microsecond,
      fifo_assumptions: fifo,
      pre_queue_allowance: allowance,
      fifo_upper_bound: bound,
      requested_upper_bound: Result.requested_bound(interval, bound, allowance)
    }
  end

  defp fifo_bound([], _contract), do: nil
  defp fifo_bound(_entries, nil), do: nil

  defp fifo_bound(entries, contract),
    do: {:assumed_upper_bound, maximum_duration(entries, contract)}

  defp maximum_duration([], _contract), do: 0

  defp maximum_duration(
         [%{holder: holder, queued: queued} | rest],
         %{
           initialization: init,
           predecessor: predecessor,
           target: target,
           handoff_and_reply: overhead
         } = contract
       ) do
    duration = Result.fifo_duration(holder, length(queued), init, predecessor, target, overhead)
    max(duration, maximum_duration(rest, contract))
  end
end
