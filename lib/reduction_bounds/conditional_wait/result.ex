defmodule ReductionBounds.ConditionalWait.Result do
  @moduledoc false

  @pre_queue [:delivery_and_dispatch, :dispatch_to_fifo_entry]

  @spec waits_for(map(), term()) :: map()
  def waits_for(%{holder: holder, queued: queue} = entry, id) do
    {admission, dependencies} = queue_waits(queue, id)
    {admission, dependencies} = holder_waits(holder, admission, dependencies)

    %{
      at_entry: entry,
      admission_waits: admission,
      reply_wait: {:reply_received, id},
      dependencies: dependencies
    }
  end

  defp queue_waits([], id) do
    {[], [%{condition: :always, event: {:reply_received, id}}]}
  end

  defp queue_waits([id | queue], target) do
    {admission, dependencies} = queue_waits(queue, target)
    event = {:completed, id}
    {[event | admission], [%{condition: {:queued, id}, event: event} | dependencies]}
  end

  defp holder_waits(:idle, admission, dependencies), do: {admission, dependencies}

  defp holder_waits(:initialization, admission, dependencies) do
    event = {:released, :initialization}

    {[event | admission], [%{condition: :initialization_holds_slot, event: event} | dependencies]}
  end

  defp holder_waits({:request, id}, admission, dependencies) do
    event = {:completed, id}
    {[event | admission], [%{condition: {:active, id}, event: event} | dependencies]}
  end

  @spec finish(mfa(), module(), tuple(), atom(), list(), list(), map(), map()) :: map()
  def finish(
        site,
        server,
        {:check, id, _input} = request,
        interval,
        cases,
        deps,
        assumptions,
        timing
      ) do
    {status, uncovered, diagnostics} = scope(interval)

    %{
      status: status,
      call_site: site,
      server: server,
      request: request,
      reply: %{kind: :deferred, destination: :original_from},
      requested_interval: interval,
      covered_interval: {{:entered, id}, {:reply_received, id}},
      uncovered_phases: uncovered,
      dependencies: deps,
      cases: cases,
      assumptions: assumptions,
      timing: timing,
      diagnostics: diagnostics
    }
  end

  defp scope(:queue_entry_to_reply), do: {:complete, [], []}

  defp scope(:call_send_to_reply),
    do:
      {:incomplete, [:delivery_and_dispatch, :dispatch_to_fifo_entry],
       [:uncovered_pre_queue_interval]}

  @spec reject(mfa(), tuple(), atom(), term(), map(), map()) :: map()
  def reject(site, {server, request, reply}, interval, reason, assumptions, timing) do
    uncovered =
      case interval do
        :queue_entry_to_reply -> [:fifo_entry_to_matching_reply]
        :call_send_to_reply -> @pre_queue ++ [:fifo_entry_to_matching_reply]
      end

    %{
      status: :incomplete,
      call_site: site,
      server: server,
      request: request,
      reply: reply,
      requested_interval: interval,
      covered_interval: nil,
      uncovered_phases: uncovered,
      dependencies: [],
      cases: [],
      assumptions: assumptions,
      timing: timing,
      diagnostics: [reason]
    }
  end

  # The provisional report comes from the checked aggregation kernel. The
  # evidence gate either keeps its exact FIFO coverage or rejects it, while
  # retaining the applicable evidence even on earlier no-coverage paths.
  @spec certify(map(), ReductionBounds.conditional_wait_service_correspondence()) ::
          ReductionBounds.conditional_wait_result()
  def certify(%{assumptions: assumptions} = report, evidence) do
    certify_report(report, evidence, :maps.put(:service_correspondence, evidence, assumptions))
  end

  defp certify_report(
         %{
           covered_interval: nil,
           call_site: site,
           server: server,
           request: request,
           reply: reply,
           requested_interval: interval,
           diagnostics: [reason],
           timing: timing
         },
         _evidence,
         assumptions
       ),
       do: reject(site, {server, request, reply}, interval, reason, assumptions, timing)

  defp certify_report(
         %{
           call_site: site,
           server: server,
           request: request,
           requested_interval: interval,
           cases: cases,
           dependencies: deps,
           timing: timing
         },
         %{status: status},
         assumptions
       )
       when status in [:checked, :assumed],
       do: finish(site, server, request, interval, cases, deps, assumptions, timing)

  defp certify_report(
         %{
           call_site: site,
           server: server,
           request: request,
           reply: reply,
           requested_interval: interval,
           timing: %{fifo_assumptions: fifo, pre_queue_allowance: pre}
         },
         _evidence,
         assumptions
       ) do
    timing = %{
      unit: :microsecond,
      fifo_assumptions: fifo,
      pre_queue_allowance: pre,
      fifo_upper_bound: nil,
      requested_upper_bound: nil
    }

    reject(
      site,
      {server, request, reply},
      interval,
      :service_correspondence_not_established,
      assumptions,
      timing
    )
  end

  @spec fifo_duration(
          term(),
          non_neg_integer(),
          non_neg_integer(),
          non_neg_integer(),
          non_neg_integer(),
          non_neg_integer()
        ) :: non_neg_integer()
  def fifo_duration(holder, queued, initialization, predecessor, target, overhead) do
    residual =
      case holder do
        :idle -> 0
        :initialization -> initialization
        {:request, _id} -> predecessor
      end

    residual + queued * predecessor + target + overhead
  end

  @spec requested_bound(atom(), term(), term()) :: term()
  def requested_bound(:queue_entry_to_reply, bound, _pre_queue), do: bound

  def requested_bound(
        :call_send_to_reply,
        {:assumed_upper_bound, fifo},
        {:assumed_upper_bound, pre}
      ),
      do: {:assumed_upper_bound, fifo + pre}

  def requested_bound(:call_send_to_reply, _fifo, _pre_queue), do: nil
end
