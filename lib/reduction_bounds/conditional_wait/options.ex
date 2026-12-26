defmodule ReductionBounds.ConditionalWait.Options do
  @moduledoc false

  alias ReductionBounds.ConditionalWait
  alias ReductionBounds.ConditionalWait.Adapter

  @type fifo_contract :: %{
          initialization: non_neg_integer(),
          predecessor: non_neg_integer(),
          target: non_neg_integer(),
          handoff_and_reply: non_neg_integer()
        }
  @type timing :: %{
          fifo: fifo_contract() | nil,
          pre_queue: {:assumed_upper_bound | :empirical, non_neg_integer()} | nil
        }
  @type report_options :: %{
          entry_states: [ConditionalWait.entry()],
          interval: ConditionalWait.interval(),
          timing: timing()
        }
  @type normalized :: %{
          beam_binaries: [binary()],
          arguments: nonempty_list(ConditionalWait.request_id()),
          service_correspondence: :assume_one_slot_fifo_v1 | nil,
          entry_states: [ConditionalWait.entry()],
          interval: ConditionalWait.interval(),
          timing: timing()
        }

  @defaults %{
    beam_binaries: [],
    arguments: nil,
    entry_states: [],
    interval: :queue_entry_to_reply,
    timing: [],
    service_correspondence: nil
  }
  @timing_defaults %{fifo: nil, pre_queue: nil}

  @spec normalize(term()) :: {:ok, normalized()} | {:error, :invalid_options}
  def normalize(options) do
    case collect(options, @defaults, %{}) do
      {:ok, values} -> validate_service(values, options)
      :error -> {:error, :invalid_options}
    end
  end

  defp validate_service(values, options) do
    if service_option?(options), do: validate(values), else: {:error, :invalid_options}
  end

  # collect/3 has already checked the proper keyword list and unique keys.
  # Absence is different from explicitly supplying nil or an evidence label.
  defp service_option?([]), do: true

  defp service_option?([{:service_correspondence, value} | _rest]),
    do: value === :assume_one_slot_fifo_v1

  defp service_option?([_other | rest]), do: service_option?(rest)

  defp validate(
         %{
           beam_binaries: beams,
           arguments: [id, input],
           entry_states: entries,
           interval: interval,
           timing: timing
         } = values
       ) do
    if request_id?(id) and is_integer(input) and binaries?(beams) and entries?(entries, id) and
         interval in [:queue_entry_to_reply, :call_send_to_reply] do
      with_timing(values, normalize_timing(timing))
    else
      {:error, :invalid_options}
    end
  end

  defp validate(_), do: {:error, :invalid_options}

  defp with_timing(values, {:ok, timing}), do: {:ok, %{values | timing: timing}}
  defp with_timing(_values, :error), do: {:error, :invalid_options}

  # Preserve values verbatim. The map of defaults is also the allowlist.
  defp collect([], values, _seen), do: {:ok, values}

  defp collect([{key, value} | rest], values, seen) when is_atom(key) do
    if :maps.is_key(key, values) and not :maps.is_key(key, seen) do
      collect(rest, :maps.put(key, value, values), :maps.put(key, true, seen))
    else
      :error
    end
  end

  defp collect(_, _values, _seen), do: :error

  defp binaries?([]), do: true
  defp binaries?([beam | rest]) when is_binary(beam), do: binaries?(rest)
  defp binaries?(_), do: false

  defp entries?([], _id), do: true
  defp entries?([entry | rest], id), do: entry?(entry, id) and entries?(rest, id)
  defp entries?(_, _id), do: false

  defp request_id?(value),
    do: (is_atom(value) and not is_nil(value)) or is_integer(value) or is_binary(value)

  defp entry?(%{holder: :idle, queued: []} = entry, _id), do: map_size(entry) == 2

  defp entry?(%{holder: :initialization, queued: queued} = entry, id),
    do: map_size(entry) == 2 and predecessors?(queued, id, [])

  defp entry?(%{holder: {:request, active}, queued: queued} = entry, id),
    do: map_size(entry) == 2 and predecessors?([active | queued], id, [])

  defp entry?(_entry, _id), do: false

  defp predecessors?([], _target, _seen), do: true

  defp predecessors?([id | rest], target, seen) do
    request_id?(id) and id !== target and not Adapter.member?(seen, id) and
      predecessors?(rest, target, [id | seen])
  end

  defp predecessors?(_, _target, _seen), do: false

  defp normalize_timing(timing), do: validate_timing(collect(timing, @timing_defaults, %{}))

  defp validate_timing({:ok, %{fifo: fifo, pre_queue: allowance}} = result) do
    if fifo_contract?(fifo) and pre_queue_contract?(allowance), do: result, else: :error
  end

  defp validate_timing(:error), do: :error

  defp fifo_contract?(nil), do: true

  defp fifo_contract?(
         %{
           initialization: init,
           predecessor: predecessor,
           target: target,
           handoff_and_reply: overhead
         } = contract
       ),
       do:
         map_size(contract) == 4 and nonnegative?(init) and nonnegative?(predecessor) and
           nonnegative?(target) and nonnegative?(overhead)

  defp fifo_contract?(_), do: false

  defp pre_queue_contract?(nil), do: true

  defp pre_queue_contract?({status, amount}) when status in [:assumed_upper_bound, :empirical],
    do: nonnegative?(amount)

  defp pre_queue_contract?(_), do: false

  defp nonnegative?(value), do: is_integer(value) and value >= 0
end
