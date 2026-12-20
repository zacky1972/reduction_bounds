defmodule ReductionBounds.ConditionalWait do
  @moduledoc false

  alias ReductionBounds.ConditionalWait.{Adapter, Options, Source}

  @type interval :: ReductionBounds.conditional_wait_interval()
  @type request_id :: ReductionBounds.conditional_wait_request_id()
  @type entry :: %{
          holder: :initialization | :idle | {:request, request_id()},
          queued: [request_id()]
        }
  @type result :: ReductionBounds.conditional_wait_result()

  @spec analyze({module(), atom(), 2}, keyword()) :: {:ok, result()} | {:error, :invalid_options}
  def analyze({module, function, 2} = site, options)
      when is_atom(module) and not is_nil(module) and is_atom(function) and not is_nil(function) do
    with {:ok, options} <- Options.normalize(options) do
      report =
        with {:ok, modules} <- Source.read_modules(options.beam_binaries),
             {:ok, call} <- Source.resolve_call(modules, site, options.arguments) do
          analyze_call(modules, call, options)
        else
          {:error, reason} -> reject(site, {nil, nil, nil}, reason, options)
        end

      {:ok, report}
    end
  end

  def analyze(_site, _options), do: {:error, :invalid_options}

  defp analyze_call(modules, call, options) do
    case Source.resolve_reply(modules, call) do
      :ok ->
        Adapter.report(call, report_options(options))

      {:error, reason} ->
        reject(call.call_site, {call.server, call.request, nil}, reason, options)
    end
  end

  defp reject(site, identity, reason, options),
    do: Adapter.reject(site, identity, reason, report_options(options))

  defp report_options(%{entry_states: entries, interval: interval, timing: timing}),
    do: %{entry_states: entries, interval: interval, timing: timing}
end
