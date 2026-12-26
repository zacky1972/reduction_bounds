defmodule ReductionBounds.ConditionalWait do
  @moduledoc false

  alias ReductionBounds.ConditionalWait.{Adapter, Options, Result, ServiceEvidence, Source}

  @type interval :: ReductionBounds.conditional_wait_interval()
  @type request_id :: ReductionBounds.conditional_wait_request_id()
  @type entry :: %{
          holder: :initialization | :idle | {:request, request_id()},
          queued: [request_id()]
        }
  @type result :: ReductionBounds.conditional_wait_result()

  @spec analyze({module(), atom(), 2}, keyword()) :: {:ok, result()} | {:error, :invalid_options}
  def analyze(site, options) do
    analyze_with_evidence(
      site,
      options,
      &Source.read_modules/1,
      &Source.caller_definitions/2,
      &Source.resolve_reply/2,
      &ServiceEvidence.classify/2
    )
  end

  # The existing proved analyzer constructs a provisional FIFO report. It is
  # never returned publicly without evidence classification and the coverage gate.
  defp analyze_with_evidence(
         site,
         options,
         read_modules,
         caller_definitions,
         resolve_reply,
         classify
       ) do
    with {:ok, report} <-
           analyze_with(site, options, read_modules, caller_definitions, resolve_reply) do
      {:ok, Result.certify(report, classify.(report, options))}
    end
  end

  # Keep the BEAM and service-matcher calls at an explicit boundary for the Lean proof.
  defp analyze_with(
         {module, function, 2} = site,
         options,
         read_modules,
         caller_definitions,
         resolve_reply
       )
       when is_atom(module) and not is_nil(module) and is_atom(function) and not is_nil(function) do
    with {:ok, %{beam_binaries: beams, arguments: arguments} = options} <-
           Options.normalize(options) do
      resolved =
        with {:ok, modules} <- read_modules.(beams),
             {:ok, definitions} <- caller_definitions.(modules, module),
             {:ok, call} <- Source.resolve_decoded_call(definitions, site, arguments) do
          {:ok, modules, call}
        end

      report =
        case resolved do
          {:ok, modules, call} -> analyze_call(modules, call, options, resolve_reply)
          {:error, reason} -> reject(site, {nil, nil, nil}, reason, options)
        end

      {:ok, report}
    end
  end

  defp analyze_with(_site, _options, _read_modules, _caller_definitions, _resolve_reply),
    do: {:error, :invalid_options}

  defp analyze_call(
         modules,
         %{call_site: site, server: server, request: request} = call,
         options,
         resolve_reply
       ) do
    case resolve_reply.(modules, call) do
      :ok -> Adapter.report(call, report_options(options))
      {:error, reason} -> reject(site, {server, request, nil}, reason, options)
    end
  end

  defp reject(site, identity, reason, options),
    do: Adapter.reject(site, identity, reason, report_options(options))

  defp report_options(%{entry_states: entries, interval: interval, timing: timing}),
    do: %{entry_states: entries, interval: interval, timing: timing}
end
