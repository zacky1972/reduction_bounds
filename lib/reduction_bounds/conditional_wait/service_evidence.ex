defmodule ReductionBounds.ConditionalWait.ServiceEvidence do
  @moduledoc false

  alias ReductionBounds.ConditionalWait.Source

  @contract :one_slot_fifo_v1

  @spec digest(binary()) :: String.t()
  def digest(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)

  @spec identifier(map()) :: String.t()
  def identifier(record) do
    record
    |> Map.delete(:evidence_id)
    |> :erlang.term_to_binary([:deterministic])
    |> digest()
  end

  # Records and configuration must come from the independently provisioned
  # verification source, not from public analysis arguments. The identifier
  # checks record integrity; it is not a signature or a proof of provenance.
  # Configuration describes the checked build, not the analysis host.
  @spec lookup([map()], Source.modules(), mfa(), list(), map()) ::
          {:ok, map()} | :not_established
  def lookup(records, modules, site, arguments, configuration) do
    with {:ok, call} <- Source.resolve_call(modules, site, arguments),
         :ok <- Source.resolve_reply(modules, call),
         {:ok, beam} <- Map.fetch(modules, call.server),
         %{} = record <-
           Enum.find(records, &applicable?(&1, call.server, beam, configuration)) do
      {:ok, record}
    else
      _ -> :not_established
    end
  end

  # Only deployment configuration can provision trusted verification records.
  # The normal analysis option can declare a contract, never provision proof.
  @spec classify(map(), keyword()) :: ReductionBounds.conditional_wait_service_correspondence()
  def classify(report, options) do
    trusted = Application.get_env(:reduction_bounds, :conditional_wait_service_evidence)
    classify(report, options, trusted)
  end

  defp classify(%{server: nil}, _options, _trusted),
    do: evidence(:not_established, nil, nil, nil)

  defp classify(%{server: server} = report, options, trusted) do
    # The provisional report was resolved from these same validated binaries.
    # Re-indexing keeps the exact-byte lookup independent of the proof kernel.
    with {:ok, modules} <- Source.read_modules(Keyword.get(options, :beam_binaries, [])),
         {:ok, binary} <- Map.fetch(modules, server) do
      classify_service(report, options, trusted, modules, digest(binary))
    else
      _ -> evidence(:not_established, server, nil, nil)
    end
  end

  defp classify_service(
         %{reply: nil, diagnostics: [reason], server: server},
         _options,
         _trusted,
         _modules,
         sha
       )
       when reason in [:unsupported_fifo_service, :unsupported_reply_path],
       do: evidence(:unsupported, server, sha, nil)

  defp classify_service(%{reply: nil, server: server}, _, _, _, sha),
    do: evidence(:not_established, server, sha, nil)

  defp classify_service(%{call_site: site, server: server}, options, trusted, modules, sha) do
    case trusted_lookup(trusted, modules, site, Keyword.fetch!(options, :arguments)) do
      {:ok, record} ->
        evidence(:checked, server, sha, record.evidence_id)

      :not_established ->
        if options[:service_correspondence] == :assume_one_slot_fifo_v1,
          do: evidence(:assumed, server, sha, nil),
          else: evidence(:not_established, server, sha, nil)
    end
  end

  defp trusted_lookup(
         %{records: records, configuration: configuration},
         modules,
         site,
         arguments
       )
       when is_list(records) and is_map(configuration),
       do: lookup(records, modules, site, arguments, configuration)

  defp trusted_lookup(_, _, _, _), do: :not_established

  defp evidence(status, service, sha, id) do
    %{
      status: status,
      contract: if(status in [:checked, :assumed], do: @contract, else: nil),
      service: service,
      beam_sha256: sha,
      evidence_id: id
    }
  end

  defp applicable?(
         %{
           contract: @contract,
           service: service,
           beam: beam,
           beam_sha256: sha,
           configuration: configuration,
           verification: %{status: :ok, axiom_audit: :ok},
           evidence_id: id
         } = record,
         service,
         beam,
         configuration
       ) do
    sha == digest(beam) and id == identifier(record)
  end

  defp applicable?(_record, _service, _beam, _configuration), do: false
end
