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
