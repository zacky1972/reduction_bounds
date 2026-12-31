# This checker reads only locally generated ETF records from the fresh
# verification checkout. Do not use it to deserialize untrusted ETF files.
defmodule ReductionBounds.ArtifactAcceptance do
  def run!([directory, revision, lynx_revision, expected]) do
    evidence = Path.join(directory, "service-evidence")
    files = Path.wildcard(Path.join(evidence, "*.etf"))
    references = Enum.reject(files, &String.ends_with?(&1, ".variants.etf"))
    [reference_path] = references
    record = read_term!(reference_path)
    id = record.evidence_id
    check!(Path.basename(reference_path) == id <> ".etf", "reference filename")
    check!(record.contract == :one_slot_fifo_v1, "contract")
    check!(record.service == ReductionBounds.Fixtures.OneSlotFIFO.Service, "service identity")
    check!(record.source.revision == revision and record.source.changes == "", "clean source revision")
    check!(record.beam_sha256 == digest(record.beam), "exact reference BEAM digest")
    check!(id == term_digest(Map.delete(record, :evidence_id)), "record identifier")

    verify_source_inputs!(record)
    verify_proof!(record)
    configuration = actual_configuration!()
    check!(configuration.lynx == lynx_revision, "Lynx pin")
    check!(Regex.match?(~r/version 4\.36\.0([, )]|$)/, configuration.lean), "Lean pin")
    check!(record.configuration == configuration, "reference configuration")

    variant_path = Path.join(evidence, id <> ".variants.etf")
    check!(Enum.sort(files) == Enum.sort([reference_path, variant_path]), "fresh record pair")
    variants = read_term!(variant_path)
    check!(variants.reference_evidence_id == id, "variant evidence linkage")
    check!(variants.configuration == configuration, "variant configuration")
    check!(variants.source == record.source, "variant source linkage")
    verify_variants!(variants.variants)

    reproduction = %{
      configuration: configuration,
      architecture: List.to_string(:erlang.system_info(:system_architecture)),
      compiler_options: record.compiler.options,
      fixture_sha256: record.compiler.source_sha256,
      test_settings: %{seed: 0, max_cases: 16, integration_max_cases: 2},
      runtime_settings:
        Map.new(
          ~w(ERL_FLAGS ERL_AFLAGS ELIXIR_ERL_OPTIONS ELAN_TOOLCHAIN LEAN_SYSROOT LEAN_PATH REDUCTION_BOUNDS_LEAN_JOBS REDUCTION_BOUNDS_PROOF_MODE REDUCTION_BOUNDS_PROOF_CACHE),
          &{&1, System.get_env(&1)}
        )
    }

    # The optional comparison input is a local artifact produced by this
    # same checker. It is not an arbitrary downloaded ETF file.
    if expected != "" do
      check!(read_term!(expected) == reproduction, "previous reproduction configuration")
    end

    File.write!(Path.join(directory, "reference-service.beam"), record.beam)

    File.write!(
      Path.join(directory, "reproduction-configuration.etf"),
      :erlang.term_to_binary(reproduction, [:deterministic])
    )

    File.write!(
      Path.join(directory, "reproduction-configuration.txt"),
      inspect(reproduction, pretty: true, limit: :infinity, printable_limit: :infinity) <> "\n"
    )

    File.write!(
      Path.join(directory, "reference-evidence-summary.txt"),
      inspect(Map.delete(record, :beam), pretty: true, limit: :infinity, printable_limit: :infinity) <>
        "\n"
    )

    File.write!(
      Path.join(directory, "variant-evidence-summary.txt"),
      inspect(variants, pretty: true, limit: :infinity, printable_limit: :infinity) <> "\n"
    )

    IO.puts("Reference evidence ID: #{id}")
    IO.puts("Reference BEAM SHA-256: #{record.beam_sha256}")
    IO.puts("Linked variant observations: #{length(variants.variants)}")
    IO.inspect(reproduction, label: "Checked reproduction configuration", pretty: true)
    IO.puts("Reference and variant evidence integrity: PASS")
  end

  defp read_term!(path), do: path |> File.read!() |> :erlang.binary_to_term()

  defp digest(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)
  defp term_digest(term), do: term |> :erlang.term_to_binary([:deterministic]) |> digest()

  defp check!(true, _label), do: :ok
  defp check!(false, label), do: raise("artifact validation failed: #{label}")

  defp command!(program, args, directory) do
    {output, status} = System.cmd(program, args, cd: directory, stderr_to_stdout: true)
    check!(status == 0, "#{program} #{Enum.join(args, " ")}")
    String.trim(output)
  end

  defp actual_configuration! do
    project = Path.expand("deps/lynx/Lean")
    otp = System.otp_release()
    otp_version = Path.join([List.to_string(:code.root_dir()), "releases", otp, "OTP_VERSION"])

    check!(command!("git", ["status", "--porcelain", "--untracked-files=no"], project) == "", "clean Lynx")

    %{
      elixir: System.version(),
      otp: otp,
      otp_version: otp_version |> File.read!() |> String.trim(),
      erts: List.to_string(:erlang.system_info(:version)),
      lean: command!("lean", ["--version"], project),
      lake: command!("lake", ["--version"], project),
      lynx: command!("git", ["rev-parse", "HEAD"], project)
    }
  end

  defp verify_source_inputs!(record) do
    inputs = record.source.inputs
    check!(map_size(inputs) > 0, "source input fingerprints")

    Enum.each(inputs, fn {path, sha} ->
      check!(Path.type(path) == :relative and ".." not in Path.split(path), "repository-relative input")
      check!(digest(File.read!(path)) == sha, "source fingerprint #{path}")
    end)

    fixture_sha = digest(File.read!("test/fixtures/one_slot_fifo.ex"))
    check!(record.compiler.source_sha256 == fixture_sha, "fixture source")
    check!(Map.has_key?(record.compiler, :options), "compiler options")
    check!(Map.has_key?(record.compiler, :beam_compile_info), "BEAM compile information")

    {:ok, {service, [compile_info: compile_info]}} =
      :beam_lib.chunks(record.beam, [:compile_info])

    check!(service == record.service, "BEAM module")
    check!(compile_info == record.compiler.beam_compile_info, "BEAM compile information agreement")
  end

  defp verify_proof!(record) do
    verification = record.verification
    check!(verification.status == :ok and verification.axiom_audit == :ok, "verification and axiom audit")
    check!(verification.cache == false and verification.cutoffs == [], "uncached uncut reference proof")
    check!(verification.target == {record.service, :handle_call, 3}, "checked callback")
    check!(is_binary(verification.proof_inputs_sha256) and byte_size(verification.proof_inputs_sha256) == 64, "proof input digest")
    check!(Enum.all?(verification.reports, &(&1.status == :ok)), "all reference reports")
    check!(Enum.any?(verification.reports, &(&1.module == "Erlang.postlude")), "reference postlude")
    check!(:observedEntryRefinement in verification.theorems.callbacks, "entry refinement theorem")
    check!(:referenceServiceTrace in verification.theorems.runtime, "reference trace theorem")
    check!(:referenceServiceReturn in verification.theorems.runtime, "reference endpoint theorem")

    rewrite = record.observation_rewrite
    check!(rewrite.function == {:enter, 2}, "observation rewrite function")
    check!(rewrite.original == {Enum, :map, 2} and rewrite.replacement == {:lists, :map, 2}, "observation rewrite")
    check!(rewrite.argument_order == [2, 1], "observation rewrite argument order")
    check!(rewrite.scope == :proper_request_list_and_id_projection, "observation rewrite domain")
    check!(record.premises == :one_slot_fifo_v1, "independent service premises")
    check!(record.reply_encoding == :local_infinite_timeout_original_caller_and_reference, "reply encoding")
  end

  defp verify_variants!(rows) do
    check!(length(rows) == 12, "variant row count")
    check!(length(Enum.uniq_by(rows, & &1.variant)) == 12, "distinct variants")

    combinations =
      for interval <- [:queue_entry_to_reply, :call_send_to_reply], assumed <- [false, true],
        do: {interval, assumed}

    Enum.each(rows, fn row ->
      check!(byte_size(row.beam_sha256) == 64, "variant BEAM digest")
      actual = Enum.map(row.results, &{&1.interval, &1.explicit_assumption})
      check!(Enum.sort(actual) == Enum.sort(combinations), "variant interval/assumption combinations")

      Enum.each(row.results, fn result ->
        case result.evidence do
          :assumed ->
            check!(result.explicit_assumption, "explicit assumption required")

            if result.interval == :queue_entry_to_reply do
              check!(result.coverage == :complete and result.diagnostics == [], "scoped complete result")
            else
              check!(
                result.coverage == :incomplete and
                  result.diagnostics == [:uncovered_pre_queue_interval],
                "whole-call incomplete result"
              )
            end

          :not_established ->
            check!(
              not result.explicit_assumption and result.coverage == :incomplete and
                result.diagnostics == [:service_correspondence_not_established],
              "no applicable evidence"
            )

          :unsupported ->
            check!(
              result.coverage == :incomplete and
                result.diagnostics in [[:unsupported_fifo_service], [:unsupported_reply_path]],
              "unsupported variant"
            )

          _ ->
            raise "variant unexpectedly inherited checked reference evidence"
        end
      end)
    end)
  end
end

ReductionBounds.ArtifactAcceptance.run!(System.argv())
