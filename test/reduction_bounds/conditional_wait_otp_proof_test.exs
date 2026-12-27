defmodule ReductionBounds.ConditionalWaitOTPProofTest do
  use ExUnit.Case, async: false

  alias ReductionBounds.ConditionalWait.{ServiceEvidence, Source}
  alias ReductionBounds.Fixtures.OneSlotFIFO.{Caller, Service}
  alias ReductionBounds.{ConditionalWaitVariants, TestFixtures, Translation, Verification}

  @root Path.expand("../..", __DIR__)
  @site {Caller, :check, 2}
  @arguments [:target, 7]
  @moduletag :lean
  @moduletag timeout: 300_000
  @fixture Path.expand("../fixtures/one_slot_fifo.ex", __DIR__)
  @model Path.expand("../../lean/conditional_wait.lean", __DIR__)
  @runtime Path.expand("../../lean/conditional_wait_otp.lean", __DIR__)
  @callbacks Path.expand("../../lean/conditional_wait_otp_callbacks.lean", __DIR__)

  test "the accepted fixture callbacks refine the FIFO session and preserve the original reply" do
    beams = TestFixtures.one_slot_fifo_beams()

    assert {:ok, modules} = Source.read_modules(beams)

    assert {:ok, call} = Source.resolve_call(modules, @site, @arguments)
    assert call == %{call_site: @site, server: Service, request: {:check, :target, 7}}
    assert :ok = Source.resolve_reply(modules, call)

    binary = Map.fetch!(modules, Service)

    assert {:ok, {Service, [debug_info: {:debug_info_v1, backend, data}]}} =
             :beam_lib.chunks(binary, [:debug_info])

    assert {:ok, core} = backend.debug_info(:core_v1, Service, data, [])

    model = Translation.from_file!(@model)
    <<"import Std\n", statements::binary>> = model.source
    model = %{model | source: statements, span: {2, 1}}

    rewritten_core = specialize_observation_map(core)
    configuration = configuration()

    files =
      Translation.new(
        postludes: [
          model,
          Translation.from_file!(@runtime),
          Translation.from_file!(@callbacks)
        ]
      )
      |> Translation.add({@fixture, rewritten_core})
      |> Translation.translate(Service, handle_call: 3)
      |> Verification.assemble(cache: false)

    assert Enum.any?(files, &(&1["module"] == "Erlang.postlude"))
    reports = Verification.verify!(files, cache: false)

    assert Enum.all?(reports, &(&1.status == :ok and &1.cached == false)),
           inspect(reports, limit: :infinity)

    assert Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))

    record = evidence_record(binary, core, rewritten_core, files, reports, configuration)
    assert_applicability(record, modules)
    assert_public_evidence(record, beams)
    rows = assert_variant_evidence(record, beams)
    persist_evidence(record)
    persist_variant_results(record, rows)
  end

  defp evidence_record(binary, core, rewritten_core, files, reports, configuration) do
    assert {:ok, {Service, [compile_info: compile_info]}} =
             :beam_lib.chunks(binary, [:compile_info])

    compiler_inputs = TestFixtures.one_slot_fifo_compiler_inputs()
    assert compiler_inputs.source_sha256 == ServiceEvidence.digest(File.read!(@fixture))

    record = %{
      contract: :one_slot_fifo_v1,
      service: Service,
      beam: binary,
      beam_sha256: ServiceEvidence.digest(binary),
      configuration: configuration,
      compiler: Map.put(compiler_inputs, :beam_compile_info, compile_info),
      source: %{
        revision: command!("git", ["rev-parse", "HEAD"], @root),
        changes: command!("git", ["status", "--porcelain"], @root),
        inputs: source_inputs()
      },
      verification: %{
        status: :ok,
        axiom_audit: :ok,
        cache: false,
        cutoffs: [],
        target: {Service, :handle_call, 3},
        helpers: [enter: 2, grant_next: 1, holder: 1, observe: 2],
        proof_inputs_sha256: term_digest(files),
        theorems: %{
          callbacks: [
            :admission,
            :openAdmission,
            :observedEntryRefinement,
            :grantRefinement,
            :emptyGrant,
            :busyGrant,
            :runningGrant,
            :releaseRefinement,
            :completionRefinement,
            :sendsOriginalTag,
            :receivesMatchingReply,
            :acceptedMessageRefines,
            :singletonObservation
          ],
          runtime: [:referenceServiceTrace, :referenceServiceReturn]
        },
        reports: Enum.map(reports, &Map.take(&1, [:module, :status, :theorems]))
      },
      observation_rewrite: %{
        function: {:enter, 2},
        original: {Enum, :map, 2},
        replacement: {:lists, :map, 2},
        argument_order: [2, 1],
        original_core_sha256: term_digest(core),
        rewritten_core_sha256: term_digest(rewritten_core),
        scope: :proper_request_list_and_id_projection,
        premise: "ReductionBounds.ConditionalWait.OTP.Callbacks.ObservationContract"
      },
      premises: :one_slot_fifo_v1,
      reply_encoding: :local_infinite_timeout_original_caller_and_reference
    }

    Map.put(record, :evidence_id, ServiceEvidence.identifier(record))
  end

  defp source_inputs do
    paths = [
      @fixture,
      @model,
      @runtime,
      @callbacks,
      __ENV__.file,
      Path.join(@root, "test/test_helper.exs"),
      Path.join(@root, "test/support/conditional_wait_variants.ex"),
      Path.join(@root, "test/reduction_bounds/conditional_wait_test.exs"),
      Path.join(@root, "lib/reduction_bounds/conditional_wait/source.ex"),
      Path.join(@root, "lib/reduction_bounds/conditional_wait/fifo.ex"),
      Path.join(@root, "lib/reduction_bounds/conditional_wait/beam_decoder.ex"),
      Path.join(@root, "lib/reduction_bounds/conditional_wait/service_evidence.ex"),
      Path.join(@root, "lib/reduction_bounds/proof_modules.ex"),
      Path.join(@root, "lib/reduction_bounds/runner.ex"),
      Path.join(@root, "lib/reduction_bounds/translation.ex"),
      Path.join(@root, "lib/reduction_bounds/verification.ex"),
      Path.join(@root, "mix.lock"),
      Path.join(@root, "lean-toolchain")
    ]

    Map.new(paths, fn path ->
      {Path.relative_to(path, @root), ServiceEvidence.digest(File.read!(path))}
    end)
  end

  defp configuration do
    project = Verification.project_dir()
    otp = System.otp_release()
    otp_version = Path.join([List.to_string(:code.root_dir()), "releases", otp, "OTP_VERSION"])

    # A revision only identifies Lynx's tracked implementation when it is clean.
    assert "" == command!("git", ["status", "--porcelain", "--untracked-files=no"], project)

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

  defp command!(program, arguments, directory) do
    assert {output, 0} = System.cmd(program, arguments, cd: directory, stderr_to_stdout: true)
    String.trim(output)
  end

  defp term_digest(term),
    do: term |> :erlang.term_to_binary([:deterministic]) |> ServiceEvidence.digest()

  defp assert_applicability(record, modules) do
    config = record.configuration

    lookup = fn records, supplied, site, args, scope ->
      ServiceEvidence.lookup(records, supplied, site, args, scope)
    end

    assert {:ok, ^record} = lookup.([record], modules, @site, @arguments, config)
    assert :not_established = lookup.([], modules, @site, @arguments, config)
    assert :not_established = lookup.([record], modules, @site, [:target, 0], config)

    assert :not_established =
             lookup.([record], modules, {Caller, :missing, 2}, @arguments, config)

    assert :not_established =
             lookup.([record], modules, @site, @arguments, %{config | otp: "different"})

    assert :not_established =
             lookup.([%{record | evidence_id: "invalid"}], modules, @site, @arguments, config)

    assert :not_established =
             lookup.([record], Map.delete(modules, Service), @site, @arguments, config)

    other_contract = %{record | contract: :other_contract}
    other_contract = %{other_contract | evidence_id: ServiceEvidence.identifier(other_contract)}

    assert :not_established =
             lookup.([other_contract], modules, @site, @arguments, config)

    # A valid different BEAM with the same module and matching definitions
    # must not inherit the checked record.
    assert {:ok, Service, chunks} = :beam_lib.all_chunks(record.beam)
    assert {:ok, changed} = :beam_lib.build_module(chunks ++ [{~c"Xtra", "different"}])
    assert changed != record.beam

    assert {:ok, changed_modules} = Source.read_modules([Map.fetch!(modules, Caller), changed])

    assert {:ok, call} = Source.resolve_call(changed_modules, @site, @arguments)
    assert :ok = Source.resolve_reply(changed_modules, call)
    assert :not_established = lookup.([record], changed_modules, @site, @arguments, config)

    assert {:ok, compressed_modules} =
             Source.read_modules([Map.fetch!(modules, Caller), :zlib.gzip(record.beam)])

    assert :ok = Source.resolve_reply(compressed_modules, call)
    assert :not_established = lookup.([record], compressed_modules, @site, @arguments, config)
  end

  defp assert_public_evidence(record, beams) do
    key = :conditional_wait_service_evidence
    previous = Application.fetch_env(:reduction_bounds, key)

    try do
      Application.put_env(:reduction_bounds, key, %{
        records: [record],
        configuration: record.configuration
      })

      options = [
        arguments: @arguments,
        beam_binaries: beams,
        entry_states: [%{holder: :idle, queued: []}]
      ]

      assert {:ok, fifo} = ReductionBounds.analyze_conditional_wait(@site, options)
      assert fifo.status == :complete

      assert fifo.assumptions.service_correspondence == %{
               status: :checked,
               contract: :one_slot_fifo_v1,
               service: Service,
               beam_sha256: record.beam_sha256,
               evidence_id: record.evidence_id
             }

      assumed = Keyword.put(options, :service_correspondence, :assume_one_slot_fifo_v1)
      assert {:ok, ^fifo} = ReductionBounds.analyze_conditional_wait(@site, assumed)

      whole_options = Keyword.put(options, :interval, :call_send_to_reply)
      assert {:ok, whole} = ReductionBounds.analyze_conditional_wait(@site, whole_options)
      assert whole.status == :incomplete
      assert whole.covered_interval == fifo.covered_interval
      assert whole.dependencies == fifo.dependencies
      assert whole.assumptions.service_correspondence == fifo.assumptions.service_correspondence

      empty = Keyword.put(options, :entry_states, [])
      assert {:ok, missing} = ReductionBounds.analyze_conditional_wait(@site, empty)
      assert missing.diagnostics == [:missing_entry_states]
      assert missing.assumptions.service_correspondence == fifo.assumptions.service_correspondence

      changed =
        Enum.map(beams, fn
          beam when beam == record.beam -> :zlib.gzip(beam)
          beam -> beam
        end)

      assert {:ok, mismatch} =
               ReductionBounds.analyze_conditional_wait(
                 @site,
                 Keyword.put(options, :beam_binaries, changed)
               )

      assert mismatch.diagnostics == [:service_correspondence_not_established]
      assert mismatch.covered_interval == nil
      assert mismatch.assumptions.service_correspondence.status == :not_established

      for invalid_trusted <- [
            %{records: [], configuration: record.configuration},
            %{records: [record], configuration: %{record.configuration | otp: "different"}},
            %{records: [%{record | evidence_id: "invalid"}], configuration: record.configuration}
          ] do
        Application.put_env(:reduction_bounds, key, invalid_trusted)

        for interval <- [:queue_entry_to_reply, :call_send_to_reply] do
          opts = ConditionalWaitVariants.options(beams, interval)
          assert {:ok, rejected} = ReductionBounds.analyze_conditional_wait(@site, opts)

          ConditionalWaitVariants.assert_no_coverage(
            rejected,
            interval,
            :service_correspondence_not_established
          )

          assert rejected.assumptions.service_correspondence.status == :not_established

          opts = Keyword.put(opts, :service_correspondence, :assume_one_slot_fifo_v1)
          assert {:ok, conditional} = ReductionBounds.analyze_conditional_wait(@site, opts)
          ConditionalWaitVariants.assert_coverage(conditional, interval)
          assert conditional.assumptions.service_correspondence.status == :assumed
          assert conditional.assumptions.service_correspondence.evidence_id == nil
        end
      end
    after
      case previous do
        {:ok, value} -> Application.put_env(:reduction_bounds, key, value)
        :error -> Application.delete_env(:reduction_bounds, key)
      end
    end
  end

  defp assert_variant_evidence(record, beams) do
    trusted = %{records: [record], configuration: record.configuration}

    ConditionalWaitVariants.with_trusted(trusted, fn ->
      rows =
        ConditionalWaitVariants.assert_variants(beams, __MODULE__.IndependentRename, :checked)

      assert length(rows) == 12
      rows
    end)
  end

  defp persist_variant_results(record, rows) do
    directory = Path.join(Mix.Project.build_path(), "service_evidence")
    path = Path.join(directory, record.evidence_id <> ".variants.etf")

    results = %{
      reference_evidence_id: record.evidence_id,
      configuration: record.configuration,
      source: record.source,
      variants: rows
    }

    File.write!(path, :erlang.term_to_binary(results, [:deterministic]))
  end

  defp persist_evidence(record) do
    directory = Path.join(Mix.Project.build_path(), "service_evidence")
    File.mkdir_p!(directory)
    path = Path.join(directory, record.evidence_id <> ".etf")
    temporary = path <> "." <> Integer.to_string(System.unique_integer([:positive]))
    File.write!(temporary, :erlang.term_to_binary(record, [:deterministic]))
    File.rename!(temporary, path)
  end

  # Only the observation of queued IDs uses Enum. Its input is the proper list
  # returned by :queue.to_list/1, so the single map call can use :lists.map/2
  # with the same function and elements. Erlang takes the function first.
  # The tested BEAM is untouched.
  defp specialize_observation_map(core) do
    definitions = :cerl.module_defs(core)

    rewritten =
      Enum.map(definitions, fn {name, body} = definition ->
        if :cerl.var_name(name) == {:enter, 2} do
          assert 1 == :cerl_trees.fold(&count_observation_maps/2, 0, body)

          {name,
           :cerl_trees.map(
             fn node ->
               if observation_map?(node) do
                 [items, function] = :cerl.call_args(node)

                 :cerl.update_c_call(
                   node,
                   :cerl.c_atom(:lists),
                   :cerl.call_name(node),
                   [function, items]
                 )
               else
                 node
               end
             end,
             body
           )}
        else
          definition
        end
      end)

    :cerl.update_c_module(
      core,
      :cerl.module_name(core),
      :cerl.module_exports(core),
      :cerl.module_attrs(core),
      rewritten
    )
  end

  defp count_observation_maps(node, count) do
    if observation_map?(node), do: count + 1, else: count
  end

  defp observation_map?(node) do
    :cerl.type(node) == :call and
      :cerl.is_c_atom(:cerl.call_module(node)) and :cerl.atom_val(:cerl.call_module(node)) == Enum and
      :cerl.is_c_atom(:cerl.call_name(node)) and :cerl.atom_val(:cerl.call_name(node)) == :map and
      :cerl.call_arity(node) == 2
  end
end
