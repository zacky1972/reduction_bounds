defmodule ReductionBounds.ConditionalWaitProofTest do
  use ExUnit.Case, async: true

  import Lynx.Lean

  alias ReductionBounds.ConditionalWait
  alias ReductionBounds.ConditionalWait.{Adapter, Options, Result, Source}
  alias ReductionBounds.{Translation, Verification}

  @moduletag :lean
  @moduletag timeout: 300_000
  @model Path.expand("../../lean/conditional_wait.lean", __DIR__)
  @proof Path.expand("../../lean/conditional_wait_api.lean", __DIR__)
  @adapter_proof Path.expand("../../lean/conditional_wait_adapter.lean", __DIR__)
  @options_proof Path.expand("../../lean/conditional_wait_options.lean", __DIR__)
  @caller_proof Path.expand("../../lean/conditional_wait_caller.lean", __DIR__)
  @runtime_proof Path.expand("../../lean/conditional_wait_otp.lean", __DIR__)
  @public_proof Path.expand("../../lean/conditional_wait_public.lean", __DIR__)
  @premises_proof Path.expand("../../lean/conditional_wait_premises.lean", __DIR__)
  @composition_proof Path.expand("../../lean/conditional_wait_composition.lean", __DIR__)
  @guarantees_proof Path.expand("../../lean/conditional_wait_guarantees.lean", __DIR__)

  test "the compiled wait API kernel preserves the FIFO model and report boundaries" do
    # The runner provides imports before the postlude. Include the same model
    # checked independently by FirstRunTimeoutTest.
    model = Translation.from_file!(@model)
    <<"import Std\n", statements::binary>> = model.source
    model = %{model | source: statements, span: {2, 1}}
    proof = Translation.from_file!(@proof)
    {Result, beam, _file} = :code.get_object_code(Result)

    translation =
      Translation.new(
        postludes: [model, proof],
        termination_suffixes: %{{Result, :queue_waits, 2} => ~LEAN"partial_fixpoint"}
      )
      |> Translation.add(beam)
      |> Translation.translate(Result,
        waits_for: 2,
        finish: 8,
        reject: 6,
        certify: 2,
        fifo_duration: 6,
        requested_bound: 3
      )

    reports = Verification.verify!(translation, cache: false, options: [maxHeartbeats: 800_000])
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, limit: :infinity)
    assert Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))
  end

  test "the compiled public analysis composes decoded resolution, FIFO traces and report coverage" do
    model = Translation.from_file!(@model)
    <<"import Std\n", statements::binary>> = model.source
    model = %{model | source: statements, span: {2, 1}}

    recursive = [
      {Adapter, :unique, 2},
      {Adapter, :cases, 2},
      {Adapter, :member?, 2},
      {Adapter, :maximum_duration, 2},
      {Result, :queue_waits, 2},
      {Options, :collect, 3},
      {Options, :service_option?, 1},
      {Options, :binaries?, 1},
      {Options, :entries?, 2},
      {Options, :predecessors?, 3},
      {Source, :metadata, 2},
      {Source, :normalize, 2},
      {Source, :normalize_list, 2},
      {Source, :normalize_clauses, 1}
    ]

    translation =
      Translation.new(
        postludes: [
          model,
          Translation.from_file!(@proof),
          Translation.from_file!(@adapter_proof),
          Translation.from_file!(@options_proof),
          Translation.from_file!(@caller_proof),
          Translation.from_file!(@runtime_proof),
          Translation.from_file!(@public_proof),
          Translation.from_file!(@premises_proof),
          Translation.from_file!(@composition_proof),
          Translation.from_file!(@guarantees_proof)
        ],
        termination_suffixes: Map.new(recursive, &{&1, ~LEAN"partial_fixpoint"})
      )
      |> Translation.translate(ConditionalWait, analyze_with_evidence: 6)

    reports =
      Verification.verify!(translation,
        cache: false,
        options: [maxHeartbeats: 800_000],
        postlude_imports: ["Lynx.Term.Canonical"]
      )

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, limit: :infinity)
    assert Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))
  end

  test "OTP BEAM filename guards preserve arbitrary binary inputs and error labels" do
    proof = ~LEAN"""
    set_option warningAsError true

    namespace ReductionBounds.ConditionalWait.BeamFilename
    open Lynx (Term)
    open Erlang.beam_lib

    theorem beamFilenameBinary (bytes : ByteArray) :
        «beam_filename/1» (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) =
          .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) := by
      rfl

    theorem binaryErrorLabel (pos contents : Term) (bytes : ByteArray) :
        «filename/1» (.tuple #[.atom "bb", pos, contents,
          .bitstring bytes 0 (Term.Bitstring.valid_aligned _)]) =
          .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) := by
      rfl

    end ReductionBounds.ConditionalWait.BeamFilename
    """

    # The cutoffs are only the unreachable alternatives in these two helpers.
    translation =
      Translation.new(
        postludes: [proof],
        cutoffs: [{:filename, :rootname, 2}, {:erlang, :list_to_atom, 1}]
      )
      |> Translation.translate(:beam_lib, beam_filename: 1, filename: 1)

    reports = Verification.verify!(translation, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, limit: :infinity)
    assert Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))
  end

  test "the compiled normalized call matcher accepts a literal target and rejects unsupported calls" do
    proof = ~LEAN"""
    set_option warningAsError true

    namespace ReductionBounds.ConditionalWait.SourceTriage
    open Lynx (Term)
    open Elixir.ReductionBounds.ConditionalWait.Source

    def var (ordinal : Int) : Term := .tuple #[.atom "var", .integer ordinal]
    def callBody (target : Term) (timeout : Term) : Term :=
      .tuple #[.atom "remote", .atom "Elixir.GenServer", .atom "call",
        .list [target, .tuple #[.atom "tuple", .list [.atom "check", var 0, var 1]], timeout]]

    theorem literalTarget (id : Term) (input : Int) :
        «extract_call/3» (callBody (.atom "Elixir.Service") (.atom "infinity")) id (.integer input) =
        .ok (.tuple #[.atom "ok", .atom "Elixir.Service",
          .tuple #[.atom "check", id, .integer input]]) := by rfl

    theorem dynamicTarget :
        «extract_call/3» (callBody (var 0) (.atom "infinity")) (.atom "target") (.integer 7) =
        .ok (.tuple #[.atom "error", .atom "dynamic_server"]) := by rfl

    theorem unsupportedTimeout :
        «extract_call/3» (callBody (.atom "Elixir.Service") (.integer 100)) (.atom "target")
          (.integer 7) = .ok (.tuple #[.atom "error", .atom "unsupported_call_site"]) := by rfl

    -- This is Lynx's OTP model, independently of the translated source matcher.
    open Lynx.Servers.GenServer (Answer callAnswer)

    theorem otherReferenceIgnored (reply : Term) :
        callAnswer (.reference [2]) [2] (.tuple #[.reference [1], reply]) = none := by rfl

    theorem matchingReferenceAccepted (reply : Term) :
        callAnswer (.reference [2]) [2] (.tuple #[.reference [2], reply]) =
          some (Answer.reply reply) := by rfl

    end ReductionBounds.ConditionalWait.SourceTriage
    """

    {Source, beam, _file} = :code.get_object_code(Source)

    translation =
      Translation.new(postludes: [proof])
      |> Translation.add(beam)
      |> Translation.translate(Source, extract_call: 3, guarded_call: 2)

    reports =
      Verification.verify!(translation,
        cache: false,
        postlude_imports: ["Lynx.Servers.GenServer"]
      )

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, limit: :infinity)
    assert Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))
  end

  test "the compiled decoded caller resolver preserves bindings, clause order and call identity" do
    {Source, beam, _file} = :code.get_object_code(Source)
    proof = Translation.from_file!(@caller_proof)

    suffixes =
      for {function, arity} <- [
            metadata: 2,
            normalize: 2,
            normalize_list: 2,
            normalize_clauses: 1
          ],
          into: %{} do
        {{Source, function, arity}, ~LEAN"partial_fixpoint"}
      end

    translation =
      Translation.new(postludes: [proof], termination_suffixes: suffixes)
      |> Translation.add(beam)
      |> Translation.translate(Source, resolve_decoded_call: 3)

    reports = Verification.verify!(translation, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, limit: :infinity)
    assert Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))
  end
end
