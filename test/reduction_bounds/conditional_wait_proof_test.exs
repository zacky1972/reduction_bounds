defmodule ReductionBounds.ConditionalWaitProofTest do
  use ExUnit.Case, async: true

  import Lynx.Lean

  alias ReductionBounds.ConditionalWait.Result
  alias ReductionBounds.{Translation, Verification}

  @moduletag :lean
  @moduletag timeout: 300_000
  @model Path.expand("../../lean/conditional_wait.lean", __DIR__)
  @proof Path.expand("../../lean/conditional_wait_api.lean", __DIR__)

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
        fifo_duration: 6,
        requested_bound: 3
      )

    reports = Verification.verify!(translation, cache: false, options: [maxHeartbeats: 800_000])
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, limit: :infinity)
    assert Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))
  end
end
