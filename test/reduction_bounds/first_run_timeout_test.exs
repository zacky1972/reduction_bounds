defmodule ReductionBounds.FirstRunTimeoutTest do
  use ExUnit.Case, async: true

  @moduletag :lean
  @project_root Path.expand("../..", __DIR__)

  test "Lean verifies the one-slot first-run timeout model" do
    check_model("lean/first_run_timeout.lean")
  end

  test "Lean verifies conditional FIFO wait coverage and the pre-queue boundary" do
    check_model("lean/conditional_wait.lean")
  end

  defp check_model(path) do
    {output, status} =
      System.cmd("lean", [path],
        cd: @project_root,
        stderr_to_stdout: true
      )

    assert status == 0, output
  end
end
