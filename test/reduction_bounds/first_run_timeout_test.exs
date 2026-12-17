defmodule ReductionBounds.FirstRunTimeoutTest do
  use ExUnit.Case, async: true

  @moduletag :lean
  @project_root Path.expand("../..", __DIR__)

  test "Lean verifies the one-slot first-run timeout model" do
    {output, status} =
      System.cmd("lean", ["lean/first_run_timeout.lean"],
        cd: @project_root,
        stderr_to_stdout: true
      )

    assert status == 0, output
  end
end
