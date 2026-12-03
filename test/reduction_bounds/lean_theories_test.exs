defmodule ReductionBounds.LeanTheoriesTest do
  use ExUnit.Case, async: true

  alias ReductionBounds.{ProofModules, Translation, Verification}

  @moduletag :lean
  @moduletag timeout: 300_000

  test "packaged Lean theories compile and pass their axiom audits" do
    # Generated sources and theories depending on them are checked by integration tests.
    # This suite checks only mathematical sources, without computing Elixir expectations.
    roots =
      for entry <- ProofModules.entries(),
          Enum.all?(ProofModules.closure([entry.id]), &(not Map.has_key?(&1, :producer))),
          do: entry.id

    assert roots != []
    input = Translation.new(postludes: ProofModules.load(roots))
    reports = Verification.verify!(input, cache: false, shared_modules: true)

    expected = Enum.map(ProofModules.closure(roots), & &1.module)
    assert Enum.map(reports, & &1.module) == expected
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, limit: :infinity)
    refute Enum.any?(reports, & &1.cached)
  end
end
