#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
work_dir=$(mktemp -d)
trap 'rm -rf "$work_dir"' EXIT

if [[ ${1:-} == --published ]]; then
  dependency='{:reduction_bounds, "== 0.3.0"}'
else
  mix hex.build --unpack --output "$work_dir/package"
  test -n "$(find "$work_dir/package/priv/lean/reduction_bounds" -name '*.lean' -print -quit)"
  test -f "$work_dir/package/LICENSE.md"
  # Hex renders relative README links against the files in the package.
  # HexDocs also links to the package preview for each guide's source.
  while IFS= read -r -d '' file; do
    if [[ ! -f "$work_dir/package/$file" ]]; then
      printf 'Missing documentation file in Hex package: %s\n' "$file" >&2
      exit 1
    fi
  done < <(git ls-files -z -- README.md docs)
  dependency='{:reduction_bounds, path: "../package"}'
fi

cd "$work_dir"
mix new consumer --module Consumer
cd consumer
cat > mix.exs <<EOF
defmodule Consumer.MixProject do
  use Mix.Project

  def project do
    [app: :consumer, version: "0.0.0", deps: [$dependency]]
  end
end
EOF
cat > lib/consumer.ex <<'ELIXIR'
defmodule Consumer do
  @compile :debug_info
  def identity(x), do: x
  def unsupported(), do: {0, 1}
end
ELIXIR

mix deps.get
export ELAN_TOOLCHAIN="$(cat deps/lynx/lean-toolchain)"
lean --version
lake --version
mix compile --warnings-as-errors
cat > smoke.exs <<'ELIXIR'
import Lynx.Lean

compiled = Code.compile_string("""
defmodule FirstBound do
  @compile :debug_info
  def zero(), do: 0
end
""")

target = {FirstBound, :zero, 0}
opts = [beam_binaries: Enum.map(compiled, &elem(&1, 1))]

{:ok, cold} = ReductionBounds.infer_integer_cost_bound(target, opts)
{:ok, warm} = ReductionBounds.infer_integer_cost_bound(target, opts)
true = cold.upper_bound == warm.upper_bound
true = cold.result_size == warm.result_size

for result <- [cold, warm] do
  true = Enum.any?(result.reports, &String.starts_with?(&1.module, "ReductionBounds.Proofs."))
  true = Enum.all?(result.reports, &match?(%{status: :ok}, &1))
end

identity = {Consumer, :identity, 1}

proof = ~LEAN"""
theorem identityReturnsInput (x : Lynx.Term) :
    Elixir.Consumer.«identity/1» x = .ok x := by
  rfl
"""

{:ok, [{^identity, {:ok, reports}}]} = ReductionBounds.verify([identity], postlude: proof)
true = Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))

false_proof = ~LEAN"""
theorem impossible : False := by
  trivial
"""

{:ok, [{^identity, {:error, {:verification_failed, reports}}}]} =
  ReductionBounds.verify([identity], postlude: false_proof)

true = Enum.any?(reports, &match?(%{status: :error}, &1))
{:error, _reason} = ReductionBounds.infer_integer_cost_bound({Consumer, :unsupported, 0})
IO.puts("ReductionBounds package smoke checks passed")
ELIXIR
REDUCTION_BOUNDS_PROOF_CACHE=on mix run smoke.exs
