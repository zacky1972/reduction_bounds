#!/usr/bin/env bash
# Reproduce the immutable milestone #2 verification input in a fresh worktree.
set -eu
set -o pipefail

revision=30856c3aa2b2d142d05ec2f33e524719bf6f895c
lynx_revision=8cc881a7ad25836c5201a5960a05cea61b85e5c1
root="$(git rev-parse --show-toplevel)"
script_dir="$(cd "$(dirname "$0")" && pwd)"
expected=""
# Optional trusted, preinstalled Bun runtime for the static checker only.
bun_source="${REDUCTION_BOUNDS_ARTIFACT_BUN-}"
if [ -n "$bun_source" ]; then
  case "$bun_source" in
    /*) ;;
    *) echo "REDUCTION_BOUNDS_ARTIFACT_BUN must be an absolute path" >&2; exit 2 ;;
  esac
  test -f "$bun_source" && test -x "$bun_source" || exit 2
fi
if [ "$#" -gt 1 ]; then
  echo "Usage: bash scripts/freeze_conditional_wait_artifact.sh [previous-reproduction-configuration.etf]" >&2
  exit 2
fi
if [ "$#" -eq 1 ]; then
  expected="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
  test -f "$expected"
fi

cd "$root"
test "$(git rev-parse "$revision^{commit}")" = "$revision"
git cat-file -e "$revision:lean/conditional_wait_guarantees.lean"
directory="$root/_build/conditional_wait_artifact/$revision-$(date -u +%Y%m%dT%H%M%SZ)-$$"
mkdir -p "$directory"
temporary="$(mktemp -d "${TMPDIR:-/tmp}/reduction-bounds-artifact.XXXXXX")"
checkout="$temporary/checkout"
created=0
passed=0

finish() {
  result=$?
  trap - EXIT
  set +e
  if [ "$created" -eq 1 ]; then
    git -C "$root" worktree remove --force "$checkout" > "$directory/worktree-cleanup.log" 2>&1 || result=1
  fi
  rmdir "$temporary" 2>/dev/null || true
  if [ "$result" -eq 0 ] && [ "$passed" -eq 1 ]; then
    printf 'PASS\n' > "$directory/status.txt"
  else
    printf 'FAIL or INCOMPLETE\n' > "$directory/status.txt"
    result=1
  fi
  if ! (
    cd "$directory" || exit 1
    LC_ALL=C find . -type f ! -name SHA256SUMS -print | LC_ALL=C sort |
      while IFS= read -r file; do shasum -a 256 "$file" || exit 1; done > SHA256SUMS || exit 1
    test -s SHA256SUMS || exit 1
    shasum -a 256 -c SHA256SUMS >/dev/null
  ); then
    printf 'FAIL or INCOMPLETE (manifest validation)\n' > "$directory/status.txt"
    rm -f "$directory/SHA256SUMS"
    result=1
  fi
  printf '\nArtifact records: %s\n' "$directory"
  cat "$directory/results.tsv" 2>/dev/null || true
  cat "$directory/status.txt" 2>/dev/null || true
  exit "$result"
}
trap finish EXIT

printf 'command\texit_status\n' > "$directory/results.tsv"
run() {
  local name="$1"
  shift
  local status=0
  printf '\nRunning %s\n' "$*"
  "$@" 2>&1 | tee "$directory/$name.log" || status=$?
  printf '%s\t%s\n' "$*" "$status" >> "$directory/results.tsv"
  return "$status"
}

# The acceptance harness is retained as an input separate from the pinned
# implementation tree. Do not include the user's dirty tree in the artifact.
cp "$script_dir/freeze_conditional_wait_artifact.sh" "$directory/"
cp "$script_dir/check_conditional_wait_artifact.exs" "$directory/"
cp "$script_dir/../docs/conditional_wait_verification.md" "$directory/acceptance-guide.md"
if [ -n "$expected" ]; then
  cp "$expected" "$directory/expected-configuration.etf"
  expected="$directory/expected-configuration.etf"
fi
git show -s --format=fuller "$revision" > "$directory/source-revision.txt"
git ls-tree -r "$revision" > "$directory/source-tree.txt"
git archive --format=tar.gz --prefix=reduction_bounds/ "$revision" > "$directory/source.tar.gz"
run checkout git worktree add --detach "$checkout" "$revision"
created=1
cd "$checkout"

# Keep dependencies and build products in this fresh checkout. The explicit
# uncached focused checks keep their existing policy; the full suite uses
# the repository's normal cache policy, with no previous checkout's cache.
unset MIX_ENV MIX_TARGET MIX_BUILD_PATH MIX_DEPS_PATH MIX_LOCKFILE MIX_BUILD_ROOT
unset REDUCTION_BOUNDS_BENCH_EVENTS
export REDUCTION_BOUNDS_PROOF_MODE=shared
export REDUCTION_BOUNDS_PROOF_CACHE=on
{
  printf 'UTC: %s\n' "$(date -u +%FT%TZ)"
  printf 'Revision: %s\n' "$(git rev-parse HEAD)"
  printf 'Host: %s\n' "$(uname -srm)"
  printf 'Working tree: %s\n' "$(git status --porcelain)"
  printf 'Test seed: 0; max cases: 16 (integration alias: 2)\n'
  printf 'REDUCTION_BOUNDS_PROOF_MODE=%s\n' "$REDUCTION_BOUNDS_PROOF_MODE"
  printf 'REDUCTION_BOUNDS_PROOF_CACHE=%s\n' "$REDUCTION_BOUNDS_PROOF_CACHE"
  printf 'ERL_FLAGS=%s\n' "${ERL_FLAGS-}"
  printf 'ERL_AFLAGS=%s\n' "${ERL_AFLAGS-}"
  printf 'ELIXIR_ERL_OPTIONS=%s\n' "${ELIXIR_ERL_OPTIONS-}"
  printf 'ELAN_TOOLCHAIN=%s\n' "${ELAN_TOOLCHAIN-}"
  printf 'LEAN_SYSROOT=%s\n' "${LEAN_SYSROOT-}"
  printf 'REDUCTION_BOUNDS_ARTIFACT_BUN=%s\n' "$bun_source"
  printf 'LEAN_PATH=%s\n' "${LEAN_PATH-}"
  printf 'REDUCTION_BOUNDS_LEAN_JOBS=%s\n' "${REDUCTION_BOUNDS_LEAN_JOBS-}"
  printf 'TZ=%s; LANG=%s; LC_ALL=%s\n' "${TZ-}" "${LANG-}" "${LC_ALL-}"
} > "$directory/environment.txt"
run mix_version mix --version
run deps mix deps.get
test "$(git rev-parse HEAD)" = "$revision"
test -z "$(git status --porcelain)"
test "$(git -C deps/lynx rev-parse HEAD)" = "$lynx_revision"
test -z "$(git -C deps/lynx status --porcelain --untracked-files=no)"
cp mix.lock "$directory/"
cp lean-toolchain "$directory/"
cp deps/lynx/lean-toolchain "$directory/lynx-lean-toolchain"
printf '%s\n' "$lynx_revision" > "$directory/lynx-revision.txt"
run lean_version lean --version
run lake_version lake --version
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
test "$(cat deps/lynx/lean-toolchain)" = "$(cat lean-toolchain)"
grep -E 'version 4\.36\.0([, )]|$)' "$directory/lean_version.log"

# Keep the original reference evidence from the fresh focused run, before
# the full Lean suite can generate further records.
test ! -d _build/test/service_evidence
failed=0
run public_proof mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs --seed 0 --max-cases 16 || failed=1
if run affected_proofs mix test.lean test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/conditional_wait_otp_proof_test.exs --seed 0 --max-cases 16; then
  mkdir "$directory/service-evidence"
  cp _build/test/service_evidence/*.etf "$directory/service-evidence/"
  # The ETF files were generated locally by the just-completed proof.
  run evidence elixir "$directory/check_conditional_wait_artifact.exs" \
    "$directory" "$revision" "$lynx_revision" "$expected" || failed=1
else
  failed=1
fi
run affected_otp mix test test/reduction_bounds/conditional_wait_test.exs test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/one_slot_fifo_test.exs --seed 0 --max-cases 16 || failed=1
run diff git diff --check HEAD || failed=1
# Bun 1.6.0 uses _build/bun, not PATH. Only the standalone tool may
# be staged; never copy project build products or proof caches.
if [ -n "$bun_source" ]; then
  mkdir -p _build
  run bun_stage cp "$bun_source" _build/bun
  run bun_preflight _build/bun --version
  grep -Fx '1.3.0' "$directory/bun_preflight.log"
fi
run check mix check || failed=1
if [ -x _build/bun ]; then
  run bun_version _build/bun --version || failed=1
  grep -Fx '1.3.0' "$directory/bun_version.log" || failed=1
  run bun_digest shasum -a 256 _build/bun || failed=1
else
  failed=1
fi
run docs mix docs --warnings-as-errors || failed=1
run test mix test --seed 0 --max-cases 16 || failed=1
run lean mix test.lean --seed 0 --max-cases 16 || failed=1
run integration mix test.integration --seed 0 || failed=1

# No successful test result can compensate for a changed pinned input.
git status --porcelain > "$directory/final-source-status.txt"
git -C deps/lynx status --porcelain --untracked-files=no > "$directory/final-lynx-status.txt"
test "$(git rev-parse HEAD)" = "$revision"
test "$(git -C deps/lynx rev-parse HEAD)" = "$lynx_revision"
test ! -s "$directory/final-source-status.txt"
test ! -s "$directory/final-lynx-status.txt"
test "$failed" -eq 0
test -f "$directory/reproduction-configuration.etf"
passed=1
