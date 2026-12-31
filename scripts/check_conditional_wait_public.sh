#!/usr/bin/env bash
# cspell:words toplevel
# Record the actual #47 public proof and regression run without changing the repository.
set -eu
set -o pipefail

cd "$(git rev-parse --show-toplevel)"
directory="_build/conditional_wait_public_validation/$(date -u +%Y%m%dT%H%M%SZ)-$$"
mkdir -p "$directory"

{
  printf 'UTC: %s\n' "$(date -u +%FT%TZ)"
  printf 'ReductionBounds: '
  git rev-parse HEAD
  git status --short
  printf '\nToolchain:\n'
  mix --version
  lean --version
  lake --version
  git -C deps/lynx rev-parse HEAD
  git -C deps/lynx status --short
} > "$directory/configuration.txt" 2>&1

# Capture the working-tree delta, even when validation precedes commit.
git diff --binary HEAD > "$directory/working-tree.patch"
git ls-files --others --exclude-standard -z |
  while IFS= read -r -d '' file; do
    printf '%s  %s\n' "$(git hash-object -- "$file")" "$file"
  done > "$directory/untracked-inputs.txt"

printf 'command\texit_status\n' > "$directory/results.tsv"
failed=0

run() {
  local name="$1"
  shift
  printf '\nRunning %s\n' "$*"
  local status=0
  "$@" 2>&1 | tee "$directory/$name.log" || status=$?
  printf '%s\t%s\n' "$*" "$status" >> "$directory/results.tsv"
  if [ "$status" -ne 0 ]; then
    failed=1
  fi
}

run public_proof mix test.lean test/reduction_bounds/conditional_wait_proof_test.exs
run affected_proofs mix test.lean test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/conditional_wait_otp_proof_test.exs
run affected_otp mix test test/reduction_bounds/conditional_wait_test.exs test/reduction_bounds/conditional_wait_beam_decoder_test.exs test/reduction_bounds/one_slot_fifo_test.exs
run diff git diff --check
run check mix check
run docs mix docs --warnings-as-errors
run test mix test
run lean mix test.lean
run integration mix test.integration

# List candidate records, not a claim that all old records belong to this
# run. The reference evidence ID links each variant result to its proof.
if [ -d _build/test/service_evidence ]; then
  find _build/test/service_evidence -type f -name '*.etf' -print |
    sort > "$directory/service-evidence-files.txt"
fi

printf '\nValidation records: %s\n' "$directory"
cat "$directory/results.tsv"
exit "$failed"
