# Changelog

## v0.3.0

- Separate Elixir unit tests, Lean proof checks, and Elixir–Lean integration
  tests into `mix test`, `mix test.lean`, and `mix test.integration`. Run all
  categories with `mix test.all`; precommit and benchmark runs retain full coverage.

## v0.2.0

- Ship the guides and their supporting files so links from the Hex package
  README and HexDocs file previews resolve inside the package.

## v0.1.0

Initial experimental Hex release.

- Check symbolic cost bounds for supported Erlang and Elixir functions in Lean.
  The included examples cover integer and list analysis, contract reuse,
  ring buffers, and selected RPC and Port models.
- Verify caller-supplied Lean proofs against translated targets and report
  per-target verification results.
- Use Lynx 0.2.x in a Mix project with Elixir 1.20 or later in the 1.x series
  and the Lean toolchain selected by the resolved Lynx package. See
  [toolchains](docs/toolchains.md) for the release check configuration.
- Bounds apply under the reported model assumptions and input conditions.
  Concrete BEAM reduction accounting and real-time guarantees remain outside
  the scope of these results.
