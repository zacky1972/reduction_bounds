defmodule ReductionBounds.MixProject do
  use Mix.Project

  @version "0.3.0"
  @source_url "https://github.com/zacky1972/reduction_bounds"

  def project do
    [
      app: :reduction_bounds,
      version: @version,
      elixir: "~> 1.20",
      start_permanent: Mix.env() == :prod,
      deps: deps(),
      name: "ReductionBounds",
      description:
        "Derive symbolic cost bounds for supported Erlang and Elixir functions and check them in Lean.",
      docs: docs(),
      package: package(),
      aliases: aliases(),
      dialyzer: dialyzer(),
      test_ignore_filters: [&String.starts_with?(&1, ["test/fixtures/", "test/support/"])]
    ]
  end

  # Run "mix help compile.app" to learn about applications.
  def application do
    [
      mod: {ReductionBounds.Application, []},
      extra_applications: [:logger, :crypto]
    ]
  end

  def docs do
    [
      main: "readme",
      source_url: @source_url,
      source_ref: "v#{@version}",
      before_closing_head_tag: %{
        html: ~S"""
        <link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.19.1/dist/katex.min.css" integrity="sha384-WwGtaC6ywCHxA5cstpj/3+xIZvTez8dq2IcBQaXRkenHZ7FVVq1ZROtURwfbtTlG" crossorigin="anonymous">
        <style>.katex-display { overflow-x: auto; overflow-y: hidden; padding: 0.25em 0; }</style>
        """
      },
      before_closing_body_tag: %{
        html: ~S"""
        <script>
          window.renderDocumentationMath = function () {
            if (typeof window.renderMathInElement !== "function") return;
            const root = document.querySelector("main") || document.body;
            root.querySelectorAll("pre > code.math").forEach(code => {
              const display = document.createElement("div");
              window.katex.render(code.textContent, display, {
                displayMode: true, throwOnError: false
              });
              code.parentElement.replaceWith(display);
            });
            root.querySelectorAll("code").forEach(code => {
              if (code.closest("pre")) return;
              const text = code.textContent;
              if (text.startsWith("$") && text.endsWith("$") && text.length > 2) {
                const inline = document.createElement("span");
                window.katex.render(text.slice(1, -1), inline, {throwOnError: false});
                code.replaceWith(inline);
              }
            });
            window.renderMathInElement(root, {
              delimiters: [
                {left: "$$", right: "$$", display: true},
                {left: "$", right: "$", display: false}
              ],
              ignoredClasses: ["katex"],
              throwOnError: false
            });
          };
          window.addEventListener("exdoc:loaded", window.renderDocumentationMath);
          document.addEventListener("DOMContentLoaded", window.renderDocumentationMath);
        </script>
        <script defer src="https://cdn.jsdelivr.net/npm/katex@0.19.1/dist/katex.min.js" integrity="sha384-a1WQdjRj162i159OYq041X6I4K8NenkrI09LlPmiHg0YOb7CR+wJOraXwK9abpnE" crossorigin="anonymous"></script>
        <script defer src="https://cdn.jsdelivr.net/npm/katex@0.19.1/dist/contrib/auto-render.min.js" integrity="sha384-bjyGPfbij8/NDKJhSGZNP/khQVgtHUE5exjm4Ydllo42FwIgYsdLO2lXGmRBf5Mz" crossorigin="anonymous" onload="window.renderDocumentationMath()"></script>
        """
      },
      skip_code_autolink_to: ["ReductionBounds.ConditionalWait.Result", "IO.warn_once/3"],
      assets: %{"docs/baselines" => "."},
      extras: [
        "README.md",
        "docs/getting_started.md",
        "docs/case_studies.md",
        "docs/examples.md",
        "docs/examples/verification.md",
        "docs/examples/cost_contracts.md",
        "docs/examples/list_bounds.md",
        "docs/examples/ports.md",
        "docs/examples/rpc.md",
        "docs/examples/rpc_mailbox.md",
        "docs/examples/rpc_cost.md",
        "docs/examples/rpc_completion.md",
        "docs/examples/rpc_source.md",
        "docs/examples/conditional_wait.md",
        "docs/conditional_wait_verification.md",
        "docs/conditional_wait_triage.md",
        "docs/examples/rpc_workflow.md",
        "docs/proof.md",
        "docs/roadmap.md",
        "CHANGELOG.md",
        "docs/toolchains.md",
        "docs/releasing.md",
        "docs/test_performance.md",
        "docs/benchmarking.md",
        "docs/shared_proofs.md",
        "docs/job_budget.md",
        "docs/job_calibration.md",
        "docs/test_concurrency.md",
        "docs/regression_isolation.md",
        "docs/runner_optimization_review.md",
        "docs/verification_defaults.md",
        "docs/issue8_status.md",
        "docs/baselines/issue8-linux-otp29.md",
        "docs/baselines/issue8-integer-cache.md",
        "docs/baselines/issue8-all-proofs.md",
        "docs/baselines/issue8-job-budget.md",
        "docs/baselines/issue8-fixture-concurrency.md",
        "docs/baselines/issue8-remaining-proof-concurrency.md",
        "docs/baselines/issue8-heavy-regression-isolation.md",
        "docs/baselines/issue8-conditional-runner-review.md",
        "docs/baselines/issue8-mac-job-calibration.md",
        "docs/baselines/issue8-final-validation.md",
        "LICENSE.md"
      ],
      groups_for_extras: [
        "Using ReductionBounds": ~r{^(README|docs/(getting_started|case_studies|examples|proof))},
        "Project and maintenance": ~r{^(CHANGELOG|LICENSE|docs/(toolchains|releasing|roadmap))},
        "Performance history": ~r{^docs/}
      ]
    ]
  end

  def package do
    [
      files: ~w(lib priv/lean/reduction_bounds docs mix.exs README.md LICENSE.md CHANGELOG.md),
      licenses: ["Apache-2.0"],
      links: %{"GitHub" => @source_url}
    ]
  end

  def aliases do
    [
      "test.lean": ["test --only lean"],
      "test.integration": ["test --only integration --max-cases 2"],
      "test.all": ["test --include lean --include integration"],
      check: [
        "hex.audit",
        "compile --warnings-as-errors --force",
        "format --check-formatted",
        "credo --strict",
        "deps.unlock --check-unused",
        "spellweaver.check",
        "dialyzer"
      ],
      precommit: [
        "hex.audit",
        "compile --warnings-as-errors --force",
        "format",
        "credo --strict",
        "deps.unlock --unused",
        "spellweaver.check",
        "dialyzer",
        "test.all"
      ]
    ]
  end

  def cli do
    [
      preferred_envs: [
        precommit: :test,
        "test.lean": :test,
        "test.integration": :test,
        "test.all": :test,
        "reduction_bounds.bench": :test,
        "reduction_bounds.calibrate": :test,
        "reduction_bounds.assess": :test
      ]
    ]
  end

  def dialyzer do
    [
      plt_add_apps: [:mix],
      ignore_warnings: ".dialyzer_ignore.exs"
    ]
  end

  # Run "mix help deps" to learn about dependencies.
  defp deps do
    [
      {:ex_doc, "~> 0.40", only: [:dev, :test], runtime: false},
      {:dialyxir, "~> 1.4", only: [:dev, :test], runtime: false},
      {:credo, "~> 1.7", only: [:dev, :test], runtime: false},
      {:spellweaver, "~> 0.1.8", only: [:dev, :test], runtime: false},
      {:lynx,
       git: "https://github.com/josevalim/lynx.git",
       ref: "8cc881a7ad25836c5201a5960a05cea61b85e5c1"},
      {:circular_buffer,
       git: "https://github.com/elixir-toniq/circular_buffer.git", tag: "v1.1.0", only: :test}
    ]
  end
end
