defmodule ReductionBounds.TestCommandsTest do
  use ExUnit.Case, async: true

  @moduletag :tmp_dir
  @moduletag timeout: 120_000

  setup %{tmp_dir: directory} do
    aliases =
      Mix.Project.config()[:aliases]
      |> Keyword.take([:"test.lean", :"test.integration", :"test.all"])

    # Exercise the real aliases and helper configuration in a dependency-free project.
    helper = Path.expand("../test_helper.exs", __DIR__) |> File.read!()
    {:__block__, _, [start | _]} = Code.string_to_quoted!(helper)

    File.mkdir_p!(Path.join(directory, "test"))

    File.write!(Path.join(directory, "mix.exs"), """
    defmodule SuiteFixture.MixProject do
      use Mix.Project
      def project, do: [app: :suite_fixture, version: "0.1.0", aliases: #{inspect(aliases)}]
      def cli, do: #{inspect(ReductionBounds.MixProject.cli())}
    end
    """)

    File.write!(Path.join(directory, "test/test_helper.exs"), Macro.to_string(start))

    File.write!(Path.join(directory, "test/suites_test.exs"), """
    defmodule SuiteFixtureTest do
      use ExUnit.Case
      for category <- [:elixir, :lean, :integration] do
        if category != :elixir, do: @tag(category)
        @category category
        test "runs \#{category}" do
          IO.puts("executed_suite:\#{@category}")
          assert Mix.env() == :test
          refute System.get_env("REDUCTION_BOUNDS_FAIL_SUITE") == to_string(@category)
        end
      end
    end
    """)

    %{directory: directory}
  end

  test "entry points select disjoint suites and all runs each test once", %{directory: directory} do
    for {command, expected} <- [
          {"test", ["elixir"]},
          {"test.lean", ["lean"]},
          {"test.integration", ["integration"]},
          {"test.all", ["elixir", "integration", "lean"]}
        ] do
      {output, status} = run(directory, command)
      assert status == 0, output
      assert executed(output) == expected, output
    end
  end

  test "all propagates a failure from every category", %{directory: directory} do
    for category <- ["elixir", "lean", "integration"] do
      {output, status} = run(directory, "test.all", [{"REDUCTION_BOUNDS_FAIL_SUITE", category}])
      assert status != 0, output
      assert executed(output) == ["elixir", "integration", "lean"], output
    end
  end

  defp run(directory, command, env \\ []) do
    System.cmd("mix", [command, "--seed", "0", "--max-cases", "1"],
      cd: directory,
      env:
        env ++
          [
            {"MIX_ENV", nil},
            {"MIX_BUILD_PATH", nil},
            {"MIX_DEPS_PATH", nil},
            {"ERL_FLAGS", "+S 2:2"}
          ],
      stderr_to_stdout: true
    )
  end

  defp executed(output) do
    Regex.scan(~r/executed_suite:(\w+)/, output, capture: :all_but_first)
    |> List.flatten()
    |> Enum.sort()
  end
end
