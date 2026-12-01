defmodule ReductionBounds.Runner do
  @moduledoc false

  @doc false
  @spec backend() :: map()
  def backend() do
    %{
      request_mode: "one_shot",
      request_partition: "cache_policy_groups",
      module_schedule: "dependency_ready_parallel",
      cache_keys: "computed_by_lynx_runner",
      shared_preparation: "coalesced_dependency_closure",
      empty_request: "no_runner_launch",
      reusable_session_api: "not integrated"
    }
  end

  # Lynx now owns persistent cache keys. Keep our policy and dependency
  # fingerprints outside its request, and send ordinary Lean source modules.
  @spec verify!(String.t(), [map()], keyword()) :: [Lynx.Laws.report()]
  def verify!(project, files, options) do
    groups = Enum.chunk_by(files, &Map.has_key?(&1, "cache_key"))

    temporary =
      Path.join(
        System.tmp_dir!(),
        "reduction-bounds-#{System.pid()}-#{System.unique_integer([:positive])}"
      )

    try do
      if length(groups) > 1, do: File.mkdir_p!(temporary)

      context = %{
        project: project,
        files: files,
        options: options,
        temporary: if(length(groups) > 1, do: temporary)
      }

      Enum.reduce(groups, [], &verify_group(&1, &2, context))
    after
      if length(groups) > 1, do: File.rm_rf(temporary)
    end
  end

  defp verify_group(group, reports, context) do
    {blocked, ready} = ready_files(group, reports)
    {inputs, origins} = encode(ready, context.options)

    request = %{
      "command" => "verify",
      "version" => "1.0",
      "files" => inputs,
      "options" => Map.new(context.options, fn {key, value} -> {Atom.to_string(key), value} end)
    }

    request =
      if Map.has_key?(hd(group), "cache_key"),
        do: Map.put(request, "cache_dir", cache_dir(group, context.files)),
        else: request

    {request, env} = artifact_environment(request, context.temporary)

    checked =
      if ready == [],
        do: [],
        else: run(context.project, request, env) |> Enum.map(&decode(&1, origins))

    results = Map.new(Enum.map(blocked, &skipped/1) ++ checked, &{&1.module, &1})
    reports ++ Enum.map(group, &Map.fetch!(results, &1["module"]))
  end

  defp ready_files(group, reports) do
    failed = for report <- reports, report.status != :ok, do: report.module
    {blocked, ready, _failed} = Enum.reduce(group, {[], [], failed}, &partition_file/2)
    {Enum.reverse(blocked), Enum.reverse(ready)}
  end

  defp partition_file(file, {blocked, ready, failed}) do
    if Enum.any?(file["imports"], &(&1 in failed)),
      do: {[file | blocked], ready, [file["module"] | failed]},
      else: {blocked, [file | ready], failed}
  end

  defp artifact_environment(request, nil), do: {request, []}

  defp artifact_environment(request, directory) do
    {Map.merge(request, %{"debug_dir" => directory, "debug" => "olean"}),
     [{"LEAN_PATH", lean_path(directory)}]}
  end

  defp cache_dir(group, files) do
    # A later group may import compiled artifacts from an earlier group.
    # Include our complete dependency fingerprints in its cache namespace.
    names = Enum.map(group, & &1["module"])
    keys = Map.new(files, &{&1["module"], &1["cache_key"]})

    dependencies =
      group |> Enum.flat_map(& &1["imports"]) |> Enum.uniq() |> Enum.reject(&(&1 in names))

    keys = for name <- dependencies, Map.has_key?(keys, name), do: {name, keys[name]}
    digest = :crypto.hash(:sha256, :erlang.term_to_binary(keys)) |> Base.encode16(case: :lower)
    Path.join([Mix.Project.build_path(), "lynx", "reduction_bounds", digest]) |> Path.expand()
  end

  defp lean_path(directory) do
    case System.get_env("LEAN_PATH") do
      nil -> directory
      "" -> directory
      path -> directory <> if(match?({:win32, _}, :os.type()), do: ";", else: ":") <> path
    end
  end

  defp encode(files, options) do
    names = Enum.map(files, & &1["module"])

    Enum.map_reduce(files, %{}, fn file, origins ->
      {input, ranges} = encode_file(file, options, names)
      {input, Map.put(origins, file["module"], ranges)}
    end)
  end

  defp encode_file(file, options, names) do
    input = Map.delete(file, "cache_key")

    case Map.pop(input, "preludes") do
      {blocks, input} when blocks in [nil, []] ->
        {audit_source(input), []}

      {[header | blocks], input} ->
        imports =
          Enum.map_join(input["imports"], "", fn name ->
            name = resolve_import(name, input["module"], names)
            "public import #{name}\n"
          end)

        prefix =
          String.replace(header["source"], "module\n", "module\n" <> imports, global: false) <>
            source_options(options)

        {parts, {_line, ranges}} =
          Enum.map_reduce(blocks, {line_count(prefix), []}, &source_block/2)

        audit = ReductionBounds.ProofModules.audit(input["file"]).source
        fingerprint = "\n-- ReductionBounds input: #{file["cache_key"]}\n"
        {Map.put(input, "source", prefix <> Enum.join(parts) <> audit <> fingerprint), ranges}
    end
  end

  defp audit_source(%{"source" => source} = input) when is_binary(source) do
    audit = ReductionBounds.ProofModules.audit(input["file"]).source
    %{input | "source" => source <> "\n" <> audit}
  end

  defp audit_source(input), do: input

  defp resolve_import(name, current, names) do
    if String.starts_with?(name, ["Erlang.", "Elixir."]) and
         (name == current or name not in names),
       do: "Lynx.Modules." <> name,
       else: name
  end

  defp source_options(options) do
    Enum.map_join(options, "", fn {name, value} ->
      value = if is_binary(value), do: inspect(value), else: to_string(value)
      "set_option #{name} #{value}\n"
    end)
  end

  defp source_block(block, {line, ranges}) do
    source = block["source"] <> "\n"
    count = line_count(source)
    {source, {line + count, [{line + 1, line + count, block} | ranges]}}
  end

  defp line_count(source), do: length(String.split(source, "\n")) - 1

  defp skipped(file),
    do: %{
      module: file["module"],
      file: file["file"],
      status: :skipped,
      time_ms: 0,
      cached: false,
      theorems: [],
      diagnostics: []
    }

  defp decode(report, origins) do
    %{
      module: report["module"],
      file: report["file"],
      status:
        Map.fetch!(%{"ok" => :ok, "error" => :error, "skipped" => :skipped}, report["status"]),
      time_ms: report["time_ms"],
      cached: report["cached"],
      theorems: Enum.map(report["theorems"], &%{name: &1["name"], time_ms: &1["time_ms"]}),
      diagnostics:
        Enum.map(report["diagnostics"], &diagnostic(&1, Map.get(origins, report["module"], [])))
    }
  end

  defp diagnostic(value, ranges) do
    diagnostic = %{
      file: value["file"],
      module: value["module"],
      declaration: value["declaration"],
      severity:
        Map.fetch!(
          %{"error" => :error, "warning" => :warning, "information" => :information},
          value["severity"]
        ),
      message: value["message"]
    }

    diagnostic =
      Enum.reduce([:line, :column], diagnostic, fn key, acc ->
        case Map.fetch(value, Atom.to_string(key)) do
          {:ok, location} -> Map.put(acc, key, location)
          :error -> acc
        end
      end)

    remap_diagnostic(diagnostic, ranges)
  end

  defp remap_diagnostic(%{line: line} = diagnostic, ranges) do
    case Enum.find(ranges, fn {first, last, _} -> line >= first and line <= last end) do
      nil ->
        diagnostic

      {first, _, block} ->
        [origin | _] = block["span"]

        diagnostic
        |> Map.put(:file, block["file"])
        |> Map.put(:line, origin + line - first)
        |> remap_column(block, line == first)
    end
  end

  defp remap_diagnostic(diagnostic, _ranges), do: diagnostic

  defp remap_column(%{column: column} = diagnostic, block, first?) do
    offset =
      case {first?, block["span"]} do
        {true, [_, origin]} -> origin - 1
        _ -> block["indentation"]
      end

    %{diagnostic | column: column + offset}
  end

  defp remap_column(diagnostic, _block, _first?), do: diagnostic

  defp run(project, request, env) do
    executable =
      System.find_executable("lake") || raise "lake command line executable could not be found"

    port =
      Port.open({:spawn_executable, String.to_charlist(executable)}, [
        :binary,
        :exit_status,
        :use_stdio,
        :hide,
        {:line, 1_000_000},
        args: ["--dir", Path.expand(project), "--quiet", "exe", "Lynx/Lynx.Runner"],
        env:
          Enum.map(env, fn {key, value} ->
            {String.to_charlist(key), String.to_charlist(value)}
          end)
      ])

    ref = Port.monitor(port)

    try do
      Port.command(port, JSON.encode!(request) <> "\n")
      collect(port, ref, [], [])
    after
      if Port.demonitor(ref, [:flush, :info]), do: Port.close(port)
    end
  end

  defp collect(port, ref, chunks, reports) do
    receive do
      {^port, {:data, {:noeol, data}}} ->
        collect(port, ref, [data | chunks], reports)

      {^port, {:data, {:eol, data}}} ->
        response = [data | chunks] |> Enum.reverse() |> IO.iodata_to_binary() |> JSON.decode!()

        case response do
          %{"status" => "done"} -> Enum.reverse(reports)
          %{"status" => "failure", "message" => message} -> raise message
          report -> collect(port, ref, [], [report | reports])
        end

      {^port, {:exit_status, status}} ->
        receive do
          {:DOWN, ^ref, :port, ^port, _} -> :ok
        end

        raise "lynx runner exited with status #{status} before responding"
    end
  end
end
