alias ReductionBounds.ConditionalWait
alias ConditionalWait.{Adapter, FIFO, Options, Result, Source}
alias ReductionBounds.Fixtures.OneSlotFIFO.Service

[{snippet, beam}] =
  Code.compile_string(
    """
    defmodule ConditionalWaitTriageSnippet do
      @compile :debug_info
      def binary(value), do: :erlang.list_to_binary(value)
      def beam_info(beam), do: :beam_lib.info(beam)
      def debug_info(beam), do: :beam_lib.chunks(beam, [:debug_info])
      def keyword(options), do: Keyword.validate(options, count: 0)
      def map_reduce(list), do: Enum.map_reduce(list, 0, fn x, acc -> {x, acc + x} end)
      def uniq(list), do: Enum.uniq(list)
      def range(count), do: 0..(count - 1)
    end
    """,
    "conditional_wait_triage_snippet.ex"
  )

minimal = [
  {:binary, [65, [66], <<67>>], "ABC"},
  {:beam_info, beam, snippet},
  {:debug_info, beam, {snippet, true}},
  {:keyword, [], {:ok, [count: 0]}},
  {:map_reduce, [1, 2], {[1, 2], 3}},
  {:uniq, [2, 1, 2], [2, 1]},
  {:range, 3, 0..2}
]

production = [
  {ReductionBounds, :analyze_conditional_wait, 2},
  {Options, :normalize, 1},
  {Source, :read_modules, 1},
  {Source, :read_definitions, 2},
  {Source, :caller_definitions, 2},
  {Source, :resolve_call, 3},
  {Source, :caller_call, 2},
  {Source, :normalize_clause, 1},
  {Source, :extract_call, 3},
  {Source, :guarded_call, 2},
  {Source, :resolve_reply, 2},
  {FIFO, :check, 3},
  {FIFO, :completion?, 1},
  {Adapter, :report, 2},
  {Result, :finish, 8},
  {Service, :init, 1},
  {Service, :handle_call, 3}
]

{binary_probe?, selected} =
  case System.argv() do
    ["--binary-input" | names] -> {true, names}
    names -> {false, names}
  end

binary_probes = [
  "beam_info",
  "debug_info",
  Exception.format_mfa(Source, :read_modules, 1),
  Exception.format_mfa(Source, :read_definitions, 2)
]

selected = if binary_probe? and selected == [], do: binary_probes, else: selected

matches? = fn name ->
  selected == [] or name in selected
end

choices =
  Enum.map(minimal, fn {fun, _, _} -> Atom.to_string(fun) end) ++
    Enum.map(production, fn {module, fun, arity} -> Exception.format_mfa(module, fun, arity) end)

unless Enum.all?(selected, &(&1 in choices)) do
  raise ArgumentError, "expected probe names from: #{Enum.join(choices, ", ")}"
end

if binary_probe? and not Enum.all?(selected, &(&1 in binary_probes)) do
  raise ArgumentError, "--binary-input applies to: #{Enum.join(binary_probes, ", ")}"
end

translation_probe = fn translation, module, fun, arity ->
  try do
    files =
      translation
      |> Lynx.Translation.translate(module, [{fun, arity}])
      |> Lynx.Translation.assemble()

    IO.puts("Translation assembled #{length(files)} Lean module(s)")
  rescue
    error in CompileError ->
      IO.puts("Translation blocked")
      IO.puts(Exception.message(error))
  end
end

lynx = Application.spec(:lynx, :vsn)
otp_release = :erlang.system_info(:otp_release) |> List.to_string()
otp_version = Path.join([to_string(:code.root_dir()), "releases", otp_release, "OTP_VERSION"])

otp =
  if File.regular?(otp_version), do: File.read!(otp_version) |> String.trim(), else: otp_release

IO.puts("Elixir #{System.version()}, OTP #{otp}, Lynx #{lynx}")

base_translation =
  if binary_probe? do
    {:beam_lib, otp_beam, filename} = :code.get_object_code(:beam_lib)

    {:ok, {:beam_lib, [debug_info: {:debug_info_v1, backend, data}]}} =
      :beam_lib.chunks(otp_beam, [:debug_info])

    {:ok, core} = backend.debug_info(:core_v1, :beam_lib, data, [])

    # Isolate the call in beam_filename/1. Leave other filename handling,
    # including encrypted debug-info key lookup, in the translation graph.
    literal? = fn node, value -> :cerl.is_literal(node) and :cerl.concrete(node) == value end

    rootname? = fn node ->
      :cerl.is_c_call(node) and literal?.(:cerl.call_module(node), :filename) and
        literal?.(:cerl.call_name(node), :rootname) and length(:cerl.call_args(node)) == 2
    end

    checked_clauses = fn function ->
      body = :cerl.fun_body(function)

      with [arg] <- :cerl.fun_vars(function),
           true <- :cerl.is_c_case(body),
           true <- :cerl.is_c_var(:cerl.case_arg(body)),
           true <- :cerl.var_name(:cerl.case_arg(body)) == :cerl.var_name(arg),
           [binary, fallback] <- :cerl.case_clauses(body),
           [bound] <- :cerl.clause_pats(binary),
           true <- :cerl.is_c_var(bound),
           [other] <- :cerl.clause_pats(fallback),
           true <- :cerl.is_c_var(other),
           true <- literal?.(:cerl.clause_guard(fallback), true),
           guard = :cerl.clause_guard(binary),
           true <- :cerl.is_c_call(guard),
           true <- literal?.(:cerl.call_module(guard), :erlang),
           true <- literal?.(:cerl.call_name(guard), :is_binary),
           [guard_arg] <- :cerl.call_args(guard),
           returned = :cerl.clause_body(binary),
           aliases = [:cerl.var_name(arg), :cerl.var_name(bound)],
           true <- :cerl.is_c_var(guard_arg) and :cerl.var_name(guard_arg) in aliases,
           true <- :cerl.is_c_var(returned) and :cerl.var_name(returned) in aliases do
        {body, binary, fallback}
      else
        _ ->
          raise "--binary-input: OTP #{otp} beam_lib:beam_filename/1 has an unrecognized binary guard"
      end
    end

    {definitions, count} =
      Enum.map_reduce(:cerl.module_defs(core), 0, fn {name, function} = definition, count ->
        if :cerl.var_name(name) == {:beam_filename, 1} do
          {body, binary, fallback} = checked_clauses.(function)

          {specialized, node_count} =
            :cerl_trees.mapfold(
              fn node, count ->
                if rootname?.(node) do
                  failure =
                    :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
                      :cerl.c_atom(:unexpected_filename_input)
                    ])

                  {failure, count + 1}
                else
                  {node, count}
                end
              end,
              0,
              :cerl.clause_body(fallback)
            )

          fallback =
            :cerl.update_c_clause(
              fallback,
              :cerl.clause_pats(fallback),
              :cerl.clause_guard(fallback),
              specialized
            )

          body = :cerl.update_c_case(body, :cerl.case_arg(body), [binary, fallback])

          {{name, :cerl.update_c_fun(function, :cerl.fun_vars(function), body)},
           count + node_count}
        else
          {definition, count}
        end
      end)

    unless count == 1 do
      raise "--binary-input: expected one rootname/2 call in the OTP #{otp} filename fallback"
    end

    core =
      :cerl.update_c_module(
        core,
        :cerl.module_name(core),
        :cerl.module_exports(core),
        :cerl.module_attrs(core),
        definitions
      )

    IO.puts("Binary input probe: specialized only the rootname call in beam_lib:beam_filename/1")
    Lynx.Translation.new() |> Lynx.Translation.add({to_string(filename), core})
  else
    Lynx.Translation.new()
  end

for {fun, input, expected} <- minimal, matches?.(Atom.to_string(fun)) do
  IO.puts("\nMinimal #{fun}/1")
  runtime = apply(snippet, fun, [input])

  observed =
    case {fun, runtime} do
      {:beam_info, info} when is_list(info) ->
        Keyword.fetch!(info, :module)

      {:debug_info, {:ok, {module, [debug_info: {:debug_info_v1, :elixir_erl, payload}]}}} ->
        {:elixir_v1, %{module: ^module, definitions: definitions}, _} = payload
        {module, is_list(definitions)}

      _ ->
        runtime
    end

  if observed != expected do
    raise "OTP #{fun}/1 returned #{inspect(observed)}, expected #{inspect(expected)}"
  end

  IO.puts("OTP returned #{inspect(observed)}")
  translation_probe.(Lynx.Translation.add(base_translation, beam), snippet, fun, 1)
end

fixture = Path.expand("../test/fixtures/one_slot_fifo.ex", __DIR__)

fixture_translation =
  fixture
  |> Code.compile_file()
  |> Enum.reduce(Lynx.Translation.new(), fn {_module, beam}, translation ->
    Lynx.Translation.add(translation, beam)
  end)

for {module, fun, arity} <- production,
    name = Exception.format_mfa(module, fun, arity),
    matches?.(name) do
  IO.puts("\nProduction #{name}")
  translation = if module == Service, do: fixture_translation, else: base_translation
  translation_probe.(translation, module, fun, arity)
end
