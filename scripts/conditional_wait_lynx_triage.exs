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

selected = System.argv()

matches? = fn name ->
  selected == [] or name in selected
end

choices =
  Enum.map(minimal, fn {fun, _, _} -> Atom.to_string(fun) end) ++
    Enum.map(production, fn {module, fun, arity} -> Exception.format_mfa(module, fun, arity) end)

unless Enum.all?(selected, &(&1 in choices)) do
  raise ArgumentError, "expected probe names from: #{Enum.join(choices, ", ")}"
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
  translation_probe.(Lynx.Translation.new() |> Lynx.Translation.add(beam), snippet, fun, 1)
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
  translation = if module == Service, do: fixture_translation, else: Lynx.Translation.new()
  translation_probe.(translation, module, fun, arity)
end
