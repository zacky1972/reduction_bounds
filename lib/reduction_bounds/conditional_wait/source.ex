defmodule ReductionBounds.ConditionalWait.Source do
  @moduledoc false

  alias ReductionBounds.ConditionalWait.FIFO

  @type reason :: atom() | {atom(), atom()}
  @type definitions :: %{optional({atom(), arity()}) => {atom(), keyword(), list()}}
  @type modules :: %{optional(module()) => binary()}
  @type call :: %{call_site: mfa(), server: module(), request: {:check, term(), integer()}}

  @default_callbacks [{:handle_info, 2}, {:handle_cast, 2}, {:code_change, 3}]

  defmacro __before_compile__(env) do
    defaults =
      Map.new(@default_callbacks, fn key ->
        {:v1, :def, _meta, clauses} = Module.get_definition(env.module, key)
        {key, Enum.map(clauses, &normalize_clause/1)}
      end)

    quote do
      @spec definitions() :: map()
      def definitions(), do: unquote(Macro.escape(defaults))
    end
  end

  @spec read_modules([binary()]) :: {:ok, modules()} | {:error, reason()}
  def read_modules(beams) do
    Enum.reduce_while(beams, {:ok, %{}}, fn beam, {:ok, modules} ->
      case index_module(beam, modules) do
        {:ok, module} -> {:cont, {:ok, Map.put(modules, module, beam)}}
        {:error, reason} -> {:halt, {:error, reason}}
      end
    end)
  end

  defp index_module(beam, modules) do
    case :beam_lib.info(beam) do
      info when is_list(info) ->
        module = Keyword.fetch!(info, :module)

        if Map.has_key?(modules, module),
          do: {:error, {:duplicate_module, module}},
          else: {:ok, module}

      {:error, :beam_lib, _} ->
        {:error, :unreadable_beam}
    end
  end

  defp read_definitions(module, beam) do
    with {:ok, {^module, [debug_info: {:debug_info_v1, :elixir_erl, {:elixir_v1, data, _}}]}} <-
           :beam_lib.chunks(beam, [:debug_info]),
         %{module: ^module, definitions: definitions} when is_list(definitions) <- data do
      {:ok,
       Map.new(definitions, fn {key, kind, meta, clauses} -> {key, {kind, meta, clauses}} end)}
    else
      _ -> {:error, {:debug_info_unavailable, module}}
    end
  end

  @spec resolve_call(modules(), mfa(), list()) :: {:ok, call()} | {:error, reason()}
  def resolve_call(modules, {module, name, arity} = site, arguments) do
    with {:ok, definitions} <- fetch_definitions(modules, module, :unresolved_caller),
         {:ok, server, request} <- caller_call(definitions[{name, arity}], arguments) do
      {:ok, %{call_site: site, server: server, request: request}}
    end
  end

  @spec resolve_reply(modules(), call()) :: :ok | {:error, reason()}
  def resolve_reply(modules, %{server: server, request: request}) do
    with {:ok, definitions} <- fetch_definitions(modules, server, :unresolved_server) do
      FIFO.check(definitions, server, request)
    end
  end

  defp fetch_definitions(modules, module, reason) do
    case Map.fetch(modules, module) do
      {:ok, beam} -> read_definitions(module, beam)
      :error -> {:error, {reason, module}}
    end
  end

  defp caller_call({:def, _, clauses}, arguments) do
    case Enum.map(clauses, &normalize_clause/1) do
      [clause] ->
        direct_call(clause, arguments)

      [clause, {[{:var, 0}, {:var, 1}], [], {:tuple, [:error, reason]}}] when is_atom(reason) ->
        guarded_call(clause, arguments)

      _ ->
        {:error, :unsupported_call_site}
    end
  end

  defp caller_call(nil, _arguments), do: {:error, :call_site_not_found}
  defp caller_call(_definition, _arguments), do: {:error, :unsupported_call_site}

  defp direct_call({[{:var, 0}, {:var, 1}], [], body}, [id, input]) do
    extract_call(body, id, input)
  end

  defp direct_call(_clause, _arguments), do: {:error, :unsupported_call_site}

  defp guarded_call(
         {[{:var, 0}, {:var, 1}],
          [
            {:remote, :erlang, :andalso,
             [{:remote, :erlang, :is_integer, [var]}, {:remote, :erlang, :>=, [var, 0]}]}
          ], body},
         [id, input]
       )
       when var == {:var, 1} do
    if is_integer(input) and input >= 0,
      do: extract_call(body, id, input),
      else: {:error, :caller_does_not_issue_call}
  end

  defp guarded_call(_clause, _arguments), do: {:error, :unsupported_call_site}

  defp extract_call(
         {:remote, GenServer, :call,
          [server, {:tuple, [:check, {:var, 0}, {:var, 1}]}, :infinity]},
         id,
         input
       )
       when is_atom(server) and not is_nil(server) and is_integer(input) do
    {:ok, server, {:check, id, input}}
  end

  defp extract_call({:remote, GenServer, :call, [target | _]}, _, _) when not is_atom(target),
    do: {:error, :dynamic_server}

  defp extract_call(_body, _id, _input), do: {:error, :unsupported_call_site}

  @spec clauses(definitions(), {atom(), arity()}, :def | :defp) :: list() | nil
  def clauses(definitions, key, kind) do
    case definitions[key] do
      {^kind, _, clauses} -> Enum.map(clauses, &normalize_clause/1)
      _ -> nil
    end
  end

  # Alpha-normalize compiler-expanded variables per clause and distinguish
  # literal tuples from syntax. Alias expansion has already taken place.
  defp normalize_clause({_meta, args, guards, body}) do
    {nodes, _variables} = Enum.map_reduce([args, guards, body], %{}, &normalize/2)
    List.to_tuple(nodes)
  end

  defp normalize({{:., _, [module, name]}, _, args}, variables) do
    {[module, args], variables} = Enum.map_reduce([module, args], variables, &normalize/2)
    {{:remote, module, name, args}, variables}
  end

  defp normalize({name, meta, context}, variables)
       when is_atom(name) and is_list(meta) and is_atom(context) do
    key = {name, context, meta[:version], meta[:counter]}
    ordinal = Map.get(variables, key, map_size(variables))
    {{:var, ordinal}, Map.put(variables, key, ordinal)}
  end

  defp normalize({:{}, _, args}, variables) do
    {args, variables} = normalize(args, variables)
    {{:tuple, args}, variables}
  end

  defp normalize({name, meta, args}, variables)
       when is_atom(name) and is_list(meta) and is_list(args) do
    {args, variables} = normalize(args, variables)
    {{:form, name, args}, variables}
  end

  defp normalize(tuple, variables) when is_tuple(tuple) do
    {args, variables} = normalize(Tuple.to_list(tuple), variables)
    {{:tuple, args}, variables}
  end

  defp normalize(list, variables) when is_list(list),
    do: Enum.map_reduce(list, variables, &normalize/2)

  defp normalize(literal, variables), do: {literal, variables}
end
