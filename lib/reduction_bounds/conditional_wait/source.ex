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
        {key, normalize_clauses(clauses)}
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
  def resolve_call(modules, {module, _, _} = site, arguments) do
    with {:ok, definitions} <- caller_definitions(modules, module) do
      resolve_decoded_call(definitions, site, arguments)
    end
  end

  @spec caller_definitions(modules(), module()) :: {:ok, definitions()} | {:error, reason()}
  def caller_definitions(modules, module) do
    fetch_definitions(modules, module, :unresolved_caller)
  end

  # Keep the decoded-definition boundary available to the production proof.
  @spec resolve_decoded_call(definitions(), mfa(), list()) :: {:ok, call()} | {:error, reason()}
  def resolve_decoded_call(definitions, {_, name, arity} = site, arguments) do
    definition = :maps.get({name, arity}, definitions, nil)

    with {:ok, server, request} <- caller_call(definition, arguments) do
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
    case normalize_clauses(clauses) do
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
      {^kind, _, clauses} -> normalize_clauses(clauses)
      _ -> nil
    end
  end

  defp normalize_clauses([]), do: []

  defp normalize_clauses([clause | rest]),
    do: [normalize_clause(clause) | normalize_clauses(rest)]

  # Alpha-normalize compiler-expanded variables per clause and distinguish
  # literal tuples from syntax. Alias expansion has already taken place.
  defp normalize_clause({_meta, args, guards, body}) do
    {nodes, _variables} = normalize_list([args, guards, body], %{})
    List.to_tuple(nodes)
  end

  defp normalize({{:., _, [module, name]}, _, args}, variables) do
    {[module, args], variables} = normalize_list([module, args], variables)
    {{:remote, module, name, args}, variables}
  end

  defp normalize({name, meta, context}, variables)
       when is_atom(name) and is_list(meta) and is_atom(context) do
    key = {name, context, metadata(meta, :version), metadata(meta, :counter)}
    ordinal = :maps.get(key, variables, map_size(variables))
    {{:var, ordinal}, :maps.put(key, ordinal, variables)}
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
    do: normalize_list(list, variables)

  defp normalize(literal, variables), do: {literal, variables}

  # Walk proper compiler AST lists in order without protocol dispatch.
  defp normalize_list([], variables), do: {[], variables}

  defp normalize_list([head | tail], variables) do
    {head, variables} = normalize(head, variables)
    {tail, variables} = normalize_list(tail, variables)
    {[head | tail], variables}
  end

  defp metadata([{key, value} | _], key), do: value
  defp metadata([_ | tail], key), do: metadata(tail, key)
  defp metadata([], _key), do: nil
end
