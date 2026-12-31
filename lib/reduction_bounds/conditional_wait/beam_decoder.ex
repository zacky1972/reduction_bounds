defmodule ReductionBounds.ConditionalWait.BeamDecoder do
  @moduledoc false

  alias ReductionBounds.ConditionalWait.Source

  @spec module(binary()) :: {:ok, module()} | {:error, :unreadable_beam}
  def module(beam) do
    with {:ok, {encoding, atoms}, _debug} <- read(beam),
         {:ok, module} <- module_atom(encoding, atoms) do
      {:ok, module}
    else
      :error -> {:error, :unreadable_beam}
    end
  end

  @spec definitions(binary(), module()) ::
          {:ok, Source.definitions()} | {:error, {:debug_info_unavailable, module()}}
  def definitions(beam, expected_module) do
    with {:ok, {encoding, atoms}, <<131, _::binary>> = debug} <- read(beam),
         {:ok, ^expected_module} <- module_atom(encoding, atoms),
         {:ok, payload} <- external_term(debug),
         {:ok, definitions} <- decoded_definitions(payload, expected_module) do
      {:ok, definitions}
    else
      _ -> {:error, {:debug_info_unavailable, expected_module}}
    end
  end

  # Only the envelope and ETF boundaries call OTP codecs. This code never
  # interprets binary input as a path or delegates to a debug-info backend.
  defp read(<<31, 139, _::binary>> = gzip) do
    case gunzip(gzip) do
      {:ok, beam} -> raw_chunks(beam)
      :error -> :error
    end
  end

  defp read(beam), do: raw_chunks(beam)

  defp gunzip(gzip) do
    {:ok, :zlib.gunzip(gzip)}
  rescue
    ArgumentError -> :error
    ErlangError -> :error
  end

  defp external_term(debug) do
    case :erlang.binary_to_term(debug, [:used]) do
      {term, used} when used == byte_size(debug) -> {:ok, term}
      _ -> :error
    end
  rescue
    ArgumentError -> :error
  end

  defp module_atom(encoding, data) do
    with {:ok, name} <- first_atom(encoding, data) do
      {:ok, :erlang.binary_to_atom(name, encoding)}
    end
  rescue
    ArgumentError -> :error
    SystemLimitError -> :error
  end

  defp raw_chunks(<<"FOR1", size::32, "BEAM", body::binary>>) when size == byte_size(body) + 4,
    do: chunks(body, nil, nil)

  defp raw_chunks(_), do: :error

  defp chunks(<<>>, {_encoding, _atoms} = entry, debug), do: {:ok, entry, debug}

  defp chunks(<<tag::binary-size(4), size::32, data::binary>>, atoms, debug) do
    padding = rem(4 - rem(size, 4), 4)

    case data do
      <<payload::binary-size(^size), _padding::binary-size(^padding), tail::binary>> ->
        case remember(tag, payload, atoms, debug) do
          {:ok, next_atoms, next_debug} -> chunks(tail, next_atoms, next_debug)
          :error -> :error
        end

      _ ->
        :error
    end
  end

  defp chunks(_, _, _), do: :error

  defp remember("Atom", payload, nil, debug), do: {:ok, {:latin1, payload}, debug}
  defp remember("AtU8", payload, nil, debug), do: {:ok, {:utf8, payload}, debug}
  defp remember("Dbgi", payload, atoms, nil), do: {:ok, atoms, payload}
  defp remember("Atom", _, _, _), do: :error
  defp remember("AtU8", _, _, _), do: :error
  defp remember("Dbgi", _, _, _), do: :error
  defp remember(_, _, atoms, debug), do: {:ok, atoms, debug}

  defp first_atom(:utf8, <<count::32-signed, length::4, 0::1, _tag::3, data::binary>>)
       when count < 0,
       do: atom_name(length, data)

  defp first_atom(:utf8, <<count::32-signed, high::3, 0::1, 1::1, _tag::3, low, data::binary>>)
       when count < 0,
       do: atom_name(high * 256 + low, data)

  defp first_atom(_, <<count::32-signed, length, data::binary>>) when count > 0,
    do: atom_name(length, data)

  defp first_atom(_, _), do: :error

  defp atom_name(length, data) when length <= byte_size(data),
    do: {:ok, :erlang.binary_part(data, 0, length)}

  defp atom_name(_, _), do: :error

  defp decoded_definitions(
         {:debug_info_v1, :elixir_erl, {:elixir_v1, %{module: module, definitions: defs}, _}},
         module
       ),
       do: definition_map(defs, %{})

  defp decoded_definitions(_, _), do: :error

  # length/1 fails its guard on an improper list.
  defguardp compiler_definition?(name, arity, kind, meta, clauses)
            when is_atom(name) and is_integer(arity) and arity in 0..255 and
                   kind in [:def, :defp, :defmacro, :defmacrop] and
                   is_integer(length(meta)) and is_integer(length(clauses))

  defp definition_map([], decoded), do: {:ok, decoded}

  defp definition_map([{{name, arity} = key, kind, meta, clauses} | rest], decoded)
       when compiler_definition?(name, arity, kind, meta, clauses) and
              not is_map_key(decoded, key),
       do: definition_map(rest, :maps.put(key, {kind, meta, clauses}, decoded))

  defp definition_map(_, _), do: :error
end
