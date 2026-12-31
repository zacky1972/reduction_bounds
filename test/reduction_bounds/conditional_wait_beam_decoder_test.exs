defmodule ReductionBounds.ConditionalWaitBeamDecoderTest do
  use ExUnit.Case, async: true

  import Lynx.Lean

  alias ReductionBounds.ConditionalWait.BeamDecoder
  alias ReductionBounds.{TestFixtures, Translation, Verification}

  @proof Path.expand("../../lean/conditional_wait_beam_decoder.lean", __DIR__)

  @tag :lean
  @tag timeout: 300_000
  test "the compiled decoder selects and validates binary and definition inputs" do
    translation =
      Translation.new(
        postludes: [Translation.from_file!(@proof)],
        termination_suffixes: %{
          {BeamDecoder, :chunks, 3} => ~LEAN"partial_fixpoint",
          {BeamDecoder, :definition_map, 2} => ~LEAN"partial_fixpoint"
        }
      )
      |> Translation.translate(BeamDecoder, raw_chunks: 1, first_atom: 2, decoded_definitions: 2)

    reports = Verification.verify!(translation, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, limit: :infinity)
    assert Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))
  end

  test "plain and gzipped compiler BEAMs agree with OTP for both caller and service" do
    [_, caller, service] = TestFixtures.one_slot_fifo_beams()

    for beam <- [caller, service], bytes <- [beam, :zlib.gzip(beam)] do
      module = Keyword.fetch!(:beam_lib.info(bytes), :module)

      assert {:ok, {^module, [debug_info: {:debug_info_v1, :elixir_erl, {:elixir_v1, data, _}}]}} =
               :beam_lib.chunks(bytes, [:debug_info])

      assert BeamDecoder.module(bytes) == {:ok, module}

      assert BeamDecoder.definitions(bytes, module) ==
               {:ok,
                Map.new(data.definitions, fn {key, kind, meta, body} ->
                  {key, {kind, meta, body}}
                end)}
    end
  end

  test "invalid containers and debug definitions return explicit errors" do
    [_, beam, _] = TestFixtures.one_slot_fifo_beams()
    {:ok, module, chunks} = :beam_lib.all_chunks(beam)
    unavailable = {:error, {:debug_info_unavailable, module}}

    for bytes <- [<<>>, <<31, 139, 0>>, binary_part(beam, 0, 12)] do
      assert BeamDecoder.module(bytes) == {:error, :unreadable_beam}
      assert BeamDecoder.definitions(bytes, module) == unavailable
    end

    {atom_table, _} = Enum.find(chunks, fn {tag, _} -> tag in [~c"Atom", ~c"AtU8"] end)
    {:ok, duplicate_atoms} = :beam_lib.build_module(chunks ++ [{atom_table, <<>>}])
    assert BeamDecoder.module(duplicate_atoms) == {:error, :unreadable_beam}

    {:ok, duplicate_debug} = :beam_lib.build_module(chunks ++ [{~c"Dbgi", <<>>}])
    assert BeamDecoder.definitions(duplicate_debug, module) == unavailable

    for debug <- [
          <<0, 8, "des3_cbc">>,
          <<131, 0>>,
          payload(module, []) <> <<0>>,
          payload(:other_module, []),
          payload(module, [:malformed]),
          payload(module, [{{:foo, 0}, :def, [], []}, {{:foo, 0}, :def, [], []}])
        ] do
      {:ok, invalid} =
        :beam_lib.build_module(List.keyreplace(chunks, ~c"Dbgi", 0, {~c"Dbgi", debug}))

      assert BeamDecoder.definitions(invalid, module) == unavailable
    end
  end

  defp payload(module, defs),
    do:
      :erlang.term_to_binary(
        {:debug_info_v1, :elixir_erl, {:elixir_v1, %{module: module, definitions: defs}, []}}
      )
end
