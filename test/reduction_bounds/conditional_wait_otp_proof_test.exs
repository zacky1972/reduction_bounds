defmodule ReductionBounds.ConditionalWaitOTPProofTest do
  use ExUnit.Case, async: true

  alias ReductionBounds.ConditionalWait.Source
  alias ReductionBounds.Fixtures.OneSlotFIFO.Service
  alias ReductionBounds.{TestFixtures, Translation, Verification}

  @moduletag :lean
  @moduletag timeout: 300_000
  @fixture Path.expand("../fixtures/one_slot_fifo.ex", __DIR__)
  @model Path.expand("../../lean/conditional_wait.lean", __DIR__)
  @runtime Path.expand("../../lean/conditional_wait_otp.lean", __DIR__)
  @callbacks Path.expand("../../lean/conditional_wait_otp_callbacks.lean", __DIR__)

  test "the accepted fixture callbacks refine the FIFO session and preserve the original reply" do
    beams = TestFixtures.one_slot_fifo_beams()

    assert {:ok, modules} = Source.read_modules(beams)

    assert :ok =
             Source.resolve_reply(modules, %{server: Service, request: {:check, :target, 7}})

    binary = Map.fetch!(modules, Service)

    assert {:ok, {Service, [debug_info: {:debug_info_v1, backend, data}]}} =
             :beam_lib.chunks(binary, [:debug_info])

    assert {:ok, core} = backend.debug_info(:core_v1, Service, data, [])

    model = Translation.from_file!(@model)
    <<"import Std\n", statements::binary>> = model.source
    model = %{model | source: statements, span: {2, 1}}

    translation =
      Translation.new(
        postludes: [model, Translation.from_file!(@runtime), Translation.from_file!(@callbacks)]
      )
      |> Translation.add({@fixture, specialize_observation_map(core)})
      |> Translation.translate(Service, handle_call: 3)

    reports = Verification.verify!(translation, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, limit: :infinity)
    assert Enum.any?(reports, &match?(%{module: "Erlang.postlude", status: :ok}, &1))
  end

  # Only the observation of queued IDs uses Enum. Its input is the proper list
  # returned by :queue.to_list/1, so the single map call can use :lists.map/2
  # with the same function and elements. Erlang takes the function first.
  # The tested BEAM is untouched.
  defp specialize_observation_map(core) do
    definitions = :cerl.module_defs(core)

    rewritten =
      Enum.map(definitions, fn {name, body} = definition ->
        if :cerl.var_name(name) == {:enter, 2} do
          assert 1 == :cerl_trees.fold(&count_observation_maps/2, 0, body)

          {name,
           :cerl_trees.map(
             fn node ->
               if observation_map?(node) do
                 [items, function] = :cerl.call_args(node)

                 :cerl.update_c_call(
                   node,
                   :cerl.c_atom(:lists),
                   :cerl.call_name(node),
                   [function, items]
                 )
               else
                 node
               end
             end,
             body
           )}
        else
          definition
        end
      end)

    :cerl.update_c_module(
      core,
      :cerl.module_name(core),
      :cerl.module_exports(core),
      :cerl.module_attrs(core),
      rewritten
    )
  end

  defp count_observation_maps(node, count) do
    if observation_map?(node), do: count + 1, else: count
  end

  defp observation_map?(node) do
    :cerl.type(node) == :call and
      :cerl.is_c_atom(:cerl.call_module(node)) and :cerl.atom_val(:cerl.call_module(node)) == Enum and
      :cerl.is_c_atom(:cerl.call_name(node)) and :cerl.atom_val(:cerl.call_name(node)) == :map and
      :cerl.call_arity(node) == 2
  end
end
