defmodule ReductionBounds.Translation do
  @moduledoc false

  # Proof blocks belong to ReductionBounds, not to Lynx's Core translator.
  defstruct [:core, postludes: []]

  @type t :: %__MODULE__{core: %Lynx.Translation{}, postludes: [Lynx.Lean.t()]}

  @spec new(keyword()) :: t()
  def new(opts \\ []) do
    {postludes, opts} = Keyword.pop(opts, :postludes, [])
    %__MODULE__{core: Lynx.Translation.new(opts), postludes: postludes}
  end

  @spec add(t(), binary() | {String.t(), term()}) :: t()
  def add(input, beam), do: %{input | core: Lynx.Translation.add(input.core, beam)}

  @spec translate(t(), module(), [{atom(), non_neg_integer()}]) :: t()
  def translate(input, module, functions),
    do: %{input | core: Lynx.Translation.translate(input.core, module, functions)}

  @spec assemble(t()) :: [map()]
  def assemble(input) do
    files = Lynx.Translation.assemble(input.core)

    case input.postludes do
      [] ->
        files

      [first | _] = blocks ->
        header = %Lynx.Lean{
          source: "module\n\n@[expose] public section\n",
          file: first.file,
          span: 1,
          indentation: 0
        }

        files ++
          [
            %{
              "module" => "Erlang.postlude",
              "file" => first.file,
              "imports" => Enum.map(files, & &1["module"]),
              "contents" => [],
              "preludes" => Enum.map([header | blocks], &block/1)
            }
          ]
    end
  end

  @spec from_file!(Path.t()) :: Lynx.Lean.t()
  def from_file!(path) do
    path = Path.expand(path)
    %Lynx.Lean{source: File.read!(path), file: path, span: {1, 1}, indentation: 0}
  end

  defp block(source) do
    %{
      "source" => source.source,
      "file" => source.file,
      "span" => if(is_tuple(source.span), do: Tuple.to_list(source.span), else: [source.span]),
      "indentation" => source.indentation
    }
  end
end
