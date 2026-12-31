set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace ReductionBounds.ConditionalWait.BeamDecoderProof

open Lynx (Term)
open Elixir.ReductionBounds.ConditionalWait.BeamDecoder

def atom := Term.atom
def bytes (data : Array UInt8) : Term :=
  .bitstring ⟨data⟩ 0 (Term.Bitstring.valid_aligned _)

theorem utf8ChunkPreservesPayload (payload debug : Term) :
    «remember/4» (bytes #[65, 116, 85, 56]) payload (atom "nil") debug =
      .ok (.tuple #[atom "ok", .tuple #[atom "utf8", payload], debug]) := by rfl

theorem latin1ChunkPreservesPayload (payload debug : Term) :
    «remember/4» (bytes #[65, 116, 111, 109]) payload (atom "nil") debug =
      .ok (.tuple #[atom "ok", .tuple #[atom "latin1", payload], debug]) := by rfl

theorem debugChunkPreservesPayload (payload atoms : Term) :
    «remember/4» (bytes #[68, 98, 103, 105]) payload atoms (atom "nil") =
      .ok (.tuple #[atom "ok", atoms, payload]) := by rfl

theorem rejectsDuplicateAtomTable (payload original debug : Term) :
    «remember/4» (bytes #[65, 116, 85, 56]) payload (.tuple #[atom "latin1", original]) debug =
      .ok (atom "error") := by rfl

theorem rejectsDuplicateDebugChunk (payload atoms : Term) (original : ByteArray) :
    «remember/4» (bytes #[68, 98, 103, 105]) payload atoms
      (.bitstring original 0 (Term.Bitstring.valid_aligned _)) = .ok (atom "error") := by rfl

theorem atomNameIsExactPrefix (input : ByteArray) (length : Nat) (within : length ≤ input.size) :
    «atom_name/2» (.integer length) (.bitstring input 0 (Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[atom "ok", .bitstring (input.extract 0 length) 0 (Term.Bitstring.valid_aligned _)]) := by
  have fits : (length : Int) ≤ (input.size : Int) := by omega
  have notNeg : ¬ (length : Int) < 0 := by omega
  open Erlang.erlang in
  simp [«atom_name/2», «byte_size/1», «binary_part/3», atom, fits, notNeg]

theorem rejectsShortAtomName (input : ByteArray) (length : Nat) (short : input.size < length) :
    «atom_name/2» (.integer length) (.bitstring input 0 (Term.Bitstring.valid_aligned _)) =
      .ok (atom "error") := by
  have exceeds : ¬ (length : Int) ≤ (input.size : Int) := by omega
  open Erlang.erlang in
  simp [«atom_name/2», «byte_size/1», atom, exceeds]

theorem acceptsLegacyAtomName :
    «first_atom/2» (atom "latin1") (bytes #[0, 0, 0, 1, 2, 97, 98]) =
      .ok (.tuple #[atom "ok", bytes #[97, 98]]) := by
  change «atom_name/2» (.integer 2) (bytes #[97, 98]) = _
  exact atomNameIsExactPrefix _ 2 (by decide)

theorem acceptsCompactAtomName :
    «first_atom/2» (atom "utf8") (bytes #[255, 255, 255, 255, 32, 97, 98]) =
      .ok (.tuple #[atom "ok", bytes #[97, 98]]) := by
  change «atom_name/2» (.integer 2) (bytes #[97, 98]) = _
  exact atomNameIsExactPrefix _ 2 (by decide)

theorem acceptsTwoByteCompactLength :
    «first_atom/2» (atom "utf8") (bytes #[255, 255, 255, 255, 8, 2, 97, 98]) =
      .ok (.tuple #[atom "ok", bytes #[97, 98]]) := by
  change «atom_name/2» (.integer 2) (bytes #[97, 98]) = _
  exact atomNameIsExactPrefix _ 2 (by decide)

theorem rejectsTruncatedAtomName :
    «first_atom/2» (atom "utf8") (bytes #[0, 0, 0, 1, 3, 97, 98]) =
      .ok (atom "error") := by
  change «atom_name/2» (.integer 3) (bytes #[97, 98]) = _
  exact rejectsShortAtomName _ 3 (by decide)

theorem rejectsBadContainerSize :
    «raw_chunks/1» (bytes #[70, 79, 82, 49, 0, 0, 0, 20, 66, 69, 65, 77]) =
      .ok (atom "error") := by rfl

theorem rejectsTruncatedChunk :
    «chunks/3» (bytes #[68, 98, 103, 105, 0, 0, 0, 4, 131]) (atom "nil") (atom "nil") =
      .ok (atom "error") := by
  rw [«chunks/3».eq_def]
  rfl

theorem extractsChunkPayloadWithoutPadding :
    «chunks/3» (bytes #[68, 98, 103, 105, 0, 0, 0, 1, 131, 0, 0, 0])
      (.tuple #[atom "utf8", bytes #[1]]) (atom "nil") =
        .ok (.tuple #[atom "ok", .tuple #[atom "utf8", bytes #[1]], bytes #[131]]) := by
  rw [«chunks/3».eq_def]
  change «chunks/3» (bytes #[]) (.tuple #[atom "utf8", bytes #[1]]) (bytes #[131]) = _
  rw [«chunks/3».eq_def]
  rfl

theorem extractsFramedChunks :
    «raw_chunks/1» (bytes #[70, 79, 82, 49, 0, 0, 0, 32, 66, 69, 65, 77,
      65, 116, 85, 56, 0, 0, 0, 7, 0, 0, 0, 1, 2, 97, 98, 0,
      68, 98, 103, 105, 0, 0, 0, 1, 131, 0, 0, 0]) =
      .ok (.tuple #[atom "ok", .tuple #[atom "utf8", bytes #[0, 0, 0, 1, 2, 97, 98]],
        bytes #[131]]) := by
  change «chunks/3» (bytes #[65, 116, 85, 56, 0, 0, 0, 7, 0, 0, 0, 1, 2, 97, 98, 0,
    68, 98, 103, 105, 0, 0, 0, 1, 131, 0, 0, 0]) (atom "nil") (atom "nil") = _
  rw [«chunks/3».eq_def]
  change «chunks/3» (bytes #[68, 98, 103, 105, 0, 0, 0, 1, 131, 0, 0, 0])
    (.tuple #[atom "utf8", bytes #[0, 0, 0, 1, 2, 97, 98]]) (atom "nil") = _
  rw [«chunks/3».eq_def]
  change «chunks/3» (bytes #[]) (.tuple #[atom "utf8", bytes #[0, 0, 0, 1, 2, 97, 98]]) (bytes #[131]) = _
  rw [«chunks/3».eq_def]
  rfl

def debugPayload (name : String) (defs : Term) : Term :=
  .tuple #[atom "debug_info_v1", atom "elixir_erl", .tuple #[atom "elixir_v1",
    .map [(atom "module", atom name), (atom "definitions", defs)], .nil]]

theorem rejectsWrongDebugModule (defs : Term) :
    «decoded_definitions/2» (debugPayload "Elixir.Other" defs) (atom "Elixir.Requested") =
      .ok (atom "error") := by rfl

theorem usesDefinitionsOfMatchingDebugModule (defs : Term) :
    «decoded_definitions/2» (debugPayload "Elixir.Requested" defs) (atom "Elixir.Requested") =
      «definition_map/2» defs (.map []) := by rfl

def definitionKey (name : String) (arity : Int) := Term.tuple #[atom name, .integer arity]

def supportedKind (kind : Term) : Term :=
  Term.isMember kind [atom "def", atom "defp", atom "defmacro", atom "defmacrop"]

theorem definitionPreservesPayload (name : String) (arity : Int) (kind : Term)
    (metadata clauses : List Term) (rest : Term) (known : List (Term × Term))
    (nonnegative : 0 ≤ arity) (bounded : arity ≤ 255) (supported : supportedKind kind = atom "true")
    (fresh : Term.mapLookup known (definitionKey name arity) = none) :
    «definition_map/2» (.cons (.tuple #[definitionKey name arity, kind, .list metadata, .list clauses]) rest)
      (.map known) =
    «definition_map/2» rest
      (.map (Term.mapPut (definitionKey name arity) (.tuple #[kind, .list metadata, .list clauses]) known)) := by
  rw [«definition_map/2».eq_def]
  simp only [definitionKey, atom] at fresh
  simp only [supportedKind, atom] at supported
  open Erlang.erlang in
  simp [definitionKey, atom, «is_map_key/2», «length/1_list», Lynx.Except.andAlso,
    Lynx.Except.guard, Erlang.maps.«put/3», nonnegative, bounded, supported]
  erw [fresh]
  rfl

theorem rejectsDuplicateDefinition (name : String) (arity : Int) (kind : Term)
    (metadata clauses : List Term) (rest : Term) (known : List (Term × Term))
    (nonnegative : 0 ≤ arity) (bounded : arity ≤ 255) (supported : supportedKind kind = atom "true")
    (duplicate : Term.mapLookup known (definitionKey name arity) = some previous) :
    «definition_map/2» (.cons (.tuple #[definitionKey name arity, kind, .list metadata, .list clauses]) rest)
      (.map known) = .ok (atom "error") := by
  rw [«definition_map/2».eq_def]
  simp only [definitionKey, atom] at duplicate
  simp only [supportedKind, atom] at supported
  open Erlang.erlang in
  simp [definitionKey, atom, «is_map_key/2», «length/1_list», Lynx.Except.andAlso,
    Lynx.Except.guard, Erlang.maps.«put/3», nonnegative, bounded, supported]
  erw [duplicate]
  rfl

/-- A proper compiler definition list with distinct, admissible keys.
The relation computes the map by retaining each original kind and both lists. -/
inductive DefinitionSteps : Term → List (Term × Term) → List (Term × Term) → Prop where
  | empty (known) : DefinitionSteps .nil known known
  | cons {rest known result name arity kind metadata clauses}
      (nonnegative : 0 ≤ arity) (bounded : arity ≤ 255) (supported : supportedKind kind = atom "true")
      (fresh : Term.mapLookup known (definitionKey name arity) = none)
      (remaining : DefinitionSteps rest
        (Term.mapPut (definitionKey name arity) (.tuple #[kind, .list metadata, .list clauses]) known)
        result) :
      DefinitionSteps (.cons (.tuple #[definitionKey name arity, kind, .list metadata, .list clauses]) rest)
        known result

theorem definitionMapExact (steps : DefinitionSteps input known result) :
    «definition_map/2» input (.map known) = .ok (.tuple #[atom "ok", .map result]) := by
  induction steps with
  | empty => rw [«definition_map/2».eq_def]; rfl
  | cons nonnegative bounded supported fresh _ ih =>
    rw [definitionPreservesPayload _ _ _ _ _ _ _ nonnegative bounded supported fresh, ih]

end ReductionBounds.ConditionalWait.BeamDecoderProof
