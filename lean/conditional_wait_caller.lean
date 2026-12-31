set_option warningAsError true
set_option maxRecDepth 4096

namespace ReductionBounds.ConditionalWait.Caller

open Lynx (Term)
open Elixir.ReductionBounds.ConditionalWait.Source

def atom := Term.atom
def tuple (fields : List Term) : Term := .tuple fields.toArray
def list := Term.list

def rawVar (name context : String) (metadata : List Term) : Term :=
  tuple [atom name, list metadata, atom context]

def field (key : String) (value : Term) : Term := tuple [atom key, value]

def rawRemote (receiver : Term) (name : String) (args : List Term) : Term :=
  tuple [tuple [atom ".", .nil, list [receiver, atom name]], .nil, list args]

def rawTuple (fields : List Term) : Term := tuple [atom "{}", .nil, list fields]

def rawBody (target id input timeout : Term) : Term :=
  rawRemote (atom "Elixir.GenServer") "call" [target, rawTuple [atom "check", id, input], timeout]

def rawClause (id input : Term) (guards : List Term) (body : Term) : Term :=
  tuple [.nil, list [id, input], list guards, body]

def guardExpr (input : Term) : Term :=
  rawRemote (atom "erlang") "andalso"
    [rawRemote (atom "erlang") "is_integer" [input], rawRemote (atom "erlang") ">=" [input, .integer 0]]

def definition (clauses : List Term) : Term := tuple [atom "def", .nil, list clauses]
def site : Term := tuple [atom "Elixir.Caller", atom "check", .integer 2]
def definitions (clauses : List Term) : Term :=
  .map [(tuple [atom "check", .integer 2], definition clauses)]

def error (reason : String) : Term := tuple [atom "error", atom reason]
def accepted (server id input : Term) : Term :=
  tuple [atom "ok", .map [(atom "call_site", site), (atom "server", server),
    (atom "request", tuple [atom "check", id, input])]]

def pair (value state : Term) : Term := tuple [value, state]

theorem normalizeAtom (value : String) (state : Term) :
    «normalize/2» (atom value) state = .ok (pair (atom value) state) := by
  rw [«normalize/2».eq_def]
  rfl

theorem normalizeNil (state : Term) :
    «normalize/2» .nil state = .ok (pair .nil state) := by
  rw [«normalize/2».eq_def]
  change «normalize_list/2» .nil state = _
  rw [«normalize_list/2».eq_def]
  rfl

theorem normalizeListNil (state : Term) :
    «normalize_list/2» .nil state = .ok (pair .nil state) := by
  rw [«normalize_list/2».eq_def]
  rfl

theorem normalizeListCons {head tail state a b state' state'' : Term}
    (h : «normalize/2» head state = .ok (pair a state'))
    (t : «normalize_list/2» tail state' = .ok (pair b state'')) :
    «normalize_list/2» (.cons head tail) state = .ok (pair (.cons a b) state'') := by
  rw [«normalize_list/2».eq_def]
  simp only [h, pair, tuple]
  change (do
    let right ← «normalize_list/2» tail state'
    match right with
    | .tuple ⟨[bt, final]⟩ => pure (pair (.cons a bt) final)
    | other => .error (.error (tuple [atom "badmatch", other]))) = _
  rw [t]
  rfl

theorem normalizeInt (value : Int) (state : Term) :
    «normalize/2» (.integer value) state = .ok (pair (.integer value) state) := by
  rw [«normalize/2».eq_def]
  rfl

private theorem properList (values : List Term) :
    Erlang.erlang.«is_list/1» (list values) = .ok (atom "true") := by
  cases values <;> rfl

theorem normalizeProperList (values : List Term) (state : Term) :
    «normalize/2» (list values) state = «normalize_list/2» (list values) state := by
  cases values with
  | nil =>
    change «normalize/2» .nil state = «normalize_list/2» .nil state
    rw [normalizeNil, normalizeListNil]
  | cons head tail =>
    rw [«normalize/2».eq_def]
    change Lynx.Except.guard (Erlang.erlang.«is_list/1» (list (head :: tail)))
      (fun _ => «normalize_list/2» (list (head :: tail)) state) (fun _ => _) = _
    rw [properList]
    rfl

/-- Compiler metadata is a keyword list. The first binding supplies the field,
    so ignored entries such as line information cannot change the key. -/
def metadataValue (key : String) : List (String × Term) → Term
  | [] => atom "nil"
  | (name, value) :: rest => if key = name then value else metadataValue key rest

theorem metadataExact (key : String) (annotations : List (String × Term)) :
    «metadata/2» (list (annotations.map fun (name, value) => field name value)) (atom key) =
      .ok (metadataValue key annotations) := by
  induction annotations with
  | nil =>
    rw [«metadata/2».eq_def]
    rfl
  | cons entry rest ih =>
    rcases entry with ⟨name, value⟩
    rw [«metadata/2».eq_def]
    change Lynx.Except.guard (Erlang.erlang.«=:=/2» (atom key) (atom name))
      (fun _ => pure value) (fun _ => «metadata/2»
        (list (rest.map fun (name, value) => field name value)) (atom key)) = _
    by_cases same : key = name
    · subst name
      have hit : Erlang.erlang.«=:=/2» (atom key) (atom key) = .ok Term.true := by
        simp [Erlang.erlang.«=:=/2», atom, Term.true]
      rw [hit]
      simp [metadataValue]
    · have miss : Erlang.erlang.«=:=/2» (atom key) (atom name) = .ok Term.false := by
        simp [Erlang.erlang.«=:=/2», atom, Term.false, same]
      rw [miss]
      simpa [metadataValue, Lynx.Except.guard, same] using ih

theorem normalizeVariable {name context : String} {annotations : List Term}
    {version counter ordinal : Term} {entries : List (Term × Term)}
    (hv : «metadata/2» (list annotations) (atom "version") = .ok version)
    (hc : «metadata/2» (list annotations) (atom "counter") = .ok counter)
    (hordinal : (match Term.getMapKeys [tuple [atom name, atom context, version, counter]]
        (.map entries) with
      | [value] => value
      | _ => .integer ((entries.map Prod.fst).eraseDupsBy
          (fun a b => Term.equalExact (Term.fuel a b) a b)).length) = ordinal) :
    «normalize/2» (rawVar name context annotations) (.map entries) =
      .ok (pair (tuple [atom "var", ordinal])
        (.map (Term.mapPut (tuple [atom name, atom context, version, counter]) ordinal entries))) := by
  rw [«normalize/2».eq_def]
  simp only [rawVar, tuple, list, atom] at hv hc ⊢
  change Lynx.Except.guard
    (Lynx.Except.andAlso (Erlang.erlang.«is_atom/1» (.atom name))
      (Lynx.Except.andAlso (Erlang.erlang.«is_list/1» (list annotations))
        (Erlang.erlang.«is_atom/1» (.atom context)))) _ _ = _
  rw [properList]
  simp only [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, Lynx.Except.guard,
    atom] at hv hc ⊢
  rw [hv]
  simp only [pure, bind, Except.bind]
  rw [hc]
  simp only [Erlang.erlang.«map_size/1»]
  simp only [tuple, atom, Erlang.maps.«put/3»] at hordinal ⊢
  simp only [Except.pure]
  generalize Term.getMapKeys [Term.tuple #[Term.atom name, Term.atom context, version, counter]]
    (.map entries) = values at hordinal ⊢
  rcases values with _ | ⟨value, _ | ⟨other, rest⟩⟩ <;> simp_all [pair, tuple]

/-- A repeated compiler identity reuses its ordinal. Updating this key leaves
    the lookup of every exactly distinct compiler identity intact. -/
theorem reuseBinding {name context : String} {annotations : List (String × Term)}
    {ordinal : Term} {entries : List (Term × Term)}
    (same : Term.getMapKeys [tuple [atom name, atom context, metadataValue "version" annotations,
      metadataValue "counter" annotations]] (.map entries) = [ordinal]) :
    «normalize/2» (rawVar name context (annotations.map fun (key, value) => field key value))
      (.map entries) = .ok (let key := tuple [atom name, atom context,
        metadataValue "version" annotations, metadataValue "counter" annotations]
        pair (tuple [atom "var", ordinal]) (.map (Term.mapPut key ordinal entries))) := by
  dsimp only
  apply normalizeVariable (metadataExact "version" annotations) (metadataExact "counter" annotations)
  rw [same]

theorem otherBindingIntact (entries : List (Term × Term)) (key other ordinal : Term)
    (distinct : Term.compareExact (Term.fuel other key) other key ≠ .eq) :
    Term.mapLookup (Term.mapPut key ordinal entries) other = Term.mapLookup entries other := by
  rw [Term.mapLookup_mapPut, ite_eq_right distinct]


inductive ClausesInOrder : List Term → List Term → Prop where
  | nil : ClausesInOrder [] []
  | cons : «normalize_clause/1» raw = .ok normalized →
      ClausesInOrder rest normalizedRest → ClausesInOrder (raw :: rest) (normalized :: normalizedRest)

theorem normalizeClausesInOrder {raw normalized : List Term}
    (h : ClausesInOrder raw normalized) :
    «normalize_clauses/1» (list raw) = .ok (list normalized) := by
  induction h with
  | nil =>
    rw [«normalize_clauses/1».eq_def]
    rfl
  | cons head _ tail =>
    rw [«normalize_clauses/1».eq_def]
    simp only [list, Term.list, head]
    change (do
      let rest ← «normalize_clauses/1» _
      pure (Term.cons _ rest)) = _
    simp only [list] at tail
    rw [tail]
    rfl

def ordinal (index : Int) : Term := tuple [atom "var", .integer index]
def bindings : Term := list [ordinal 0, ordinal 1]
def remote (receiver : String) (name : String) (args : List Term) : Term :=
  tuple [atom "remote", atom receiver, atom name, list args]
def normalizedBody (target timeout : Term) : Term :=
  tuple [atom "remote", atom "Elixir.GenServer", atom "call",
    list [target, tuple [atom "tuple", list [atom "check", ordinal 0, ordinal 1]], timeout]]
def normalizedGuard : Term :=
  remote "erlang" "andalso"
    [remote "erlang" "is_integer" [ordinal 1], remote "erlang" ">=" [ordinal 1, .integer 0]]
def directClause (body : Term) : Term := tuple [bindings, .nil, body]
def guardedClause (body : Term) : Term := tuple [bindings, list [normalizedGuard], body]
def fallbackClause (reason : String) : Term :=
  directClause (tuple [atom "tuple", list [atom "error", atom reason]])

private theorem selectDirect {raw body arguments : Term}
    (h : «normalize_clauses/1» raw = .ok (list [directClause body])) :
    «caller_call/2» (tuple [atom "def", .nil, raw]) arguments =
      «direct_call/2» (directClause body) arguments := by
  unfold «caller_call/2»
  simp only [tuple, atom] at h ⊢
  rw [h]
  rfl

private theorem selectGuarded {raw body arguments : Term} {reason : String}
    (h : «normalize_clauses/1» raw = .ok (list [guardedClause body, fallbackClause reason])) :
    «caller_call/2» (tuple [atom "def", .nil, raw]) arguments =
      «guarded_call/2» (guardedClause body) arguments := by
  unfold «caller_call/2»
  simp only [tuple, atom] at h ⊢
  rw [h]
  rfl

private def reportValue (caller name : String) (arity : Int) : Term → Term
  | .tuple ⟨[.atom "ok", server, request]⟩ => tuple [atom "ok", .map
      [(atom "call_site", tuple [atom caller, atom name, .integer arity]),
        (atom "server", server), (atom "request", request)]]
  | value => value

private theorem lookupCall {entries : List (Term × Term)} {caller name : String}
    {arity : Int} {args raw value : Term}
    (lookup : Term.getMapKeys [tuple [atom name, .integer arity]] (.map entries) = [raw])
    (call : «caller_call/2» raw args = .ok value) :
    «resolve_decoded_call/3» (.map entries) (tuple [atom caller, atom name, .integer arity]) args =
      .ok (reportValue caller name arity value) := by
  unfold «resolve_decoded_call/3»
  simp only [tuple, atom] at lookup call ⊢
  simp only [pure, bind, Except.bind, Except.pure]
  rw [lookup]
  dsimp only
  rw [call]
  change (match value with
    | .tuple ⟨[.atom "ok", server, request]⟩ =>
      Except.ok (ε := Lynx.Exception) (tuple [atom "ok", .map [(atom "call_site", tuple [atom caller, atom name, .integer arity]),
        (atom "server", server), (atom "request", request)]])
    | value => Except.ok value) = _
  unfold reportValue
  split <;> rfl

theorem genericTarget {server : String} (named : server ≠ "nil") (id : Term) (input : Int) :
    «extract_call/3» (normalizedBody (atom server) (atom "infinity")) id (.integer input) =
      .ok (tuple [atom "ok", atom server, tuple [atom "check", id, .integer input]]) := by
  unfold «extract_call/3»
  have check : Erlang.erlang.«==/2» (atom server) (atom "nil") = .ok (atom "false") := by
    simp [Erlang.erlang.«==/2», atom, named, Term.false]
  simp only [normalizedBody, tuple, atom, list, Term.list, ordinal]
  change Lynx.Except.guard
    (Lynx.Except.andAlso (Erlang.erlang.«is_atom/1» (atom server)) (do
      let equal ← Erlang.erlang.«==/2» (atom server) (atom "nil")
      Lynx.Except.andAlso (Erlang.erlang.«not/1» equal)
        (Erlang.erlang.«is_integer/1» (.integer input)))) _ _ = _
  rw [check]
  rfl

private theorem guardInteger (input : Int) :
    Erlang.erlang.«>=/2» (.integer input) (.integer 0) =
      .ok (if 0 ≤ input then atom "true" else atom "false") := by
  rw [Erlang.erlang.«>=/2», Term.compare_integers]
  simp only [Int.isGE_compare, atom, Term.true, Term.false]


theorem resolveDirect {definitions : List (Term × Term)} {caller name server : String}
    {raw : Term} {id : Term} {input : Int} (named : server ≠ "nil")
    (lookup : Term.getMapKeys [tuple [atom name, .integer 2]] (.map definitions) =
      [tuple [atom "def", .nil, raw]])
    (normalized : «normalize_clauses/1» raw = .ok
      (list [directClause (normalizedBody (atom server) (atom "infinity"))])) :
    «resolve_decoded_call/3» (.map definitions) (tuple [atom caller, atom name, .integer 2])
      (list [id, .integer input]) = .ok (tuple [atom "ok", .map
        [(atom "call_site", tuple [atom caller, atom name, .integer 2]), (atom "server", atom server),
          (atom "request", tuple [atom "check", id, .integer input])]]) := by
  refine lookupCall (caller := caller) (value := tuple
    [atom "ok", atom server, tuple [atom "check", id, .integer input]]) lookup ?_
  rw [selectDirect normalized]
  exact genericTarget named id input

theorem resolveGuarded {definitions : List (Term × Term)} {caller name server reason : String}
    {raw : Term} {id : Term} {input : Int} (named : server ≠ "nil")
    (lookup : Term.getMapKeys [tuple [atom name, .integer 2]] (.map definitions) =
      [tuple [atom "def", .nil, raw]])
    (normalized : «normalize_clauses/1» raw = .ok
      (list [guardedClause (normalizedBody (atom server) (atom "infinity")), fallbackClause reason])) :
    «resolve_decoded_call/3» (.map definitions) (tuple [atom caller, atom name, .integer 2])
      (list [id, .integer input]) = .ok (if 0 ≤ input then
        tuple [atom "ok", .map
          [(atom "call_site", tuple [atom caller, atom name, .integer 2]), (atom "server", atom server),
            (atom "request", tuple [atom "check", id, .integer input])]]
      else error "caller_does_not_issue_call") := by
  by_cases h : 0 ≤ input
  · rw [ite_eq_left h]
    refine lookupCall (caller := caller) (value := tuple
      [atom "ok", atom server, tuple [atom "check", id, .integer input]]) lookup ?_
    rw [selectGuarded normalized]
    unfold «guarded_call/2»
    simp only [guardedClause, normalizedGuard, normalizedBody, tuple, atom, bindings, list,
      Term.list, ordinal, remote, guardInteger, ite_eq_left h]
    exact genericTarget named id input
  · rw [ite_eq_right h]
    refine lookupCall (caller := caller) (value := error "caller_does_not_issue_call") lookup ?_
    rw [selectGuarded normalized]
    unfold «guarded_call/2»
    simp only [guardedClause, normalizedGuard, normalizedBody, tuple, atom, bindings, list,
      Term.list, ordinal, remote, guardInteger, ite_eq_right h]
    rfl


theorem reorderedGuardRejected {raw body arguments : Term} {reason : String}
    (h : «normalize_clauses/1» raw = .ok (list [fallbackClause reason, guardedClause body])) :
    «caller_call/2» (tuple [atom "def", .nil, raw]) arguments =
      .ok (error "unsupported_call_site") := by
  unfold «caller_call/2»
  simp only [tuple, atom] at h ⊢
  rw [h]
  rfl

theorem dynamicTargetRejected {raw id : Term} {input : Int}
    (h : «normalize_clauses/1» raw = .ok
      (list [directClause (normalizedBody (ordinal 0) (atom "infinity"))])) :
    «caller_call/2» (tuple [atom "def", .nil, raw]) (list [id, .integer input]) =
      .ok (error "dynamic_server") := by
  rw [selectDirect h]
  rfl

theorem missingDefinition (id : Term) (input : Int) :
    «resolve_decoded_call/3» (.map []) site (list [id, .integer input]) =
      .ok (error "call_site_not_found") := by rfl


private theorem consInput (head tail state : Term) :
    «normalize/2» (.cons head tail) state = «normalize_list/2» (.cons head tail) state := by
  rw [«normalize/2».eq_def]
  rfl

private def badMatch (other : Term) : Except Lynx.Exception Term :=
  .error (.error (tuple [atom "badmatch", other]))

private theorem consStep (head tail state : Term) :
    «normalize_list/2» (.cons head tail) state = (do
      match ← «normalize/2» head state with
      | .tuple ⟨[a, next]⟩ =>
        match ← «normalize_list/2» tail next with
        | .tuple ⟨[b, final]⟩ => pure (pair (.cons a b) final)
        | other => badMatch other
      | other => badMatch other) := by
  rw [«normalize_list/2».eq_def]
  rfl

private theorem remoteStep (receiver : Term) (name : String) (args : List Term) (state : Term) :
    «normalize/2» (rawRemote receiver name args) state = (do
      match ← «normalize_list/2» (list [receiver, list args]) state with
      | .tuple ⟨[.cons target (.cons values .nil), final]⟩ =>
        pure (pair (tuple [atom "remote", target, atom name, values]) final)
      | other => badMatch other) := by
  rw [«normalize/2».eq_def]
  rfl

private theorem tupleStep (args : List Term) (state : Term) :
    «normalize/2» (rawTuple args) state = (do
      match ← «normalize/2» (list args) state with
      | .tuple ⟨[values, final]⟩ => pure (pair (tuple [atom "tuple", values]) final)
      | other => badMatch other) := by
  cases args <;> rw [«normalize/2».eq_def] <;> rfl

private theorem clauseStep (id input : Term) (guards : List Term) (body : Term) :
    «normalize_clause/1» (rawClause id input guards body) = (do
      match ← «normalize_list/2» (list [list [id, input], list guards, body]) (.map []) with
      | .tuple ⟨[value, _]⟩ => Erlang.erlang.«list_to_tuple/1» value
      | other => badMatch other) := by
  rfl

/-- These witnesses are produced by the variable normalization rules from
    the compiler keys. The guards and request use the same environment built
    by the two argument binders. Separate occurrences may have different
    non-identity metadata. -/
structure CallerBindings (idBinder inputBinder idUse inputUse : Term) where
  afterId : List (Term × Term)
  afterInput : List (Term × Term)
  idBinding : «normalize/2» idBinder (.map []) = .ok (pair (ordinal 0) (.map afterId))
  inputBinding : «normalize/2» inputBinder (.map afterId) = .ok (pair (ordinal 1) (.map afterInput))
  idReference : «normalize/2» idUse (.map afterInput) = .ok (pair (ordinal 0) (.map afterInput))
  inputReference : «normalize/2» inputUse (.map afterInput) = .ok (pair (ordinal 1) (.map afterInput))

set_option linter.unusedSimpArgs false in
theorem normalizeDirectWithBindings {idBinder inputBinder idUse inputUse : Term}
    (b : CallerBindings idBinder inputBinder idUse inputUse) (server : String) :
    «normalize_clause/1» (rawClause idBinder inputBinder []
      (rawBody (atom server) idUse inputUse (atom "infinity"))) =
      .ok (directClause (normalizedBody (atom server) (atom "infinity"))) := by
  simp only [rawBody, clauseStep, remoteStep, tupleStep, list, Term.list,
    consStep, consInput, normalizeListNil, normalizeNil, normalizeAtom,
    b.idBinding, b.inputBinding, b.idReference, b.inputReference, pair, tuple,
    pure, bind, Except.bind, Except.pure]
  rfl

set_option linter.unusedSimpArgs false in
theorem normalizeGuardedWithBindings {idBinder inputBinder idUse inputUse guardUse : Term}
    (b : CallerBindings idBinder inputBinder idUse inputUse) (server : String)
    (guardReference : «normalize/2» guardUse (.map b.afterInput) =
      .ok (pair (ordinal 1) (.map b.afterInput))) :
    «normalize_clause/1» (rawClause idBinder inputBinder [guardExpr guardUse]
      (rawBody (atom server) idUse inputUse (atom "infinity"))) =
      .ok (guardedClause (normalizedBody (atom server) (atom "infinity"))) := by
  simp only [rawBody, guardExpr, clauseStep, remoteStep, tupleStep, list, Term.list,
    consStep, consInput, normalizeListNil, normalizeNil, normalizeInt, normalizeAtom,
    b.idBinding, b.inputBinding, b.idReference, b.inputReference, guardReference,
    pair, tuple, pure, bind, Except.bind, Except.pure]
  rfl

def versioned (version : Int) (line : List Term) : Term :=
  rawVar "value" "nil" (field "version" (.integer version) :: line)

private theorem versionedStep (version : Int) (line : List Term)
    (entries : List (Term × Term))
    (hc : «metadata/2» (list (field "version" (.integer version) :: line))
      (atom "counter") = .ok (atom "nil")) :
    «normalize/2» (versioned version line) (.map entries) =
      .ok (let key := tuple [atom "value", atom "nil", .integer version, atom "nil"]
        let value := match Term.getMapKeys [key] (.map entries) with
          | [value] => value
          | _ => .integer ((entries.map Prod.fst).eraseDupsBy
              (fun a b => Term.equalExact (Term.fuel a b) a b)).length
        pair (tuple [atom "var", value]) (.map (Term.mapPut key value entries))) := by
  apply normalizeVariable
  · rw [«metadata/2».eq_def]
    rfl
  · exact hc
  · rfl

private def key (version : Int) : Term :=
  tuple [atom "value", atom "nil", .integer version, atom "nil"]

private def firstBinding : List (Term × Term) := [(key 0, .integer 0)]
private def bothBindings : List (Term × Term) := firstBinding ++ [(key 1, .integer 1)]

private theorem counterAbsent (v : Int) :
    «metadata/2» (list [field "version" (.integer v)]) (atom "counter") = .ok (atom "nil") := by
  rw [«metadata/2».eq_def]
  change «metadata/2» .nil (atom "counter") = _
  rw [«metadata/2».eq_def]
  rfl

private theorem counterAbsentWithLine :
    «metadata/2» (list [field "version" (.integer 1), field "line" (.integer 10)])
      (atom "counter") = .ok (atom "nil") := by
  rw [«metadata/2».eq_def]
  change «metadata/2» (list [field "line" (.integer 10)]) (atom "counter") = _
  rw [«metadata/2».eq_def]
  change «metadata/2» .nil (atom "counter") = _
  rw [«metadata/2».eq_def]
  rfl

private theorem firstBinder :
    «normalize/2» (versioned 0 []) (.map []) = .ok (pair (ordinal 0) (.map firstBinding)) := by
  rw [versionedStep 0 [] [] (counterAbsent 0)]
  rfl

private theorem secondBinder :
    «normalize/2» (versioned 1 []) (.map firstBinding) = .ok (pair (ordinal 1) (.map bothBindings)) := by
  rw [versionedStep 1 [] _ (counterAbsent 1)]
  rfl

private theorem firstUse :
    «normalize/2» (versioned 0 []) (.map bothBindings) = .ok (pair (ordinal 0) (.map bothBindings)) := by
  rw [versionedStep 0 [] _ (counterAbsent 0)]
  rfl

private theorem secondUse :
    «normalize/2» (versioned 1 []) (.map bothBindings) = .ok (pair (ordinal 1) (.map bothBindings)) := by
  rw [versionedStep 1 [] _ (counterAbsent 1)]
  rfl

private theorem secondUseAtOtherLine :
    «normalize/2» (versioned 1 [field "line" (.integer 10)]) (.map bothBindings) =
      .ok (pair (ordinal 1) (.map bothBindings)) := by
  rw [versionedStep 1 _ _ counterAbsentWithLine]
  rfl

-- The restricted rewrite set executes the translated traversal using its constructor
-- equations. It avoids unfolding recursive calls in branches which have not been selected.
macro "normalize_caller_example" : tactic => `(tactic|
  simp only [rawBody, guardExpr, clauseStep, remoteStep, tupleStep, list, Term.list,
    consStep, consInput, normalizeListNil, normalizeNil, normalizeInt, normalizeAtom,
    firstBinder, secondBinder, firstUse, secondUse, secondUseAtOtherLine, pair, tuple,
    pure, bind, Except.bind, Except.pure] <;> rfl)

private def exampleBindings :
    CallerBindings (versioned 0 []) (versioned 1 []) (versioned 0 [])
      (versioned 1 [field "line" (.integer 10)]) :=
  ⟨firstBinding, bothBindings, firstBinder, secondBinder, firstUse, secondUseAtOtherLine⟩

private theorem normalizedRawDirect (server : String) :
    «normalize_clause/1»
      (rawClause (versioned 0 []) (versioned 1 []) []
        (rawBody (atom server) (versioned 0 [])
          (versioned 1 [field "line" (.integer 10)]) (atom "infinity"))) =
      .ok (directClause (normalizedBody (atom server) (atom "infinity"))) :=
  normalizeDirectWithBindings exampleBindings server

private theorem normalizedRawGuard (server : String) :
    «normalize_clause/1»
      (rawClause (versioned 0 []) (versioned 1 []) [guardExpr (versioned 1 [])]
        (rawBody (atom server) (versioned 0 [])
          (versioned 1 [field "line" (.integer 10)]) (atom "infinity"))) =
      .ok (guardedClause (normalizedBody (atom server) (atom "infinity"))) :=
  normalizeGuardedWithBindings exampleBindings server secondUse

set_option linter.unusedSimpArgs false in
private theorem normalizedRawFallback (reason : String) :
    «normalize_clause/1»
      (rawClause (versioned 0 []) (versioned 1 []) [] (rawTuple [atom "error", atom reason])) =
      .ok (fallbackClause reason) := by
  normalize_caller_example


/-- The checked resolver starts at a decoded definition map. The runtime caller
    uses the same argument slots and literal server under stable registration. -/
theorem resolveRawDirect (server : String) (named : server ≠ "nil") (id : Term) (input : Int) :
    «resolve_decoded_call/3»
      (definitions [rawClause (versioned 0 []) (versioned 1 []) []
        (rawBody (atom server) (versioned 0 [])
          (versioned 1 [field "line" (.integer 10)]) (atom "infinity"))])
      site (list [id, .integer input]) = .ok (accepted (atom server) id (.integer input)) := by
  exact resolveDirect named rfl
    (normalizeClausesInOrder (.cons (normalizedRawDirect server) .nil))

theorem resolveRawGuarded (server reason : String) (named : server ≠ "nil")
    (id : Term) (input : Int) :
    «resolve_decoded_call/3»
      (definitions [
        rawClause (versioned 0 []) (versioned 1 []) [guardExpr (versioned 1 [])]
          (rawBody (atom server) (versioned 0 [])
            (versioned 1 [field "line" (.integer 10)]) (atom "infinity")),
        rawClause (versioned 0 []) (versioned 1 []) [] (rawTuple [atom "error", atom reason])])
      site (list [id, .integer input]) = .ok (if 0 ≤ input then
        accepted (atom server) id (.integer input) else error "caller_does_not_issue_call") := by
  exact resolveGuarded named rfl
    (normalizeClausesInOrder (.cons (normalizedRawGuard server)
      (.cons (normalizedRawFallback reason) .nil)))


end ReductionBounds.ConditionalWait.Caller
