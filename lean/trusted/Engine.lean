/-
  **The engine as the enforcer of Algorithm 1.** The engine's functions (`engine.Engine.new`, `react`,
  `act`) are the Rust code of `enfflash/core`, translated by Aeneas. What is around them is written here
  by hand and trusted to match the Rust code:
  * parts 1 and 2 (the program in the engine's types, and the initial state) are `enfflash/src/lean_ffi.rs`.
    Both fail on numbers that are too large, but not with the same bounds: the Rust code also refuses
    integer constants beyond 64 bits, and then the tool refuses the policy;
  * part 3 is what `enfflash/src/core_engine.rs` does around the engine.
-/
import EnfflashCore.Extracted.Funs
import trusted.Algorithm1
import trusted.Policy

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core EnfflashCore

/-! ## 1. The compiler's program in the engine's types, constructor to constructor -/

theorem pow32_le_usize : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])

def u32 (n : ℕ) : Option U32 := if h : n < 2 ^ 32 then some (UScalar.ofNatCore n h) else none
def u64 (n : ℕ) : Option U64 := if h : n < 2 ^ 64 then some (UScalar.ofNatCore n h) else none
def usize (n : ℕ) : Option Usize :=
  if h : n < 2 ^ 32 then some (UScalar.ofNatCore n (lt_of_lt_of_le h pow32_le_usize)) else none

def vec {α : Type} (l : List α) : Option (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then some (.from l h) else none

/-- A list, element by element. -/
def liftList {α β : Type} (f : α → Option β) (l : List α) : Option (alloc.vec.Vec β) :=
  l.mapM f >>= vec

def liftOpt {α β : Type} (f : α → Option β) : Option α → Option (Option β)
  | none => some none
  | some a => some <$> f a

mutual
def liftTerm : Efc.Core.Term → Option (eval.Term V)
  | .var x => .Var <$> u32 x
  | .const v => some (.Const v)
  | .app f ts => do pure (.App (← u32 f) (← liftTerms ts))
def liftTerms : List Efc.Core.Term → Option (eval.Terms V)
  | [] => some .Nil
  | t :: ts => do pure (.Cons (← liftTerm t) (← liftTerms ts))
end

def liftArg : Efc.Core.Arg → Option (eval.Arg V)
  | .var x => .Var <$> u32 x
  | .val v => some (.Val v)

def liftAtom : Efc.Core.Atom → Option (eval.Atom V)
  | .pred p args => do pure (.Pred (← u32 p) (← liftList liftArg args))
  | .eq x v => do pure (.Eq (← u32 x) v)

def liftFilter : Efc.Core.Filter → Option (eval.Filter V)
  | .tt => some .True
  | .ff => some .False
  | .pred p ts => do pure (.Pred (← u32 p) (← liftTerms ts))
  | .and a b => do pure (.And (← liftFilter a) (← liftFilter b))
  | .or a b => do pure (.Or (← liftFilter a) (← liftFilter b))
  | .not a => do pure (.Not (← liftFilter a))

def liftClause (c : Efc.Core.Clause) : Option (eval.Clause V) := do
  pure ⟨← liftList (liftList liftAtom) c.guards, ← liftFilter c.filter⟩

def liftWhen : Efc.Core.When → Option engine.When
  | .now => some .Now
  | .delay n e => do pure (.Delay (← u64 n) (← usize e))
  | .next n e => do pure (.Next (← u64 n) (← usize e))

def liftRule (r : Efc.Core.Rule) : Option (engine.Rule V) := do
  pure ⟨r.cause, ← u32 r.event, ← liftTerms r.args, ← liftWhen r.when, ← liftClause r.trigger⟩

def liftSection (s : Efc.Core.Section) : Option (engine.Section V) := do
  pure ⟨s.fixpoint, ← liftList liftRule s.rules⟩

def liftDef : Efc.Core.Def → Option (engine.Def V)
  | .table p cols a r => do
    pure (.Table (← u32 p) (← liftList u32 cols) (← liftClause a) (← liftOpt liftClause r))
  | .lagged p cols a b c => do
    pure (.Lagged (← u32 p) (← liftList u32 cols) (← u64 a) (← liftOpt u64 b) (← liftClause c))
  | .let_ p cols c => do pure (.Let (← u32 p) (← liftList u32 cols) (← liftClause c))
  | .agg p f args groups vars c => do
    pure (.Agg (← u32 p) (← u32 f) (← liftTerms args) (← liftList u32 groups) (← liftList u32 vars)
      (← liftClause c))

def liftProgram (pg : Efc.Core.Program) : Option (engine.Program V) := do
  pure ⟨← liftList liftDef pg.defs, ← liftList liftSection pg.sections,
    ← liftList (liftList usize) pg.readers, ← liftList (liftList liftClause) pg.excuses⟩

/-- A relation, given the table that the engine makes for a relation with rows. -/
def liftRel {R : Type} (table : ℕ → table.Table V R) (p : ℕ) : Efc.Core.Rel → Option (eval.Relation V R)
  | .rows .. => some (.Rows (table p))
  | .test args c => do pure (.Test (← liftList liftArg args) (← liftClause c))
  | .check f => .Check <$> u32 f

def liftRels {R : Type} (table : ℕ → table.Table V R) (rels : List Efc.Core.Rel) :
    Option (List (eval.Relation V R)) :=
  (rels.zip (List.range rels.length)).mapM fun (r, p) => liftRel table p r

def liftWindow (w : ℕ × ℕ × Option ℕ) : Option (U32 × U64 × Option U64) := do
  pure (← u32 w.1, ← u64 w.2.1, ← liftOpt u64 w.2.2)

/-- The number of the event `n` in the program (`numbers.get(name)`). -/
def number (l : Efc.Core.Loaded) (n : String) : Option U32 := if n ∈ l.names then u32 (l.names.idxOf n) else none

/-- The event `_tp(n)`, if the program reads it (`builtins[2]`). -/
def outTpEv (l : Efc.Core.Loaded) (n : ℕ) : List (U32 × List V) :=
  if l.builtins.2.2 then ((number l "_tp").map fun p => (p, [Efc.EF.domToEf (.int n)])).toList else []

def vecOf {α : Type} (xs : List α) : Result (alloc.vec.Vec α) :=
  if h : xs.length ≤ Usize.max then .ok (alloc.vec.Vec.from xs h) else .fail .maximumSizeExceeded

def u64Of (n : ℕ) : Result U64 := Result.ofOption (u64 n) .integerOverflow

/-! ## 2. The initial state -/

namespace Named
open Paper

abbrev Row := alloc.vec.Vec V

/-- What the engine calls: comparison and hashing of values and rows (any), and the functions. -/
structure Host where
  F : Type
  funs : F
  key : coll.Key V
  rowKey : coll.Key Row
  calls : coll.Functions F V

/-- Rows are vectors of values. -/
def Host.row (H : Host) : coll.Tuple Row V := ⟨H.rowKey, fun v => .ok v.deref, .ok⟩

/-- The new table of a relation (`relation` in `lean_ffi.rs`; unused if it has no rows). -/
def newTable (H : Host) : Efc.Core.Rel → Result (table.Table V Row)
  | .rows w sparse => do
    let w ← Result.ofOption (usize w) .integerOverflow
    if sparse then table.Table.sparse H.key H.row w core.num.Usize.MAX else table.Table.new H.key H.row w
  | _ => table.Table.new H.key H.row 0#usize

/-- The engine's program and its initial state. -/
def create (H : Host) (l : Efc.Core.Loaded) : Result (engine.Program V × engine.Engine V Row) := do
  let tables ← l.rels.mapM (newTable H)
  let none' ← newTable H (.check 0)
  let prog ← Result.ofOption (liftProgram l.prog) .integerOverflow
  let rels ← Result.ofOption (liftRels (fun p => tables.getD p none') l.rels >>= vec) .integerOverflow
  let windows ← Result.ofOption (l.windows.mapM liftWindow >>= vec) .integerOverflow
  let e ← engine.Engine.new H.key H.row prog rels windows
  .ok (prog, e)

/-! ## 3. The enforcer -/

variable (M : Meaning) (E : Finset (String × ℕ)) (H : Host) (sg : Efc.Sig) (l : Efc.Core.Loaded)

/-- The state of the enforcer: the engine runs, or a call did not return, or it had an effect that
    the signature does not allow (which `Enforces` excludes). -/
inductive State where
  | running (prog : engine.Program V) (e : engine.Engine V Row)
  | stopped
  | illegal

/-- The events of the signature with a property of their enforcement type. -/
def allowed (ok : Efc.Enftype → Bool) : Set (voc M E).ℰ :=
  {e | ∃ p, sg.find? e.1.1 = some (.pred p) ∧ ok p.enftype = true}

/-- The program's own events (obligations), which the output leaves out. -/
def hidden (n : String) : Bool := n.startsWith "Cau_" || n.startsWith "Sup_"

/-- `ev` is the event `x` of the engine. -/
def Is (ev : Event (voc M E).toSignature) (x : U32 × List V) : Prop :=
  l.names[x.1.val]? = some ev.e.1.1 ∧ ev.args = x.2

/-- Each event of `C` is hidden or one of `A`. -/
def Legal (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : Prop :=
  ∀ x ∈ C, (∃ n, l.names[x.1.val]? = some n ∧ hidden n = true) ∨ ∃ ev, Is M E l ev x ∧ ev.e ∈ A

/-- The events of `C` that are not hidden, as events of `A`. -/
def visible (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : DBOf (voc M E).toSignature A :=
  ⟨{ev | ev.e ∈ A ∧ hidden ev.e.1.1 = false ∧ ∃ x ∈ C, Is M E l ev x}, fun _ h => h.1⟩

/-- What the engine gets: the events of `evs` that the program knows and, if it reads `_tp`, the
    number `n` of time-points output so far. -/
def input (n : ℕ) (evs : List (Event (voc M E).toSignature)) : Result (alloc.vec.Vec (U32 × Row)) := do
  let xs := evs.filterMap fun ev => (number l ev.e.1.1).map (·, ev.args)
  let rows ← (xs ++ outTpEv l n).mapM fun x : U32 × List V => do
    let row ← vecOf x.2
    .ok (x.1, row)
  vecOf rows

/-- The events in the engine's tables of effects: one set of rows for each number of an event. -/
def events (tables : List (Finset Row)) : Set (U32 × List V) :=
  {x | ∃ rows, tables[x.1.val]? = some rows ∧ ∃ r ∈ rows, r.val = x.2}

/-- `react` and `act` of the engine, at time `τ`, after `n` time-points of the output. -/
noncomputable def react (prog : engine.Program V) (e : engine.Engine V Row) (n τ : ℕ) (evs : List (Event (voc M E).toSignature)) :
    Result (engine.Engine V Row) := do
  let now ← u64Of τ
  let D ← input M E l n evs
  engine.Engine.react H.key H.row H.calls e prog H.funs now D

noncomputable def act (prog : engine.Program V) (e : engine.Engine V Row) (n τ : ℕ) : Result (Bool × engine.Engine V Row) := do
  let now ← u64Of τ
  let D ← input M E l n []
  engine.Engine.act H.key H.row H.calls e prog H.funs now D

open Classical in
/-- The value that `m` returns, if it returns. -/
noncomputable def value? {α : Type} (m : Result α) : Option α := if h : ∃ a, m = .ok a then some h.choose else none

abbrev Causable := allowed M E sg Efc.Enftype.isCausable
abbrev Suppressable := allowed M E sg Efc.Enftype.isSuppressable

open Classical in
/-- **The engine as an enforcer** `(𝒮, s₀, μ, ν)`: `μ` is `react`, `ν` is `act`. The events of a
    time-point reach the engine in any order (`ord`). If `act` inserts a time-point without visible
    events, it is in the trace here, but the tool prints the same as if it had inserted none. -/
noncomputable def enforcer (ord : ℕ → DB (voc M E).toSignature → List (Event (voc M E).toSignature)) :
    Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) where
  𝒮 := State
  s₀ := match value? (create H l) with
    | some (prog, e) => .running prog e
    | none => .stopped
  μ s σ τ D :=
    match s with
    | .running prog e =>
      match value? (react M E H l prog e σ.len τ (ord σ.len D)) with
      | some e' =>
        let C := events e'.caused.val
        let S := events e'.suppressed.val
        if Legal M E l (Causable M E sg) C ∧ Legal M E l (Suppressable M E sg) S
        then (.running prog e', visible M E l _ C, visible M E l _ S)
        else (.illegal, visible M E l _ ∅, visible M E l _ ∅)
      | none => (.stopped, visible M E l _ ∅, visible M E l _ ∅)
    | s => (s, visible M E l _ ∅, visible M E l _ ∅)
  ν s σ t :=
    match s with
    | .running prog e =>
      match value? (act M E H l prog e σ.len t) with
      | some (true, e') =>
        let C := events e'.caused.val
        if Legal M E l (Causable M E sg) C then (.running prog e', some (visible M E l _ C)) else (.illegal, none)
      | some (false, e') => (.running prog e', none)
      | none => (.stopped, none)
    | s => (s, none)

end Named

end EnfflashVerified
