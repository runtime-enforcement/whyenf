/-
  **What an `.ef` program means, for any type `V` of values** (`Vals`): the definitions of `trusted/Ef/EF.lean` and `trusted/Ef/RunsEF.lean`, which are about the
  values of the compiler (`Efc.EF.Val`), with `V` for them.
-/
import Spec.Tool
import trusted.Ef.RunsEF

namespace EnfflashVerified.Gen.Ef
open Paper Named
open Efc.EF.Src (TE PA GP FE EClause SrcItem)

section Sem
variable {V : Type} [Vals V] (M : Meaning V)

/-! ## 1. Clauses -/

mutual
/-- Terms are those of MFOTL. -/
def tm : TE → Term (voc M ∅)
  | .var x => .var x
  | .lit d => .const (Vals.of d)
  | .app f ts => .app f (tms ts)
def tms : List TE → List (Term (voc M ∅))
  | [] => []
  | t :: ts => tm t :: tms ts
end

/-- A valuation `v`: a value for some of the variables. -/
abbrev Vl := Val (voc M ∅)

/-- An interpretation `R`: the rows of each relation. -/
abbrev Rels (V : Type) := String → Set (List V)

variable {M}

/-- `⟦t̄⟧_v`, if `v` has all variables of `t̄`. -/
def value (v : Vl M) (ts : List TE) : Option (List V) := Term.evalList v (tms M ts)

def argTerm : PA → TE
  | .var x => .var x
  | .lit d => .lit d

/-- `v ⊨_R γ` for an atom `γ` of a guard. -/
def atomHolds (R : (Rels V)) (v : Vl M) : GP → Prop
  | .event p zs => ∃ r ∈ R p, value v (zs.map argTerm) = some r
  | .eqConst x d => v x = some (Vals.of d)

/-- `v ⊨_R φ` for a filter `φ`. -/
def holds (R : (Rels V)) (v : Vl M) : FE → Prop
  | .bool b => b = true
  | .lookup p ts => ∃ r ∈ R p, value v ts = some r
  | .cmp s op t => ∃ a b, value v [s, t] = some [a, b] ∧ M.fn (opFn op) [a, b] = Vals.of (.int 1)
  | .and φ ψ => holds R v φ ∧ holds R v ψ
  | .or φ ψ => holds R v φ ∨ holds R v ψ
  | .not φ => ¬ holds R v φ

variable (M)

def atomVars : GP → Set String
  | .event _ zs => Term.varsList (tms M (zs.map argTerm))
  | .eqConst x _ => {x}

def filterVars : FE → Set String
  | .bool _ => ∅
  | .lookup _ ts => Term.varsList (tms M ts)
  | .cmp s _ t => Term.varsList (tms M [s, t])
  | .and φ ψ | .or φ ψ => filterVars φ ∪ filterVars ψ
  | .not φ => filterVars φ

/-- `⟦κ₁ or … or κₙ if φ⟧_R`: the valuations of the variables of some `κᵢ`, of `φ` and of `xs` that satisfy `κᵢ` and `φ`.
    (`xs`: the parameters, for a filter let; otherwise `∅`.) No guards count as one that always holds.

    In the paper they are valuations of the variables of `κᵢ` only, and every variable of `φ` must occur in every `κᵢ`:
    `⟦κ₁ or … or κₙ if φ⟧_R = {v ∈ ⋃ᵢ ⋈_{γ ∈ κᵢ} ⟦γ⟧_R ∣ v ⊨_R φ}` and `⟦if φ⟧_R = {v ∣ dom(v) = fv(φ), v ⊨_R φ}`. -/
def clause (R : (Rels V)) (xs : Set String) (c : EClause) : Set (Vl M) :=
  {v | ∃ κ ∈ (if c.patterns.isEmpty then [[]] else c.patterns), (∀ γ ∈ κ, atomHolds R v γ) ∧ holds R v c.filter ∧
    {x | (v x).isSome} = xs ∪ {x | ∃ γ ∈ κ, x ∈ atomVars M γ} ∪ filterVars M c.filter}

/-- `{v↾x̄ ∣ v ∈ ⟦c⟧_R}`: the rows of the columns `x̄`. -/
def rows (R : (Rels V)) (cols : List (String × Efc.Ty)) (c : EClause) (filter : Bool := false) : Set (List V) :=
  let xs := cols.map (·.1)
  {r | ∃ v ∈ clause M R (if filter then {x | x ∈ xs} else ∅) c, xs.mapM v = some r}

/-! ## 2. Definitions -/

/-- `T`: the rows of each table, with the times when they were added. -/
abbrev Tables (V : Type) := String → Set (ℕ × List V)

/-- An event with its arguments. -/
abbrev Fact (V : Type) := String × List V

/-- The rows of a table whose age at `τ` is in the window `[a, b]` (all rows, if there is none). -/
def active (s : Set (ℕ × List V)) (τ : ℕ) (w : Option (ℕ × Option ℕ)) : Set (List V) :=
  {r | ∃ t ≤ τ, (t, r) ∈ s ∧ ∀ x ∈ w, x.1 ≤ τ - t ∧ ∀ b ∈ x.2, τ - t ≤ b}

/-- `Eval(d, R, T, τ)`, with the name that `d` defines. -/
def eval (R : (Rels V)) (T : (Tables V)) (τ : ℕ) : SrcItem → Option (String × Set (List V))
  | .let_ filter p cols c => some (p, rows M R cols c filter)
  | .table false p cols w a r => some (p,
      (active (T p) τ w \ {x | ∃ c ∈ r, x ∈ rows M R cols c}) ∪ {x | (∀ y ∈ w, y.1 = 0) ∧ x ∈ rows M R cols a})
  | .table true p _ w _ _ => some (p, active (T p) τ w)
  | .agg p cols op ts gs rs c => some (p, {row | ∃ u ∈ clause M R ∅ c,
      ∃ fin : {v ∈ clause M R ∅ c | gs.map v = gs.map u}.Finite, ∃ X : Multiset (Fin ts.length → V),
        X.map some = fin.toFinset.val.map (fun v => (value v ts).bind (toVec _)) ∧
        ∃ w ∈ M.agg op ts.length rs.length X,
          cols.mapM (fun x => if x.1 ∈ gs then u x.1 else (rs.zip (List.ofFn w)).lookup x.1) = some row})
  | _ => none

/-- An obligation: to cause or suppress `event` at the end of the time `n` (`due = .inl n`) or at time-point `n`
    (`due = .inr n`), if `validate` holds then for the valuation `val`. -/
structure Duty where
  event : (Fact V)
  cause : Bool
  validate : FE
  val : Vl M
  due : ℕ ⊕ ℕ

/-- `(Ω, C, S)`: the obligations, and the events caused and suppressed so far. -/
abbrev Acts := Set (Duty M) × Set (Fact V) × Set (Fact V)

variable (P : List SrcItem)

/-- `Interp(𝒮)` for `𝒮 = (T, τ, D, C, S)`: starting from the events `(D ∖ S) ∪ C`, each definition in its turn. -/
def interp (T : (Tables V)) (τ : ℕ) (D : Set (Fact V)) (x : Acts M) : (Rels V) :=
  P.foldl (fun R d => match eval M R T τ d with | some (p, A) => Function.update R p A | none => R)
    fun p => {r | (p, r) ∈ (D \ x.2.2) ∪ x.2.1}

/-! ## 3. Rules -/

/-- `Update(r, Ω, 𝒮, σ)`, with `n = |σ|`. `last`: the time-point is inserted, so it is the last one at the time `τ`. -/
def update (last : Bool) (T : (Tables V)) (τ n : ℕ) (D : Set (Fact V)) (x : Acts M) : SrcItem → Acts M
  | .rule cause p ts delay next c φ =>
    let W := clause M (interp M P T τ D x) ∅ c
    let A : Set (Fact V) := {e | ∃ v ∈ W, ∃ r, value v ts = some r ∧ e = (p, r)}
    let now : Acts M := if cause then (x.1, x.2.1 ∪ A, x.2.2) else (x.1, x.2.1, x.2.2 ∪ A)
    let later (k : ℕ ⊕ ℕ) : Acts M := (x.1 ∪ {o | ∃ v ∈ W, ∃ r, value v ts = some r ∧ o = ⟨(p, r), cause, φ, v, k⟩}, x.2)
    match delay, next with
    | some N, _ => if last ∧ N = 0 then now else later (.inl (τ + N))
    | none, some N => later (.inr (n + N))
    | none, none => now
  | _ => x

/-- The sections: whether each is a `fixpoint`, and what follows it up to the next one. -/
def sections : List SrcItem → List (Bool × List SrcItem)
  | [] => []
  | .sec fix :: ds => (fix, ds.takeWhile fun | .sec _ => false | _ => true) :: sections ds
  | _ :: ds => sections ds

open Classical in
/-- `repeat f until x unchanged` (`none`: it never ends). -/
noncomputable def untilSame {α : Type} (f : α → α) (x : α) : Option α :=
  if h : ∃ k, f^[k + 1] x = f^[k] x then some (f^[Nat.find h] x) else none

/-- The tables after the rules. Lagged tables get their rows last, from the new tables. -/
def store (T : (Tables V)) (τ : ℕ) (D : Set (Fact V)) (x : Acts M) : (Tables V) :=
  let T' := P.foldl (fun T d => match d with
    | .table false p cols _ a r =>
      let R := interp M P T τ D x
      Function.update T p ({e ∈ T p | ¬ ∃ c ∈ r, e.2 ∈ rows M R cols c} ∪ {e | e.1 = τ ∧ e.2 ∈ rows M R cols a})
    | _ => T) T
  P.foldl (fun T d => match d with
    | .table true p cols _ c _ => Function.update T p {e | e.1 = τ ∧ e.2 ∈ rows M (interp M P T' τ D x) cols c}
    | _ => T) T'

/-! ## 4. The enforcer -/

/-- The state `(T, Ω)`. -/
abbrev EState := (Tables V) × Set (Duty M)

/-- The obligations due at `k` that are valid: on the tables as they are at `τ`, before the time-point, `validate` holds
    for all values of the variables that `val` does not have. -/
def valid (s : EState M) (τ : ℕ) (k : ℕ ⊕ ℕ) : Set (Duty M) :=
  let R : (Rels V) := fun p => {r | ∃ cols w a c, SrcItem.table false p cols w a c ∈ P ∧ r ∈ active (s.1 p) τ w}
  {o ∈ s.2 | o.due = k ∧ ∀ u : Vl M, (∀ x d, o.val x = some d → u x = some d) →
    {x | (u x).isSome} = {x | (o.val x).isSome} ∪ filterVars M o.validate → holds R u o.validate}

/-- `Saturate`: the obligations `O` are carried out, then the sections in order, then the tables are stored.
    The program can read the number of the time-point as `_tp(n)`. -/
noncomputable def saturate (last : Bool) (s : EState M) (n τ : ℕ) (D : Set (Fact V)) (O : Set (Duty M)) :
    Option (EState M × Set (Fact V) × Set (Fact V)) :=
  let D := D ∪ {("_tp", [Vals.of (.int n)])}
  let start : Acts M := (s.2, {e | ∃ o ∈ O, o.cause = true ∧ o.event = e}, {e | ∃ o ∈ O, o.cause = false ∧ o.event = e})
  ((sections P).foldlM (fun x ((fix, rs) : Bool × List SrcItem) =>
      let pass := fun x => rs.foldl (update M P last s.1 τ n D) x
      if fix then untilSame pass x else some (pass x)) start).map
    fun x => ((store M P s.1 τ D x, x.1), x.2)

/-- `μ`: the new state, and the events caused and suppressed, for the events `D` at `τ`, after `n` time-points. -/
noncomputable def mu (s : EState M) (n τ : ℕ) (D : Set (Fact V)) : Option (EState M × Set (Fact V) × Set (Fact V)) :=
  saturate M P false s n τ D (valid M P s τ (.inr n))

open Classical in
/-- `ν`: at the end of `τ`, a time-point is inserted only if an obligation is due then or at the next time-point. -/
noncomputable def nu (s : EState M) (n τ : ℕ) : Option (EState M × Option (Set (Fact V))) :=
  let O := valid M P s τ (.inl τ) ∪ valid M P s τ (.inr n)
  if O = ∅ then some (s, none) else (saturate M P true s n τ ∅ O).map fun (s, C, _) => (s, some C)

end Sem

variable {V : Type} [Vals V] (M : Meaning V) (E : Finset (String × ℕ)) (s : Efc.EF.Src.Source)

/-- The facts of `C` that the output may show. -/
def shown (A : Set (voc M E).ℰ) (C : Set (Fact V)) : DBOf (voc M E).toSignature A :=
  ⟨{ev | ev.e ∈ A ∧ (ev.e.1.1, ev.args) ∈ C}, fun _ h => h.1⟩

/-- The enforcer `(𝒮, s₀, μ, ν)` of the program. (The state `none`: a `fixpoint` section did not end. `Gen.RunsEF` says that
    this never happens.) -/
noncomputable def efEnforcer : Enforcer (voc M E).toSignature (Causable M E (sigOf s)) (Suppressable M E (sigOf s)) where
  𝒮 := Option (EState M)
  s₀ := some (fun _ => ∅, ∅)
  μ st σ τ D := match st.bind (mu M s.items · σ.len τ ((fun ev => (ev.e.1.1, ev.args)) '' D)) with
    | some (st, C, S) => (some st, shown M E _ C, shown M E _ S)
    | none => (none, shown M E _ ∅, shown M E _ ∅)
  ν st σ τ := match st.bind (nu M s.items · σ.len τ) with
    | some (st, C) => (some st, C.map (shown M E _))
    | none => (none, none)

/-- **The tool runs `.ef` programs as Algorithms 1 and 2 say**: `RunsEF`, for any type of values. -/
def RunsEF (V : Type) [Vals V] : Prop :=
  ∀ (s : Efc.EF.Src.Source) (c : Efc.Core.Compiled), Efc.EfLoad.Loads s c →
  ∀ M : Meaning V, M.Ok (sigOf s) → ConstsOk V →
  ∃ E : Finset (String × ℕ), (∀ n k, IsEvent (sigOf s) n k → (n, k) ∈ E) ∧
  ∃ num : Numbers, num.Of c ∧
  ∀ H : Host V, Behaves M H c num → H.Ok →
  ∀ inp : ℕ → Entry V, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) →
  ∃ ρ : Trace (voc M E).toSignature, (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, (∃ j, f j = n) ↔ ¬ (inp n).isTick) ∧
    ∀ j, ρ.seq.get? j = some (timeAt inp (f j), dbAt M E (sigOf s) inp (f j))) ∧
  ∃ σ' : Trace (voc M E).toSignature, (∀ k, ∃ st l σ, (efEnforcer M E s).run ρ k = some (some st, σ) ∧ σ.seq = .fin l ∧
    k ≤ l.length ∧ ∀ i x, l[i]? = some x → σ'.seq.get? i = some x) ∧
  Runs M E H (sigOf s) c (Dom.ofC c) inp σ'

end EnfflashVerified.Gen.Ef
