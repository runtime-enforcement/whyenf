/-
  EF, part 3: Algorithm 2 (§4).
  The text is the approved one, cut by whole lines (alice/step0/gen.py); see OneEF for the departures.
-/
import trusted.Spec.Semantics
import trusted.Ef.Syntax

noncomputable section
namespace Draft

/-! # §4 EF: Algorithm 2 -/

section Alg2
open Classical
variable {V : Vocabulary}

/-- An element `p(ā)` of `ℰ × 𝔻*`. -/
abbrev REv (V : Vocabulary) := V.ℰ × List V.𝔻
/-- `R : ℰ ⇀ 𝒫(𝔻*)` (undefined is `∅`). -/
abbrev Interpretation (V : Vocabulary) := V.ℰ → Set (List V.𝔻)
/-- Valuations of clauses are partial (l.862). -/
abbrev Val (V : Vocabulary) := V.𝕍 → Option V.𝔻

def Val.dom (v : Val V) : Set V.𝕍 := {x | (v x).isSome}

/-- `⟦t⟧_v` for a partial `v`: defined iff `v` has the variables of `t`. -/
def Term.eval? (v : Val V) (t : Term V.toNames) : Option V.𝔻 :=
  if t.vars V ⊆ v.dom then some (t.eval V fun x => (v x).getD (Classical.arbitrary _)) else none

/-- `⟦t̄⟧_v` -/
def evalList? (v : Val V) (ts : List (Term V.toNames)) : Option (List V.𝔻) := ts.mapM (Term.eval? v)

def GArg.term : GArg V.toNames → Term V.toNames
  | .var x => .var x
  | .val c => .const c

def Atom.vars : Atom V.toNames → Set V.𝕍
  | .pred _ args => {x | ∃ a ∈ args, x ∈ (GArg.term a).vars V}
  | .eq x _ => {x}

/-- `v ∈ ⟦γ⟧_R`, on the variables of `γ` (l.862–863). -/
def Atom.holds (R : Interpretation V) (v : Val V) : Atom V.toNames → Prop
  | .pred p args => ∃ r ∈ R p, evalList? v (args.map GArg.term) = some r
  | .eq x c => v x = some (V.val c)

/-- `v ⊨_R φ` -/
def Filter.holds (R : Interpretation V) (v : Val V) : Filter V.toNames → Prop
  | .tt => True
  | .ff => False
  | .pred p ts => ∃ r ∈ R p, evalList? v ts = some r
  | .eq t c => Term.eval? v t = some (V.val c)
  | .and φ ψ => φ.holds R v ∧ ψ.holds R v
  | .or φ ψ => φ.holds R v ∨ ψ.holds R v
  | .not φ => ¬ φ.holds R v

def Filter.fv : Filter V.toNames → Set V.𝕍
  | .tt | .ff => ∅
  | .pred _ ts => {x | ∃ t ∈ ts, x ∈ t.vars V}
  | .eq t _ => t.vars V
  | .and φ ψ | .or φ ψ => φ.fv ∪ ψ.fv
  | .not φ => φ.fv

/-- `⟦κ₁ or … or κ_m if φ⟧_R = {v ∈ ⋃ᵢ ⋈_{γ ∈ κᵢ} ⟦γ⟧_R ∣ v ⊨_R φ}` (l.864), with the join written out: `v` is in
    `⋈_{γ ∈ κ} ⟦γ⟧_R` iff its domain is the variables of `κ` and it is in each `⟦γ⟧_R`.
    DEPARTURE (E1): the domain also has the variables of `φ`. The paper requires that each of them occurs in each `κᵢ`,
      and then nothing changes; the tool's compiler also writes clauses where it does not hold.
    DEPARTURE (E2): and the variables `X`: the parameters of a filter let (`Eval`), whose clause need not mention all of
      them. Elsewhere `X = ∅`. -/
def Clause.sem (R : Interpretation V) (X : Set V.𝕍) : Clause V.toNames → Set (Val V)
  | .guarded π φ => {v | ∃ κ ∈ π.toList, v.dom = {x | ∃ γ ∈ κ.toList, x ∈ γ.vars} ∪ {x | ∃ f ∈ φ, x ∈ f.fv} ∪ X ∧
      (∀ γ ∈ κ.toList, γ.holds R v) ∧ ∀ f ∈ φ, f.holds R v}
  | .filter φ => {v | v.dom = φ.fv ∪ X ∧ φ.holds R v}

/-- `{v↾x̄ ∣ v ∈ ⟦c⟧_R}` (l.877) -/
def rows (R : Interpretation V) (c : Clause V.toNames) (xs : List V.𝕍) (X : Set V.𝕍 := ∅) : Set (List V.𝔻) :=
  {r | ∃ v ∈ c.sem R X, xs.mapM v = some r}

/-- `T : ℰ ⇀ 𝒫(ℕ × 𝔻*)`, timestamped rows `τ · r`. -/
abbrev Tables (V : Vocabulary) := V.ℰ → Set (ℕ × List V.𝔻)

/-- `\overline{s}^{[n,b]} = {ā ∣ τ' · ā ∈ s, τ − τ' ∈ [n, b]}` (l.875); no window is `[0, *]`. -/
def window (s : Set (ℕ × List V.𝔻)) (τ : ℕ) (w : Option (ℕ × Option ℕ)) : Set (List V.𝔻) :=
  {a | ∃ τ' ≤ τ, (τ', a) ∈ s ∧ ∀ nb ∈ w, nb.1 ≤ τ - τ' ∧ ∀ b ∈ nb.2, τ - τ' ≤ b}

/-- `{ts, tp}` -/
inductive DKind | ts | tp

/-- An obligation `(p(ā), (k, n))` (l.854).
    DEPARTURE (E4): it keeps the sign of its rule (the paper's `Update` drops it, so that `ν` would cause an event that
    a rule `−p(t̄) [next n]` suppresses, as `examples/tests/32_next_sup.mfotl` needs), the rule's `validate` and the
    valuation of the trigger. -/
structure Obligation (V : Vocabulary) where
  e : REv V
  sign : Sign
  validate : Filter V.toNames
  val : Val V
  due : DKind × ℕ

/-- The enforcer state `(T, T^○, Ω)` (l.852). -/
structure EState (V : Vocabulary) where
  T : Tables V
  TN : Tables V
  Ω : Set (Obligation V)

/-- The working set `𝒮 = (T, τ, D, C, S)` (l.871). -/
structure WorkingSet (V : Vocabulary) where
  T : Tables V
  τ : ℕ
  D : Set (REv V)
  C : Set (REv V)
  S : Set (REv V)

namespace Item
def defName? : Item V.toNames → Option V.ℰ
  | .table _ _ p _ _ _ _ | .let_ _ _ p _ _ | .agg _ p _ _ _ _ _ _ => some p
  | _ => none
def isRule : Item V.toNames → Bool
  | .rule .. => true
  | _ => false
end Item

/-- The sections, each with the rules that follow it up to the next one (l.763–765). -/
def sections : List (Item V.toNames) → Option (SecKind × List (Item V.toNames)) → List (SecKind × List (Item V.toNames))
  | [], none => []
  | [], some g => [g]
  | .sec k :: r, none => sections r (some (k, []))
  | .sec k :: r, some g => g :: sections r (some (k, []))
  | it :: r, cur => sections r (if it.isRule then cur.map fun g => (g.1, g.2 ++ [it]) else cur)

variable (P : Program V.toNames)

/-- `Eval(d, R, T, τ)` (l.955–970). -/
def Eval (d : Item V.toNames) (R : Interpretation V) (T : Tables V) (τ : ℕ) : Set (List V.𝔻) :=
  match d with
  -- `{v↾x̄ ∣ v ∈ ⟦c⟧_R}`; for a filter let, valuations of its parameters too (E2)
  | .let_ _ filter _ cols c =>
      let xs := cols.map Col.var
      rows R c xs (if filter then {x | x ∈ xs} else ∅)
  -- `(\overline{T(p)}^{[n,b]} ∖ {v↾x̄ ∣ v ∈ ⟦r⟧_R}) ∪ (n = 0 ? {v↾x̄ ∣ v ∈ ⟦a⟧_R} : ∅)`
  | .table _ false p cols w a r =>
      let xs := cols.map Col.var
      (window (T p) τ w \ {x | ∃ c ∈ r, x ∈ rows R c xs}) ∪ {x | (∀ nb ∈ w, nb.1 = 0) ∧ x ∈ rows R a xs}
  -- `\overline{T(p)}^{[n,b]}`
  | .table _ true p _ w _ _ => window (T p) τ w
  -- `{v̄(ḡ) · w̄ ∣ v̄ ∈ ⟦c⟧_R, w̄ ∈ ĝ⟅⟦s̄⟧_v ∣ v ∈ ⟦c⟧_R, v(ḡ) = v̄(ḡ)⟆}`, the columns by name (E6)
  | .agg _ _ cols ω ss gs ys c =>
      {row | ∃ u ∈ c.sem R ∅, ∃ fin : {v ∈ c.sem R ∅ | gs.map v = gs.map u}.Finite, ∃ M : Multiset (List V.𝔻),
        M.map some = fin.toFinset.val.map (evalList? · ss) ∧ ∃ w ∈ V.ωhat ω ys.length M,
          (cols.map Col.var).mapM (fun x => if x ∈ gs then u x else (ys.zip w).lookup x) = some row}
  | _ => ∅

/-- `Interp(𝒮)`: `R₀ ← (D ∖ S) ∪ C`, then `Rᵢ ← R_{i−1}[pᵢ ↦ Eval(dᵢ, R_{i−1}, T, τ)]`. -/
def Interp (𝒮 : WorkingSet V) : Interpretation V :=
  P.items.foldl (fun R d => match d.defName? with
      | some p => Function.update R p (Eval d R 𝒮.T 𝒮.τ)
      | none => R)
    fun p => {r | (p, r) ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C}

/-- `Update(r, Ω, 𝒮, σ)` (l.972–986), with `n = |σ|`.
    DEPARTURE (E5): `last`: the time-point is inserted by `ν`, so no later one has its time; there a `delay 0` takes
    effect at once (the paper would make it due at a time that has passed). -/
def Update (last : Bool) (n : ℕ) (r : Item V.toNames) (Ω : Set (Obligation V)) (𝒮 : WorkingSet V) :
    Set (Obligation V) × Set (REv V) × Set (REv V) :=
  match r with
  | .rule _ α p ts delay next c φ =>
    -- `A ← {⟦t̄⟧_v ∣ v ∈ ⟦c⟧_{Interp(𝒮)}}`
    let 𝒱 := c.sem (Interp P 𝒮) ∅
    let A : Set (REv V) := {e | ∃ v ∈ 𝒱, ∃ a, evalList? v ts = some a ∧ e = (p, a)}
    let later (k : DKind × ℕ) := Ω ∪ {o | ∃ v ∈ 𝒱, ∃ a, evalList? v ts = some a ∧ o = ⟨(p, a), α, φ, v, k⟩}
    let now := match α with
      | .plus => (Ω, 𝒮.C ∪ A, 𝒮.S)
      | .minus => (Ω, 𝒮.C, 𝒮.S ∪ A)
    match delay, next with
    | some N, _ => if last ∧ N = 0 then now else (later (.ts, 𝒮.τ + N), 𝒮.C, 𝒮.S)
    | none, some N => (later (.tp, n + N), 𝒮.C, 𝒮.S)
    | none, none => now
  | _ => (Ω, 𝒮.C, 𝒮.S)

/-- `repeat body until x unchanged` (`none`: never). -/
noncomputable def repeatUntilUnchanged {α : Type} (body : α → α) (x : α) : Option α :=
  if h : ∃ k, body^[k + 1] x = body^[k] x then some (body^[Nat.find h + 1] x) else none

/-- `Saturate(𝒮, T^○, Ω, σ)` (l.920–940), returning `(T, C, S, Ω)`.
    DEPARTURE (E7): the program also reads `TP n`, events that say which time-point it is (the tool's `_tp(n)`, which
    the compiler needs to tell an obligation from one made earlier in the same time unit); the paper's are none. -/
noncomputable def Saturate (TP : ℕ → Set (REv V)) (last : Bool) (n : ℕ) (𝒮 : WorkingSet V) (TN : Tables V)
    (Ω : Set (Obligation V)) : Option (Tables V × Set (REv V) × Set (REv V) × Set (Obligation V)) :=
  let D := 𝒮.D ∪ TP n
  let pass (rs : List (Item V.toNames)) (x : Set (Obligation V) × Set (REv V) × Set (REv V)) :=
    rs.foldl (fun x r => Update P last n r x.1 ⟨𝒮.T, 𝒮.τ, D, x.2.1, x.2.2⟩) x
  -- for all sections `s` of `P` in order: repeat … until `(Ω, C, S)` unchanged or `s` is `once`
  ((sections P.items none).foldlM (fun x (s : SecKind × List (Item V.toNames)) => match s.1 with
      | .once => some (pass s.2 x)
      | .fixpoint => repeatUntilUnchanged (pass s.2) x) (Ω, 𝒮.C, 𝒮.S)).map fun (Ω, C, S) =>
    -- the tables, in order, each seeing those updated before it
    let T := P.items.foldl (fun T (d : Item V.toNames) => match d with
      | .table _ false p cols _ a r =>
        let R := Interp P ⟨T, 𝒮.τ, D, C, S⟩
        let xs := cols.map Col.var
        Function.update T p ((T p \ {e | ∃ c ∈ r, e.2 ∈ rows R c xs}) ∪ {e | e.1 = 𝒮.τ ∧ e.2 ∈ rows R a xs})
      | _ => T) 𝒮.T
    -- the lagged tables: `T^○(pᵢ) ← {τ · v↾x̄ᵢ ∣ v ∈ ⟦cᵢ⟧_{Interp(𝒮)}}`, then `T(pᵢ) ← T^○(pᵢ)`
    let TN := P.items.foldl (fun TN (d : Item V.toNames) => match d with
      | .table _ true p cols _ c _ =>
        Function.update TN p {e : ℕ × List V.𝔻 | e.1 = 𝒮.τ ∧ e.2 ∈ rows (Interp P ⟨T, 𝒮.τ, D, C, S⟩) c (cols.map Col.var)}
      | _ => TN) TN
    let T := P.items.foldl (fun T' (d : Item V.toNames) => match d with
      | .table _ true p _ _ _ _ => Function.update T' p (TN p)
      | _ => T') T
    (T, C, S, Ω)

/-- The obligations due at `k`.
    DEPARTURE (E4): only those whose `validate` holds, on the tables at `τ`, for every value of the variables of
    `validate` that the obligation's valuation leaves open. -/
def due (st : EState V) (τ : ℕ) (k : DKind × ℕ) : Set (Obligation V) :=
  let R : Interpretation V := fun p => {r | ∃ ℓ cols w a c, Item.table ℓ false p cols w a c ∈ P.items ∧ r ∈ window (st.T p) τ w}
  {o ∈ st.Ω | o.due = k ∧ ∀ u : Val V, (∀ x d, o.val x = some d → u x = some d) →
    u.dom = o.val.dom ∪ o.validate.fv → o.validate.holds R u}

/-- The events that obligations cause and suppress (the paper's obligations only cause, E4). -/
def caused (O : Set (Obligation V)) : Set (REv V) := {e | ∃ o ∈ O, o.sign = .plus ∧ o.e = e}
def suppressed (O : Set (Obligation V)) : Set (REv V) := {e | ∃ o ∈ O, o.sign = .minus ∧ o.e = e}

/-- `μ((T, T^○, Ω), σ, τ, D)`, with `n = |σ|`, returning `((T, T^○, Ω), C, S)`. -/
noncomputable def mu (TP : ℕ → Set (REv V)) (st : EState V) (n τ : ℕ) (D : Set (REv V)) :
    Option (EState V × Set (REv V) × Set (REv V)) :=
  let O := due P st τ (.tp, n)
  (Saturate P TP false n ⟨st.T, τ, D, caused O, suppressed O⟩ st.TN st.Ω).map fun (T, C, S, Ω) => (⟨T, st.TN, Ω⟩, C, S)

/-- `ν((T, T^○, Ω), σ, τ)` (l.911–918), with `n = |σ|`. -/
noncomputable def nu (TP : ℕ → Set (REv V)) (st : EState V) (n τ : ℕ) : Option (EState V × Option (Set (REv V))) :=
  let O := due P st τ (.tp, n) ∪ due P st τ (.ts, τ)
  if O = ∅ then some (st, none)
  else (Saturate P TP true n ⟨st.T, τ, ∅, caused O, suppressed O⟩ st.TN st.Ω).map fun (T, C, _, Ω) =>
    (⟨T, st.TN, Ω⟩, some C)

/-! ## Where the departures of EF change nothing -/

def Atom.varsOf (κ : EGuard V.toNames) : Set V.𝕍 := {x | ∃ γ ∈ κ.toList, x ∈ γ.vars}

/-- No `t == c` in the filter (E3). -/
def Filter.Plain : Filter V.toNames → Prop
  | .tt | .ff | .pred .. => True
  | .eq .. => False
  | .and φ ψ | .or φ ψ => φ.Plain ∧ ψ.Plain
  | .not φ => φ.Plain

/-- The paper's rule for a clause (E1), with the variables `X` that must be in every valuation (E2): each variable of the
    filter, and each of `X`, occurs in every conjunction of guards; without guards, `X` is among the filter's variables. -/
def Clause.Plain (X : Set V.𝕍) : Clause V.toNames → Prop
  | .guarded π φ => (∀ κ ∈ π.toList, (∀ f ∈ φ, f.fv ⊆ Atom.varsOf κ) ∧ X ⊆ Atom.varsOf κ) ∧ ∀ f ∈ φ, f.Plain
  | .filter φ => X ⊆ φ.fv ∧ φ.Plain

/-- An item that uses none of the additions. -/
def Item.Plain : Item V.toNames → Prop
  | .table _ _ _ _ _ a r => a.Plain ∅ ∧ ∀ c ∈ r, c.Plain ∅
  | .let_ _ filter _ cols c => c.Plain (if filter then {x | x ∈ cols.map Col.var} else ∅)
  -- E6: the groups first, then the results, as the paper's `v̄(ḡ) · w̄`
  | .agg _ _ cols _ _ gs ys c => cols.map Col.var = gs ++ ys ∧ c.Plain ∅
  -- E4: no `validate`, and no delayed suppression; E5: no `delay 0`
  | .rule _ sign _ _ delay next c φ => c.Plain ∅ ∧ φ = .tt ∧ (delay = none ∧ next = none ∨ sign = .plus) ∧ delay ≠ some 0
  | .sec _ => True

/-- **The programs for which the departures E1–E6 change nothing**: every item is plain. With `noTP` (E7), and `sfun` (E8)
    having no meaning, `mu`/`nu` are then those of the printed Algorithm 2, one step at a time, provided functions get their
    declared numbers of arguments and an aggregation has one column per group and per result, the results with distinct
    names that are not groups (proved outside this draft: `check/ThmD.lean`). -/
def Program.Plain (P : Program V.toNames) : Prop := ∀ d ∈ P.items, d.Plain

end Alg2


end Draft

end
