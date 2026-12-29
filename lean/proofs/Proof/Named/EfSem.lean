/-
  **The meaning of a file's program on the syntax of the loader.** The loader works on `SrcItem`; `di` (EfDi.lean)
  gives the item of the trusted program (`Lang.Item`) for one of them. Here is what `Lang` says about a term, a guard and a
  filter, in the words of the loader's syntax. Nothing is defined a second time: `value`, `atomHolds` and `holds` are those
  of `Lang`, on the translated syntax.
-/
import Proof.Named.EfDi
import Spec.Tool
import trusted.Ef.Enforcer
import EnfflashCore.EvalBasics
import Efc.EfLoad

namespace EnfflashVerified.Gen.Ef
open Efc.EF.Src Efc.EfLoad EfRead EnfflashCore

variable {V : Type} [Vals V]

/-- What the constants and the aggregations of a file mean, by the names that the trusted program has for them: the same as
    `M` says. `ι`, `ιF` and `ι'` are the arities, which EF does not read. -/
class NamesOf (M : Meaning V) where
  const : EnfflashVerified.Const → V
  const_of : ∀ d, const (ofVal d) = Vals.of d
  agg : String → ℕ → Multiset (List V) → Finset (List V)
  agg_of : ∀ (op : Efc.Core.Operator) (n m : ℕ) (X : Multiset (List V)), X ≠ 0 → (∀ r ∈ X, r.length = n) →
    ∀ w, w ∈ agg (opName op) m X ↔ w ∈ M.agg op n m X ∧ w.length = m
  ι : String → ℕ
  ιF : String → ℕ
  ι' : String → ℕ × ℕ

/-- The vocabulary of the trusted program (`Meaning.voc` of trusted/Spec/Tool.lean, if `V` is `Value`). -/
abbrev VE (M : Meaning V) [NamesOf M] : Lang.Vocabulary where
  𝔻 := V
  ℰ := String
  ι := NamesOf.ι M
  𝕍 := String
  𝔽 := String
  Ω := String
  𝕂 := EnfflashVerified.Const
  ne𝔻 := ⟨Vals.of (.int 0)⟩
  ιF := NamesOf.ιF M
  ι' := NamesOf.ι' M
  fhat := M.fn
  ωhat := NamesOf.agg M
  val := NamesOf.const M

variable (M : Meaning V) [NamesOf M]

/-- A valuation: a value for some of the variables. -/
abbrev Vl := Lang.Val (VE M)

/-- An interpretation: the rows of each relation. -/
abbrev Rels (V : Type) := String → Set (List V)

/-- The rows of each table, with the times when they were added. -/
abbrev Tables (V : Type) := String → Set (ℕ × List V)

/-- An event with its arguments. -/
abbrev Fact (V : Type) := String × List V

variable {M}

/-- `⟦t⟧_v`. -/
noncomputable def ev (v : Vl M) (t : TE) : Option V := Lang.Term.eval? (V := VE M) v (dt t)

/-- `⟦t̄⟧_v`, if `v` has all variables of `t̄`. -/
noncomputable def value (v : Vl M) (ts : List TE) : Option (List V) := Lang.evalList? (V := VE M) v (ts.map dt)

def argTerm : PA → TE
  | .var x => .var x
  | .lit d => .lit d

/-- `v ⊨_R γ` for an atom `γ` of a guard. -/
def atomHolds (R : Rels V) (v : Vl M) (γ : GP) : Prop := Lang.Atom.holds (V := VE M) R v (dg γ)

/-- `v ⊨_R φ` for a filter `φ`. -/
def holds (R : Rels V) (v : Vl M) (φ : FE) : Prop := Lang.Filter.holds (V := VE M) R v (df φ)

/-! ### Terms -/

theorem ev_var (v : Vl M) (x : String) : ev v (.var x) = v x := by
  unfold ev; rw [dt]; exact eval?_var (Voc := VE M) v x
theorem ev_lit (v : Vl M) (d : Efc.EF.Val) : ev v (.lit d) = some (Vals.of d) := by
  unfold ev; rw [dt]; exact (eval?_const (Voc := VE M) v _).trans (congrArg some (NamesOf.const_of d))
theorem ev_app (v : Vl M) (f : String) (ts : List TE) : ev v (.app f ts) = (value v ts).map (M.fn f) := by
  unfold ev; rw [dt]; exact eval?_app (Voc := VE M) v f _

theorem value_nil (v : Vl M) : value v [] = some [] := rfl

theorem value_cons (v : Vl M) (t : TE) (ts : List TE) :
    value v (t :: ts) = (ev v t).bind fun d => (value v ts).map (d :: ·) := evalList?_cons (Voc := VE M) v _ _

theorem value_mapM (v : Vl M) : ∀ ts : List TE, value v ts = ts.mapM (ev v)
  | [] => rfl
  | t :: ts => by
    rw [value_cons, value_mapM v ts, List.mapM_cons]
    cases ev v t <;> [rfl; skip]
    cases ts.mapM (ev v) <;> rfl

/-! ### Guards and filters -/

theorem term_da (a : PA) : Lang.GArg.term (V := VE M) (da a) = dt (argTerm a) := by cases a <;> simp [argTerm, da, dt, Lang.GArg.term]

theorem atomHolds_event {R : Rels V} {v : Vl M} {p : String} {zs : List PA} :
    atomHolds R v (.event p zs) ↔ ∃ r ∈ R p, value v (zs.map argTerm) = some r := by
  unfold atomHolds value
  simp only [dg, Lang.Atom.holds]
  have : (zs.map da).map (Lang.GArg.term (V := VE M)) = (zs.map argTerm).map dt := by
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun a _ => term_da a
  rw [← this]

theorem atomHolds_eq {R : Rels V} {v : Vl M} {x : String} {d : Efc.EF.Val} :
    atomHolds R v (.eqConst x d) ↔ v x = some (Vals.of d) := by
  rw [← NamesOf.const_of (M := M) d]; exact Iff.rfl

theorem holds_bool {R : Rels V} {v : Vl M} {b : Bool} : holds R v (.bool b) ↔ b = true := by
  cases b <;> simp [holds, df, Lang.Filter.holds]
theorem holds_lookup {R : Rels V} {v : Vl M} {p : String} {ts : List TE} :
    holds R v (.lookup p ts) ↔ ∃ r ∈ R p, value v ts = some r := Iff.rfl
theorem holds_cmp {R : Rels V} {v : Vl M} {s t : TE} {op : Efc.EF.Cmp} :
    holds R v (.cmp s op t) ↔ ∃ a b, value v [s, t] = some [a, b] ∧ M.fn (opFn op) [a, b] = Vals.of (.int 1) := by
  have h1 : holds R v (.cmp s op t) ↔ (value v [s, t]).map (M.fn (opFn op)) = some (Vals.of (.int 1)) := by
    rw [← NamesOf.const_of (M := M) (.int 1), ← ev_app]
    unfold ev; rw [dt]; exact Iff.rfl
  rw [h1, value_cons, value_cons, value_nil]
  cases ev v s <;> cases ev v t <;> simp
theorem holds_and {R : Rels V} {v : Vl M} {a b : FE} : holds R v (.and a b) ↔ holds R v a ∧ holds R v b := Iff.rfl
theorem holds_or {R : Rels V} {v : Vl M} {a b : FE} : holds R v (.or a b) ↔ holds R v a ∨ holds R v b := Iff.rfl
theorem holds_not {R : Rels V} {v : Vl M} {a : FE} : holds R v (.not a) ↔ ¬ holds R v a := Iff.rfl

/-! ### Variables -/

variable (M) in
mutual
theorem mem_teVars (x : String) : ∀ t : TE, x ∈ teVars t ↔ x ∈ Lang.Term.vars (VE M) (dt t)
  | .var y => by simp [teVars, dt, Lang.Term.vars]
  | .lit _ => by simp [teVars, dt, Lang.Term.vars]
  | .app _ ts => by
    simp only [teVars, dt, Lang.Term.vars, Set.mem_setOf_eq, exists_prop]; exact mem_tesVars x ts
theorem mem_tesVars (x : String) : ∀ ts : List TE, x ∈ tesVars ts ↔ ∃ t ∈ ts.map dt, x ∈ Lang.Term.vars (VE M) t
  | [] => by simp [tesVars]
  | t :: ts => by
    rw [tesVars, List.mem_append, mem_teVars x t, mem_tesVars x ts]; simp
end

theorem tesVars_args (zs : List PA) : tesVars (zs.map argTerm) = zs.flatMap paVars := by
  induction zs with
  | nil => rfl
  | cons a zs ih => cases a <;> simp [tesVars, argTerm, teVars, paVars, ih]

variable (M) in
theorem mem_atomVars (x : String) (γ : GP) : x ∈ Lang.Atom.vars (V := VE M) (dg γ) ↔ x ∈ gpVars γ := by
  cases γ with
  | event p zs =>
    rw [show gpVars (.event p zs) = tesVars (zs.map argTerm) from (tesVars_args zs).symm, mem_tesVars M]
    simp only [dg, Lang.Atom.vars, Set.mem_setOf_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩; exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, by rw [← term_da]; exact hx⟩
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hx⟩; exact ⟨_, ⟨a, ha, rfl⟩, by rw [term_da]; exact hx⟩
  | eqConst y d => simp [dg, Lang.Atom.vars, gpVars]

variable (M) in
theorem mem_filterVars (x : String) : ∀ φ : FE, x ∈ Lang.Filter.fv (V := VE M) (df φ) ↔ x ∈ feVars φ
  | .bool b => by cases b <;> simp [df, Lang.Filter.fv, feVars]
  | .lookup _ ts => (mem_tesVars M x ts).symm
  | .cmp s _ t => by
    have h := mem_tesVars M x [s, t]
    simp only [tesVars, List.append_nil] at h
    simp only [feVars, h, df, Lang.Filter.fv, Lang.Term.vars, Set.mem_setOf_eq, exists_prop, List.map_cons, List.map_nil]
  | .and a b => by simp only [df, Lang.Filter.fv, feVars, Set.mem_union, List.mem_append, mem_filterVars x a, mem_filterVars x b]
  | .or a b => by simp only [df, Lang.Filter.fv, feVars, Set.mem_union, List.mem_append, mem_filterVars x a, mem_filterVars x b]
  | .not a => by simp only [df, Lang.Filter.fv, feVars, mem_filterVars x a]

end EnfflashVerified.Gen.Ef
