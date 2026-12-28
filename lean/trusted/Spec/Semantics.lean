/-
  **What formulas mean**: signatures and vocabularies (§1 of OneEF), the value of a term, its variables, structures,
  free variables and `v, i ⊨_σ φ` (§2, Figure 1).
  The text is the approved one (OneEF), cut by whole lines (alice/one/layout.py); see OneEF for the departures.
-/
import Mathlib
import trusted.Spec.Mfotl

noncomputable section
namespace Draft

/-- A signature `Σ = (𝔻, ℰ, ι)`.
    DEPARTURE (V0): `ℰ` need not be finite. The tool names events by strings; a theorem that needs finitely many names
    says `[Finite Voc.ℰ]`. -/
structure Signature where
  𝔻 : Type
  ℰ : Type
  ι : ℰ → ℕ

/-- The vocabulary (§2.2): the signature, the names, and what functions, aggregations and constants mean.
    DEPARTURE (V1): `fhat` is given on all lists of values, not on `𝔻^{ι(f)}`: the tool's functions take lists. The paper
    applies `f` only to `ι(f)` arguments, so nothing it says depends on the other values.
    DEPARTURE (V2): `ωhat` takes a multiset of rows and the number `m` of result columns, and gives rows (lists), for the same
    reason (`ι'(ω) = (n, m)` in the paper).
    V5: the arities `ιF` of the functions and `ι'` of the aggregations are the paper's; `Formula.ArityOK` says that a formula
    applies every name to as many arguments as its arity says, which the paper's terms and formulas do by construction. -/
structure Vocabulary extends Signature, Names where
  [ne𝔻 : Nonempty 𝔻]
  [dec𝕍 : DecidableEq 𝕍]
  [decℰ : DecidableEq ℰ]
  ιF : 𝔽 → ℕ
  ι' : Ω → ℕ × ℕ
  fhat : 𝔽 → List 𝔻 → 𝔻
  ωhat : Ω → ℕ → Multiset (List 𝔻) → Finset (List 𝔻)
  val : 𝕂 → 𝔻

attribute [instance] Vocabulary.ne𝔻 Vocabulary.dec𝕍 Vocabulary.decℰ

section Sem
variable (V : Vocabulary)

/-- `⟦t⟧_v` (Figure 1).
    DEPARTURE (F6): valuations give every variable a value; Figure 1 looks at `v` only on `fv(φ)`, and the domain is not
    empty. -/
def Term.eval (v : V.𝕍 → V.𝔻) : Term V.toNames → V.𝔻
  | .var x => v x
  | .const c => V.val c
  | .app f ts => V.fhat f (ts.map (Term.eval v))

def Term.vars : Term V.toNames → Set V.𝕍
  | .var x => {x}
  | .const _ => ∅
  | .app _ ts => {x | ∃ t, ∃ _ : t ∈ ts, x ∈ Term.vars t}

/-- V5: every function is applied to `ιF f` arguments. -/
def Term.ArityOK : Term V.toNames → Prop
  | .var _ | .const _ => True
  | .app f ts => ts.length = V.ιF f ∧ ∀ t, ∀ _ : t ∈ ts, Term.ArityOK t

/-- V5: every name is applied to as many arguments as its arity says: events and lets `ι`, functions `ιF`, and an
    aggregation `ω` with `ι'(ω) = (n, m)` to `n` terms with `m` results. -/
def Formula.ArityOK : Formula V.toNames → Prop
  | .top => True
  | .pred e ts => ts.length = V.ι e ∧ ∀ t ∈ ts, t.ArityOK V
  | .neg φ | .ex _ φ | .next _ φ | .prev _ φ | .note _ φ => φ.ArityOK
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => φ.ArityOK ∧ ψ.ArityOK
  | .letin e xs φ ψ => xs.length = V.ι e ∧ φ.ArityOK ∧ ψ.ArityOK
  | .agg ys ω ts _ φ => V.ι' ω = (ts.length, ys.length) ∧ (∀ t ∈ ts, t.ArityOK V) ∧ φ.ArityOK
  | .eq t _ => t.ArityOK V

/-- What a formula is evaluated on: timestamps, and the events of each time-point (`Str` in `Paper/MFOTL.lean`). -/
structure Str where
  τ : ℕ → ℕ
  D : ℕ → Set (V.ℰ × List V.𝔻)

variable {V}

/-- `fv(φ)` (l.585). -/
def Formula.fv : Formula V.toNames → Set V.𝕍
  | .top => ∅
  | .pred _ ts => {x | ∃ t ∈ ts, x ∈ t.vars V}
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ => φ.fv
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => φ.fv ∪ ψ.fv
  | .ex x φ => φ.fv \ {x}
  | .letin _ _ _ ψ => ψ.fv
  | .agg ys _ _ gs _ => {x | x ∈ gs} ∪ {x | x ∈ ys}
  | .eq t _ => t.vars V

/-- `v, i ⊨_σ φ` (Figure 1). -/
def Formula.sat : Formula V.toNames → Str V → (V.𝕍 → V.𝔻) → ℕ → Prop
  | .top, _, _, _ => True
  | .pred e ts, σ, v, i => (e, ts.map (Term.eval V v)) ∈ σ.D i
  | .neg φ, σ, v, i => ¬ φ.sat σ v i
  | .and φ ψ, σ, v, i => φ.sat σ v i ∧ ψ.sat σ v i
  | .ex x φ, σ, v, i => ∃ d, φ.sat σ (Function.update v x d) i
  | .next I φ, σ, v, i => φ.sat σ v (i + 1) ∧ σ.τ (i + 1) - σ.τ i ∈ I
  | .prev I φ, σ, v, i => i > 0 ∧ φ.sat σ v (i - 1) ∧ σ.τ i - σ.τ (i - 1) ∈ I
  | .since I φ ψ, σ, v, i => ∃ j ≤ i, σ.τ i - σ.τ j ∈ I ∧ ψ.sat σ v j ∧ ∀ k, j < k → k ≤ i → φ.sat σ v k
  | .«until» I φ ψ, σ, v, i => ∃ j ≥ i, σ.τ j - σ.τ i ∈ I ∧ ψ.sat σ v j ∧ ∀ k, i ≤ k → k < j → φ.sat σ v k
  -- `σ[e ↦ φ]`: each time-point `j` also has `e(x̄)` for the solutions of `φ` at `j`
  | .letin e xs φ ψ, σ, v, i =>
      ψ.sat ⟨σ.τ, fun j => σ.D j ∪ {ev | ∃ v', ev = (e, xs.map v') ∧ φ.sat σ v' j}⟩ v i
  -- `v(ȳ) ∈ ωhat⟅⟦t̄⟧_{v'} ∣ v' ∈ 𝒢⟆`, `𝒢` finite and non-empty: the solutions of `φ` that agree with `v` on `ḡ`
  -- CHANGED from the approved spec (`Spec/Tool.lean`), to follow Figure 1: the group variables and the variables of `t̄`
  -- must be free in `φ`. Figure 1 has `dom(v') = fv(φ)`, so otherwise no `v'` agrees with `v` on `ḡ`, or `⟦t̄⟧_{v'}` is
  -- undefined, and the formula is false. Outside `fv(φ)`, `v'` is `v` (valuations are total, F6). The tool's compiler
  -- checks this (`ok`) on the policy that it compiles: the given one with its LETs renamed or, if that is refused, the
  -- rewritten one (`stronger`). So a policy with an aggregation that breaks the condition can still be accepted, if the
  -- rewriting removes it.
  | .agg ys ω ts gs φ, σ, v, i =>
      let 𝒢 := {v' | φ.sat σ v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.fv, v' x = v x}
      (∀ x ∈ gs, x ∈ φ.fv) ∧ (∀ t ∈ ts, t.vars V ⊆ φ.fv) ∧ 𝒢.Nonempty ∧ ∃ fin : 𝒢.Finite,
        ys.map v ∈ V.ωhat ω ys.length (fin.toFinset.val.map fun v' => ts.map (Term.eval V v'))
  | .eq t c, _, v, _ => t.eval V v = V.val c
  | .note _ φ, σ, v, i => φ.sat σ v i

end Sem

end Draft

end
