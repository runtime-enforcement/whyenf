/-
  **The formulas of the proofs** (`UFormula`), and when an infinite trace satisfies them: the logic of the paper
  (`Paper/MFOTL.lean`) with `until`, which the compiler accepts, and `t = c` for any term `t`. The formula that a policy
  stands for is `Gen.formula` (`Tool.lean`). The text to read has its own formulas, `MFOTL` (`../../trusted/Spec/`);
  `Proof/New/Bridge/` shows that both mean the same.
-/
import Paper.MFOTL
import Efc.Syntax

namespace EnfflashVerified
open Paper

variable {Voc : Vocabulary}

/-! ## Formulas and satisfaction -/

inductive UFormula (Voc : Vocabulary) where
  | top : UFormula Voc
  | pred : Voc.ℰ → List (Term Voc) → UFormula Voc
  | neg : UFormula Voc → UFormula Voc
  | and : UFormula Voc → UFormula Voc → UFormula Voc
  | ex : Voc.𝕍 → UFormula Voc → UFormula Voc
  | next : Interval → UFormula Voc → UFormula Voc
  | prev : Interval → UFormula Voc → UFormula Voc
  | since : Interval → UFormula Voc → UFormula Voc → UFormula Voc
  | «until» : Interval → UFormula Voc → UFormula Voc → UFormula Voc
  | letin : Voc.ℰ → List Voc.𝕍 → UFormula Voc → UFormula Voc → UFormula Voc
  | agg : List Voc.𝕍 → Voc.Ω → List (Term Voc) → List Voc.𝕍 → UFormula Voc → UFormula Voc
  /-- `t = c`: the paper has it for variables `t` only; the compiler writes comparisons so,
      as `lt(x, y) = 1`. -/
  | eq : Term Voc → Voc.𝔻 → UFormula Voc

namespace UFormula

/-- The free variables, as in the paper. -/
def fv : UFormula Voc → Set Voc.𝕍
  | top => ∅
  | pred _ ts => Term.varsList ts
  | neg φ => fv φ
  | and φ ψ => fv φ ∪ fv ψ
  | ex x φ => fv φ \ {x}
  | next _ φ => fv φ
  | prev _ φ => fv φ
  | since _ φ ψ => fv φ ∪ fv ψ
  | «until» _ φ ψ => fv φ ∪ fv ψ
  | letin _ _ _ ψ => fv ψ
  | agg ys _ _ gs _ => {x | x ∈ gs} ∪ {x | x ∈ ys}
  | eq t _ => Term.vars t

/-- `v, i ⊨_σ φ`: Figure 1 of the paper on infinite traces, with `until`. -/
def sat : UFormula Voc → Str Voc.toSignature → Val Voc → ℕ → Prop
  | .top, _, _, _ => True
  | .pred e ts, σ, v, i =>
      ∃ ds, Term.evalList v ts = some ds ∧ ∃ ev ∈ σ.D i, ev.e = e ∧ ev.args = ds
  | .neg φ, σ, v, i => ¬ φ.sat σ v i
  | .and φ ψ, σ, v, i => φ.sat σ v i ∧ ψ.sat σ v i
  | .ex x φ, σ, v, i => ∃ d, φ.sat σ (v.upd x d) i
  | .next I φ, σ, v, i => φ.sat σ v (i + 1) ∧ σ.τ (i + 1) - σ.τ i ∈ I
  | .prev I φ, σ, v, i => i > 0 ∧ φ.sat σ v (i - 1) ∧ σ.τ i - σ.τ (i - 1) ∈ I
  | .since I φ ψ, σ, v, i =>
      ∃ j ≤ i, σ.τ i - σ.τ j ∈ I ∧ ψ.sat σ v j ∧ ∀ k, j < k → k ≤ i → φ.sat σ v k
  | .«until» I φ ψ, σ, v, i =>
      ∃ j ≥ i, σ.τ j - σ.τ i ∈ I ∧ ψ.sat σ v j ∧ ∀ k, i ≤ k → k < j → φ.sat σ v k
  | .letin e xs φ ψ, σ, v, i => ψ.sat (σ.extend e xs φ.fv (fun v' j => φ.sat σ v' j)) v i
  | .agg ys ω ss gs φ, σ, v, i =>
      let 𝒢 := {v' : Val Voc | (∀ x, (v' x).isSome ↔ x ∈ φ.fv) ∧
                  gs.map v' = gs.map v ∧ φ.sat σ v' i}
      𝒢.Nonempty ∧ ∃ h𝒢 : 𝒢.Finite, ∃ M : Multiset (Fin (Voc.ι' ω).1 → Voc.𝔻),
        M.map some = h𝒢.toFinset.val.map (fun v' => (Term.evalList v' ss).bind (toVec _)) ∧
        ∃ y, ((ys.map v).mapM id).bind (toVec _) = some y ∧ y ∈ Voc.ωhat ω M
  | .eq t c, _, v, _ => Term.eval v t = some c

/-- `v, i ⊨_σ φ` on a trace, which must be infinite. -/
def satTr (φ : UFormula Voc) (σ : Trace Voc.toSignature) (v : Val Voc) (i : ℕ) : Prop :=
  σ.length = ⊤ ∧ φ.sat σ.toStr v i

end UFormula

/-! ## Intervals, in seconds -/

/-- The length of a span in seconds, if it has one. -/
def seconds : Efc.Span → Option ℕ
  | .second u => if 0 ≤ u then some u.toNat else none
  | .minute u o => if 0 ≤ u * 60 + o then some (u * 60 + o).toNat else none
  | .hour u o => if 0 ≤ u * 3600 + o then some (u * 3600 + o).toNat else none
  | .day u o => if 0 < u * 86400 - 3600 + o then some (u * 86400 - 3600 + o).toNat else none
  | .month u o => if 0 < u * 86400 * 28 - 3600 + o then some (u * 86400 * 28 - 3600 + o).toNat else none
  | .year u o => if 0 < u * 86400 * 365 - 3600 + o then some (u * 86400 * 365 - 3600 + o).toNat else none

/-- `[a, b]` or `[a, ∞)` in seconds. -/
def interval : Efc.Interval → Option Interval
  | .B a b => do
    let a ← seconds a
    let b ← seconds b
    if h : a ≤ b then some (Interval.icc a b (by exact_mod_cast h)) else none
  | .U a => do
    let a ← seconds a
    some (Interval.icc a ⊤ le_top)

end EnfflashVerified
