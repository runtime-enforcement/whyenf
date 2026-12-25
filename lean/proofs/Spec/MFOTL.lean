/-
  MFOTL with `until`: the logic of the formulas that the compiler accepts.

  The paper (`../lean/Paper/MFOTL.lean`, main.tex §2) restricts MFOTL to `eventually` as
  the only future operator, "a deliberate restriction to the fragment we enforce"; the
  compiler accepts `until` (Hublet et al. 2025). This is the paper's MFOTL with `until`
  added, and everything else taken from the paper: terms, intervals, traces, valuations,
  let bindings and aggregations (which also give the meaning of table operators: an
  operator of `Ω` gives a finite set of rows from a multiset of rows). One more atom: `t = c`
  for any term `t`, where the paper has `x = c`.

  `v, i ⊨ φ U_I ψ` iff there is `j ≥ i` with `τ_j − τ_i ∈ I`, `v, j ⊨ ψ`, and
  `v, k ⊨ φ` for all `i ≤ k < j`.
-/
import Spec.Engine

namespace EnfflashVerified
open Paper

variable {Voc : Vocabulary}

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

/-- `v, i ⊨_σ φ`: Figure 1 of the paper, with `until`. -/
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

/-- `v, i ⊨_σ φ` on a trace (infinite, as in the paper). -/
def satTr (φ : UFormula Voc) (σ : Trace Voc.toSignature) (v : Val Voc) (i : ℕ) : Prop :=
  σ.length = ⊤ ∧ φ.sat σ.toStr v i

/-- `◇_I φ = ⊤ U_I φ`, `□φ = ¬◇¬φ`. -/
def eventually (I : Interval) (φ : UFormula Voc) : UFormula Voc := .«until» I .top φ
def always (φ : UFormula Voc) : UFormula Voc := .neg (eventually Interval.univ (.neg φ))

/-- A formula of the paper is one with `until` (its `◇_I φ` is `⊤ U_I φ`). -/
def ofPaper : Formula Voc → UFormula Voc
  | .top => .top
  | .pred e ts => .pred e ts
  | .neg φ => .neg (ofPaper φ)
  | .and φ ψ => .and (ofPaper φ) (ofPaper ψ)
  | .ex x φ => .ex x (ofPaper φ)
  | .next I φ => .next I (ofPaper φ)
  | .prev I φ => .prev I (ofPaper φ)
  | .eventually I φ => eventually I (ofPaper φ)
  | .since I φ ψ => .since I (ofPaper φ) (ofPaper ψ)
  | .letin e xs φ ψ => .letin e xs (ofPaper φ) (ofPaper ψ)
  | .agg ys ω ss gs φ => .agg ys ω ss gs (ofPaper φ)
  | .eq x c => .eq (.var x) c

end UFormula

end EnfflashVerified
