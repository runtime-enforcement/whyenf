/-
  MFOTL with `until`: the logic of the formulas that the compiler accepts.

  The paper (`../../paper/Paper/MFOTL.lean`, main.tex §2) restricts MFOTL to `eventually` as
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

namespace UFormula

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
