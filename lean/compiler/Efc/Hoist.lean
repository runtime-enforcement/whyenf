import Efc.LetMore

/-!
  **Terms in the uses of LETs, for the further attempts** (`spread`). `flat` writes `e(t)` as `EXISTS y. (y = t AND e(y))`.
  Two steps make this usable in more places; each gives a policy that means the same (`Proof/New/Hoist.lean`):
  * `turn`: where the policy asks for the formula, so that its effects are causes, `FORALL y. (y = t IMPLIES e(y))`. The
    compiler does not cause an `EXISTS` with a condition. The `FORALL` of several arguments stand together (`imply`).
  * `hoist`: the other `EXISTS` go before the conjunction that they are part of, so that its other parts can give values to
    the variables of `t`.
-/

namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-! ## `turn` -/

def isOne : EnfflashVerified.Const → Bool
  | .Int 1 => true
  | _ => false

/-- `ε IMPLIES φ`, with the `FORALL` of `φ` before it. -/
def imply (ε : MFOTL) : MFOTL → MFOTL
  | .note h (.neg (.ex x (.neg φ))) =>
    if h == words ["all"] && !(fvL ε).contains x then .note h (.neg (.ex x (.neg (imply ε φ))))
    else .note (words ["imp", "N"]) (.neg (.and ε (.neg (.note h (.neg (.ex x (.neg φ)))))))
  | φ => .note (words ["imp", "N"]) (.neg (.and ε (.neg φ)))

/-- `EXISTS y. (y = t AND φ)` as `FORALL y. (y = t IMPLIES φ)`, where `φ` is asked for (`p`). Not inside LETs and aggregations. -/
def turn : Bool → MFOTL → MFOTL
  | p, .note h (.ex y (.note k (.and (.note q (.eq (.app g [.var z, t]) c)) φ))) =>
    if p && z == y && g == "eq" && isOne c && !(Term.varsL t).contains y then
      .note (words ["all"]) (.neg (.ex y (.neg (imply (.note q (.eq (.app g [.var z, t]) c)) (turn p φ)))))
    else .note h (.ex y (.note k (.and (.note q (.eq (.app g [.var z, t]) c)) (turn p φ))))
  | p, .note h φ => .note h (turn p φ)
  | p, .neg φ => .neg (turn (!p) φ)
  | p, .ex x φ => .ex x (turn p φ)
  | p, .prev i φ => .prev i (turn p φ)
  | p, .next i φ => .next i (turn p φ)
  | p, .and φ ψ => .and (turn p φ) (turn p ψ)
  | p, .since i φ ψ => .since i (turn p φ) (turn p ψ)
  | p, .«until» i φ ψ => .«until» i (turn p φ) (turn p ψ)
  | p, .letin e xs φ ψ => .letin e xs φ (turn p ψ)
  | _, φ => φ

/-! ## `hoist` -/

/-- `∃xs. φ` -/
def exAll (p : List String × MFOTL) : MFOTL := p.1.foldr (fun x φ => .note (words ["ex"]) (.ex x φ)) p.2

/-- `φ` as `∃xs. ψ`: the quantifiers of the parts of a conjunction, before it. `b`: `φ` is right below a note, or part of a
    conjunction that is. A quantifier that is free in the other part stays where it is. -/
def up : Bool → MFOTL → List String × MFOTL
  | _, .note h (.ex x φ) =>
    let p := up false φ
    if h = words ["ex"] then (x :: p.1, p.2) else ([], .note h (.ex x (exAll p)))
  | _, .note h φ => let p := up true φ; (p.1, .note h p.2)
  | b, .and φ ψ =>
    let p := up b φ
    let q := up b ψ
    if b && [p.2, q.2].all aggOk && !(fvL q.2).any p.1.contains && !(fvL p.2).any q.1.contains then (p.1 ++ q.1, .and p.2 q.2)
    else ([], .and (exAll p) (exAll q))
  | _, .neg φ => ([], .neg (exAll (up false φ)))
  | _, .ex x φ => ([], .ex x (exAll (up false φ)))
  | _, .prev i φ => ([], .prev i (exAll (up false φ)))
  | _, .next i φ => ([], .next i (exAll (up false φ)))
  | _, .since i φ ψ => ([], .since i (exAll (up false φ)) (exAll (up false ψ)))
  | _, .«until» i φ ψ => ([], .«until» i (exAll (up false φ)) (exAll (up false ψ)))
  | _, .letin e xs φ ψ => ([], .letin e xs (exAll (up false φ)) (exAll (up false ψ)))
  | _, φ => ([], φ)

/-- **Each `EXISTS` before the conjunction that it is part of**, so that the other parts can give values to the variables of
    its terms: `h(x) AND EXISTS y. (eq(y, f(x)) = 1 AND e(y))` becomes `EXISTS y. (h(x) AND (eq(y, f(x)) = 1 AND e(y)))`. -/
def hoist (φ : MFOTL) : MFOTL := exAll (up false (uniq [] φ).1)

/-- Both steps, if they change something. -/
def spread (φ : MFOTL) : Option MFOTL := if (fvL φ).isEmpty then (fun ψ => if ψ == φ then none else some ψ) (hoist (turn true φ)) else none
end Efc.Pol
