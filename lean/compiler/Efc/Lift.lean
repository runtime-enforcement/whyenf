import Efc.Simple

/-!
  **A LET in the body of a LET, put before it** (`lift`): `LET B(n) = (LET A(j) = α IN β) IN ψ` becomes
  `LET A(j) = α IN LET B(n) = β IN ψ`. The compiler copies the body of `B` where `B` has a constant or a variable twice,
  and a copy may have no LET. The new policy means the same.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-- `LET nm(xs) = body IN …`, with its note. -/
structure Let where
  note : String
  nm : String
  xs : List String
  body : MFOTL

/-- `φ` does not have the names of `ls`. -/
def fresh (ls : List Let) (φ : MFOTL) : Bool := ls.all fun l => okName l.nm && !(names φ).contains l.nm

/-- The lets of the two parts, if they do not change the other part. -/
def two (f : MFOTL → MFOTL → MFOTL) (ψ : MFOTL) : Option (List Let × MFOTL) → Option (List Let × MFOTL) → Option (List Let × MFOTL)
  | some (ls, φ'), some (ks, ψ') => if fresh ks φ' && fresh ls ψ then some (ls ++ ks, f φ' ψ') else none
  | _, _ => none

/-- The lets of `φ` in their order, and `φ` without them. Those in aggregations stay. -/
def raise : MFOTL → Option (List Let × MFOTL)
  | .note h (.letin e xs φ ψ) => match raise φ, raise ψ with
    | some (ls, φ'), some (ks, ψ') => if fresh ls ψ then some (ls ++ ⟨h, e, xs, φ'⟩ :: ks, ψ') else none
    | _, _ => none
  | .note h φ => (raise φ).map fun (ls, φ) => (ls, .note h φ)
  | .neg φ => (raise φ).map fun (ls, φ) => (ls, .neg φ)
  | .ex x φ => (raise φ).map fun (ls, φ) => (ls, .ex x φ)
  | .prev i φ => (raise φ).map fun (ls, φ) => (ls, .prev i φ)
  | .next i φ => (raise φ).map fun (ls, φ) => (ls, .next i φ)
  | .and φ ψ => two .and ψ (raise φ) (raise ψ)
  | .since i φ ψ => two (.since i) ψ (raise φ) (raise ψ)
  | .«until» i φ ψ => two (.«until» i) ψ (raise φ) (raise ψ)
  | φ => some ([], φ)

def wrap (ls : List Let) (φ : MFOTL) : MFOTL := ls.foldr (fun l φ => .note l.note (.letin l.nm l.xs l.body φ)) φ

/-- `φ`, where no body of a let has a let (outside aggregations), if the names allow it. -/
def lift : MFOTL → MFOTL
  | .note h (.letin e xs φ ψ) => match raise φ with
    | some (ls, φ') => if fresh ls ψ then wrap ls (.note h (.letin e xs φ' (lift ψ))) else .note h (.letin e xs φ (lift ψ))
    | none => .note h (.letin e xs φ (lift ψ))
  | .note h φ => .note h (lift φ)
  | .neg φ => .neg (lift φ)
  | .ex x φ => .ex x (lift φ)
  | .prev i φ => .prev i (lift φ)
  | .next i φ => .next i (lift φ)
  | .and φ ψ => .and (lift φ) (lift ψ)
  | .since i φ ψ => .since i (lift φ) (lift ψ)
  | .«until» i φ ψ => .«until» i (lift φ) (lift ψ)
  | φ => φ

/-- **The policy for the second attempt, as far as it means the same**: `simple`, then `lift`; nothing if this changes nothing. -/
def prepare (φ : MFOTL) : Option MFOTL :=
  let ψ := lift ((simple φ).getD φ)
  if !(fvL φ).isEmpty || ψ == φ then none else some ψ
end Efc.Pol
