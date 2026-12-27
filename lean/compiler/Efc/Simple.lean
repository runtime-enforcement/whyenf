import Efc.Pull

/-!
  **Constants and quantifiers without use, left out** (`simple`): `p() AND TRUE` becomes `p()`, and `EXISTS y. φ` becomes `φ`
  if `y` is not free in `φ`. Such a `y` has no type, and the compiler refuses it. The new policy means the same.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-- `TRUE` or `FALSE` -/
def con : MFOTL → Option Bool
  | .top | .note _ .top => some true
  | .neg .top | .note _ (.neg .top) => some false
  | _ => none

def cst (b : Bool) : MFOTL := if b then tt else ff

/-! For a part `φ` with these parts of its own: something shorter, or `φ`. -/

/-- `EXISTS x. ψ`, `FORALL x. ψ` -/
def quant (x : String) (ψ φ : MFOTL) : MFOTL :=
  match con ψ with
  | some b => cst b
  | none => if (fvL ψ).contains x || !aggOk ψ then φ else ψ

/-- The conjuncts, up to the next note. -/
def ands : MFOTL → List MFOTL
  | .and φ ψ => φ :: ands ψ
  | φ => [φ]
def ors : MFOTL → List MFOTL
  | .neg (.and (.neg φ) (.neg ψ)) => φ :: ors ψ
  | φ => [φ]

def join (p : Bool) : List MFOTL → MFOTL
  | [] => cst p
  | [φ] => φ
  | φs => .note (words [if p then "and" else "or", "N", toString φs.length]) (if p then conj φs else disj φs)

/-- `h` is the note of an `AND` (`p`), `OR` of `n` parts without a side. -/
def noSide (p : Bool) (n : Nat) (h : String) : Bool := h == words [if p then "and" else "or", "N", toString n]

/-- `AND` (`p`), `OR` of `φs`, with the note `h`. A note that says which side to enforce is not lost: with such a note, the
    part stays as it is, unless one side only is left. -/
def junct (p : Bool) (h : String) (φs : List MFOTL) (φ : MFOTL) : MFOTL :=
  if φs.any (con · == some !p) then cst !p
  else
    let ψs := φs.filter (con · != some p)
    if ψs.length ≤ 1 || ψs.length < φs.length && noSide p φs.length h then join p ψs
    else φ

/-- `a IMPLIES b` -/
def impl (a b φ : MFOTL) : MFOTL :=
  match con a, con b with
  | some false, _ | _, some true => tt
  | some true, _ => b
  | _, some false => nt a
  | _, _ => φ

/-- `a SINCE ψ`, `a UNTIL ψ` -/
def span (I : PInterval) (a ψ φ : MFOTL) : MFOTL :=
  match con ψ, con a with
  | some false, _ => ff
  | some true, _ => if I.lo == 0 then tt else φ
  | none, some false => if I.lo == 0 then ψ else ff
  | none, _ => φ

/-- `HISTORICALLY ψ`, `ALWAYS ψ` -/
def every (I : PInterval) (ψ φ : MFOTL) : MFOTL :=
  match con ψ with
  | some true => tt
  | some false => if I.lo == 0 then ff else φ
  | none => φ

/-- The part `.note h φ`, without its constants and its quantifier if that has no use. -/
def tidy (h : String) : MFOTL → MFOTL
  | .ex x ψ => quant x ψ (.note h (.ex x ψ))
  | .neg (.ex x (.neg ψ)) => quant x ψ (.note h (.neg (.ex x (.neg ψ))))
  | .and a b => junct true h (a :: ands b) (.note h (.and a b))
  | .neg (.and (.neg a) (.neg b)) => junct false h (a :: ors b) (.note h (.neg (.and (.neg a) (.neg b))))
  | .neg (.and a (.neg b)) => impl a b (.note h (.neg (.and a (.neg b))))
  | .neg (.since I .top (.neg ψ)) => every I ψ (.note h (.neg (.since I .top (.neg ψ))))
  | .neg (.«until» I .top (.neg ψ)) => every I ψ (.note h (.neg (.«until» I .top (.neg ψ))))
  | .neg ψ => match con ψ with | some b => cst !b | none => .note h (.neg ψ)
  | .prev I ψ => if con ψ == some false then ff else .note h (.prev I ψ)
  | .next I ψ =>
    if con ψ == some false then ff
    else if con ψ == some true && I.lo == 0 && I.hi.isNone then tt
    else .note h (.next I ψ)
  | .since I a ψ => span I a ψ (.note h (.since I a ψ))
  | .«until» I a ψ => span I a ψ (.note h (.«until» I a ψ))
  | .letin e xs χ ψ => match con ψ with | some b => cst b | none => .note h (.letin e xs χ ψ)
  | φ => match con φ with | some b => cst b | none => .note h φ

/-- From the inside out. An aggregation stays as it is: its groups depend on the variables of its formula. -/
def tidyAll : MFOTL → MFOTL
  | .note h φ => tidy h (tidyAll φ)
  | .neg φ => .neg (tidyAll φ)
  | .ex x φ => .ex x (tidyAll φ)
  | .prev i φ => .prev i (tidyAll φ)
  | .next i φ => .next i (tidyAll φ)
  | .and φ ψ => .and (tidyAll φ) (tidyAll ψ)
  | .since i φ ψ => .since i (tidyAll φ) (tidyAll ψ)
  | .«until» i φ ψ => .«until» i (tidyAll φ) (tidyAll ψ)
  | .letin e xs φ ψ => .letin e xs (tidyAll φ) (tidyAll ψ)
  | φ => φ

def simpleIn (φ : MFOTL) : Option MFOTL :=
  let ψ := tidyAll φ
  if ψ == φ then none else some (prune ψ)

/-- **The policy without constants and quantifiers that have no use**, if it has any. An `ALWAYS` around the policy stays. -/
def simple (φ : MFOTL) : Option MFOTL :=
  if !(fvL φ).isEmpty then none else
  match φ with
  | .note h (.neg (.«until» ⟨0, none⟩ .top (.neg φ))) => (simpleIn φ).map fun φ => .note h (.neg (.«until» ⟨0, none⟩ .top (.neg φ)))
  | φ => simpleIn φ
end Efc.Pol
