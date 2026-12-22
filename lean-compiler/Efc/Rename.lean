import Efc.Convert

/-! **α-equivalence** (for the verified fragment): `convertVars` renames bound variables, but
does not undo a renaming at the end of its scope, so it may capture a variable
(`∀x. (∃x. A(x)) → B(x)` becomes `∀x. (∃x.1. A(x.1)) → B(x.1)`). The verified fragment asks
that its result be α-equivalent to its input (`F.alpha`), which keeps the meaning. -/

namespace Efc

variable {ν : Type} [VarLike ν]

/-- Equal constants, provably: integers and strings (floats are compared by bits elsewhere, which
    Lean cannot relate to their equality; the check refuses them). -/
def Dom.same : Dom → Dom → Bool
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | _, _ => false

/-- No variable twice. -/
def nodupB : List ν → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- `x` (of the first formula) stands for `y` (of the second) under the binders `env`
    (innermost first): both bound by the same binder, or both free and equal. -/
def vrel : List (ν × ν) → ν → ν → Bool
  | [], x, y => x == y
  | (a, b) :: env, x, y => (x == a && y == b) || (!(x == a) && !(y == b) && vrel env x y)

mutual
def Term.alpha (env : List (ν × ν)) : Term ν → Term ν → Bool
  | .var x, .var y => vrel env x y
  | .const d, .const d' => Dom.same d d'
  | .app f ts, .app f' ts' => f == f' && Term.alphaList env ts ts'
  | _, _ => false
def Term.alphaList (env : List (ν × ν)) : List (Term ν) → List (Term ν) → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => Term.alpha env t t' && Term.alphaList env ts ts'
  | _, _ => false
end

mutual
/-- **α-equivalence** (`f` and `g` differ by the names of their bound variables), for formulas
    without aggregations; a let's definition is checked under its parameters only, and must
    have no other free variables. -/
def Form.alpha (env : List (ν × ν)) : Form ν Unit → Form ν Unit → Bool
  | .TT, .TT | .FF, .FF => true
  | .eqConst t d, .eqConst t' d' => Term.alpha env t t' && Dom.same d d'
  | .pred p ts, .pred p' ts' => p == p' && Term.alphaList env ts ts'
  | .pred' p ts _, .pred' p' ts' _ => p == p' && Term.alphaList env ts ts'
  | .flet n ty vs f g, .flet n' ty' vs' f' g' | .flet' n ty vs f g, .flet' n' ty' vs' f' g' =>
    let xs := vs.map (·.1)
    let ys := vs'.map (·.1)
    n == n' && xs.length == ys.length && nodupB xs && nodupB ys &&
      (fv f).all xs.contains && (fv f').all ys.contains &&
      F.alpha (xs.zip ys) f f' && F.alpha env g g'
  | .neg f, .neg f' => F.alpha env f f'
  | .and _ fs, .and _ fs' | .or _ fs, .or _ fs' => F.alphaList env fs fs'
  | .imp _ f g, .imp _ f' g' => F.alpha env f f' && F.alpha env g g'
  | .exists x f, .exists x' f' | .forall x f, .forall x' f' => F.alpha ((x, x') :: env) f f'
  | .prev i f, .prev i' f' | .next i f, .next i' f' | .once i f, .once i' f'
  | .eventually i f, .eventually i' f' | .historically i f, .historically i' f'
  | .always i f, .always i' f' => i == i' && F.alpha env f f'
  | .since _ i f g, .since _ i' f' g' | .until _ i f g, .until _ i' f' g' =>
    i == i' && F.alpha env f f' && F.alpha env g g'
  | .type f _, .type f' _ => F.alpha env f f'
  | .label _ f, .label _ f' => F.alpha env f f'
  | _, _ => false
def F.alpha (env : List (ν × ν)) : F ν Unit → F ν Unit → Bool
  | .mk f _, .mk f' _ => Form.alpha env f f'
def F.alphaList (env : List (ν × ν)) : List (F ν Unit) → List (F ν Unit) → Bool
  | [], [] => true
  | f :: fs, f' :: fs' => F.alpha env f f' && F.alphaList env fs fs'
  | _, _ => false
end

end Efc
