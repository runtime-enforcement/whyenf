import Efc.Convert
import Efc.Typing

/-! **α-equivalence** (for the verified fragment): `convertVars` renames bound variables, but
does not undo a renaming at the end of its scope, so it may capture a variable
(`∀x. (∃x. A(x)) → B(x)` becomes `∀x. (∃x.1. A(x.1)) → B(x.1)`). The verified fragment asks
that its result be α-equivalent to its input (`F.alpha`), which keeps the meaning. -/

namespace Efc

variable {ν : Type} [VarLike ν]

/-- Equal constants: integers and strings, and floats with the same bits (which the proofs
    assume to be the same float: Lean's `Float` is opaque). -/
def Dom.same : Dom → Dom → Bool
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .float a, .float b => a.toBits == b.toBits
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

/-- The list without repetitions (first occurrences kept). -/
def uniqB {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (uniqB xs).filter (fun y => !(y == x))

/-- The two lists are as long and related pairwise. -/
def pairsRel (env : List (ν × ν)) (as bs : List ν) : Bool :=
  as.length == bs.length && (as.zip bs).all (fun p => vrel env p.1 p.2)

/-- **How the scopes of two aggregations correspond**, for the terms, groups and bodies `ts`, `gs`, `f` and `ts'`, `gs'`, `f'`: the pairs of
    variables at the same places, without repeats and without those that are bound in the bodies. (With the bound ones, the body
    `(EXISTS z. r(y,z)) AND (EXISTS z. h(z))`, where `convertVars` renames one `z`, had one variable more than before.) -/
def aggScope (ts : List (Term ν)) (gs : List ν) (f : F ν Unit) (ts' : List (Term ν)) (gs' : List ν) (f' : F ν Unit) : List (ν × ν) :=
  let xs := gs ++ Term.fvList ts ++ fv f
  let ys := gs' ++ Term.fvList ts' ++ fv f'
  uniqB (((gs ++ Term.allVarsL ts ++ F.allVars f).zip (gs' ++ Term.allVarsL ts' ++ F.allVars f')).filter
    fun p => xs.contains p.1 && ys.contains p.2)

mutual
/-- **α-equivalence** (`f` and `g` differ by the names of their bound variables). An
    aggregation's result and group variables are related under `env`; its terms and body under
    the pairing of the two scopes (`aggScope`) only, in which the group variables are related
    too; a let's definition is checked under its parameters only, and must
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
  | .agg y op t gs f, .agg y' op' t' gs' f' =>
    let ps := aggScope [t] gs f [t'] gs' f'
    let xs := ps.map (·.1)
    let xs' := ps.map (·.2)
    op == op' && vrel env y y' && pairsRel env gs gs' && xs.length == xs'.length &&
      nodupB xs && nodupB xs' && pairsRel (xs.zip xs') gs gs' &&
      Term.alpha (xs.zip xs') t t' && F.alpha (xs.zip xs') f f'
  | .top ys op ts gs f, .top ys' op' ts' gs' f' =>
    let ps := aggScope ts gs f ts' gs' f'
    let xs := ps.map (·.1)
    let xs' := ps.map (·.2)
    op == op' && pairsRel env ys ys' && pairsRel env gs gs' && xs.length == xs'.length &&
      nodupB xs && nodupB xs' && pairsRel (xs.zip xs') gs gs' &&
      Term.alphaList (xs.zip xs') ts ts' && F.alpha (xs.zip xs') f f'
  | _, _ => false
def F.alpha (env : List (ν × ν)) : F ν Unit → F ν Unit → Bool
  | .mk f _, .mk f' _ => Form.alpha env f f'
def F.alphaList (env : List (ν × ν)) : List (F ν Unit) → List (F ν Unit) → Bool
  | [], [] => true
  | f :: fs, f' :: fs' => F.alpha env f f' && F.alphaList env fs fs'
  | _, _ => false
end

/-! ### Erasing the types of variables -/

section
variable {ν μ : Type}

mutual
def Term.mapV (r : ν → μ) : Term ν → Term μ
  | .var x => .var (r x)
  | .const d => .const d
  | .app f ts => .app f (Term.mapVList r ts)
def Term.mapVList (r : ν → μ) : List (Term ν) → List (Term μ)
  | [] => []
  | t :: ts => Term.mapV r t :: Term.mapVList r ts
end

mutual
/-- `f` with its variables mapped by `r`. -/
def Form.mapV {ι : Type} (r : ν → μ) : Form ν ι → Form μ ι
  | .TT => .TT
  | .FF => .FF
  | .eqConst t d => .eqConst (Term.mapV r t) d
  | .pred p ts => .pred p (Term.mapVList r ts)
  | .pred' p ts f => .pred' p (Term.mapVList r ts) (F.mapV r f)
  | .flet n ty vs f g => .flet n ty (vs.map fun (x, t) => (r x, t)) (F.mapV r f) (F.mapV r g)
  | .flet' n ty vs f g => .flet' n ty (vs.map fun (x, t) => (r x, t)) (F.mapV r f) (F.mapV r g)
  | .agg s op x y f => .agg (r s) op (Term.mapV r x) (y.map r) (F.mapV r f)
  | .top s op x y f => .top (s.map r) op (Term.mapVList r x) (y.map r) (F.mapV r f)
  | .neg f => .neg (F.mapV r f)
  | .and s fs => .and s (F.mapVList r fs)
  | .or s fs => .or s (F.mapVList r fs)
  | .imp s f g => .imp s (F.mapV r f) (F.mapV r g)
  | .exists x f => .exists (r x) (F.mapV r f)
  | .forall x f => .forall (r x) (F.mapV r f)
  | .prev i f => .prev i (F.mapV r f)
  | .next i f => .next i (F.mapV r f)
  | .once i f => .once i (F.mapV r f)
  | .eventually i f => .eventually i (F.mapV r f)
  | .historically i f => .historically i (F.mapV r f)
  | .always i f => .always i (F.mapV r f)
  | .since s i f g => .since s i (F.mapV r f) (F.mapV r g)
  | .until s i f g => .until s i (F.mapV r f) (F.mapV r g)
  | .type f ty => .type (F.mapV r f) ty
  | .label s f => .label s (F.mapV r f)
def F.mapV {ι : Type} (r : ν → μ) : F ν ι → F μ ι
  | .mk f i => .mk (Form.mapV r f) i
def F.mapVList {ι : Type} (r : ν → μ) : List (F ν ι) → List (F μ ι)
  | [] => []
  | f :: fs => F.mapV r f :: F.mapVList r fs
end
end

/-- A typed formula without the types of its variables. -/
def erase (f : TyFormula) : Formula := F.mapV Prod.fst f

/-- **The front end's check** (verified fragment): the formula after `convertVars` and
    `typeFormula`, without types, is α-equivalent to the formula given (`F.alpha`). -/
def frontOk (f : Formula) (g : TyFormula) : Bool := F.alpha [] f (erase g)

end Efc
