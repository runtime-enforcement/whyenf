/-
  **The policy fits the signature** (`Fits`): one of the conditions of the theorem that what the paper types is accepted (not proved yet).
-/
import trusted.Spec.Tool
import Efc.Pol
set_option linter.unusedVariables false
namespace Accepted
open EnfflashVerified (MFOTL)
noncomputable section

/-- The paper's vocabulary for the tool's formulas. Only names matter here, so any meaning of the functions will do. -/
abbrev voc (ar : String → ℕ) : Lang.Vocabulary := EnfflashVerified.Meaning.voc ⟨fun _ _ => .Bool false, fun _ _ _ => ∅⟩ ar

section
open Efc

/-- `t` has the type `ty`, with the types `Γ` of the variables. -/
def constTy : EnfflashVerified.Const → Option Ty
  | .Int _ => some .int | .Str _ => some .str | .Float _ => some .float | .Bool _ => none

def inst (α : String → Ty) : TTT → Ty
  | .const t => t
  | .tvar a | .named a => α a

mutual
def HasTy (s : Efc.Sig) (Γ : String → Ty) : EnfflashVerified.Term → Ty → Prop
  | .var x, ty => Γ x = ty
  | .const c, ty => constTy c = some ty
  | .app f ts, ty => ∃ fn α r, s.find? f = some (.func fn) ∧ fn.retTtts = [r] ∧ ty = inst α r ∧ fn.arity = ts.length ∧
      HasTys s Γ ts (fn.argTtts.map fun a => inst α a.2)
def HasTys (s : Efc.Sig) (Γ : String → Ty) : List EnfflashVerified.Term → List Ty → Prop
  | [], [] => True
  | t :: ts, ty :: tys => HasTy s Γ t ty ∧ HasTys s Γ ts tys
  | _, _ => False
end

/-- **The policy fits the signature**: events, lets and functions have their numbers and types of arguments. `Λ` gives the
    types of the parameters of the lets. An event is one of the signature, `tp` or `ts`, not `tick`. A let has the name of no event; its parameters are distinct, and they are
    exactly the free variables of its formula (the paper's well-formedness, note N6). -/
def Fits (s : Efc.Sig) (Λ : String → Option (List Ty)) (Γ : String → Ty) : MFOTL → Prop
  | .top => True
  | .pred e ts => match Λ e with
    | some tys => HasTys s Γ ts tys
    | none => e ≠ "tick" ∧ ∃ p, s.find? e = some (.pred p) ∧ HasTys s Γ ts (p.argTtts.map fun a => inst (fun _ => .int) a.2)
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ => Fits s Λ Γ φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => Fits s Λ Γ φ ∧ Fits s Λ Γ ψ
  | .ex x φ => ∃ ty, Fits s Λ (Function.update Γ x ty) φ
  | .eq t c => ∃ ty, HasTy s Γ t ty ∧ constTy c = some ty
  | .letin e xs φ ψ => s.find? e = none ∧ Λ e = none ∧ xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ EnfflashVerified.MFOTL.fv φ) ∧
      ∃ Γ', Fits s Λ Γ' φ ∧ Fits s (Function.update Λ e (some (xs.map Γ'))) Γ ψ
  | .agg ys op ts gs φ => (∀ x ∈ gs, x ∈ EnfflashVerified.MFOTL.fv φ) ∧ (∀ t ∈ ts, t.vars (voc fun _ => 0) ⊆ EnfflashVerified.MFOTL.fv φ) ∧ ∃ Γ', (∀ x ∈ gs, Γ' x = Γ x) ∧ Fits s Λ Γ' φ ∧
      ((∃ o t ty y, op = Pol.aggName o ∧ ts = [t] ∧ ys = [y] ∧ HasTy s Γ' t ty ∧ Check.AggOp.retTt o ty = some (Γ y)) ∨
        ∃ fn, s.find? op = some (.func fn) ∧ fn.kind = .Table ∧ HasTys s Γ' ts (fn.argTtts.map fun a => inst (fun _ => .int) a.2) ∧
          ys.map Γ = fn.retTtts.map (inst fun _ => .int))

end
end
end Accepted
