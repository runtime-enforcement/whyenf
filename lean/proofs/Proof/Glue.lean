/-
  **The parts of the end theorem put together**: what the enforcer gives the engine is an input of the engine (`input_is`),
  for any list of events of the signature followed by the `_tp(n)` of the place; the formula given means what the typed copy of its
  simplification does (`front_link'`).
-/
import Proof.AlgRun
import Proof.TextFront
import Proof.FrontLink
import Proof.Front.MergeImps
import Proof.EndFinal
import Proof.Engine
import Proof.Named.Events
import Proof.Named.Inputs
import Spec.Engine
import Efc.Export

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

section
variable {R : Type} (S : Sem V) (cells : R → List V) {sg : Sig} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {table : ℕ → table.Table V R} {kinds : List (eval.Relation V R)}
  {ws : List (U32 × U64 × Option U64)}

end

/-! ### The front end -/

/-- **The formula given means what the typed copy of its simplification does** (`firstPass_sem`,
    `front_equiv`), with numbers `r` for the variables of both. -/
theorem front_link' {S : Sem V} (N0 : Names String V) {f : Efc.Formula} {f0 : Efc.TyFormula}
    (hfront : ∃ merge, Efc.frontOk (Efc.firstPass merge f) f0 = true)
    (hinj0 : ∀ x ∈ Efc.F.allVars f0, ∀ y ∈ Efc.F.allVars f0, N0.var x.1 = N0.var y.1 → x.1 = y.1)
    (hlen : (Efc.F.allVars f).length + (Efc.F.allVars f0).length < 4294967296) :
    ∃ r : String → U32, (∀ x ∈ Efc.F.allVars f0, r x.1 = N0.var x.1) ∧
      (∀ x ∈ Efc.F.allVars f, ∀ y ∈ Efc.F.allVars f, r x = r y → x = y) ∧
      ((∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N0.dom a = N0.dom b) → Front.EqOk S N0 (Efc.items f) → ∀ (φ ψ : UFormula S.voc),
        formula { N0 with var := r } f = some φ → formula (Front.liftN N0) f0 = some ψ →
        ∀ σ v i, φ.sat σ v i ↔ ψ.sat σ v i) := by
  obtain ⟨merge, hfront⟩ := hfront
  have hvars : Efc.F.allVars (Efc.erase f0) = (Efc.F.allVars f0).map Prod.fst := formula_vars_mapV _ f0
  obtain ⟨r, hrA, hrI⟩ := fresh_ext (Efc.F.allVars f) (Efc.F.allVars (Efc.erase f0)) N0.var (fun x hx y hy e => by
      rw [hvars, List.mem_map] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      exact hinj0 x hx y hy e) (by rw [hvars, List.length_map]; norm_num; exact hlen)
  refine ⟨r, fun x hx => hrA x.1 (by rw [hvars]; exact List.mem_map_of_mem hx),
    fun x hx y hy e => hrI x (.inr hx) y (.inr hy) e, fun hfl hq φ ψ hφ hψ => ?_⟩
  obtain ⟨φ1, hφ1, -, h1⟩ := Front.firstPass_sem (N := { N0 with var := r }) merge
    (fun x hx y hy e => hrI x (.inr hx) y (.inr hy) e) hfl hq hφ
  obtain ⟨ψ', hψ', he⟩ := Front.front_equiv (N := { N0 with var := r })
    (X := {x | x ∈ Efc.F.allVars (Efc.erase f0) ∨ x ∈ Efc.F.allVars f}) (fun x hx y hy e => hrI x hx y hy e) hfl
    (fun x hx => .inr (Front.firstPass_vars merge f hx)) (fun x hx => .inl hx) hfront hφ1
  rw [Front.formula_erase] at hψ hψ'
  have hc := formula_var_congr (S := S) N0 r (Efc.erase f0) hrA
  have : some ψ' = some ψ := hψ'.symm.trans (hc.trans hψ)
  cases this
  exact fun σ v i => (h1 σ v i).symm.trans (he.2 σ v i)

theorem formula_closed_f {S : Sem V} (N : Names String V) {f : Efc.Formula} (hc : (Efc.fv f).isEmpty = true)
    {φ : UFormula S.voc} (hφ : formula N f = some φ) : φ.fv = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx, -⟩ := Front.formula_efv (N := N) (fun a b e => congrArg N.var e) f hφ y hy
  rw [List.isEmpty_iff.1 hc] at hx; cases hx

theorem names_nodup {o : Fragment.Out} (hU : o.l.names = o.sf.names.toList) (hA : Arity.namesApart o.sf = true) :
    o.l.names.Nodup := by
  rw [hU, List.nodup_iff_injective_get]
  intro i j hij
  have hi : o.sf.names[i.val]? = some (o.sf.names.toList.get i) := by
    rw [← Array.getElem?_toList]; exact List.getElem?_eq_getElem i.2
  have hj : o.sf.names[j.val]? = some (o.sf.names.toList.get i) := by
    rw [← Array.getElem?_toList, hij]; exact List.getElem?_eq_getElem j.2
  have := (find_of_names hA hi).symm.trans (find_of_names hA hj)
  exact Fin.ext (Option.some.inj this)

end EnfflashVerified
