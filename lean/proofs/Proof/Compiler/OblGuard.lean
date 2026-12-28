/-
  The obligation guard (`obl_guard`): the rule that causes the obligation `Cau_x(ts)` now is
  guarded by `¬x(ts)`; where the guard fails, `x(ts)` holds, so `Cau_x(ts)` holds on the
  structure with the virtual obligation events (`withObl`).
-/
import Proof.Compiler.Trigger
import Proof.Logic.WithObl
import Proof.Compiler.FormNames

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic

variable {V : Type} [Vals V]

theorem foldl_app : ∀ (b : List String) (acc : String),
    List.foldl (fun r s => r ++ s) acc b = acc ++ List.foldl (fun r s => r ++ s) "" b
  | [], acc => by simp
  | s :: b, acc => by
    simp only [List.foldl_cons]
    rw [foldl_app b (acc ++ s), foldl_app b ("" ++ s), String.empty_append, String.append_assoc]

theorem join_append (a b : List String) : String.join (a ++ b) = String.join a ++ String.join b := by
  simp only [String.join, List.foldl_append]
  exact foldl_app b _

theorem join_cons (s : String) (l : List String) : String.join (s :: l) = s ++ String.join l := by
  simp only [String.join, List.foldl_cons, String.empty_append]
  exact foldl_app l s

theorem join_toString : ∀ cs : List Char, String.join (cs.map Char.toString) = String.ofList cs
  | [] => by simp [String.join]
  | c :: cs => by
    rw [List.map_cons, join_cons, join_toString cs, show c :: cs = [c] ++ cs from rfl, String.ofList_append]
    rfl

theorem san_eq_slow (s : String) : EF.san s = EF.sanSlow s := by
  unfold EF.san
  split
  · rename_i h
    unfold EF.sanSlow
    rw [List.map_congr_left (g := Char.toString) (fun c hc => if_pos (List.all_eq_true.1 h c hc)),
      join_toString, String.ofList_toList]
  · rfl

theorem san_append (a b : String) : EF.san (a ++ b) = EF.san a ++ EF.san b := by
  rw [san_eq_slow, san_eq_slow, san_eq_slow]
  unfold EF.sanSlow
  rw [String.toList_append, List.map_append, join_append]

theorem san_cau (x : String) : EF.san ("Cau_" ++ x) = "Cau_" ++ EF.san x := by
  rw [san_append]; rfl

theorem drop_cau (y : String) : EF.dropPrefix ("Cau_" ++ y) 4 = y := by
  unfold EF.dropPrefix
  rw [String.toList_append]
  simp

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **Where the guard of an obligation fails, the obligation holds on `withObl σ Γ`.** -/
theorem obl_guard (hC : Compat M N) {σ : Draft.Str S.voc} {Γ : Set (Obl S.voc)} {x : String}
    (hΓ : (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ)
    (ts : List Enf.TT) {w : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}
    (h : ¬ (feF M (.not (.lookup (EF.dropPrefix (EF.san ("Cau_" ++ x)) 4) (ts.map EF.termToEf)))).sat σ w i) :
    Signed .plus (N.ev ("Cau_" ++ x)) (terms N ts) (withObl σ Γ) w i := by
  rw [san_cau, drop_cau] at h
  simp only [feF, Draft.Formula.sat, not_not] at h
  rw [hC.rel, teTs_map hC] at h
  exact withObl_plus hΓ h

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic EnfflashCore

theorem isPrefix_append (p y : String) : EF.isPrefix (p ++ y) p = true := by
  unfold EF.isPrefix
  rw [String.toList_append]
  exact List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)

theorem san_sup (x : String) : EF.san ("Sup_" ++ x) = "Sup_" ++ EF.san x := by
  rw [san_append]; rfl

/-- **A name that the compiler allows is no obligation's.** -/
theorem reserved_ne {n : String} (h : !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (x : String) : EF.san n ≠ EF.san ("Cau_" ++ x) ∧ EF.san n ≠ EF.san ("Sup_" ++ x) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, san_cau, isPrefix_append] at h; simp at h
  · rw [e, san_sup, isPrefix_append] at h; simp at h

variable {V : Type} {S : Sem V} {N : Names Efc.TVar V}

/-- **A trigger that reads no obligation holds alike on `withObl σ Γ` and on `σ`.** -/
theorem trigger_withObl {f : Efc.F Efc.TVar Unit} {τ : UFormula S.voc} (hτ : formula N f = some τ)
    {σ : Draft.Str S.voc} {Γ : Set (Obl S.voc)} (hres : ∀ n ∈ Efc.fNames f, ∀ o ∈ Γ, N.ev n ≠ o.2.1)
    (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : τ.sat (withObl σ Γ) w i ↔ τ.sat σ w i :=
  sat_agree τ (withObl σ Γ) σ {e | ∀ o ∈ Γ, e ≠ o.2.1} rfl (fun _ _ he => withObl_agree he)
    (fun e he => by obtain ⟨n, hn, rfl⟩ := formula_names f hτ e he; exact hres n hn) w i

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic EnfflashCore

variable {V : Type} {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **A main trigger reads `withObl σ Γ` as `σ`**, if its names are allowed, the requests of
    `Γ` are the obligation events of lets, and their numbers are their own. -/
theorem main_trigger_withObl (hC : Compat M N) {f : Efc.F Efc.TVar Unit} {τ : UFormula S.voc}
    (hτ : formula N f = some τ)
    (hres : ∀ n ∈ Efc.fNames f, !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {σ : Draft.Str S.voc} {Γ : Set (Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : τ.sat (withObl σ Γ) w i ↔ τ.sat σ w i := by
  refine trigger_withObl hτ (fun n hn o ho e => ?_) w i
  obtain ⟨x, hxX, hx | hx⟩ := hΓ o ho <;> rw [hx, ← hC.rel, ← hC.rel] at e
  · exact hinj _ x hxX (reserved_ne (hres n hn) x).1 e
  · exact hinj' _ x hxX (reserved_ne (hres n hn) x).2 e

end EnfflashVerified

namespace EnfflashVerified

theorem triggersReserved_mem {tnf : Efc.Enf.TNFormula} (h : Efc.EF.triggersReservedOk tnf = true)
    {cl : Efc.Enf.Clause} (hcl : cl ∈ tnf.clauses.take tnf.mainCount) :
    ∀ n ∈ Efc.fNames (Efc.EF.triggerFormula cl.trigger),
      !(Efc.EF.isPrefix (Efc.EF.san n) "Cau_" || Efc.EF.isPrefix (Efc.EF.san n) "Sup_") = true := by
  unfold Efc.EF.triggersReservedOk at h
  intro n hn
  have := List.all_eq_true.1 (List.all_eq_true.1 h cl hcl) n hn
  simpa using this

end EnfflashVerified
