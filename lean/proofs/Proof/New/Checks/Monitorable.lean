/-
  **"This formula is not monitorable" is not the answer** (`enforce_types`, C12) if in the policy each quantified variable that occurs in
  its scope is an argument itself there (`Mon`), not only in a function: of an event or a LET, or in `x = c`, or the result or a
  grouping variable of an aggregation. `enforce` asks this of the typed formula, which the compiler has checked to be the
  policy's up to the names of bound variables (`frontOk`), with one type for each name.
-/
import Proof.Front.QuantFv
import Proof.Front.Pass
import Proof.New.Bridge.Sig
import Efc.Enforce

namespace EnfflashVerified.Monitorable
open Efc EnfflashVerified.Front
open Efc.Enf (TF)

local instance lawfulString : @LawfulBEq String VarLike.toBEq := inferInstanceAs (LawfulBEq String)

/-! ## The condition, on the policy -/

mutual
/-- `x`, free in the formula, is an argument itself in it. -/
def Plain (x : String) : F String Unit → Prop
  | .mk f _ => PlainF x f
def PlainF (x : String) : Form String Unit → Prop
  | .TT | .FF | .pred' .. | .flet' .. => False
  | .eqConst t _ => t = .var x
  | .pred _ ts => Efc.Term.var x ∈ ts
  | .agg s _ _ gs _ => x = s ∨ x ∈ gs
  | .top ss _ _ gs _ => x ∈ ss ∨ x ∈ gs
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => Plain x f
  | .exists z f | .forall z f => x ≠ z ∧ Plain x f
  | .and _ fs | .or _ fs => PlainL x fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => Plain x f ∨ Plain x g
  | .flet _ _ _ _ g => Plain x g
def PlainL (x : String) : List (F String Unit) → Prop
  | [] => False
  | f :: fs => Plain x f ∨ PlainL x fs
end

mutual
/-- **Each quantified variable that occurs in its scope is an argument itself there.** -/
def Mon : F String Unit → Prop
  | .mk f _ => MonF f
def MonF : Form String Unit → Prop
  | .TT | .FF | .eqConst .. | .pred .. => True
  | .pred' .. | .flet' .. => False
  | .exists x f | .forall x f => (x ∈ fv f → Plain x f) ∧ Mon f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f
  | .agg _ _ _ _ f | .top _ _ _ _ f => Mon f
  | .and _ fs | .or _ fs => MonL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g | .flet _ _ _ f g => Mon f ∧ Mon g
def MonL : List (F String Unit) → Prop
  | [] => True
  | f :: fs => Mon f ∧ MonL fs
end

/-! ## Renamed variables -/

set_option linter.unusedSectionVars false

theorem vrel_func : ∀ {env : List (String × String)} {x y y' : String}, vrel env x y = true → vrel env x y' = true → y = y'
  | [], _, _, _, h, h' => by simp only [vrel, beq_iff_eq] at h h'; exact h ▸ h'
  | (a, b) :: env, x, y, y', h, h' => by
    simp only [vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h h'
    rcases h with ⟨h1, h2⟩ | ⟨⟨h1, -⟩, h3⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨⟨h1', -⟩, h3'⟩
    · rw [h2, h2']
    · exact absurd h1 h1'
    · exact absurd h1' h1
    · exact vrel_func h3 h3'

theorem pairs_right {env : List (String × String)} : ∀ {ls bs : List String}, pairsRel env ls bs = true →
    (∀ b ∈ bs, ∃ a ∈ ls, vrel env a b = true) ∧ ∀ a ∈ ls, ∃ b ∈ bs, vrel env a b = true
  | [], [], _ => ⟨by simp, by simp⟩
  | [], _ :: _, h => by simp [pairsRel] at h
  | _ :: _, [], h => by simp [pairsRel] at h
  | a :: ls, b :: bs, h => by
    simp only [pairsRel, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff] at h
    obtain ⟨h1, h2⟩ := pairs_right (ls := ls) (bs := bs) (by simp only [pairsRel, Bool.and_eq_true, beq_iff_eq]; exact ⟨h.1, h.2.2⟩)
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨a, by simp, h.2.1⟩
      · obtain ⟨d, hd, h3⟩ := h1 c hc; exact ⟨d, by simp [hd], h3⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨b, by simp, h.2.1⟩
      · obtain ⟨d, hd, h3⟩ := h2 c hc; exact ⟨d, by simp [hd], h3⟩

section terms
variable {env : List (String × String)}

theorem term_plain {x : String} : ∀ {t' : Efc.Term TVar}, Term.alpha env (.var x) (Term.mapV Prod.fst t') = true →
    ∃ z, t' = .var z ∧ vrel env x z.1 = true
  | .var z, h => ⟨z, rfl, h⟩
  | .const _, h | .app _ _, h => by simp [Term.mapV, Term.alpha] at h

theorem terms_plain {x : String} : ∀ {ts : List (Efc.Term String)} {ts' : List (Efc.Term TVar)},
    Term.alphaList env ts (Term.mapVList Prod.fst ts') = true → Efc.Term.var x ∈ ts → ∃ z, Efc.Term.var z ∈ ts' ∧ vrel env x z.1 = true
  | t :: ts, t' :: ts', h, hx => by
    simp only [Term.mapVList, Term.alphaList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨z, rfl, hz⟩ := term_plain h.1; exact ⟨z, by simp, hz⟩
    · obtain ⟨z, h1, hz⟩ := terms_plain h.2 hx; exact ⟨z, by simp [h1], hz⟩
  | _ :: _, [], h, _ => by simp [Term.mapVList, Term.alphaList] at h

theorem fvs_alpha : ∀ {ts : List (Efc.Term String)} {ts' : List (Efc.Term TVar)}, Term.alphaList env ts (Term.mapVList Prod.fst ts') = true →
    ∀ y ∈ Term.fvList ts', ∃ x ∈ Term.fvList ts, vrel env x y.1 = true
  | [], [], _, y, hy => by simp [Term.fvList] at hy
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [Term.mapVList, Term.alphaList] at h
  | t :: ts, t' :: ts', h, y, hy => by
    simp only [Term.mapVList, Term.alphaList, Bool.and_eq_true] at h
    rw [fvList_cons, List.mem_append] at hy
    rw [fvList_cons]
    rcases hy with hy | hy
    · cases t' with
      | const _ => simp [Term.fvList] at hy
      | var z =>
        cases t <;> simp only [Term.mapV, Term.alpha, Bool.false_eq_true, false_and] at h
        simp only [Term.fvList, List.append_nil, List.mem_singleton] at hy
        subst hy; exact ⟨_, by simp [Term.fvList], h.1⟩
      | app _ us' =>
        cases t <;> simp only [Term.mapV, Term.alpha, Bool.false_eq_true, false_and, Bool.and_eq_true] at h
        simp only [Term.fvList, List.append_nil] at hy
        obtain ⟨x, hx, h1⟩ := fvs_alpha h.1.2 y hy
        exact ⟨x, by simp [Term.fvList, hx], h1⟩
    · obtain ⟨x, hx, h1⟩ := fvs_alpha h.2 y hy
      exact ⟨x, List.mem_append_right _ hx, h1⟩
end terms

/-! ## The formula of the compiler -/

mutual
/-- `bindsVar`, by the name only. -/
def Sees (y : String) : TF → Prop
  | .mk f _ => SeesF y f
def SeesF (y : String) : Form TVar Unit → Prop
  | .TT | .FF => False
  | .eqConst t _ => ∃ z, t = .var z ∧ z.1 = y
  | .pred _ ts | .pred' _ ts _ => ∃ z, Efc.Term.var z ∈ ts ∧ z.1 = y
  | .agg s _ _ gs f => (∃ z ∈ s :: gs, z.1 = y) ∨ Sees y f
  | .top ss _ _ gs f => (∃ z ∈ ss ++ gs, z.1 = y) ∨ Sees y f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f
  | .exists _ f | .forall _ f => Sees y f
  | .and _ fs | .or _ fs => SeesL y fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g | .flet _ _ _ f g | .flet' _ _ _ f g => Sees y f ∨ Sees y g
def SeesL (y : String) : List TF → Prop
  | [] => False
  | f :: fs => Sees y f ∨ SeesL y fs
end

theorem mem_allVarsL {z : TVar} : ∀ {ts : List (Efc.Term TVar)}, Efc.Term.var z ∈ ts → z ∈ Term.allVarsL ts
  | t :: ts, h => by
    simp only [Term.allVarsL, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl (by simp [Term.allVars])
    · exact .inr (mem_allVarsL h)

section one
variable {x : TVar} {A : List TVar} (one : ∀ z ∈ A, z.1 = x.1 → z = x)
include one

omit one in
theorem var_beq : (Efc.Term.var x == Enf.dummyVar x) = true := by
  show Efc.Term.beq (.var x) (.var x) = true
  simp only [Efc.Term.beq, beq_self_eq_true]

mutual
/-- With one type for each name, the name is enough. -/
theorem sees_binds : ∀ f : TF, (∀ z ∈ F.allVars f, z ∈ A) → Sees x.1 f → Enf.bindsVar x f = true
  | .mk f _, hA, h => by simp only [F.allVars, Sees, Enf.bindsVar] at hA h ⊢; exact seesF_binds f hA h
theorem seesF_binds : ∀ f : Form TVar Unit, (∀ z ∈ Form.allVars f, z ∈ A) → SeesF x.1 f → Enf.bindsVarF x f = true
  | .TT, _, h | .FF, _, h => by simp only [SeesF] at h
  | .eqConst t _, hA, h => by
    obtain ⟨z, rfl, hz⟩ := h
    obtain rfl := one z (hA z (by simp [Form.allVars, Term.allVars])) hz
    exact var_beq
  | .pred _ ts, hA, h => by
    obtain ⟨z, hm, hz⟩ := h
    obtain rfl := one z (hA z (by simp only [Form.allVars]; exact mem_allVarsL hm)) hz
    exact List.any_eq_true.2 ⟨_, hm, var_beq⟩
  | .pred' _ ts f, hA, h => by
    obtain ⟨z, hm, hz⟩ := h
    obtain rfl := one z (hA z (by simp only [Form.allVars, List.mem_append]; exact .inl (mem_allVarsL hm))) hz
    exact List.any_eq_true.2 ⟨_, hm, var_beq⟩
  | .agg s _ t gs f, hA, h => by
    simp only [Enf.bindsVarF, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact h.imp id fun h => sees_binds f (fun z hz => hA z (by simp [Form.allVars, hz])) h
  | .top ss _ ts gs f, hA, h => by
    simp only [Enf.bindsVarF, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact h.imp id fun h => sees_binds f (fun z hz => hA z (by simp [Form.allVars, hz])) h
  | .neg f, hA, h | .prev _ f, hA, h | .next _ f, hA, h | .once _ f, hA, h | .eventually _ f, hA, h | .historically _ f, hA, h
  | .always _ f, hA, h | .type f _, hA, h | .label _ f, hA, h => by
    simp only [Form.allVars, SeesF, Enf.bindsVarF] at hA h ⊢; exact sees_binds f hA h
  | .exists _ f, hA, h | .forall _ f, hA, h => by
    simp only [SeesF, Enf.bindsVarF] at h ⊢; exact sees_binds f (fun z hz => hA z (by simp [Form.allVars, hz])) h
  | .and _ fs, hA, h | .or _ fs, hA, h => by simp only [Form.allVars, SeesF, Enf.bindsVarF] at hA h ⊢; exact seesL_binds fs hA h
  | .imp _ f g, hA, h | .since _ _ f g, hA, h | .until _ _ f g, hA, h | .flet _ _ _ f g, hA, h | .flet' _ _ _ f g, hA, h => by
    simp only [SeesF, Enf.bindsVarF, Bool.or_eq_true] at h ⊢
    exact h.imp (sees_binds f fun z hz => hA z (by simp [Form.allVars, hz])) (sees_binds g fun z hz => hA z (by simp [Form.allVars, hz]))
theorem seesL_binds : ∀ fs : List TF, (∀ z ∈ F.allVarsL fs, z ∈ A) → SeesL x.1 fs → Enf.bindsVarL x fs = true
  | [], _, h => by simp only [SeesL] at h
  | f :: fs, hA, h => by
    simp only [SeesL, Enf.bindsVarL, Bool.or_eq_true] at h ⊢
    exact h.imp (sees_binds f fun z hz => hA z (by simp [F.allVarsL, hz])) (seesL_binds fs fun z hz => hA z (by simp [F.allVarsL, hz]))
end
end one

/-! ## From the policy to the typed formula -/

section alpha

mutual
/-- A free variable of the typed formula stands for one of the policy. -/
theorem fv_alpha : ∀ (env : List (String × String)) (f : F String Unit) (g : TF), Mon f → F.alpha env f (F.mapV Prod.fst g) = true →
    ∀ y ∈ fv g, ∃ x ∈ fv f, vrel env x y.1 = true
  | env, .mk f _, .mk g _, hm, h => by simp only [Mon, F.mapV, F.alpha, fv] at hm h ⊢; exact fvF_alpha env f g hm h
theorem fvF_alpha : ∀ (env : List (String × String)) (f : Form String Unit) (g : Form TVar Unit), MonF f →
    Form.alpha env f (Form.mapV Prod.fst g) = true → ∀ y ∈ fvForm g, ∃ x ∈ fvForm f, vrel env x y.1 = true
  | env, .TT, g, _, h | env, .FF, g, _, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h; simp [fvForm]
  | env, .eqConst t _, g, _, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i t' _
    intro y hy
    simp only [fvForm, Front.mem_setOfList] at hy ⊢
    obtain ⟨x, hx, h1⟩ := fvs_alpha (env := env) (ts := [t]) (ts' := [t']) (by simp [Term.mapVList, Term.alphaList, h.1]) y hy
    exact ⟨x, hx, h1⟩
  | env, .pred _ ts, g, _, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    intro y hy
    simp only [fvForm, Front.mem_setOfList] at hy ⊢
    exact fvs_alpha h.2 y hy
  | env, .pred' _ _ _, _, hm, _ | env, .flet' _ _ _ _ _, _, hm, _ => hm.elim
  | env, .flet _ _ _ a b, g, hm, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [fvForm]; exact fv_alpha _ b _ hm.2 h.2
  | env, .agg s _ t gs f, g, _, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    intro y hy
    simp only [fvForm, Front.mem_setOfList, List.mem_cons] at hy ⊢
    rcases hy with rfl | hy
    · exact ⟨s, .inl rfl, h.1.1.1.1.1.1.1.2⟩
    · obtain ⟨x, hx, h1⟩ := (pairs_right h.1.1.1.1.1.1.2).1 y.1 (List.mem_map_of_mem hy); exact ⟨x, .inr hx, h1⟩
  | env, .top ss _ ts gs f, g, _, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    intro y hy
    simp only [fvForm, Front.mem_setOfList, List.mem_append] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨x, hx, h1⟩ := (pairs_right h.1.1.1.1.1.1.1.2).1 y.1 (List.mem_map_of_mem hy); exact ⟨x, .inl hx, h1⟩
    · obtain ⟨x, hx, h1⟩ := (pairs_right h.1.1.1.1.1.1.2).1 y.1 (List.mem_map_of_mem hy); exact ⟨x, .inr hx, h1⟩
  | env, .neg f, g, hm, h | env, .type f _, g, hm, h | env, .label _ f, g, hm, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h
    simp only [fvForm]; exact fv_alpha _ f _ hm h
  | env, .prev _ f, g, hm, h | env, .next _ f, g, hm, h | env, .once _ f, g, hm, h | env, .eventually _ f, g, hm, h
  | env, .historically _ f, g, hm, h | env, .always _ f, g, hm, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [fvForm]; exact fv_alpha _ f _ hm h.2
  | env, .exists x f, g, hm, h | env, .forall x f, g, hm, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h
    rename_i x' f'
    intro y hy
    simp only [fvForm, List.mem_filter] at hy ⊢
    have hne : y.1 ≠ x'.1 := fun e => by have := hy.2; simp [VarLike.ident, e] at this
    obtain ⟨z, hz, h1⟩ := fv_alpha _ f _ hm.2 h y hy.1
    simp only [vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
    rcases h1 with ⟨-, h1⟩ | ⟨⟨h1, -⟩, h2⟩
    · exact absurd h1 hne
    · exact ⟨z, ⟨hz, by simpa [VarLike.ident] using h1⟩, h2⟩
  | env, .and _ fs, g, hm, h | env, .or _ fs, g, hm, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h
    simp only [fvForm, Front.mem_setOfList]; exact fvL_alpha _ fs _ hm h
  | env, .imp _ a b, g, hm, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    intro y hy
    simp only [fvForm, mem_setUnion] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨x, hx, h1⟩ := fv_alpha _ a _ hm.1 h.1 y hy; exact ⟨x, .inl hx, h1⟩
    · obtain ⟨x, hx, h1⟩ := fv_alpha _ b _ hm.2 h.2 y hy; exact ⟨x, .inr hx, h1⟩
  | env, .since _ _ a b, g, hm, h | env, .until _ _ a b, g, hm, h => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    intro y hy
    simp only [fvForm, mem_setUnion] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨x, hx, h1⟩ := fv_alpha _ a _ hm.1 h.1.2 y hy; exact ⟨x, .inl hx, h1⟩
    · obtain ⟨x, hx, h1⟩ := fv_alpha _ b _ hm.2 h.2 y hy; exact ⟨x, .inr hx, h1⟩
theorem fvL_alpha : ∀ (env : List (String × String)) (fs : List (F String Unit)) (gs : List TF), MonL fs →
    F.alphaList env fs (F.mapVList Prod.fst gs) = true → ∀ y ∈ fvs gs, ∃ x ∈ fvs fs, vrel env x y.1 = true
  | _, [], [], _, _ => by simp [fvs]
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp [F.mapVList, F.alphaList] at h
  | env, f :: fs, g :: gs, hm, h => by
    simp only [F.mapVList, F.alphaList, Bool.and_eq_true] at h
    intro y hy
    simp only [fvs, List.mem_append] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨x, hx, h1⟩ := fv_alpha _ f _ hm.1 h.1 y hy; exact ⟨x, .inl hx, h1⟩
    · obtain ⟨x, hx, h1⟩ := fvL_alpha _ fs _ hm.2 h.2 y hy; exact ⟨x, .inr hx, h1⟩
end

mutual
/-- A variable that is an argument itself in the policy is one in the typed formula, with its name there. -/
theorem plain_alpha : ∀ (env : List (String × String)) (f : F String Unit) (g : TF) {x : String},
    F.alpha env f (F.mapV Prod.fst g) = true → Plain x f → ∃ y, vrel env x y = true ∧ Sees y g
  | env, .mk f _, .mk g _, x, h, hp => by
    simp only [F.mapV, F.alpha, Plain, Sees] at h hp ⊢; exact plainF_alpha env f g h hp
theorem plainF_alpha : ∀ (env : List (String × String)) (f : Form String Unit) (g : Form TVar Unit) {x : String},
    Form.alpha env f (Form.mapV Prod.fst g) = true → PlainF x f → ∃ y, vrel env x y = true ∧ SeesF y g
  | env, .TT, g, x, _, hp | env, .FF, g, x, _, hp | env, .pred' _ _ _, g, x, _, hp
  | env, .flet' _ _ _ _ _, g, x, _, hp => hp.elim
  | env, .eqConst t _, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [PlainF] at hp; subst hp
    obtain ⟨z, h1, h2⟩ := term_plain h.1
    exact ⟨_, h2, z, h1, rfl⟩
  | env, .pred _ ts, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨z, h1, h2⟩ := terms_plain h.2 hp
    exact ⟨_, h2, z, h1, rfl⟩
  | env, .flet _ _ _ a b, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨y, h1, h2⟩ := plain_alpha _ b _ h.2 hp
    exact ⟨y, h1, .inr h2⟩
  | env, .agg s _ t gs f, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    rcases hp with rfl | hp
    · exact ⟨_, h.1.1.1.1.1.1.1.2, .inl ⟨_, .head _, rfl⟩⟩
    · obtain ⟨b, hb, h1⟩ := (pairs_right h.1.1.1.1.1.1.2).2 x hp
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
      exact ⟨_, h1, .inl ⟨z, .tail _ hz, rfl⟩⟩
  | env, .top ss _ ts gs f, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    rcases hp with hp | hp
    · obtain ⟨b, hb, h1⟩ := (pairs_right h.1.1.1.1.1.1.1.2).2 x hp
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
      exact ⟨_, h1, .inl ⟨z, List.mem_append_left _ hz, rfl⟩⟩
    · obtain ⟨b, hb, h1⟩ := (pairs_right h.1.1.1.1.1.1.2).2 x hp
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
      exact ⟨_, h1, .inl ⟨z, List.mem_append_right _ hz, rfl⟩⟩
  | env, .neg f, g, x, h, hp | env, .type f _, g, x, h, hp | env, .label _ f, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h
    exact plain_alpha _ f _ h hp
  | env, .prev _ f, g, x, h, hp | env, .next _ f, g, x, h, hp | env, .once _ f, g, x, h, hp
  | env, .eventually _ f, g, x, h, hp | env, .historically _ f, g, x, h, hp | env, .always _ f, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    exact plain_alpha _ f _ h.2 hp
  | env, .exists z f, g, x, h, hp | env, .forall z f, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h
    obtain ⟨y, h1, h2⟩ := plain_alpha _ f _ h hp.2
    simp only [vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd h1.1 hp.1
    · exact ⟨y, h1.2, h2⟩
  | env, .and _ fs, g, x, h, hp | env, .or _ fs, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h
    exact plainL_alpha _ fs _ h hp
  | env, .imp _ a b, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    rcases hp with hp | hp
    · obtain ⟨y, h1, h2⟩ := plain_alpha _ a _ h.1 hp; exact ⟨y, h1, .inl h2⟩
    · obtain ⟨y, h1, h2⟩ := plain_alpha _ b _ h.2 hp; exact ⟨y, h1, .inr h2⟩
  | env, .since _ _ a b, g, x, h, hp | env, .until _ _ a b, g, x, h, hp => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    rcases hp with hp | hp
    · obtain ⟨y, h1, h2⟩ := plain_alpha _ a _ h.1.2 hp; exact ⟨y, h1, .inl h2⟩
    · obtain ⟨y, h1, h2⟩ := plain_alpha _ b _ h.2 hp; exact ⟨y, h1, .inr h2⟩
theorem plainL_alpha : ∀ (env : List (String × String)) (fs : List (F String Unit)) (gs : List TF) {x : String},
    F.alphaList env fs (F.mapVList Prod.fst gs) = true → PlainL x fs → ∃ y, vrel env x y = true ∧ SeesL y gs
  | _, [], _, _, _, hp => hp.elim
  | _, _ :: _, [], _, h, _ => by simp [F.mapVList, F.alphaList] at h
  | env, f :: fs, g :: gs, x, h, hp => by
    simp only [F.mapVList, F.alphaList, Bool.and_eq_true] at h
    rcases hp with hp | hp
    · obtain ⟨y, h1, h2⟩ := plain_alpha _ f _ h.1 hp; exact ⟨y, h1, .inl h2⟩
    · obtain ⟨y, h1, h2⟩ := plainL_alpha _ fs _ h.2 hp; exact ⟨y, h1, .inr h2⟩
end

variable {A : List TVar} (one : ∀ z ∈ A, ∀ y ∈ A, z.1 = y.1 → z = y)
include one

/-- One quantifier. -/
theorem quant {env : List (String × String)} {x : String} {x' : TVar} {f : F String Unit} {g : TF} (hx' : x' ∈ A)
    (hA : ∀ z ∈ F.allVars g, z ∈ A) (h : F.alpha ((x, x'.1) :: env) f (F.mapV Prod.fst g) = true) (hm : Mon f) (hp : x ∈ fv f → Plain x f) :
    ((fv g).contains x' && !Enf.bindsVar x' g) = false := by
  rw [Bool.and_eq_false_iff]
  by_cases hf : x' ∈ fv g
  · obtain ⟨z, hz, h1⟩ := fv_alpha _ f _ hm h x' hf
    have hzx : z = x := by
      revert h1; simp [vrel]
    subst hzx
    obtain ⟨y, h2, h3⟩ := plain_alpha _ f _ h (hp hz)
    obtain rfl := vrel_func h2 h1
    exact .inr (by rw [sees_binds (A := A) (fun w hw => one w hw x' hx') g hA h3]; rfl)
  · exact .inl (Bool.eq_false_iff.2 fun h => hf (List.contains_iff_mem.1 h))

mutual
theorem mon_alpha : ∀ (env : List (String × String)) (f : F String Unit) (g : TF), (∀ z ∈ F.allVars g, z ∈ A) →
    F.alpha env f (F.mapV Prod.fst g) = true → Mon f → Enf.notMonitorable g = false
  | env, .mk f _, .mk g _, hA, h, hm => by
    simp only [F.mapV, F.alpha, Mon, Enf.notMonitorable, F.allVars] at hA h hm ⊢; exact monF_alpha env f g hA h hm
theorem monF_alpha : ∀ (env : List (String × String)) (f : Form String Unit) (g : Form TVar Unit), (∀ z ∈ Form.allVars g, z ∈ A) →
    Form.alpha env f (Form.mapV Prod.fst g) = true → MonF f → Enf.notMonitorableF g = false
  | env, .TT, g, _, h, _ | env, .FF, g, _, h, _ | env, .eqConst _ _, g, _, h, _ | env, .pred _ _, g, _, h, _ => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h <;> simp only [Enf.notMonitorableF]
  | env, .pred' _ _ _, _, _, _, hm | env, .flet' _ _ _ _ _, _, _, _, hm => hm.elim
  | env, .flet _ _ _ a b, g, hA, h, hm => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [Enf.notMonitorableF, Bool.or_eq_false_iff]
    exact ⟨mon_alpha _ a _ (fun z hz => hA z (by simp [Form.allVars, hz])) h.1.2 hm.1, mon_alpha _ b _ (fun z hz => hA z (by simp [Form.allVars, hz])) h.2 hm.2⟩
  | env, .agg _ _ _ _ f, g, hA, h, hm | env, .top _ _ _ _ f, g, hA, h, hm => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [Enf.notMonitorableF]
    exact mon_alpha _ f _ (fun z hz => hA z (by simp [Form.allVars, hz])) h.2 hm
  | env, .neg f, g, hA, h, hm | env, .type f _, g, hA, h, hm | env, .label _ f, g, hA, h, hm => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h
    simp only [Enf.notMonitorableF]
    exact mon_alpha _ f _ (fun z hz => hA z (by simp [Form.allVars, hz])) h hm
  | env, .prev _ f, g, hA, h, hm | env, .next _ f, g, hA, h, hm | env, .once _ f, g, hA, h, hm | env, .eventually _ f, g, hA, h, hm
  | env, .historically _ f, g, hA, h, hm | env, .always _ f, g, hA, h, hm => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [Enf.notMonitorableF]
    exact mon_alpha _ f _ (fun z hz => hA z (by simp [Form.allVars, hz])) h.2 hm
  | env, .exists x f, g, hA, h, hm | env, .forall x f, g, hA, h, hm => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h
    have hA' := fun z hz => hA z (List.mem_cons_of_mem _ hz)
    simp only [Enf.notMonitorableF, Bool.or_eq_false_iff]
    exact ⟨quant one (hA _ (List.mem_cons_self ..)) hA' h hm.2 hm.1, mon_alpha _ f _ hA' h hm.2⟩
  | env, .and _ fs, g, hA, h, hm | env, .or _ fs, g, hA, h, hm => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true] at h
    simp only [Enf.notMonitorableF]
    exact monL_alpha _ fs _ hA h hm
  | env, .imp _ a b, g, hA, h, hm => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [Enf.notMonitorableF, Bool.or_eq_false_iff]
    exact ⟨mon_alpha _ a _ (fun z hz => hA z (by simp [Form.allVars, hz])) h.1 hm.1, mon_alpha _ b _ (fun z hz => hA z (by simp [Form.allVars, hz])) h.2 hm.2⟩
  | env, .since _ _ a b, g, hA, h, hm | env, .until _ _ a b, g, hA, h, hm => by
    cases g <;> simp only [Form.mapV, Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [Enf.notMonitorableF, Bool.or_eq_false_iff]
    exact ⟨mon_alpha _ a _ (fun z hz => hA z (by simp [Form.allVars, hz])) h.1.2 hm.1, mon_alpha _ b _ (fun z hz => hA z (by simp [Form.allVars, hz])) h.2 hm.2⟩
theorem monL_alpha : ∀ (env : List (String × String)) (fs : List (F String Unit)) (gs : List TF), (∀ z ∈ F.allVarsL gs, z ∈ A) →
    F.alphaList env fs (F.mapVList Prod.fst gs) = true → MonL fs → Enf.notMonitorableL gs = false
  | _, _, [], _, _, _ => by simp only [Enf.notMonitorableL]
  | _, [], _ :: _, _, h, _ => by simp [F.mapVList, F.alphaList] at h
  | env, f :: fs, g :: gs, hA, h, hm => by
    simp only [F.mapVList, F.alphaList, Bool.and_eq_true] at h
    simp only [Enf.notMonitorableL, Bool.or_eq_false_iff]
    exact ⟨mon_alpha _ f _ (fun z hz => hA z (by simp [F.allVarsL, hz])) h.1 hm.1, monL_alpha _ fs _ (fun z hz => hA z (by simp [F.allVarsL, hz])) h.2 hm.2⟩
end
end alpha

/-- The typed formula is monitorable, if the policy's formula `f` is `Mon`. -/
theorem monitorable_of {f : Formula} {f0 : TyFormula} (h : frontOk f f0 = true) (ho : oneTypeEach f0 = true) (hm : Mon f) :
    Enf.notMonitorable f0 = false :=
  mon_alpha (A := F.allVars f0) (fun _ hz _ hy e => oneType ho hz hy e) [] f f0 (fun _ h => h) h hm

/-- **C12**: `enforce` gives what `types` finds, first without tables as guards, then with them. -/
theorem enforce_types {sg : Efc.Sig} {b : _} {f : Formula} {lf : LFormula TVar} {nf : Enf.NFormula} (h : frontOk f lf.origin = true)
    (ho : oneTypeEach lf.origin = true) (hm : Mon f) (hf : fv lf.formula = [])
    (ht : Enf.types { sg, b, allowTable := false } lf = .ok (.possible [nf]) ∨
      (∃ e, Enf.types { sg, b, allowTable := false } lf = .ok (.impossible e)) ∧ Enf.types { sg, b, allowTable := true } lf = .ok (.possible [nf])) :
    Enf.enforce sg b true lf = .ok nf := by
  unfold Enf.enforce
  rw [monitorable_of h ho hm, hf]
  rcases ht with ht | ⟨⟨e, h1⟩, ht⟩
  · rw [ht]; rfl
  · rw [h1]; show (do let v ← Enf.types { sg, b, allowTable := true } lf; _) = _; rw [ht]; rfl

end EnfflashVerified.Monitorable
#print axioms EnfflashVerified.Monitorable.enforce_types
