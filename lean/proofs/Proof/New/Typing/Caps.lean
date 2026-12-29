/-
  **`Ty` with other capabilities** (for B4 → C11): more names with rows keep it; and only the capabilities of the names that occur in the formula count,
  so a let's body keeps its type when `K` is cut down to the lets before it.
-/
import Proof.New.Typing.ByD
set_option linter.unusedVariables false
open Efc Efc.Enf
namespace AtomsOf
theorem mk' {P : String → List TT → Prop} {f : Form TVar Unit} {u : Unit} (h : Pt P f) : HA P (F.mk f u) := gf_mk.2 (gparts.2 h)
theorem un {P : String → List TT → Prop} {f : Form TVar Unit} {u : Unit} (h : HA P (F.mk f u)) : Pt P f := gparts.1 (gf_mk.1 h)
mutual
/-- `subst` adds no names. -/
theorem sb {A : String → Prop} (v : VMap TVar (Efc.Term TVar)) : ∀ (f : TF), HA (fun e _ => A e) f → ∀ g, subst v f = .ok g → HA (fun e _ => A e) g
  | .mk f u, h, g, e => by
    have h := un h
    unfold subst at e
    cases f with
    | TT | FF | eqConst | pred =>
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e; exact mk' h
    | pred' _ _ f =>
      obtain ⟨_, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e
      exact mk' ⟨h.1, sb _ f h.2 _ e1⟩
    | «exists» _ f | «forall» _ f =>
      obtain ⟨_, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e
      exact mk' (sb _ f h _ e1)
    | flet _ _ _ f k | flet' _ _ _ f k =>
      obtain ⟨_, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e
      exact mk' ⟨h.1, h.2.1, sb _ k h.2.2 _ e1⟩
    | neg f | prev _ f | next _ f | once _ f | eventually _ f | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; obtain ⟨_, e1, rfl⟩ := Enf.except_map_ok e'; cases e
      exact mk' (sb _ f h _ e1)
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; obtain ⟨_, e1, rfl⟩ := Enf.except_map_ok e'; cases e
      exact mk' (sbL _ fs h _ e1)
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e2, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e', e⟩ := Enf.except_bind_ok e
      cases e'; cases e
      exact mk' ⟨sb _ f h.1 _ e1, sb _ k h.2 _ e2⟩
    | agg _ _ _ _ f | top _ _ _ _ f =>
      obtain ⟨_, -, e⟩ := Enf.except_bind_ok e; obtain ⟨_, -, e⟩ := Enf.except_bind_ok e
      obtain ⟨_, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e
      exact mk' (sb _ f h _ e1)
theorem sbL {A : String → Prop} (v : VMap TVar (Efc.Term TVar)) : ∀ (fs : List (TF)), AllA (fun e _ => A e) fs → ∀ gs, substList v fs = .ok gs → AllA (fun e _ => A e) gs
  | [], _, gs, e => by simp only [substList] at e; cases e; exact gl_nil
  | f :: fs, h, gs, e => by
    simp only [substList] at e
    obtain ⟨g1, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨g2, e2, e⟩ := Enf.except_bind_ok e; cases e
    rw [gl_cons] at h ⊢; exact ⟨sb v f h.1 _ e1, sbL v fs h.2 _ e2⟩
end
end AtomsOf
namespace GuardKeep

section
variable {A G G' : String → Prop} {x : TVar}
open AtomsOf (HA HAo AllA gf_mk gparts gl_cons)
/-- All names of the formula are in `A`. -/
def NamesIn (A : String → Prop) (f : TF) : Prop := HA (fun e _ => A e) f

mutual
theorem v_on (hG : ∀ r, A r → G r → G' r) : ∀ (f : TF) (p : Bool), NamesIn A f → V G x p f → V G' x p f
  | .mk f i, p, hn, h => by
    have hn := gparts.1 (gf_mk.1 hn)
    rw [v_mk] at h ⊢
    cases f with
    | pred e ts => simp only [VF] at h ⊢; exact ⟨h.1, hG _ hn h.2.1, h.2.2⟩
    | pred' _ _ g => simp only [VF] at h ⊢; exact v_on hG g _ hn.2 h
    | label _ g | neg g => simp only [VF] at h ⊢; exact v_on hG g _ hn h
    | and s fs => cases p <;> simp only [VF, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> first | exact (v_onL hG fs _ hn).1 h | exact (v_onL hG fs _ hn).2 h
    | or s fs => cases p <;> simp only [VF, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> first | exact (v_onL hG fs _ hn).1 h | exact (v_onL hG fs _ hn).2 h
    | imp s f g => cases p <;> simp only [VF, if_true, if_false, Bool.false_eq_true] at h ⊢ <;>
        first | exact ⟨v_on hG f _ hn.1 h.1, v_on hG g _ hn.2 h.2⟩ | exact h.imp (v_on hG f _ hn.1) (v_on hG g _ hn.2)
    | _ => simpa only [VF] using h
theorem v_onL (hG : ∀ r, A r → G r → G' r) : ∀ (fs : List TF) (p : Bool), AllA (fun e _ => A e) fs →
    (VAll G x p fs → VAll G' x p fs) ∧ (VEx G x p fs → VEx G' x p fs)
  | [], p, _ => by simp [VAll, VEx]
  | f :: fs, p, hn => by
    rw [gl_cons] at hn
    simp only [VAll, VEx]
    exact ⟨fun h => ⟨v_on hG f _ hn.1 h.1, (v_onL hG fs p hn.2).1 h.2⟩, fun h => h.imp (v_on hG f _ hn.1) (v_onL hG fs p hn.2).2⟩
end
end

theorem next_in {A : String → Prop} : ∀ (f : TF), NamesIn A f → ∀ g ∈ (destructNexts f).2, NamesIn A g
  | .mk form i, h, g, hg => by
    have h := AtomsOf.un h
    cases form with
    | next j k =>
      rw [destructNexts] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact h
      · exact next_in _ h g hg
    | _ => simp [destructNexts] at hg
theorem last_in {A : String → Prop} (f : TF) (h : NamesIn A f) : NamesIn A (lastNext f) := by
  unfold lastNext
  cases e : (f :: (destructNexts f).2).getLast? with
  | none => exact h
  | some g => rcases List.mem_cons.1 (List.mem_of_getLast? e) with rfl | hg
              · exact h
              · exact next_in f h g hg

/-- `K'` has at least the capabilities of `K` for the names in `A`. -/
structure Caps.Le (A : String → Prop) (K K' : Caps) : Prop where
  g : ∀ e, A e → K.G e → K'.G e
  c : ∀ e, A e → K.C e → K'.C e
  s : ∀ e, A e → K.S e → K'.S e
  e : ∀ e, A e → K.E e → K'.E e

theorem in_mem {A : String → Prop} {fs : List TF} {k : Nat} {f : TF} (h : AtomsOf.AllA (fun e _ => A e) fs) (hk : fs[k]? = some f) : NamesIn A f :=
  h f (List.mem_of_getElem? hk)

theorem TyD.on {A : String → Prop} {K K' : Caps} (hK : Caps.Le A K K') {b} {u : Kind} {f D W Δ} (h : TyD K b u f D W Δ) :
    NamesIn A f → TyD K' b u f D W Δ := by
  induction h with
  | tt => exact fun _ => .tt
  | ff => exact fun _ => .ff
  | cau h => exact fun hn => .cau (hK.c _ (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)) h)
  | sup h => exact fun hn => .sup (hK.s _ (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)) h)
  | supE h h' => exact fun hn => .supE (hK.s _ (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)) h) (hK.e _ (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)) h')
  | neg _ ih => exact fun hn => .neg (ih (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)))
  | label _ ih => exact fun hn => .label (ih (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)))
  | weaken _ a ih => exact fun hn => .weaken (ih hn) a
  | cond _ hl ih => exact fun hn => .cond (ih hn) hl
  | andAll Δ a _ ih => exact fun hn => .andAll Δ a fun f hf => ih f hf ((show AtomsOf.AllA _ _ from AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)) f hf)
  | orAll Δ a _ ih => exact fun hn => .orAll Δ a fun f hf => ih f hf ((show AtomsOf.AllA _ _ from AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)) f hf)
  | orOne a _ b ih =>
    intro hn
    have hn : AtomsOf.AllA (fun e _ => A e) _ := AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)
    exact .weaken (.orOne a (ih (in_mem hn a)) b) fun i => ⟨i, (fun x hx => hx.imp id fun ⟨j, g, h1, h2, h3⟩ => ⟨j, g, h1, h2, v_on hK.g g _ (in_mem hn h2) h3⟩), fun _ h => h⟩
  | andOne a _ b ih =>
    intro hn
    have hn : AtomsOf.AllA (fun e _ => A e) _ := AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)
    exact .weaken (.andOne a (ih (in_mem hn a)) b) fun i => ⟨i, (fun x hx => hx.imp id fun ⟨j, g, h1, h2, h3⟩ => ⟨j, g, h1, h2, v_on hK.g g _ (in_mem hn h2) h3⟩), fun _ h => h⟩
  | impL _ a ih =>
    intro hn
    have hn := AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)
    exact .weaken (.impL (ih hn.1) a) fun i => ⟨i, (fun x hx => hx.imp id (v_on hK.g _ _ hn.2)), fun _ h => h⟩
  | impR _ a ih =>
    intro hn
    have hn := AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)
    exact .weaken (.impR (ih hn.2) a) fun i => ⟨i, (fun x hx => hx.imp id (v_on hK.g _ _ hn.1)), fun _ h => h⟩
  | impAll _ _ ih ih' =>
    intro hn
    have hn := AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)
    exact .impAll (ih hn.1) (ih' hn.2)
  | exC a _ ih => exact fun hn => .exC a (ih (AtomsOf.sb _ _ (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)) _ a))
  | exS _ a ih => exact fun hn => .exS (ih (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn))) a
  | ev _ hk ih => exact fun hn => .ev (ih (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn))) hk
  | alw _ hk ih => exact fun hn => .alw (ih (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn))) hk
  | untilEv hg _ ih => exact fun hn => .untilEv hg (ih (AtomsOf.gf_mk.2 (AtomsOf.gparts.2 (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)).2)))
  | untilNow hg hz _ ih => exact fun hn => .untilNow hg hz (ih (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)).2)
  | untilBoth hz _ ih => exact fun hn => .untilBoth hz (ih (AtomsOf.gf_mk.2 (AtomsOf.gparts.2 (AtomsOf.gl_cons.2 ⟨(AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)).1,
      AtomsOf.gl_cons.2 ⟨(AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)).2, fun _ h => nomatch h⟩⟩))))
  | untilLeft hz _ ih => exact fun hn => .untilLeft hz (ih (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn)).1)
  | next a b _ ih => exact fun hn => .next a b (ih (last_in _ (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn))))
  | nextS a b _ ih => exact fun hn => .nextS a b (ih (last_in _ (AtomsOf.gparts.1 (AtomsOf.gf_mk.1 hn))))

/-- `K`, with rows also for what may be suppressed and for the names with the endings `_pos`, `_neg`. -/
def Caps.up (m : LetMap) (K : Caps) : Caps := { K with G := fun r => ∃ a, (K.G a ∨ K.S a) ∧ RN m a r }

theorem Caps.le_up (m : LetMap) (K : Caps) (A : String → Prop) : Caps.Le A K (K.up m) :=
  ⟨fun e _ h => ⟨e, .inl h, .refl⟩, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem names_true {A : String → Prop} (hA : ∀ e, A e) (f : TF) : NamesIn A f := (ha_ats f).2 fun a _ => hA a.1

theorem TyD.up {K : Caps} {b} {u : Kind} {f D W Δ} (m : LetMap) (h : TyD K b u f D W Δ) : TyD (K.up m) b u f D W Δ :=
  h.on (A := fun _ => True) (K.le_up m _) (names_true (fun _ => True.intro) f)

/-- **What C11 has to give**, without `ren` and without `S → G`. `hr`: the names with rows, also with an ending, are usable as guards. -/
theorem names_up [AuxRules.CC] {ctx : Ctx} {m : LetMap} {K : Caps}
    (hr : ∀ a r, K.G a ∨ K.S a → RN m a r → Gq m ctx.allowTable r) (he : ∀ e, K.E e → m.find e = none)
    (hc : ∀ e, K.C e → (∃ d, m.find e = some d ∧ AuxRules.GoodC d.cauSols) ∨
      m.find e = none ∧ ∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isCausable = true ∧ AuxRules.CC.C (AuxRules.evC e p.enftype Enftype.caubot))
    (hs : ∀ e, K.S e → (∃ d, m.find e = some d ∧ AuxRules.GoodC d.supSols) ∨
      m.find e = none ∧ ∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isSuppressable = true ∧ AuxRules.CC.C (AuxRules.evC e p.enftype Enftype.sup)) :
    Names ctx m (K.up m) :=
  ⟨fun r ⟨a, h, h1⟩ => hr a r h h1, he, fun pol r ⟨a, h, h1⟩ => ⟨a, h, .step pol h1⟩, hc, fun e h => ⟨⟨e, .inr h, .refl⟩, hs e h⟩⟩
end GuardKeep
