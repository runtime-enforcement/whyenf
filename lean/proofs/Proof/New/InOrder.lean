/-
  **The rounds of `predMap` and `monMaps` never report a circle** for the lets that `types` and `compileLets` give
  (`letMap_inOrder`): each let reads only events and lets before it, and no two lets share a name of the maps.
-/
import Proof.Compiler.Rounds
import Proof.New.EnfNames

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EnfflashVerified.LetMapOrder
open Efc Efc.Enf EnfflashVerified.EnfNames

/-! ### What a step of the typing keeps -/

/-- Run from a state with `I`, `x` ends in one with `I`, and its result has `Q`. -/
def Post {α : Type} (I : St → Prop) (Q : α → Prop) (x : EM α) : Prop :=
  ∀ s r s', I s → x s = .ok (r, s') → I s' ∧ Q r

section
variable {α β : Type} {I : St → Prop} {Q : α → Prop} {R : β → Prop}

theorem post_bind {x : EM α} {k : α → EM β} (hx : Post I Q x) (hk : ∀ a, Q a → Post I R (k a)) : Post I R (x >>= k) := by
  intro s r s' hs h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := except_bind_ok (x := x s) (g := fun p => k p.1 p.2) h
  obtain ⟨i1, q1⟩ := hx _ _ _ hs h1
  exact hk a q1 _ _ _ i1 h2

theorem post_pure {a : α} (h : Q a) : Post I Q (pure a : EM α) := by
  intro s r s' hs h; cases h; exact ⟨hs, ‹_›⟩

theorem post_map {x : EM α} {k : α → β} (hx : Post I Q x) (hk : ∀ a, Q a → R (k a)) : Post I R (k <$> x) := by
  intro s r s' hs h
  have h : (x s >>= fun p => (.ok (k p.1, p.2) : Except String (β × St))) = .ok (r, s') := h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := except_bind_ok h
  cases h2
  obtain ⟨i1, q1⟩ := hx _ _ _ hs h1
  exact ⟨i1, hk a q1⟩

theorem post_lift {x : Except String α} (h : ∀ a, x = .ok a → Q a) : Post I Q (liftE x) := by
  intro s r s' hs e
  have e : (x >>= fun a => (.ok (a, s) : Except String (α × St))) = .ok (r, s') := e
  obtain ⟨a, h1, h2⟩ := except_bind_ok e
  cases h2; exact ⟨hs, h _ h1⟩

theorem post_get : Post I I (get : EM St) := by intro s r s' hs e; cases e; exact ⟨hs, hs⟩
theorem post_set {s0 : St} (h : I s0) : Post I (fun _ => True) (set s0 : EM PUnit) := by
  intro s r s' _ e; cases e; exact ⟨h, trivial⟩
theorem post_modify {f : St → St} (h : ∀ s, I s → I (f s)) : Post I (fun _ => True) (modify f : EM PUnit) := by
  intro s r s' hs e; cases e; exact ⟨h _ hs, trivial⟩
theorem Post.weak {x : EM α} (h : Post I Q x) : Post I (fun _ => True) x := fun s r s' hs e => ⟨(h s r s' hs e).1, trivial⟩
theorem lift_true {x : Except String α} : Post I (fun _ => True) (liftE x) := post_lift fun _ _ => trivial
theorem pure_true {a : α} : Post I (fun _ => True) (pure a : EM α) := post_pure trivial
end

/-! ### The names of a let -/

def swTriggers : Switch → List Trigger
  | .once _ t | .prev _ t | .now t | .agg _ t | .top _ t => [t]
  | .since _ l r => [l, r]

def NS (P : String → Prop) (sw : Option Switch) : Prop := ∀ s, sw = some s → ∀ t ∈ swTriggers s, NT P t
theorem ns_none {P : String → Prop} : NS P none := fun _ h => nomatch h
theorem ns_one {P : String → Prop} {s : Switch} (h : ∀ t ∈ swTriggers s, NT P t) : NS P (some s) := fun _ e => by cases e; exact h

/-- `P` holds of all the names in the body and the switches of the let. -/
structure LN (P : String → Prop) (d : LetD) : Prop where
  body : NF P d.body
  pos : NS P d.switchPos
  neg : NS P d.switchNeg

def heldName (i : Nat) : String := s!"Held{i}"

/-- The lets made for deadlines are numbered, and `P` holds of their names. -/
structure HeldOk (P : String → Prop) (s : St) : Prop where
  num : ∀ i d, s.held[i]? = some d → d.name = heldName i
  ln : ∀ d ∈ s.held, LN P d

section
variable {P : String → Prop} {ctx : Ctx} {m : LetMap}

theorem spec_make {w : Interval} {a : Int} {ps : List TVar} {f : TF} {args : List TT} {hs : HeldSpec} (hf : NF P f)
    (h : heldSpecMake ctx m w a ps f args = .ok (some hs)) : NF P hs.body ∧ NT P hs.trigger := by
  unfold heldSpecMake at h
  cases hq : hasQuant f
  case true => simp only [hq, if_true] at h; cases h
  simp only [hq, Bool.false_eq_true, if_false] at h
  split at h
  · rename_i t ht
    have h0 : NT P t := by
      clear h
      induction ps generalizing t with
      | nil => cases ht; exact nt_make hf
      | cons x ps ih =>
        simp only [List.foldr_cons, quantStep, Option.bind_eq_some_iff] at ht
        obtain ⟨t0, h0, ht⟩ := ht
        split at ht
        · cases ht
        · exact nt_pull (ih t0 h0) ht
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨g, hg, h⟩ := except_bind_ok h
    cases h
    exact ⟨mk_iff.2 hf, under _ _ h0.1 _ hg, h0.2⟩
  · cases h

theorem spec_names {i : Interval} {f : TF} {hs : HeldSpec} (hf : NF P f) (h : heldSpec ctx m i f = .ok (some hs)) :
    NF P hs.body ∧ NT P hs.trigger := by
  unfold heldSpec at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨o, ho, h⟩ := except_bind_ok h
      split at h
      · cases h; exact spec_make hf ho
      · split at h
        · rename_i r ts hr
          have hr : P r := by have := nf_form.2 hf; rw [hr, parts] at this; exact this
          repeat' split at h
          all_goals first | cases h | exact spec_make (f := mkF (.pred r _)) (mk_iff.2 hr) h
        · cases h
    · cases h
  · cases h

theorem post_held {i : Interval} {f : TF} (hf : NF P f) : Post (HeldOk P) (fun _ => True) (heldOf ctx m i f) := by
  unfold heldOf
  refine post_bind (Q := fun o => ∀ hs, o = some hs → NF P hs.body ∧ NT P hs.trigger)
    (post_lift fun a h hs e => spec_names hf (e ▸ h)) fun o ho => ?_
  split
  · exact pure_true
  · rename_i hs
    refine post_bind post_get fun st hst => ?_
    dsimp only
    split
    · exact post_bind pure_true fun _ _ => pure_true
    · refine post_bind (post_set ⟨fun i d hd => ?_, fun d hd => ?_⟩) fun _ _ => post_bind pure_true fun _ _ => pure_true
      · simp only [List.getElem?_append] at hd
        split at hd
        · exact hst.num i d hd
        · rename_i hi
          have : i - st.held.length = 0 := by
            by_contra hc
            rw [List.getElem?_eq_none (by simp; omega)] at hd; cases hd
          rw [this] at hd; cases hd
          rw [show i = st.held.length by omega]; rfl
      · rcases List.mem_append.1 hd with hd | hd
        · exact hst.ln d hd
        · rw [List.mem_singleton.1 hd]
          obtain ⟨h1, h2⟩ := ho hs rfl
          exact ⟨h1, ns_one fun t ht => by rw [List.mem_singleton.1 ht]; exact h2, ns_none⟩

mutual
theorem subst_names (v : VMap TVar (Term TVar)) : ∀ (f : TF), NF P f → ∀ g, subst v f = .ok g → NF P g
  | .mk f i, h, g, e => by
    have h := parts.1 (nf_mk.1 h)
    unfold subst at e
    cases f with
    | TT | FF | eqConst | pred =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact nf_mk.2 (parts.2 h)
    | pred' _ _ f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact nf_mk.2 (parts.2 ⟨h.1, subst_names _ f h.2 _ e1⟩)
    | «exists» _ f | «forall» _ f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact nf_mk.2 (parts.2 (subst_names _ f h _ e1))
    | flet _ _ _ f k | flet' _ _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact nf_mk.2 (parts.2 ⟨h.1, h.2.1, subst_names _ k h.2.2 _ e1⟩)
    | neg f | prev _ f | next _ f | once _ f | eventually _ f | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact nf_mk.2 (parts.2 (subst_names _ f h _ e1))
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact nf_mk.2 (parts.2 (substL_names _ fs h _ e1))
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
      cases e'; cases e
      exact nf_mk.2 (parts.2 ⟨subst_names _ f h.1 _ e1, subst_names _ k h.2 _ e2⟩)
    | agg _ _ _ _ f | top _ _ _ _ f =>
      obtain ⟨_, -, e⟩ := except_bind_ok e; obtain ⟨_, -, e⟩ := except_bind_ok e
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact nf_mk.2 (parts.2 (subst_names _ f h _ e1))
theorem substL_names (v : VMap TVar (Term TVar)) : ∀ (fs : List TF), NL P fs → ∀ gs, substList v fs = .ok gs → NL P gs
  | [], _, gs, e => by simp only [substList] at e; cases e; exact nl_nil
  | f :: fs, h, gs, e => by
    simp only [substList] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [nl_cons] at h ⊢; exact ⟨subst_names v f h.1 _ e1, substL_names v fs h.2 _ e2⟩
end

theorem nexts_names : ∀ (g : TF), NF P g → NL P (destructNexts g).2
  | .mk form i, h => by
    cases form with
    | next _ g =>
      have h : NF P g := parts.1 (nf_mk.1 h)
      simp only [destructNexts]; exact nl_cons.2 ⟨h, nexts_names g h⟩
    | _ => simp only [destructNexts]; exact nl_nil

theorem last_names {g : TF} (h : NF P g) : NF P (lastNext g) := by
  unfold lastNext
  cases e : (g :: (destructNexts g).2).getLast? with
  | none => exact h
  | some x => exact nl_cons.2 ⟨h, nexts_names g h⟩ x (List.mem_of_getLast? e)

attribute [local irreducible] heldOf in
/-- **The typing makes only held lets whose names are the formula's.** -/
theorem post_aux : ∀ (k : Nat) (f : TF) (t : Enftype), F.size f ≤ k → NF P f → Post (HeldOk P) (fun _ => True) (aux ctx m t f) := by
  intro k
  induction k with
  | zero => intro f t hk; rw [F.size_form] at hk; omega
  | succ k ih =>
    intro f t hk hf
    have hs := F.size_form f
    have hp := nf_form.2 hf
    have L : ∀ (fs : List TF) t, F.sizeL fs ≤ k → NL P fs → Post (HeldOk P) (fun _ => True) (auxL ctx m t fs) := by
      intro fs
      induction fs with
      | nil => intro t _ _; rw [auxL]; exact pure_true
      | cons f fs il =>
        intro t hk h; rw [F.sizeL] at hk; rw [nl_cons] at h; rw [auxL]
        exact post_bind (ih f t (by omega) h.1) fun _ _ => post_bind (il t (by omega) h.2) fun _ _ => pure_true
    have O : ∀ (fs l : List TF) t, F.sizeL fs ≤ k → NL P fs → Post (HeldOk P) (fun _ => True) (runOr ctx m t l fs) := by
      intro fs
      induction fs with
      | nil => intro l t _ _; rw [runOr]; exact pure_true
      | cons f fs il =>
        intro l t hk h; rw [F.sizeL] at hk; rw [nl_cons] at h; rw [runOr]
        exact post_bind (il _ t (by omega) h.2) fun _ _ => post_bind (ih f t (by omega) h.1) fun _ _ => pure_true
    have A : ∀ (fs l : List TF) t, F.sizeL fs ≤ k → NL P fs → Post (HeldOk P) (fun _ => True) (runAnd ctx m t l fs) := by
      intro fs
      induction fs with
      | nil => intro l t _ _; rw [runAnd]; exact pure_true
      | cons f fs il =>
        intro l t hk h; rw [F.sizeL] at hk; rw [nl_cons] at h; rw [runAnd]
        exact post_bind (il _ t (by omega) h.2) fun _ _ => post_bind (ih f t (by omega) h.1) fun _ _ => pure_true
    rw [aux]
    dsimp only
    repeat' first
      | exact pure_true
      | exact lift_true
      | refine post_bind (Q := fun _ => True) ?_ (fun _ _ => ?_)
      | split
    all_goals
      have e := ‹F.form f = _›
      rw [e] at hs hp
      rw [parts] at hp
      simp only [Form.size, F.sizeL] at hs
      simp only [Parts] at hp
    all_goals first
      | exact ih _ _ (by omega) hp
      | exact ih _ _ (by omega) hp.1
      | exact ih _ _ (by omega) hp.2
      | exact ih _ _ (by omega) (nl_cons.1 hp).1
      | exact L _ _ (by omega) hp
      | exact O _ _ _ (by omega) hp
      | exact A _ _ _ (by omega) hp
      | exact post_held hp
      | exact post_held (ac _ (mk_iff.2 hp))
      | exact ih _ _ (by have := size_lastNext ‹TF›; omega) (last_names hp)
      | exact ih _ _ (by have := F.size_lt_sizeL (List.mem_of_getLast? ‹List.getLast? _ = _›); omega)
          (hp _ (List.mem_of_getLast? ‹List.getLast? _ = _›))
      | exact ih _ _ (by have := size_subst _ _ ‹subst _ _ = _›; omega) (subst_names _ _ hp _ ‹subst _ _ = _›)
      | exact ih _ _ (by simp only [F.size, Form.size]; omega) (nf_mk.2 (parts.2 hp.2))
      | exact ih _ _ (by simp only [F.size, Form.size, F.sizeL]; omega)
          (nf_mk.2 (parts.2 (nl_cons.2 ⟨hp.1, nl_cons.2 ⟨hp.2, nl_nil⟩⟩)))

theorem HeldOk.upd {s s' : St} (h : HeldOk P s) (e : s'.held = s.held) : HeldOk P s' := ⟨e ▸ h.num, e ▸ h.ln⟩

theorem post_auxSols {ld : LetD} (hf : NF P ld.body) : Post (HeldOk P) (fun _ => True) (typeLetAuxSols ctx m ld) := by
  unfold typeLetAuxSols
  refine post_bind (post_aux _ _ _ (Nat.le_refl _) hf) fun _ _ => ?_
  refine post_bind (post_get.weak) fun _ _ => ?_
  refine post_bind lift_true fun _ _ => ?_
  refine post_bind (post_aux _ _ _ (Nat.le_refl _) hf) fun _ _ => ?_
  refine post_bind (post_get.weak) fun _ _ => ?_
  refine post_bind lift_true fun _ _ => ?_
  exact pure_true

/-- The two triggers of a switch have the names of the let's body. -/
theorem post_letAux {P' : String → Prop} {ld : LetD} {t : Trigger} (hf : NF P ld.body) (ht : NT P' t) :
    Post (HeldOk P) (fun r => NT P' r.2.2.1 ∧ ∀ t', r.2.2.2.1 = some t' → NT P' t') (typeLetAux ctx m ld t) := by
  unfold typeLetAux
  refine post_bind (post_auxSols hf) fun _ _ => ?_
  refine post_bind (Q := NF P') (post_lift fun g hg => past _ _ ht.1 _ hg) fun a ha => ?_
  refine post_bind (Q := NF P') (post_lift fun g hg => past _ _ ht.1 _ hg) fun b hb => ?_
  refine post_pure ⟨⟨ha, ht.2⟩, fun t' e => ?_⟩
  dsimp only at e
  split at e <;> cases e
  exact ⟨hb, ht.2⟩

theorem ns_now {t : Option Trigger} (h : ∀ t', t = some t' → NT P t') : NS P (t.map .now) := by
  cases t with
  | none => exact ns_none
  | some t => exact ns_one fun u hu => by rw [List.mem_singleton.1 hu]; exact h t rfl

theorem strip_names {f : TF} (h : NF P f) : NF P (stripExists f) := by
  have key : ∀ f : TF, NF P f → NL P (allExists f).2 := by
    intro f
    match f with
    | .mk form i =>
      intro h
      cases form with
      | «exists» x g =>
        have h : NF P g := parts.1 (nf_mk.1 h)
        simp only [allExists]; exact nl_cons.2 ⟨h, strip_all g h⟩
      | _ => simp only [allExists]; exact nl_nil
  unfold stripExists
  cases e : (allExists f).2.getLast? with
  | none => exact h
  | some g => exact key f h g (List.mem_of_getLast? e)
where
  strip_all : ∀ f : TF, NF P f → NL P (allExists f).2
    | .mk form i, h => by
      cases form with
      | «exists» x g =>
        have h : NF P g := parts.1 (nf_mk.1 h)
        simp only [allExists]; exact nl_cons.2 ⟨h, strip_all g h⟩
      | _ => simp only [allExists]; exact nl_nil

/-- **`typeLet` changes the map only at its let, whose switches have names of its body only.** `G` is any property of the map that
    such changes keep. -/
theorem post_typeLet {P' : String → Prop} {G : LetMap → Prop} {errs : List Err} {ld : LetD} (hP : ∀ n, P' n → P n)
    (hl : LN P' ld) (hG : ∀ m' d, G m' → d.name = ld.name → LN P' d → G (m'.set ld.name d)) (hm : G m) :
    Post (HeldOk P) (fun r => G r.1) (typeLet ctx m errs ld) := by
  have hM : ∀ f : TF, NF P' f → NF P f := fun f h n hn => hP n (h n hn)
  have hs := strip_names hl.body
  have hU : ∀ f : St → St, (∀ s, (f s).held = s.held) → Post (HeldOk P) (fun _ => True) (modify f : EM PUnit) :=
    fun f hf => post_modify fun s h => h.upd (hf s)
  unfold typeLet
  dsimp only
  have hp := nf_form.2 hs
  split
  · -- since
    rename_i i f g hg; rw [hg, parts] at hp
    split
    · exact post_pure hm
    · exact post_pure hm
    · exact post_pure hm
    · rename_i tf tg ef eg
      have tF := nt_normalize (nt_make hp.1) ef tf (.head _)
      have tG := nt_normalize (nt_make hp.2) eg tg (.head _)
      refine post_bind (post_letAux (ld := { ld with body := f }) (hM _ hp.1) tF) fun a ha => ?_
      refine post_bind (post_letAux (ld := { ld with body := g }) (hM _ hp.2) tG) fun b hb => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      refine post_pure (hG _ _ hm rfl ⟨hl.body, ns_one fun t ht => ?_, ?_⟩)
      · simp only [swTriggers, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ha.1
        · exact hb.1
      · dsimp only
        split
        · rename_i x y ex ey
          refine ns_one fun t ht => ?_
          simp only [swTriggers, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ha.2 _ ex
          · exact hb.2 _ ey
        · exact ns_none
    · exact post_pure hm
  · -- once
    rename_i i f hg; rw [hg, parts] at hp
    split
    · exact post_pure hm
    · rename_i t e
      have tF := nt_normalize (nt_make hp) e t (.head _)
      refine post_bind (post_letAux (ld := { ld with body := f }) (hM _ hp) tF) fun a ha => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      exact post_pure (hG _ _ hm rfl ⟨hl.body, ns_one fun t ht => by rw [List.mem_singleton.1 ht]; exact ha.1, ns_now ha.2⟩)
    · exact post_pure hm
  · -- prev
    rename_i i f hg; rw [hg, parts] at hp
    split
    · exact post_pure hm
    · rename_i t e
      have tF := nt_normalize (nt_make hp) e t (.head _)
      refine post_bind (post_letAux (ld := { ld with body := f }) (hM _ hp) tF) fun a ha => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      exact post_pure (hG _ _ hm rfl ⟨hl.body, ns_one fun t ht => by rw [List.mem_singleton.1 ht]; exact ha.1, hl.neg⟩)
    · exact post_pure hm
  · -- agg
    rename_i f hg; rw [hg, parts] at hp
    split
    · exact post_pure hm
    · rename_i t e
      have tF := nt_normalize (nt_make hp) e t (.head _)
      refine post_bind (post_letAux (ld := { ld with body := f }) (hM _ hp) tF) fun a ha => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      exact post_pure (hG _ _ hm rfl ⟨hl.body, ns_one fun t ht => by rw [List.mem_singleton.1 ht]; exact ha.1, hl.neg⟩)
    · exact post_pure hm
  · -- top
    rename_i f hg; rw [hg, parts] at hp
    split
    · exact post_pure hm
    · rename_i t e
      have tF := nt_normalize (nt_make hp) e t (.head _)
      refine post_bind (post_letAux (ld := { ld with body := f }) (hM _ hp) tF) fun a ha => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      exact post_pure (hG _ _ hm rfl ⟨hl.body, ns_one fun t ht => by rw [List.mem_singleton.1 ht]; exact ha.1, hl.neg⟩)
    · exact post_pure hm
  · -- the others
    split
    · refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      have := hG m { ld with filterTrigger := some (normalizeTriggerBestEffort ctx m (some (setUnion (fv (stripExists ld.body))
        (setOfList (ld.args.map (·.1))))) (Trigger.make (stripExists ld.body)) true) } hm rfl ⟨hl.body, hl.pos, hl.neg⟩
      split
      · exact post_bind (hU _ fun _ => rfl) fun _ _ => post_pure this
      · exact post_pure this
    · rename_i t e
      have tF := nt_normalize (nt_make hs) e t (.head _)
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      refine post_bind (post_letAux (hM _ hl.body) tF) fun a ha => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      exact post_pure (hG _ _ hm rfl ⟨hl.body, ns_one fun t ht => by rw [List.mem_singleton.1 ht]; exact ha.1, ns_now ha.2⟩)
    · exact post_pure hm

/-! ### The map of the lets -/

/-- A let made: its name, and the names it may read. -/
abbrev Made := String × (String → Prop)

/-- The entries of the map are lets of `L`, the last one first, and read only what `L` allows. -/
structure Inv (L : List Made) (m : LetMap) : Prop where
  sub : (m.map (·.1)).Sublist (L.map (·.1)).reverse
  each : ∀ p ∈ m, p.2.name = p.1 ∧ ∃ d ∈ L, d.1 = p.1 ∧ LN d.2 p.2

theorem inv_nil : Inv [] [] := ⟨List.Sublist.refl _, fun _ h => nomatch h⟩

theorem Inv.more {L : List Made} (h : Inv L m) (d : Made) : Inv (L ++ [d]) m :=
  ⟨by rw [List.map_append, List.reverse_append]; exact h.sub.trans (List.sublist_append_right _ _),
   fun p hp => let ⟨h1, d', hd, h2⟩ := h.each p hp; ⟨h1, d', List.mem_append_left _ hd, h2⟩⟩

theorem Inv.set {L : List Made} {d : Made} {m : LetMap} (h : Inv (L ++ [d]) m) {x : LetD} (hn : x.name = d.1)
    (hx : ∃ d' ∈ L ++ [d], d'.1 = d.1 ∧ LN d'.2 x) : Inv (L ++ [d]) (m.set d.1 x) := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h1 := h.sub
    simp only [List.map_append, List.reverse_append, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append] at h1 ⊢
    simp only [AMap.set, List.map_cons]
    have h2 := h1.filter (· != d.1)
    rw [List.filter_cons_of_neg (by simp)] at h2
    rw [show (m.filter (·.1 != d.1)).map (·.1) = (m.map (·.1)).filter (· != d.1) by rw [List.filter_map]; rfl]
    exact (h2.trans List.filter_sublist).cons_cons _
  · simp only [AMap.set, List.mem_cons, List.mem_filter] at hp
    rcases hp with rfl | hp
    · exact ⟨hn, hx⟩
    · exact h.each p hp.1

theorem Inv.find {L : List Made} (h : Inv L m) {k : String} {x : LetD} (hx : m.find k = some x) :
    x.name = k ∧ ∃ d ∈ L, d.1 = k ∧ LN d.2 x := by
  simp only [AMap.find, Option.map_eq_some_iff] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hk : p.1 = k := by simpa using List.find?_some hp
  exact hk ▸ h.each p (List.mem_of_find?_eq_some hp)

/-- The lets of the front end, and the names of their bodies. -/
def frontMade (lf : LFormula TVar) : List Made := lf.lets.map fun d => (d.name, (· ∈ fNames d.body))

/-- The names of the formula and of the lets' bodies. -/
def allRead (lf : LFormula TVar) (n : String) : Prop := n ∈ fNames lf.formula ∨ ∃ d ∈ lf.lets, n ∈ fNames d.body

theorem foldl_held {P : String → Prop} : ∀ (hl : List LetD) (L : List Made) (m : LetMap), Inv L m → (∀ d ∈ hl, LN P d) →
    Inv (L ++ hl.map fun d => (d.name, P)) (hl.foldl (fun (m : LetMap) h => AMap.set m h.name h) m)
  | [], L, m, h, _ => by simpa using h
  | d :: hl, L, m, h, hd => by
    have h1 : Inv (L ++ [(d.name, P)]) (m.set d.name d) :=
      (h.more (d.name, P)).set rfl ⟨(d.name, P), by simp, rfl, hd d (.head _)⟩
    have := foldl_held hl _ _ h1 fun d' h' => hd d' (.tail _ h')
    simpa using this

/-- **The lets that the typing gives**: those of the front end, then the held ones. -/
theorem types_inv {lf : LFormula TVar} {nfs : List NFormula} (h : types ctx lf = .ok (.possible nfs)) :
    ∀ nf ∈ nfs, ∃ st : St, HeldOk (allRead lf) st ∧
      Inv (frontMade lf ++ st.held.map fun d => (d.name, allRead lf)) nf.letMap := by
  unfold types at h
  dsimp only at h
  have key : ∀ (ls : List (LetDef TVar)) (L : List Made) (m : LetMap) (errs : List Err), (∀ d ∈ ls, d ∈ lf.lets) → Inv L m →
      Post (HeldOk (allRead lf)) (fun r => Inv (L ++ ls.map fun d => (d.name, (· ∈ fNames d.body))) r.1)
        ((ls.map fun le => LetD.mk le.name le.enftype le.args le.body le.origin (.impossible (.formula none le.body Enftype.cau))
            (.impossible (.formula none le.body Enftype.sup)) none none none).foldlM (fun (m, errors) le => do
          let (m, errors) ← typeLet ctx m errors le
          let tag (kind : String) (v : Sols) := v.map (tagOptions (le.name ++ kind))
          let m := match m.find le.name with
            | some df => m.set le.name { df with cauSols := tag "#cau" df.cauSols, supSols := tag "#sup" df.supSols }
            | none => m
          return (m, errors)) (m, errs)) := by
    intro ls
    induction ls with
    | nil => intro L m errs _ hm; simp only [List.map_nil, List.foldlM_nil, List.append_nil]; exact post_pure hm
    | cons d ls ih =>
      intro L m errs hd hm
      simp only [List.map_cons, List.foldlM_cons]
      let D : Made := (d.name, (· ∈ fNames d.body))
      refine post_bind (Q := fun r => Inv (L ++ [D]) r.1) ?_ fun r hr => ?_
      · refine post_bind (Q := fun r => Inv (L ++ [D]) r.1) (post_typeLet (G := Inv (L ++ [D])) (P' := (· ∈ fNames d.body))
          (fun n hn => Or.inr ⟨d, hd d (.head _), hn⟩) ⟨fun _ h => h, ns_none, ns_none⟩
          (fun m' x hm' hn hx => Inv.set (d := D) hm' hn ⟨D, by simp, rfl, hx⟩) (hm.more D)) fun r hr => ?_
        refine post_pure ?_
        dsimp only
        split
        · rename_i df e
          obtain ⟨h1, d', h2, h3, h4⟩ := hr.find e
          exact Inv.set (d := D) hr h1 ⟨d', h2, h3, ⟨h4.body, h4.pos, h4.neg⟩⟩
        · exact hr
      · have := ih (L ++ [D]) r.1 r.2 (fun d' h' => hd d' (.tail _ h')) hr
        simpa [D] using this
  simp only [StateT.run'] at h
  obtain ⟨⟨v, s1⟩, h1, h2⟩ := except_map_ok h
  cases h2
  refine ((?_ : Post (HeldOk (allRead lf)) (fun v => ∀ nfs, v = .possible nfs → ∀ nf ∈ nfs, ∃ st : St, HeldOk (allRead lf) st ∧
      Inv (frontMade lf ++ st.held.map fun d => (d.name, allRead lf)) nf.letMap) _) _ _ _
      ⟨fun i d h => by simp at h, fun d h => by cases h⟩ h1).2 _ rfl
  · refine post_bind (key lf.lets [] [] [] (fun _ h => h) inv_nil) fun r hr => ?_
    split
    · refine post_bind (post_aux _ _ _ (Nat.le_refl _) fun n hn => .inl hn) fun _ _ => ?_
      refine post_bind post_get.weak fun _ _ => ?_
      refine post_bind lift_true fun _ _ => ?_
      refine post_bind post_get fun st hst => ?_
      split
      · exact post_pure fun _ e => by cases e
      · exact post_pure fun _ e => by cases e
      · refine post_pure fun _ e nf hnf => ?_
        cases e; rw [List.mem_singleton.1 hnf]
        exact ⟨st, hst, by simpa [frontMade] using foldl_held st.held _ _ hr hst.ln⟩
    · exact post_pure fun _ e => by cases e
end

/-! ### `compileLets` -/

/-- What `compileLets` keeps of a let: its key and name, and no other names in its bodies. -/
def Kept (P : String → Prop) (k : String) (q : String × TLet) : Prop :=
  q.1 = k ∧ q.2.name = k ∧ ∀ n ∈ Rounds.reads q.2, P n

theorem lift_names {P : String → Prop} {f : TF} (h : NF P f) : ∀ vs : List TVar, NF P (vs.foldr (fun x f => mkF (.exists x f)) f)
  | [] => h
  | _ :: vs => mk_iff.2 (lift_names h vs)

theorem switch_names {P : String → Prop} {s : Switch} {p : Bool} (h : ∀ t ∈ swTriggers s, NT P t) : NF P (s.toFormula p) := by
  cases s <;> simp only [Switch.toFormula]
  case since => exact mk_iff.2 ⟨to_formula (h _ (by simp [swTriggers])), to_formula (h _ (by simp [swTriggers]))⟩
  case once | prev => exact mk_iff.2 (to_formula (h _ (by simp [swTriggers])))
  all_goals exact to_formula (h _ (by simp [swTriggers]))

theorem mapM_kept {α β : Type} {F : α → Except String (Option β)} {R : α → β → Prop} (hF : ∀ p q, F p = .ok (some q) → R p q) :
    ∀ {m : List α} {out : List (Option β)} {lm : List β}, m.mapM F = .ok out → out.mapM id = some lm → List.Forall₂ R m lm
  | [], out, lm, h1, h2 => by
    rw [List.mapM_nil] at h1; cases h1
    rw [List.mapM_nil] at h2; cases h2; exact .nil
  | p :: m, out, lm, h1, h2 => by
    rw [List.mapM_cons] at h1
    obtain ⟨o, h0, h1⟩ := except_bind_ok h1
    obtain ⟨os, h3, h1⟩ := except_bind_ok h1
    cases h1
    rw [List.mapM_cons] at h2
    simp only [id, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
    obtain ⟨q, rfl, qs, h4, rfl⟩ := h2
    exact .cons (hF p q h0) (mapM_kept hF h3 h4)

/-- For each entry of `m` one of the result, in the same order. -/
theorem compileLets_kept {m : LetMap} {sol : BMap} {recipes : List (String × LetRecipe)} {lm : AMap TLet}
    (h : compileLets m sol recipes = .ok (some lm)) :
    List.Forall₂ (fun (p : String × LetD) q => ∀ P, p.2.name = p.1 → LN P p.2 → Kept P p.1 q) m lm := by
  unfold compileLets at h
  obtain ⟨out, h1, h2⟩ := except_bind_ok h
  have h2 : out.mapM id = some lm := Except.ok.inj h2
  refine mapM_kept (fun p q h0 P hn hl => ?_) h1 h2
  obtain ⟨k, le⟩ := p
  dsimp only at h0 hn hl
  split at h0 <;>
  · obtain ⟨e, -, h0⟩ := except_bind_ok h0
    have h0 := Except.ok.inj h0
    simp only [Option.map_eq_some_iff] at h0
    obtain ⟨⟨cs, ch⟩, -, rfl⟩ := h0
    refine ⟨rfl, hn, fun n hn' => ?_⟩
    simp only [Rounds.reads, List.mem_append] at hn'
    rcases hn' with hn' | hn'
    · revert hn'
      cases hsw : le.switchPos with
      | none => exact hl.body n
      | some sw => exact lift_names (switch_names (hl.pos sw hsw)) _ n
    · revert hn'
      cases hsw : le.switchNeg with
      | none => intro h; cases h
      | some sw => exact lift_names (switch_names (hl.neg sw hsw)) _ n

/-! ### Names that `predMap` and `monMaps` write -/

/-- The keys that a let named `r` has at most. -/
def nk (r : String) : List String := [r, r ++ "_pos", r ++ "_neg"]

theorem keys_sub {t : TLet} : ∀ k ∈ Rounds.keys t, k ∈ nk t.name := by
  intro k hk
  unfold Rounds.keys at hk
  simp only [nk, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · split at h
    · exact .inr (.inr (List.mem_singleton.1 h))
    · cases h

theorem pos_ne_neg {a b : String} : a ++ "_pos" ≠ b ++ "_neg" := by
  intro h
  have := congrArg (fun s => s.toList.getLast?) h
  simp [String.toList_append] at this

theorem cancel {a b c : String} (h : a ++ c = b ++ c) : a = b := by
  have := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at this
  exact String.toList_inj.1 (List.append_cancel_right this)

theorem digits (i : Nat) : ∀ c ∈ (toString i).toList, c.isDigit = true := by
  intro c hc
  rw [show toString i = i.repr from rfl, Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem heldName_eq (i : Nat) : heldName i = "Held" ++ toString i := rfl

theorem held_inj {i j : Nat} {e e' : String} (he : e ∈ ["", "_pos", "_neg"]) (he' : e' ∈ ["", "_pos", "_neg"])
    (h : heldName i ++ e = heldName j ++ e') : i = j := by
  have h := congrArg String.toList h
  simp only [heldName_eq, String.toList_append, List.append_assoc] at h
  have h := congrArg (List.takeWhile Char.isDigit) (List.append_cancel_left h)
  have tw : ∀ k : Nat, ∀ x ∈ ["", "_pos", "_neg"], ((toString k).toList ++ x.toList).takeWhile Char.isDigit = (toString k).toList := by
    intro k x hx
    rw [List.takeWhile_append_of_pos (digits k)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [show Char.isDigit '_' = false by decide]
  rw [tw i e he, tw j e' he'] at h
  exact Nat.repr_inj.1 (String.toList_inj.1 h)

theorem held_ne_part {i : Nat} {r e : String} (he : e = "_pos" ∨ e = "_neg") : heldName i ≠ r ++ e := by
  intro h
  have h := congrArg (fun s => s.toList.getLast?) h
  have hne : (toString i).toList ≠ [] := by
    rw [show toString i = i.repr from rfl, Nat.toList_repr]; exact Nat.toDigits_ne_nil
  have h1 : (heldName i).toList.getLast? = some ((toString i).toList.getLast hne) := by
    rw [heldName_eq, String.toList_append, List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne]
  have hd := digits i _ (List.getLast_mem hne)
  rw [h1] at h
  generalize (toString i).toList.getLast hne = c at h hd
  rcases he with rfl | rfl <;> simp [String.toList_append] at h <;> subst h <;> revert hd <;> decide

theorem nk_cases {r k : String} : k ∈ nk r ↔ ∃ e ∈ ["", "_pos", "_neg"], k = r ++ e := by
  simp [nk]

/-! ### The lets are in order -/

/-- In the order in which the lets are made: `a` shares no key with `b`, a later let, and reads none of the keys of `b`. -/
def Before (L : List Made) (a b : String) : Prop :=
  (∀ k ∈ nk a, k ∉ nk b) ∧ ∀ d ∈ L, d.1 = a → ∀ n, d.2 n → n ∉ nk b
def Own (L : List Made) (a : String) : Prop := ∀ d ∈ L, d.1 = a → ∀ n, d.2 n → n ∉ nk a

/-- What the names of the policy must satisfy: the lets' names differ, no let `r` has a let or an event called `r_pos` or
    `r_neg` beside it, and none is called as the lets for deadlines are. -/
structure NamesOk (lf : LFormula TVar) : Prop where
  nodup : (lf.lets.map (·.name)).Nodup
  parts : ∀ r ∈ lf.lets, ∀ e, e = "_pos" ∨ e = "_neg" → (∀ s ∈ lf.lets, s.name ≠ r.name ++ e) ∧ ¬allRead lf (r.name ++ e)
  held : ∀ i, ∀ e ∈ ["", "_pos", "_neg"], (∀ s ∈ lf.lets, s.name ≠ heldName i ++ e) ∧ ¬allRead lf (heldName i ++ e)

variable {lf : LFormula TVar}

theorem front_apart (hN : NamesOk lf) {a b : LetDef TVar} (ha : a ∈ lf.lets) (hb : b ∈ lf.lets) (h : a.name ≠ b.name) :
    ∀ k ∈ nk a.name, k ∉ nk b.name := by
  have pa := fun e he => (hN.parts a ha e he).1 b hb
  have pb := fun e he => (hN.parts b hb e he).1 a ha
  intro k h1 h2
  simp only [nk, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2
  · exact h h2
  · exact pb _ (.inl rfl) h2
  · exact pb _ (.inr rfl) h2
  · exact pa _ (.inl rfl) h2.symm
  · exact h (cancel h2)
  · exact pos_ne_neg h2
  · exact pa _ (.inr rfl) h2.symm
  · exact pos_ne_neg h2.symm
  · exact h (cancel h2)

theorem front_reads (hN : NamesOk lf) {b : LetDef TVar} (hb : b ∈ lf.lets) {n : String} (hn : allRead lf n) (h : n ≠ b.name) :
    n ∉ nk b.name := by
  intro hk
  simp only [nk, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact h rfl
  · exact (hN.parts b hb _ (.inl rfl)).2 hn
  · exact (hN.parts b hb _ (.inr rfl)).2 hn

theorem held_reads (hN : NamesOk lf) {i : Nat} {n : String} (hn : allRead lf n) : n ∉ nk (heldName i) := by
  intro hk
  obtain ⟨e, he, rfl⟩ := nk_cases.1 hk
  exact (hN.held i e he).2 hn

theorem held_front (hN : NamesOk lf) {a : LetDef TVar} (ha : a ∈ lf.lets) {i : Nat} : ∀ k ∈ nk a.name, k ∉ nk (heldName i) := by
  intro k h1 h2
  obtain ⟨e, he, rfl⟩ := nk_cases.1 h2
  simp only [nk, List.mem_cons, List.not_mem_nil, or_false] at h1
  have key : ∀ x, x = "_pos" ∨ x = "_neg" → heldName i ++ e ≠ a.name ++ x := by
    intro x hx h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [String.append_empty] at h; exact held_ne_part hx h
    · rcases hx with rfl | rfl
      · exact (hN.held i "" (by simp)).1 a ha (by rw [String.append_empty]; exact (cancel h).symm)
      · exact pos_ne_neg h
    · rcases hx with rfl | rfl
      · exact pos_ne_neg h.symm
      · exact (hN.held i "" (by simp)).1 a ha (by rw [String.append_empty]; exact (cancel h).symm)
  rcases h1 with h1 | h1 | h1
  · exact (hN.held i e he).1 a ha h1.symm
  · exact key _ (.inl rfl) h1
  · exact key _ (.inr rfl) h1

theorem scoped_pairwise : ∀ {l : List (LetDef TVar)}, letsScoped l = true →
    (∀ d ∈ l, d.name ∉ fNames d.body) ∧ l.Pairwise fun a b => b.name ∉ fNames a.body
  | [], _ => ⟨fun _ h => (by cases h), .nil⟩
  | d :: l, h => by
    simp only [letsScoped, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    obtain ⟨h1, h2⟩ := scoped_pairwise h.2
    exact ⟨fun e he => (List.mem_cons.1 he).elim (fun e' => e' ▸ h.1 d (.head _)) (h1 e),
      List.pairwise_cons.2 ⟨fun e he => h.1 e (.tail _ he), h2⟩⟩

theorem order {st : St} (hs : letsScoped lf.lets = true) (hN : NamesOk lf) (hst : HeldOk (allRead lf) st) :
    let L := frontMade lf ++ st.held.map fun d => (d.name, allRead lf)
    (L.map (·.1)).Pairwise (Before L) ∧ ∀ a ∈ L.map (·.1), Own L a := by
  intro L
  obtain ⟨own, bef⟩ := scoped_pairwise hs
  have hL : L.map (·.1) = lf.lets.map (·.name) ++ st.held.map (·.name) := by
    simp only [L, frontMade, List.map_append, List.map_map]; rfl
  have hH : ∀ d ∈ st.held, ∃ i, d.name = heldName i := fun d hd => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    exact ⟨i, hst.num i _ (List.getElem?_eq_getElem hi)⟩
  -- the names a let of the front end or a held one may read
  have allow : ∀ d ∈ L, ∀ n, d.2 n → allRead lf n := by
    intro d hd n hn
    simp only [L, frontMade, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact .inr ⟨a, ha, hn⟩
    · exact hn
  have front : ∀ a ∈ lf.lets, ∀ d ∈ L, d.1 = a.name → ∀ n, d.2 n → n ∈ fNames a.body := by
    intro a ha d hd he n hn
    simp only [L, frontMade, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [← List.inj_on_of_nodup_map hN.nodup hb ha he]; exact hn
    · obtain ⟨i, hi⟩ := hH b hb
      exact absurd (show a.name = heldName i ++ "" by rw [String.append_empty, ← hi]; exact he.symm)
        ((hN.held i "" (by simp)).1 a ha)
  have nd : lf.lets.Pairwise fun a b => a.name ≠ b.name := List.pairwise_map.1 hN.nodup
  rw [hL]
  constructor
  · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨?_, ?_, ?_⟩
    · refine (List.Pairwise.and_mem.1 (nd.and bef)).imp fun {a b} ⟨ha, hb, h1, h2⟩ => ⟨front_apart hN ha hb h1, fun d hd he n hn => ?_⟩
      have := front a ha d hd he n hn
      exact front_reads hN hb (.inr ⟨a, ha, this⟩) fun e => h2 (e ▸ this)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have ei := hst.num i _ (List.getElem?_eq_getElem hi)
      have ej := hst.num j _ (List.getElem?_eq_getElem hj)
      rw [ei, ej]
      refine ⟨fun k h1 h2 => ?_, fun d hd _ n hn => held_reads hN (allow d hd n hn)⟩
      obtain ⟨e, he, rfl⟩ := nk_cases.1 h1
      obtain ⟨e', he', h⟩ := nk_cases.1 h2
      exact absurd (held_inj he he' h) (by omega)
    · intro a ha b hb
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
      obtain ⟨i, hi⟩ := hH b hb'
      rw [hi]
      exact ⟨held_front hN ha', fun d hd _ n hn => held_reads hN (allow d hd n hn)⟩
  · intro x hx d hd he n hn
    rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    · have := front a ha d hd he n hn
      exact front_reads hN ha (.inr ⟨a, ha, this⟩) fun e => own a ha (e ▸ this)
    · obtain ⟨i, hi⟩ := hH a ha
      rw [hi]; exact held_reads hN (allow d hd n hn)

/-- **The lets of a solution are in order**, those of the front end first, then the ones for deadlines; also when `trySolution`
    keeps only some of them. -/
theorem letMap_inOrder {ctx : Ctx} {nfs : List NFormula} {nf : NFormula} {sol : BMap} {lm : AMap TLet}
    (hs : letsScoped lf.lets = true) (hN : NamesOk lf) (ht : types ctx lf = .ok (.possible nfs)) (hnf : nf ∈ nfs)
    (hc : compileLets nf.letMap sol nf.recipes = .ok (some lm)) (keep : String × TLet → Bool) :
    Rounds.InOrder (lm.filter keep) ((lm.filter keep).map (·.2)).reverse := by
  obtain ⟨st, hst, hI⟩ := types_inv ht nf hnf
  obtain ⟨hB, hO⟩ := order hs hN hst
  generalize frontMade lf ++ st.held.map (fun d => (d.name, allRead lf)) = L at hI hB hO
  have hk := compileLets_kept hc
  -- each entry of the result: its let in `L`
  have hE : ∀ q ∈ lm, ∃ d ∈ L, d.1 = q.2.name ∧ q.1 = q.2.name ∧ ∀ n ∈ Rounds.reads q.2, d.2 n := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hj' : j < nf.letMap.length := hk.length_eq ▸ hj
    have := (List.forall₂_iff_get.1 hk).2 j hj' hj
    obtain ⟨h1, d, hd, h2, h3⟩ := hI.each _ (List.getElem_mem hj')
    obtain ⟨e1, e2, e3⟩ := this d.2 h1 h3
    exact ⟨d, hd, h2.trans e2.symm, e1.trans e2.symm, e3⟩
  have hK : lm.map (·.2.name) = nf.letMap.map (·.1) := by
    have : List.Forall₂ (fun (p : String × LetD) (q : String × TLet) => p.1 = q.2.name) nf.letMap lm := by
      rw [List.forall₂_iff_get]
      refine ⟨hk.length_eq, fun j h1 h2 => ?_⟩
      have := (List.forall₂_iff_get.1 hk).2 j h1 h2
      obtain ⟨h1', d, hd, h2', h3⟩ := hI.each _ (List.getElem_mem h1)
      exact (this d.2 h1' h3).2.1.symm
    clear hc hk hE hI
    generalize nf.letMap = mm at this ⊢
    induction this with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, ih, h]
  have hP : (lm.filter keep).Pairwise fun q p => Before L p.2.name q.2.name := by
    refine List.Pairwise.filter _ ?_
    rw [← List.pairwise_map (f := fun q : String × TLet => q.2.name) (R := fun a b => Before L b a), hK]
    exact (List.pairwise_reverse.2 hB).sublist hI.sub
  have hP' := List.Pairwise.and_mem.1 hP
  have mem : ∀ q ∈ lm.filter keep, q ∈ lm := fun q hq => List.mem_of_mem_filter hq
  refine ⟨List.reverse_perm _, ?_, ?_, ?_⟩
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact hP.imp fun h k h1 h2 => h.1 k (keys_sub k h1) (keys_sub k h2)
  · intro t ht n hn hkey
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ht)
    obtain ⟨d, hd, h1, h2, h3⟩ := hE q (mem q hq)
    exact hO q.2.name (h1 ▸ List.mem_map_of_mem hd) d hd h1 n (h3 n hn) (keys_sub n hkey)
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine hP'.imp fun {q p} ⟨hq, hp, h⟩ n hn hkey => ?_
    obtain ⟨d, hd, h1, h2, h3⟩ := hE p (mem p hp)
    exact h.2 d hd h1 n (h3 n hn) (keys_sub n hkey)

/-- **`predMap` reports no circle** in `trySolution`. -/
theorem predMap_total {ctx : Ctx} {nfs : List NFormula} {nf : NFormula} {sol : BMap} {lm : AMap TLet}
    (hs : letsScoped lf.lets = true) (hN : NamesOk lf) (ht : types ctx lf = .ok (.possible nfs)) (hnf : nf ∈ nfs)
    (hc : compileLets nf.letMap sol nf.recipes = .ok (some lm)) (keep : String × TLet → Bool) :
    ∃ x, predMap (lm.filter keep) = .ok x := Rounds.predMap_ok (letMap_inOrder hs hN ht hnf hc keep)

/-! ### After `downgradeFilterLets` and `revalidate` -/

/-- The same name and bodies: all that the rounds read of a let. -/
def SameLet (a b : String × TLet) : Prop := b.2.name = a.2.name ∧ b.2.bodyPos = a.2.bodyPos ∧ b.2.bodyNeg = a.2.bodyNeg

theorem same_keys {a b : String × TLet} (h : SameLet a b) :
    Rounds.keys b.2 = Rounds.keys a.2 ∧ Rounds.reads b.2 = Rounds.reads a.2 := by
  obtain ⟨h1, h2, h3⟩ := h; simp only [Rounds.keys, Rounds.reads, h1, h2, h3, and_self]

/-- The lets of `m` are in order, the last one first. -/
def Ordered (m : AMap TLet) : Prop := Rounds.InOrder m (m.map (·.2)).reverse

theorem Ordered.same {m m' : AMap TLet} (h : Ordered m) (hs : List.Forall₂ SameLet m m') : Ordered m' := by
  have e : ∀ {m m' : AMap TLet}, List.Forall₂ SameLet m m' →
      m'.map (fun q => (Rounds.keys q.2, Rounds.reads q.2)) = m.map fun q => (Rounds.keys q.2, Rounds.reads q.2) := by
    intro m m' h
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, ih, (same_keys h).1, (same_keys h).2]
  have e := e hs
  have pw : ∀ {R : List String × List String → List String × List String → Prop} {m : AMap TLet},
      (m.map (·.2)).reverse.Pairwise (fun a b => R (Rounds.keys a, Rounds.reads a) (Rounds.keys b, Rounds.reads b)) ↔
        (m.map fun q => (Rounds.keys q.2, Rounds.reads q.2)).Pairwise fun b a => R a b := by
    intro R m; rw [List.pairwise_reverse, List.pairwise_map, List.pairwise_map]
  refine ⟨List.reverse_perm _, ?_, fun d hd => ?_, ?_⟩
  · have := (pw (R := fun a b => ∀ k ∈ a.1, k ∉ b.1)).1 h.apart
    rw [← e] at this; exact pw.2 this
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hd)
    have : (Rounds.keys q.2, Rounds.reads q.2) ∈ m.map fun q => (Rounds.keys q.2, Rounds.reads q.2) := by
      rw [← e]; exact List.mem_map_of_mem (f := fun q : String × TLet => (Rounds.keys q.2, Rounds.reads q.2)) hq
    obtain ⟨p, hp, hpq⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq] at hpq
    rw [← hpq.1, ← hpq.2]
    exact h.own p.2 (List.mem_reverse.2 (List.mem_map_of_mem hp))
  · have := (pw (R := fun a b => ∀ n ∈ a.2, n ∉ b.1)).1 h.before
    rw [← e] at this; exact pw.2 this

theorem downgrade_ordered {m : AMap TLet} {cs : List Clause} (h : Ordered m) : Ordered (downgradeFilterLets m cs) := by
  refine h.same ?_
  unfold downgradeFilterLets
  dsimp only
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, rfl⟩

def SameT (a b : TLet) : Prop := b.name = a.name ∧ b.bodyPos = a.bodyPos ∧ b.bodyNeg = a.bodyNeg
theorem SameT.refl {a : TLet} : SameT a a := ⟨rfl, rfl, rfl⟩
theorem SameT.trans {a b c : TLet} (h : SameT a b) (h' : SameT b c) : SameT a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- Every way through the function ends in an error, or in the let with other switches. -/
macro "branches" h:ident : tactic => `(tactic| (
  repeat' first
    | (cases $h:ident; done)
    | (cases $h:ident; exact ⟨rfl, rfl, rfl⟩)
    | split at $h:ident
    | (obtain ⟨_, -, h1⟩ := except_bind_ok $h; clear $h; rename _ => $h)))

theorem agg_same {sg : Sig} {reps : List NowReplay} {need : Bool} {tl t : TLet} (h : EF.rebuildAgg sg reps need tl = .ok t) :
    SameT tl t := by
  unfold EF.rebuildAgg at h
  branches h

theorem table_same {sg : Sig} {reps : List NowReplay} {obl : Bool} {tl t : TLet} (h : EF.rebuildTable sg reps obl tl = .ok t) :
    SameT tl t := by
  unfold EF.rebuildTable at h
  dsimp only at h
  branches h

theorem now_same {sg : Sig} {reps : List NowReplay} {c s : String → Bool} {tl t : TLet} {st : Bool} {n nm np : String → Bool}
    (h : EF.rebuildNow sg reps c s tl st n nm np = .ok t) : SameT tl t := by
  unfold EF.rebuildNow at h
  dsimp only at h
  branches h

theorem mapM_forall {α β : Type} {F : α → Except String β} {R : α → β → Prop} (hF : ∀ a b, F a = .ok b → R a b) :
    ∀ {l : List α} {l' : List β}, l.mapM F = .ok l' → List.Forall₂ R l l'
  | [], _, h => by rw [List.mapM_nil] at h; cases h; exact .nil
  | a :: l, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := except_bind_ok h
    obtain ⟨bs, h2, h⟩ := except_bind_ok h
    cases h; exact .cons (hF a b h1) (mapM_forall hF h2)

/-- `revalidate` keeps the order. (`hk`: each let is under its name.) -/
theorem revalidate_ordered {sg : Sig} {tnf tnf' : TNFormula} {strict : Bool} (hk : ∀ q ∈ tnf.letMap, q.1 = q.2.name)
    (h : Ordered tnf.letMap) (hr : EF.revalidate sg tnf strict = .ok tnf') : Ordered tnf'.letMap := by
  unfold EF.revalidate at hr
  dsimp only at hr
  obtain ⟨lm, h1, h2⟩ := except_bind_ok hr
  have hs : List.Forall₂ (fun a b : String × TLet => b.1 = a.1 ∧ SameT a.2 b.2) tnf.letMap lm := by
    refine mapM_forall (fun a b hab => ?_) h1
    obtain ⟨t1, e1, hab⟩ := except_bind_ok hab
    obtain ⟨t2, e2, hab⟩ := except_bind_ok hab
    obtain ⟨t3, e3, hab⟩ := except_bind_ok hab
    cases hab
    exact ⟨rfl, ((agg_same e1).trans (table_same e2)).trans (now_same e3)⟩
  have hc : ∀ {t t' : TNFormula}, EF.revalidateClauses sg t = .ok t' → t'.letMap = t.letMap := by
    intro t t' h
    unfold EF.revalidateClauses at h
    repeat' split at h
    all_goals cases h
    rfl
  rw [hc h2]
  dsimp only
  have hs' : List.Forall₂ (fun a b : String × TLet => b.1 = b.2.name ∧ SameT a.2 b.2) tnf.letMap lm := by
    rw [List.forall₂_iff_get] at hs ⊢
    refine ⟨hs.1, fun j h1 h2 => ?_⟩
    obtain ⟨e1, e2⟩ := hs.2 j h1 h2
    exact ⟨e1.trans ((hk _ (List.get_mem ..)).trans e2.1.symm), e2⟩
  split
  · refine h.same ?_
    rw [List.forall₂_map_right_iff]
    refine hs'.imp fun a b ⟨e1, e2⟩ => ?_
    unfold EF.heldFix
    split
    · exact ⟨e1.trans e2.1, e2.2⟩
    · exact e2
  · exact h.same (hs'.imp fun a b h => h.2)

/-- **`monMaps` and `predMap` report no circle**, before and after `revalidate`. -/
theorem maps_total {ctx : Ctx} {nfs : List NFormula} {nf : NFormula} {sol : BMap} {lm : AMap TLet}
    (hs : letsScoped lf.lets = true) (hN : NamesOk lf) (ht : types ctx lf = .ok (.possible nfs)) (hnf : nf ∈ nfs)
    (hc : compileLets nf.letMap sol nf.recipes = .ok (some lm)) (keep : String × TLet → Bool) (cs : List Clause) :
    let m := downgradeFilterLets (lm.filter keep) cs
    (∃ x, predMap m = .ok x) ∧ (∃ x, EF.monMaps m = .ok x) ∧
      ∀ {sg tnf tnf' strict}, tnf.letMap = m → EF.revalidate sg tnf strict = .ok tnf' →
        (∃ x, predMap tnf'.letMap = .ok x) ∧ ∃ x, EF.monMaps tnf'.letMap = .ok x := by
  intro m
  have ho : Ordered m := downgrade_ordered (letMap_inOrder hs hN ht hnf hc keep)
  refine ⟨Rounds.predMap_ok ho, Rounds.monMaps_ok ho, fun {sg tnf tnf' strict} he hr => ?_⟩
  have hk : ∀ q ∈ tnf.letMap, q.1 = q.2.name := by
    rw [he]
    intro q hq
    simp only [m, downgradeFilterLets, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨st, -, hI⟩ := types_inv ht nf hnf
    have hk := compileLets_kept hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_filter hp)
    have hj' : j < nf.letMap.length := hk.length_eq ▸ hj
    obtain ⟨h1, d, hd, h2, h3⟩ := hI.each _ (List.getElem_mem hj')
    obtain ⟨e1, e2, -⟩ := (List.forall₂_iff_get.1 hk).2 j hj' hj d.2 h1 h3
    exact e1.trans e2.symm
  have := revalidate_ordered hk (he ▸ ho) hr
  exact ⟨Rounds.predMap_ok this, Rounds.monMaps_ok this⟩

end EnfflashVerified.LetMapOrder

#print axioms EnfflashVerified.LetMapOrder.maps_total
