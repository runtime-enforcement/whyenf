/-
  **The triggers of the LETs** (C11): `normalizeTrigger` gives a trigger if every variable has a guard (`norm_ready`); each guard that is pulled
  for `x` puts an atom with `x` into every conjunction (`hxAux`); `makePastOnly` does not fail on what has the shape `N` (`past_ok`).
-/
import Proof.New.Typing.KeepFold
import Proof.New.Typing.Clause
import Proof.Front.QuantFv
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf AuxAll
namespace GuardKeep

/-- `pullGuard` is `pullGuardC` (`p21`). -/
def P21 : Prop := ∀ (ctx : Ctx) (m : LetMap) (x : TVar) (p : Bool) (t : Trigger), pullGuard ctx m x p t = pullGuardC ctx m x p t

theorem p21 : P21 := fun _ _ _ _ _ => rfl

theorem P21.quant (h : P21) {ctx : Ctx} {m : LetMap} {p : Bool} : quantStep ctx m p = quantStepC ctx m p := by
  funext x v; unfold quantStep quantStepC; simp only [h ctx m x p]

variable {ctx : Ctx} {m : LetMap}

theorem norm_ready (h21 : P21) {p : Bool} {t : Trigger} (h : Tok p t) (vs : Option (List TVar))
    (hq : ∀ y ∈ vs.getD (triggerVars t), Q (Gq m ctx.allowTable) y p t) : ∃ t', normalizeTrigger ctx m vs t p = .possible [t'] ∧ Le p t t' := by
  unfold normalizeTrigger
  dsimp only
  generalize vs.getD (triggerVars t) = l at hq
  induction l with
  | nil => exact ⟨t, rfl, h, fun _ _ h => h⟩
  | cons y l ih =>
    obtain ⟨t1, h1, h2⟩ := ih fun z hz => hq z (.tail _ hz)
    obtain ⟨t2, h3, h4⟩ := step_ready h2.1 (h2.2 _ y (hq y (.head _)))
    refine ⟨t2, ?_, h4.1, fun G y hq => h4.2 G y (h2.2 G y hq)⟩
    rw [List.foldr_cons, h1]
    dsimp only
    unfold quantStepC at h3
    simp only [Option.bind_some] at h3
    split at h3
    · cases h3
    · rename_i h5
      rw [if_neg h5, h21, h3]

mutual
theorem past_ok : ∀ (f : TF) (p q : Bool), N p f → ∃ g, makePastOnly q f = .ok g
  | .mk f i, p, q, h => by rw [makePastOnly]; exact past_okF f p q (n_mk.1 h)
theorem past_okF : ∀ (f : Form TVar Unit) (p q : Bool), NF p f → ∃ g, makePastOnlyF q f = .ok g
  | .TT, _, _, _ | .FF, _, _, _ | .eqConst .., _, _, _ | .pred .., _, _, _ => ⟨_, by simp only [makePastOnlyF]; rfl⟩
  | .next .., _, q, _ => by cases q <;> exact ⟨_, by simp only [makePastOnlyF]; rfl⟩
  | .neg f, p, q, h => by
    simp only [NF] at h; obtain ⟨g, e⟩ := past_ok f _ (!q) h; exact ⟨_, by simp only [makePastOnlyF, e]; rfl⟩
  | .prev _ f, p, q, h => by
    simp only [NF] at h; obtain ⟨g, e⟩ := q_past f q h; exact ⟨_, by simp only [makePastOnlyF, e]; rfl⟩
  | .label _ f, p, q, h | .once _ f, p, q, h | .historically _ f, p, q, h => by
    simp only [NF] at h; obtain ⟨g, e⟩ := past_ok f _ q h; exact ⟨_, by simp only [makePastOnlyF, e]; rfl⟩
  | .and _ fs, p, q, h | .or _ fs, p, q, h => by
    simp only [NF] at h; obtain ⟨g, e⟩ := past_okL fs _ q h.2; exact ⟨_, by simp only [makePastOnlyF, e]; rfl⟩
  | .imp _ f k, p, q, h | .since _ _ f k, p, q, h => by
    simp only [NF] at h; obtain ⟨g, e⟩ := past_ok f _ (!q) h.1; obtain ⟨g', e'⟩ := past_ok k _ q h.2
    exact ⟨_, by simp only [makePastOnlyF, e, e']; rfl⟩
  | .until _ i _ k, p, q, h => by
    simp only [NF] at h; obtain ⟨g, e⟩ := past_ok k _ q h.2
    simp only [makePastOnlyF]; repeat' split
    all_goals first | exact ⟨_, e⟩ | exact ⟨_, rfl⟩
  | .eventually i f, p, q, h => by
    simp only [NF] at h; obtain ⟨g, e⟩ := past_ok f _ q h
    simp only [makePastOnlyF]; repeat' split
    all_goals first | exact ⟨_, e⟩ | exact ⟨_, rfl⟩
  | .always i f, p, q, h => by
    simp only [NF] at h; obtain ⟨g, e⟩ := past_ok f _ q h
    simp only [makePastOnlyF]; repeat' split
    all_goals first | exact ⟨_, by rw [e]; rfl⟩ | exact ⟨_, rfl⟩
  | .pred' .., _, _, h | .exists .., _, _, h | .forall .., _, _, h | .agg .., _, _, h | .top .., _, _, h | .flet .., _, _, h
  | .flet' .., _, _, h | .type .., _, _, h => by simp only [NF] at h
theorem past_okL : ∀ (fs : List TF) (p q : Bool), NL p fs → ∃ gs, makePastOnlyL q fs = .ok gs
  | [], _, _, _ => ⟨_, by simp only [makePastOnlyL]; rfl⟩
  | f :: fs, p, q, h => by
    simp only [NL] at h; obtain ⟨g, e⟩ := past_ok f _ q h.1; obtain ⟨gs, e'⟩ := past_okL fs _ q h.2
    exact ⟨_, by simp only [makePastOnlyL, e, e']; rfl⟩
end

/-! ## The best effort -/

/-- Each conjunction of guards has an atom with `x`. -/
def Hx (x : TVar) (gs : List (List TF)) : Prop := ∀ κ ∈ gs, ∃ g ∈ κ, V (fun _ => True) x true g

theorem fv_atom {x : TVar} {ts : List TT} (h : dummyVar x ∈ ts) : x ∈ Efc.Term.fvList ts := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rw [EnfflashVerified.Front.fvList_cons, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h'
    · exact .inl (by simp [dummyVar, Efc.Term.fvList])
    · exact .inr (ih h')

mutual
theorem hxAux (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) :
    ∀ (p : Bool) (f : TF), ∀ t, pullGuardAux m x al tr base p f = some t → Hx x t.guards
  | p, .mk form i, t, ht => by
    have hg : V (fun _ => True) x true (.mk form i : TF) → Hx x (base.map (F.mk form i :: ·)) := fun h κ hκ => by
      obtain ⟨κ0, h0, rfl⟩ := List.mem_map.1 hκ; exact ⟨_, .head _, h⟩
    cases form with
    | TT | FF => cases p <;> simp [pullGuardAux] at ht
    | pred r ts =>
      cases p <;> simp only [pullGuardAux] at ht
      · cases ht
      · split at ht
        · rename_i h1
          have hx : V (fun _ => True) x true (.mk (.pred r ts) i : TF) := v_mk.2 (by simp only [VF]; exact ⟨trivial, trivial, h1⟩)
          repeat' split at ht
          all_goals first | cases ht; done | (cases ht; exact hg hx)
        · cases ht
    | eqConst r ts =>
      cases p <;> simp only [pullGuardAux] at ht
      · cases ht
      · split at ht
        · rename_i h1
          have hx : V (fun _ => True) x true (.mk (.eqConst r ts) i : TF) := v_mk.2 (by simp only [VF]; exact ⟨trivial, h1⟩)
          cases ht; exact hg hx
        · cases ht
    | neg f | label _ f =>
      simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      obtain ⟨t0, e, rfl⟩ := ht
      exact hxAux m x al tr base _ f t0 e
    | agg _ _ _ _ f | top _ _ _ _ f =>
      simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      obtain ⟨t0, e, rfl⟩ := ht
      exact hxAux m x al tr base _ f t0 e
    | and s fs =>
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨ts, e, rfl⟩ := ht
        intro g hg; obtain ⟨u, hu, hg⟩ := List.mem_flatMap.1 hg; exact hxAll m x al tr base _ fs ts e u hu g hg
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        exact hxFind m x al tr base _ fs _ _ e
    | or s fs =>
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        exact hxFind m x al tr base _ fs _ _ e
      · obtain ⟨ts, e, rfl⟩ := ht
        intro g hg; obtain ⟨u, hu, hg⟩ := List.mem_flatMap.1 hg; exact hxAll m x al tr base _ fs ts e u hu g hg
    | imp s f g =>
      cases p <;> simp only [pullGuardAux] at ht
      · split at ht
        · rename_i t0 e; cases ht
          exact hxAux m x al tr base _ f t0 e
        · rename_i t0 e _; cases ht
          exact hxAux m x al tr base _ g t0 e
        · cases ht
      · split at ht
        · rename_i t1 t2 e1 e2
          cases ht
          exact fun g' hg => (List.mem_append.1 hg).elim (hxAux m x al tr base _ f t1 e1 g') (hxAux m x al tr base _ g t2 e2 g')
        · cases ht
    | «exists» y f | «forall» y f =>
      simp only [pullGuardAux] at ht
      split at ht
      · simp only [Option.map_eq_some_iff] at ht
        obtain ⟨t0, e, rfl⟩ := ht
        exact hxAux m x al tr base _ f t0 e
      · cases ht
    | _ => simp [pullGuardAux] at ht
theorem hxFind (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) :
    ∀ (p : Bool) (fs : List TF), ∀ i r, pullGuardFind m x al tr base p fs i = some r → Hx x r.2.guards
  | p, [], i, r, h => by simp [pullGuardFind] at h
  | p, f :: fs, i, r, h => by
    simp only [pullGuardFind] at h
    split at h
    · rename_i t e; cases h; exact hxAux m x al tr base p f t e
    · exact hxFind m x al tr base p fs _ r h
theorem hxAll (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) :
    ∀ (p : Bool) (fs : List TF), ∀ r, pullGuardAll m x al tr base p fs = some r → ∀ t ∈ r, Hx x t.guards
  | p, [], r, h => by simp only [pullGuardAll, Option.some.injEq] at h; subst h; exact fun _ h => nomatch h
  | p, f :: fs, r, h => by
    simp only [pullGuardAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, e, ts, es, rfl⟩ := h
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hxAux m x al tr base p f _ e
    · exact hxAll m x al tr base p fs ts es u hu
end

theorem v_fv {x : TVar} {g : TF} (hl : Leaf g) (h : V (fun _ => True) x true g) : x ∈ fv g := by
  cases g with | mk f i => ?_
  rw [v_mk] at h
  cases f <;> simp only [Leaf, LeafF, F.form] at hl
  · rename_i r d
    simp only [VF] at h
    have := List.mem_singleton.1 (any_mem (ts := [r]) (x := x) (by simpa using h.2))
    subst this
    rw [fv, fvForm, EnfflashVerified.Front.mem_setOfList]; exact fv_atom (.head _)
  · simp only [VF] at h
    rw [fv, fvForm, EnfflashVerified.Front.mem_setOfList]; exact fv_atom (any_mem h.2.2)

/-- There are guards, and each conjunction has an atom with `x`. -/
def Hd (x : TVar) (t : Trigger) : Prop := t.guards ≠ [] ∧ Hx x t.guards

theorem hd_dedup {x t} (h : Hd x t) : Hd x t.dedup := by
  refine ⟨fun h0 => h.1 (EnfflashVerified.dedup_nil h0), fun κ hκ => ?_⟩
  obtain ⟨κ0, h0, rfl⟩ := dedup_mem hκ
  obtain ⟨g, hg, hp⟩ := h.2 κ0 h0
  obtain ⟨g', hg', he⟩ := (EnfflashVerified.stableDedupBy_spec _ κ0).2 g hg
  rcases he with rfl | he
  · exact ⟨_, hg', hp⟩
  · exact ⟨g', hg', (v_beq _ _ true he).2 hp⟩

theorem hd_any {x : TVar} {t : Trigger} {P : TF → Bool} (hP : ∀ g, P g = true → V (fun _ => True) x true g)
    (h : (!t.guards.isEmpty && t.guards.all fun fs => fs.any P) = true) : Hd x t := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
  refine ⟨h.1, fun κ hκ => ?_⟩
  obtain ⟨g, hg, h2⟩ := List.any_eq_true.1 (h.2 κ hκ)
  exact ⟨g, hg, hP g h2⟩

/-- A guard pulled for `x` is there, and the ones of the other variables stay. -/
theorem hd_try {x p t al t'} (h : Tok p t) (e : tryPullingGuard m x p t al = some t') : Hd x t' ∧ ∀ y, Hd y t → Hd y t' := by
  unfold tryPullingGuard at e
  dsimp only at e
  split at e
  · rename_i h1
    cases e
    refine ⟨hd_any (fun g hg => ?_) h1, fun _ h => h⟩
    cases g with | mk f i => ?_
    cases f <;> simp only [F.form, Bool.false_eq_true] at hg
    split at hg
    · cases hg
    · exact v_mk.2 (by simp only [VF]; exact ⟨trivial, trivial, hg⟩)
  · have hb : (if t.guards.isEmpty = true then [[]] else t.guards) ≠ [] := by
      split
      · simp
      · rename_i h; intro h0; exact h (by rw [h0]; rfl)
    have hl : ∀ κ ∈ (if t.guards.isEmpty = true then [[]] else t.guards), ∀ g ∈ κ, Leaf g := by
      split
      · intro κ hκ g hg; rw [List.mem_singleton.1 hκ] at hg; cases hg
      · exact h.leaf
    have hg := got m x al t _ hb hl p t.filter h.n _ e
    refine ⟨⟨hg.ne, hxAux m x al t _ p _ _ e⟩, fun y hy => ⟨hg.ne, fun κ hκ => ?_⟩⟩
    obtain ⟨κ0, h0, hs⟩ := hg.sup κ hκ
    rw [if_neg (by rw [List.isEmpty_iff]; exact hy.1)] at h0
    obtain ⟨g, hg, hp⟩ := hy.2 κ0 h0
    exact ⟨g, hs hg, hp⟩

theorem hd_pull {x p t t'} (h : Tok p t) (e : pullGuardC ctx m x p t = some t') : Hd x t' ∧ ∀ y, Hd y t → Hd y t' := by
  unfold pullGuardC at e
  dsimp only at e
  have fin : ∀ {t1}, (Hd x t1 ∧ ∀ y, Hd y t → Hd y t1) → Hd x t1.dedup ∧ ∀ y, Hd y t → Hd y t1.dedup :=
    fun h => ⟨hd_dedup h.1, fun y hy => hd_dedup (h.2 y hy)⟩
  have heq : ∀ {o t1}, (if eqGuarded x t = true then some t else o) = some t1 → o = none → Hd x t1 ∧ ∀ y, Hd y t → Hd y t1 := by
    intro o t1 h0 ho
    split at h0
    · rename_i h1
      cases h0
      refine ⟨hd_any (fun g hg => ?_) h1, fun _ h => h⟩
      cases g with | mk f i => ?_
      cases f <;> simp only [F.form, Bool.false_eq_true] at hg
      exact v_mk.2 (by simp only [VF]; exact ⟨trivial, hg⟩)
    · rw [ho] at h0; cases h0
  obtain ⟨t1, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  refine fin ?_
  cases h0 : tryPullingGuard m x p t false with
  | some t2 => rw [h0] at e1; cases e1; exact hd_try h h0
  | none =>
    rw [h0] at e1
    dsimp only at e1
    cases ha : ctx.allowTable with
    | false => rw [ha] at e1; exact heq (by simpa using e1) rfl
    | true =>
      rw [ha] at e1
      simp only [if_true] at e1
      cases h1 : tryPullingGuard m x p t true with
      | some t2 => rw [h1] at e1; cases e1; exact hd_try h h1
      | none => rw [h1] at e1; exact heq e1 rfl

theorem pull_le' {x p t t'} (h : Tok p t) (e : pullGuardC ctx m x p t = some t') : Le p t t' := by
  have fin : ∀ {t1}, Le p t t1 → Le p t t1.dedup := fun h => ⟨dedup_tok h.1, fun G y hq => (h.2 G y hq).imp id dedup_gd⟩
  have self : Le p t t := ⟨h, fun _ _ h => h⟩
  unfold pullGuardC at e
  dsimp only at e
  obtain ⟨t1, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  refine fin ?_
  have heq : ∀ {t1}, (if eqGuarded x t = true then some t else none) = some t1 → Le p t t1 := by
    intro t1 h0; split at h0
    · cases h0; exact self
    · cases h0
  cases h0 : tryPullingGuard m x p t false with
  | some t2 => rw [h0] at e1; cases e1; exact try_le h h0
  | none =>
    rw [h0] at e1
    dsimp only at e1
    cases ha : ctx.allowTable with
    | false => rw [ha] at e1; exact heq (by simpa using e1)
    | true =>
      rw [ha] at e1
      simp only [if_true] at e1
      cases h1 : tryPullingGuard m x p t true with
      | some t2 => rw [h1] at e1; cases e1; exact try_le h h1
      | none => rw [h1] at e1; exact heq e1

/-- **The best effort guards each variable that can be guarded.** -/
theorem best_ready (h21 : P21) {p : Bool} {t : Trigger} (h : Tok p t) (vs : Option (List TVar)) :
    Tok p (normalizeTriggerBestEffort ctx m vs t p) ∧
    ∀ y ∈ vs.getD (triggerVars t), Q (Gq m ctx.allowTable) y p t → Hd y (normalizeTriggerBestEffort ctx m vs t p) := by
  unfold normalizeTriggerBestEffort
  dsimp only
  generalize vs.getD (triggerVars t) = l
  suffices H : Le p t (l.foldr (fun x t => (pullGuard ctx m x p t).getD t) t) ∧
      ∀ y ∈ l, Q (Gq m ctx.allowTable) y p t → Hd y (l.foldr (fun x t => (pullGuard ctx m x p t).getD t) t) from ⟨H.1.1, H.2⟩
  induction l with
  | nil => exact ⟨⟨h, fun _ _ h => h⟩, fun _ h => nomatch h⟩
  | cons y l ih =>
    rw [List.foldr_cons]
    generalize l.foldr (fun x t => (pullGuard ctx m x p t).getD t) t = t1 at ih
    obtain ⟨h1, h2⟩ := ih
    rw [h21]
    cases e : pullGuardC ctx m y p t1 with
    | none =>
      refine ⟨h1, fun z hz hq => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · obtain ⟨t', h3, -⟩ := pull_ready h1.1 (h1.2 _ z hq); rw [e] at h3; cases h3
      · exact h2 z hz hq
    | some t2 =>
      have h3 := pull_le' h1.1 e
      have h4 := hd_pull h1.1 e
      refine ⟨⟨h3.1, fun G z hq => h3.2 G z (h1.2 G z hq)⟩, fun z hz hq => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h4.1
      · exact h4.2 z (h2 z hz hq)
end GuardKeep
