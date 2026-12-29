/-
  **Pulling a guard for one variable keeps the guards of every other one** (C7). `Q G y p t`: the trigger `t` is ready for `y`: its
  filter guards `y` by Figure 6, or every conjunction of guards has an event with `y`, or every one has an equation `y = d`.
-/
import Proof.New.Typing.KeepN
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf
namespace GuardKeep

def LeafF : Form TVar Unit → Prop
  | .pred .. | .eqConst .. => True
  | _ => False
/-- An event or an equation: what guards are. -/
def Leaf (g : TF) : Prop := LeafF g.form
/-- An equation for `y`. -/
def E (y : TVar) (g : TF) : Prop := V (fun _ => False) y true g
/-- An event with `y`. -/
def Pd (G : String → Prop) (y : TVar) (g : TF) : Prop := V G y true g ∧ ¬ E y g

def Gd (G : String → Prop) (y : TVar) (gs : List (List TF)) : Prop :=
  gs ≠ [] ∧ ((∀ κ ∈ gs, ∃ g ∈ κ, Pd G y g) ∨ ∀ κ ∈ gs, ∃ g ∈ κ, E y g)
def Q (G : String → Prop) (y : TVar) (p : Bool) (t : Trigger) : Prop := V G y p t.filter ∨ Gd G y t.guards

theorem leaf_n {g : TF} {p} (h : Leaf g) : N p g := by
  cases g with | mk f i => ?_
  rw [n_mk]
  cases f <;> simp_all [Leaf, LeafF, F.form, NF]
theorem leaf_e {G y} {g : TF} (h : Leaf g) (he : E y g) : V G y true g := by
  cases g with | mk f i => ?_
  unfold E at he
  rw [v_mk] at he ⊢
  cases f <;> simp_all [Leaf, LeafF, F.form, VF]

/-- What a pulled trigger is like, for `f` with polarity `p` and the earlier guards `base`. -/
structure Got (base : List (List TF)) (p : Bool) (f : TF) (t : Trigger) : Prop where
  ne : t.guards ≠ []
  n : N p t.filter
  leaf : ∀ κ ∈ t.guards, ∀ g ∈ κ, Leaf g
  sup : ∀ κ ∈ t.guards, ∃ κ0 ∈ base, κ0 ⊆ κ
  keep : ∀ G y, V G y p f → Q G y p t

theorem gd_each {G y gs} (hl : ∀ κ ∈ gs, ∀ g ∈ κ, Leaf g) (h : Gd G y gs) : ∀ κ ∈ gs, ∃ g ∈ κ, V G y true g := by
  intro κ hκ
  rcases h.2 with h | h
  · obtain ⟨g, hg, h⟩ := h κ hκ; exact ⟨g, hg, h.1⟩
  · obtain ⟨g, hg, h⟩ := h κ hκ; exact ⟨g, hg, leaf_e (hl κ hκ g hg) h⟩

/-- The guards as a formula. -/
theorem guards_n {gs : List (List TF)} (hn : gs ≠ []) (hl : ∀ κ ∈ gs, ∀ g ∈ κ, Leaf g) :
    N true (mkF (.or .N (gs.map fun fs => mkF (.and .N fs))) : TF) := by
  refine n_mk.2 ?_
  simp only [NF, nl_iff]
  refine ⟨fun _ h => hn (List.map_eq_nil_iff.1 h), fun f hf => ?_⟩
  obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hf
  refine n_mk.2 ?_
  simp only [NF, nl_iff]
  exact ⟨fun h => absurd h (by decide), fun g hg => leaf_n (hl κ hκ g hg)⟩
theorem guards_v {G y} {gs : List (List TF)} (h : ∀ κ ∈ gs, ∃ g ∈ κ, V G y true g) :
    V G y true (mkF (.or .N (gs.map fun fs => mkF (.and .N fs))) : TF) := by
  refine or_t.2 fun f hf => ?_
  obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hf
  exact and_t.2 (h κ hκ)

theorem toF_n {base p f t} (h : Got base p f t) : N p (t.toFormula p) := by
  have h1 : N p (acSimplify (pushNegs true t.filter)) := acN _ _ (pnN _ true p (by simpa using h.n))
  have h2 := guards_n h.ne h.leaf
  obtain ⟨gs, fl⟩ := t
  cases gs with
  | nil => exact absurd rfl h.ne
  | cons a l =>
    cases p
    · refine n_mk.2 ?_
      simp only [NF]
      exact ⟨h2, h1⟩
    · refine n_mk.2 ?_
      simp only [NF, NL]
      exact ⟨fun h => absurd h (by decide), h2, h1, trivial⟩
theorem toF_v {G y base p f t} (h : Got base p f t) (hv : V G y p f) : V G y p (t.toFormula p) := by
  have hq := h.keep G y hv
  have h1 : V G y p t.filter → V G y p (acSimplify (pushNegs true t.filter)) := fun h => ac _ _ (pn _ true p (by simpa using h))
  have h2 : Gd G y t.guards → V G y true (mkF (.or .N (t.guards.map fun fs => mkF (.and .N fs))) : TF) := fun hg => guards_v (gd_each h.leaf hg)
  have hne := h.ne
  obtain ⟨gs, fl⟩ := t
  cases gs with
  | nil => exact absurd rfl hne
  | cons a l =>
    cases p
    · refine v_mk.2 ?_
      simp only [VF]
      exact hq.elim (fun h => .inr (h1 h)) fun h => .inl (h2 h)
    · refine v_mk.2 ?_
      simp only [VF, VEx, if_true]
      exact hq.elim (fun h => .inr (.inl (h1 h))) fun h => .inl (h2 h)

theorem got_leaf {base : List (List TF)} (hb : base ≠ []) (hl : ∀ κ ∈ base, ∀ g ∈ κ, Leaf g) {f : TF} (hf : Leaf f) :
    Got base true f { guards := base.map (f :: ·), filter := mkF .TT } where
  ne h := hb (List.map_eq_nil_iff.1 h)
  n := n_mk.2 (by simp only [NF])
  leaf κ hκ g hg := by
    obtain ⟨κ0, h0, rfl⟩ := List.mem_map.1 hκ
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hf
    · exact hl κ0 h0 g hg
  sup κ hκ := by
    obtain ⟨κ0, h0, rfl⟩ := List.mem_map.1 hκ
    exact ⟨κ0, h0, List.subset_cons_self _ _⟩
  keep G y hv := by
    refine .inr ⟨fun h => hb (List.map_eq_nil_iff.1 h), ?_⟩
    by_cases he : E y f
    · refine .inr fun κ hκ => ?_
      obtain ⟨κ0, h0, rfl⟩ := List.mem_map.1 hκ; exact ⟨f, .head _, he⟩
    · refine .inl fun κ hκ => ?_
      obtain ⟨κ0, h0, rfl⟩ := List.mem_map.1 hκ; exact ⟨f, .head _, hv, he⟩

/-- A step that changes only the filter. -/
theorem got_filter {base p f t p' f' g} (h : Got base p f t) (hn : N p' g) (hv : ∀ G y, V G y p' f' → V G y p' g ∨ Gd G y t.guards) :
    Got base p' f' { t with filter := g } := ⟨h.ne, hn, h.leaf, h.sup, hv⟩

/-- One of the formulas is replaced by its filter. -/
theorem one_v {fs : List TF} {j f} (hj : fs[j]? = some f) {P : TF → Prop} {g : TF} (h : ∃ f ∈ fs, P f) :
    P f ∨ ∃ f ∈ fs.take j ++ g :: (fs.drop j).drop 1, P f := by
  obtain ⟨a, ha, hp⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  rcases Nat.lt_trichotomy k j with h | rfl | h
  · exact .inr ⟨_, List.mem_append_left _ (List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩), hp⟩
  · rw [List.getElem?_eq_getElem hk] at hj; cases hj; exact .inl hp
  · refine .inr ⟨_, List.mem_append_right _ (.tail _ ?_), hp⟩
    rw [List.drop_drop]
    exact List.mem_drop_iff_getElem.2 ⟨k - (j + 1), by omega, by congr 1; omega⟩
theorem one_n {fs : List TF} {j p} {g : TF} (h : ∀ f ∈ fs, N p f) (hg : N p g) : ∀ f ∈ fs.take j ++ g :: (fs.drop j).drop 1, N p f := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact h f (List.mem_of_mem_take hf)
  · rcases List.mem_cons.1 hf with rfl | hf
    · exact hg
    · exact h f (List.mem_of_mem_drop (List.mem_of_mem_drop hf))

/-- All formulas are pulled, and joined with their guards. -/
theorem got_all {base p} {fs : List TF} {ts : List Trigger} (h : List.Forall₂ (Got base p) fs ts) (hne : fs ≠ []) {f' : TF} {c : List TF → TF}
    (hn : ∀ l : List TF, l ≠ [] → (∀ g ∈ l, N p g) → N p (c l)) (hv : ∀ G y (l : List TF), (∀ g ∈ l, V G y p g) → V G y p (c l))
    (hf : ∀ G y, V G y p f' → ∀ g ∈ fs, V G y p g) :
    Got base p f' { guards := ts.flatMap (·.guards), filter := c (ts.map (Trigger.toFormula p)) } := by
  have back : ∀ t ∈ ts, ∃ f ∈ fs, Got base p f t := by
    clear hne hn hv hf
    induction h with
    | nil => exact fun _ h => nomatch h
    | cons h _ ih =>
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨_, .head _, h⟩
      · obtain ⟨f, hf, h⟩ := ih t ht; exact ⟨f, .tail _ hf, h⟩
  have htn : ts ≠ [] := by rintro rfl; cases h; exact hne rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ htn
    obtain ⟨f, -, hg⟩ := back t ht
    exact hg.ne (List.flatMap_eq_nil_iff.1 h0 t ht)
  · refine hn _ (fun h => htn (List.map_eq_nil_iff.1 h)) fun g hg => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
    obtain ⟨f, -, hg⟩ := back t ht
    exact toF_n hg
  · intro κ hκ
    obtain ⟨t, ht, hκ⟩ := List.mem_flatMap.1 hκ
    obtain ⟨f, -, hg⟩ := back t ht
    exact hg.leaf κ hκ
  · intro κ hκ
    obtain ⟨t, ht, hκ⟩ := List.mem_flatMap.1 hκ
    obtain ⟨f, -, hg⟩ := back t ht
    exact hg.sup κ hκ
  · intro G y hy
    refine .inl (hv G y _ fun g hg => ?_)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
    obtain ⟨f, hm, hg⟩ := back t ht
    exact toF_v hg (hf G y hy f hm)

section
variable (m : LetMap) (x : TVar) (al : Bool) (tr : Trigger) (base : List (List TF)) (hb : base ≠ []) (hl : ∀ κ ∈ base, ∀ g ∈ κ, Leaf g)
include hb hl
mutual
theorem got : ∀ (p : Bool) (f : TF), N p f → ∀ t, pullGuardAux m x al tr base p f = some t → Got base p f t
  | p, .mk form i, h, t, ht => by
    have h' := n_mk.1 h
    cases form with
    | TT | FF => cases p <;> simp [pullGuardAux] at ht
    | pred r ts | eqConst r ts =>
      cases p <;> simp only [pullGuardAux] at ht
      · cases ht
      · repeat' split at ht
        all_goals first | cases ht; done | (cases ht; exact got_leaf hb hl (by simp [Leaf, LeafF, F.form]))
    | neg f =>
      simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      obtain ⟨t0, e, rfl⟩ := ht
      have h0 := got _ f (by simpa only [NF] using h') t0 e
      refine got_filter h0 (acN _ _ (n_mk.2 (by simpa only [NF] using h0.n))) fun G y hv => ?_
      exact (h0.keep G y (by simpa only [V, VF] using hv)).imp_left fun h => ac _ _ (v_mk.2 (by simpa only [VF] using h))
    | and s fs =>
      simp only [NF, nl_iff] at h'
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨ts, e, rfl⟩ := ht
        exact got_all (c := fun l => acSimplify (mkF (.and .N l))) (gotAll _ fs h'.2 ts e) (h'.1 rfl)
          (fun l hl h => acN _ _ (n_mk.2 (by simp only [NF, nl_iff]; exact ⟨fun _ => hl, h⟩)))
          (fun G y l h => ac _ _ (and_f.2 h)) fun G y h => and_f.1 h
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        obtain ⟨-, f, hj, h0⟩ := gotFind _ fs h'.2 _ _ e
        refine got_filter h0 (acN _ _ (n_mk.2 (by simp only [NF, nl_iff]; exact ⟨fun h => absurd h (by decide), one_n h'.2 h0.n⟩))) fun G y hv => ?_
        rcases one_v hj (g := t0.filter) (and_t.1 hv) with h | h
        · refine (h0.keep G y h).imp_left fun h => ac _ _ (and_t.2 ⟨_, List.mem_append_right _ (.head _), h⟩)
        · exact .inl (ac _ _ (and_t.2 h))
    | or s fs =>
      simp only [NF, nl_iff] at h'
      cases p <;> simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      · obtain ⟨⟨j, t0⟩, e, rfl⟩ := ht
        obtain ⟨-, f, hj, h0⟩ := gotFind _ fs h'.2 _ _ e
        refine got_filter h0 (acN _ _ (n_mk.2 (by simp only [NF, nl_iff]; exact ⟨fun h => absurd h (by decide), one_n h'.2 h0.n⟩))) fun G y hv => ?_
        rcases one_v hj (g := t0.filter) (or_f.1 hv) with h | h
        · refine (h0.keep G y h).imp_left fun h => ac _ _ (or_f.2 ⟨_, List.mem_append_right _ (.head _), h⟩)
        · exact .inl (ac _ _ (or_f.2 h))
      · obtain ⟨ts, e, rfl⟩ := ht
        exact got_all (c := fun l => acSimplify (mkF (.or .N l))) (gotAll _ fs h'.2 ts e) (h'.1 rfl)
          (fun l hl h => acN _ _ (n_mk.2 (by simp only [NF, nl_iff]; exact ⟨fun _ => hl, h⟩)))
          (fun G y l h => ac _ _ (or_t.2 h)) fun G y h => or_t.1 h
    | imp s f g =>
      simp only [NF] at h'
      cases p <;> simp only [pullGuardAux] at ht
      · split at ht
        · cases ht
          have h0 := got _ f h'.1 _ ‹pullGuardAux m x al tr base true f = some _›
          refine got_filter h0 (acN _ _ (n_mk.2 (by simp only [NF]; exact ⟨h0.n, h'.2⟩))) fun G y hv => ?_
          rw [v_mk] at hv; simp only [VF] at hv
          rcases hv with h | h
          · exact (h0.keep G y h).imp_left fun h => ac _ _ (v_mk.2 (by simp only [VF]; exact .inl h))
          · exact .inl (ac _ _ (v_mk.2 (by simp only [VF]; exact .inr h)))
        · cases ht
          have h0 := got _ g h'.2 _ ‹pullGuardAux m x al tr base false g = some _›
          refine got_filter h0 (acN _ _ (n_mk.2 (by simp only [NF]; exact ⟨h'.1, h0.n⟩))) fun G y hv => ?_
          rw [v_mk] at hv; simp only [VF] at hv
          rcases hv with h | h
          · exact .inl (ac _ _ (v_mk.2 (by simp only [VF]; exact .inl h)))
          · exact (h0.keep G y h).imp_left fun h => ac _ _ (v_mk.2 (by simp only [VF]; exact .inr h))
        · cases ht
      · split at ht
        · rename_i t1 t2 e1 e2
          cases ht
          have h1 := got _ f h'.1 t1 e1
          have h2 := got _ g h'.2 t2 e2
          exact ⟨fun h => h1.ne (List.append_eq_nil_iff.1 h).1, h, fun κ hκ => (List.mem_append.1 hκ).elim (h1.leaf κ) (h2.leaf κ),
            fun κ hκ => (List.mem_append.1 hκ).elim (h1.sup κ) (h2.sup κ), fun G y h => .inl h⟩
        · cases ht
    | label s f =>
      simp only [pullGuardAux, Option.map_eq_some_iff] at ht
      obtain ⟨t0, e, rfl⟩ := ht
      have h0 := got _ f (by simpa only [NF] using h') t0 e
      refine got_filter h0 (n_mk.2 (by simpa only [NF] using h0.n)) fun G y hv => ?_
      exact (h0.keep G y (by simpa only [V, VF] using hv)).imp_left fun h => v_mk.2 (by simpa only [VF] using h)
    | «exists» | «forall» | agg | top => simp [NF] at h'
    | _ => simp [pullGuardAux] at ht
theorem gotFind : ∀ (p : Bool) (fs : List TF), (∀ f ∈ fs, N p f) → ∀ i r, pullGuardFind m x al tr base p fs i = some r →
    i ≤ r.1 ∧ ∃ f, fs[r.1 - i]? = some f ∧ Got base p f r.2
  | p, [], _, i, r, h => by simp [pullGuardFind] at h
  | p, f :: fs, hf, i, r, h => by
    simp only [pullGuardFind] at h
    split at h
    · rename_i t e; cases h; exact ⟨Nat.le_refl _, f, by simp, got p f (hf f (.head _)) t e⟩
    · obtain ⟨h1, g, h2, h3⟩ := gotFind p fs (fun g hg => hf g (.tail _ hg)) _ r h
      refine ⟨by omega, g, ?_, h3⟩
      rw [show r.1 - i = (r.1 - (i + 1)) + 1 by omega, List.getElem?_cons_succ]; exact h2
theorem gotAll : ∀ (p : Bool) (fs : List TF), (∀ f ∈ fs, N p f) → ∀ r, pullGuardAll m x al tr base p fs = some r → List.Forall₂ (Got base p) fs r
  | p, [], _, r, h => by simp only [pullGuardAll, Option.some.injEq] at h; subst h; exact .nil
  | p, f :: fs, hf, r, h => by
    simp only [pullGuardAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, e, ts, es, rfl⟩ := h
    exact .cons (got p f (hf f (.head _)) t e) (gotAll p fs (fun g hg => hf g (.tail _ hg)) ts es)
end
end
end GuardKeep
