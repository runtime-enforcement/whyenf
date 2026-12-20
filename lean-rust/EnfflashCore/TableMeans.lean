/-
  Tables of the engine and tables of the semantics: what a table represents, and what
  adding and removing rows does to that.
-/
import EnfflashCore.TableCount
import EnfflashCore.TableOps
import EnfflashCore.Eval
import EnfflashCore.Eager

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow Model
open enfflash_core enfflash_core.window enfflash_core.table
open Classical

variable {R V : Type}

/-! ### Tables and their checkpoint -/

/-- `t` represents `s`, and its checkpoint, if there is one, `s₀`. -/
structure Tab (cells : R → List V) (t : Table V R) (s₀ s : State R) : Prop where
  ok : ∃ seen, Ok cells t s seen
  check : Checkpoint cells t s₀ s
  rows : s.rows.card ≤ t.added.val
  obs : s.obs.card ≤ t.added.val
  rows₀ : s₀.rows.card ≤ t.added.val
  obs₀ : s₀.obs.card ≤ t.added.val

/-- The table `t'` has the columns and the window of `t`, and says if it has changed. -/
structure Same (t t' : Table V R) : Prop where
  window : SameWindow t.window t'.window
  width : t'.width = t.width
  quiet : Quiet t t'

theorem Same.refl (t : Table V R) : Same t t := ⟨SameWindow.refl _, rfl, Quiet.refl _⟩
theorem Same.trans {t₁ t₂ t₃ : Table V R} (h : Same t₁ t₂) (h' : Same t₂ t₃) : Same t₁ t₃ :=
  ⟨h.window.trans h'.window, h'.width.trans h.width, h.quiet.trans h'.quiet⟩

/-! ### Meaning -/

/-- The observations, as in the semantics. -/
def obsRows (cells : R → List V) (T : Obs R) : Set (ℕ × List V) :=
  {x | ∃ r, (x.1, r) ∈ T ∧ cells r = x.2}

/-- At `τ`, a table with the window `w` that represents `s` is the table `X` of the
    semantics.  Without a window, it does not know when its rows were observed. -/
def Means (cells : R → List V) (w : Option (Window R)) (τ : ℕ) (s : State R)
    (X : Set (ℕ × List V)) : Prop :=
  match w with
  | none => (∀ x ∈ X, x.1 ≤ τ) ∧ ∀ l, (∃ r ∈ s.rows, cells r = l) ↔ ∃ t, (t, l) ∈ X
  | some w => w.now.val = τ ∧ X = obsRows cells s.obs ∧ ∀ r ∈ s.latest, (τ, r) ∈ s.obs

/-- The bounds of a window. -/
def bounds : Option (Window R) → ℕ × ℕ∞
  | none => (0, ⊤)
  | some w => (w.a.val, match w.b with | none => ⊤ | some b => (b.val : ℕ∞))

theorem bounds_same {w w' : Option (Window R)} (h : SameWindow w w') : bounds w' = bounds w := by
  cases w <;> cases w'
  · rfl
  · exact h.elim
  · exact h.elim
  · simp only [bounds]; rw [h.1, h.2.1]

theorem means_same {cells : R → List V} {w w' : Option (Window R)} (h : SameWindow w w') {τ : ℕ}
    {s : State R} {X : Set (ℕ × List V)} (hm : Means cells w τ s X) : Means cells w' τ s X := by
  cases w <;> cases w'
  · exact hm
  · exact h.elim
  · exact h.elim
  · exact ⟨by rw [h.2.2]; exact hm.1, hm.2⟩

/-- The rows are those that the semantics has in the window. -/
theorem means_rows {Voc : Paper.Vocabulary} {cells : R → List Voc.𝔻} {t : Table Voc.𝔻 R}
    {s : State R} {seen : List (Set R)}
    (h : Ok cells t s seen) {τ : ℕ} {X : Set (ℕ × List Voc.𝔻)} (hm : Means cells t.window τ s X) :
    cells '' ↑s.rows = Paper.window X τ (bounds t.window).1 (bounds t.window).2 := by
  cases hw : t.window with
  | none =>
    rw [hw] at hm
    obtain ⟨hle, hm⟩ := hm
    ext l
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨t, ht⟩ := (hm _).1 ⟨r, hr, rfl⟩
      exact ⟨t, ht, hle _ ht, Nat.zero_le _, le_top⟩
    · rintro ⟨t, ht, _⟩
      obtain ⟨r, hr, e⟩ := (hm l).2 ⟨t, ht⟩
      exact ⟨r, hr, e⟩
  | some w =>
    rw [hw] at hm
    obtain ⟨rfl, rfl, _⟩ := hm
    have hW := h.window w hw
    have key : ∀ r, r ∈ (↑s.rows : Set R) ↔ ∃ k, (k, r) ∈ s.obs ∧ InWin w.a.val (w.b.map (·.val)) w.now.val k := by
      intro r
      rw [← hW.active]
      exact (hW.holds.active r).trans num_pos
    ext l
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨k, hk, h₁, h₂⟩ := (key r).1 hr
      refine ⟨k, ⟨r, hk, rfl⟩, by omega, by show w.a.val ≤ _; omega, ?_⟩
      cases hb : w.b with
      | none => simp [bounds, hb]
      | some b =>
        simp only [bounds, hb]
        have := h₂ b.val (by rw [hb]; rfl)
        exact_mod_cast (by omega : w.now.val - k ≤ b.val)
    · rintro ⟨k, ⟨r, hk, rfl⟩, h₁, h₂, h₃⟩
      refine ⟨r, (key r).2 ⟨k, hk, ?_, ?_⟩, rfl⟩
      · have : w.a.val ≤ w.now.val - k := h₂
        have h₁ : k ≤ w.now.val := h₁
        omega
      · intro b' hb'
        cases hb : w.b with
        | none => rw [hb] at hb'; cases hb'
        | some b =>
          rw [hb] at hb'; cases hb'
          simp only [bounds, hb] at h₃
          have h₃ : w.now.val - k ≤ b.val := by exact_mod_cast h₃
          show w.now.val ≤ k + b.val
          omega

/-! ### Adding and removing -/

theorem means_added {cells : R → List V} {w : Option (Window R)} {τ : ℕ} {s s' : State R} {r : R}
    {X : Set (ℕ × List V)} (hm : Means cells w τ s X) (ha : Added w r s s') :
    Means cells w τ s' (X ∪ {(τ, cells r)}) := by
  cases w with
  | none =>
    obtain ⟨hle, hm⟩ := hm
    have ha : s' = { s with rows := insert r s.rows } := ha
    subst ha
    refine ⟨?_, fun l => ?_⟩
    · rintro x (h | rfl)
      · exact hle x h
      · exact le_rfl
    · constructor
      · rintro ⟨r', hr', rfl⟩
        rcases Finset.mem_insert.1 hr' with rfl | hr'
        · exact ⟨τ, Or.inr rfl⟩
        · obtain ⟨t, ht⟩ := (hm _).1 ⟨r', hr', rfl⟩
          exact ⟨t, Or.inl ht⟩
      · rintro ⟨t, ht | ht⟩
        · obtain ⟨r', hr', e⟩ := (hm l).2 ⟨t, ht⟩
          exact ⟨r', Finset.mem_insert_of_mem hr', e⟩
        · cases ht
          exact ⟨r, Finset.mem_insert_self _ _, rfl⟩
  | some w =>
    obtain ⟨rfl, rfl, hl⟩ := hm
    rcases ha with ⟨hr, rfl⟩ | ⟨ho, hl'⟩
    · refine ⟨rfl, ?_, hl⟩
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ rfl
      exact ⟨r, hl r hr, rfl⟩
    · refine ⟨rfl, ?_, ?_⟩
      · rw [ho]
        ext ⟨k, l⟩
        constructor
        · rintro (⟨r', h, e⟩ | h)
          · exact ⟨r', Multiset.mem_cons_of_mem h, e⟩
          · cases h; exact ⟨r, Multiset.mem_cons_self _ _, rfl⟩
        · rintro ⟨r', h, e⟩
          rcases Multiset.mem_cons.1 h with h | h
          · have h₁ : k = w.now.val := congrArg Prod.fst h
            have h₂ : r' = r := congrArg Prod.snd h
            have e : cells r' = l := e
            subst h₁ h₂ e
            exact Or.inr rfl
          · exact Or.inl ⟨r', h, e⟩
      · rw [ho, hl']
        rintro r' (rfl | h)
        · exact Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem (hl r' h)

theorem means_removed {cells : R → List V} (hi : Function.Injective cells)
    {w : Option (Window R)} {τ : ℕ} {s s' : State R} {r : R}
    {X : Set (ℕ × List V)} (hm : Means cells w τ s X) (ha : Removed w r s s') :
    Means cells w τ s' (X \ {x | x.2 = cells r}) := by
  cases w with
  | none =>
    obtain ⟨hle, hm⟩ := hm
    have ha : s' = { s with rows := s.rows.erase r } := ha
    subst ha
    refine ⟨fun x h => hle x h.1, fun l => ?_⟩
    constructor
    · rintro ⟨r', hr', rfl⟩
      obtain ⟨hne, hr'⟩ := Finset.mem_erase.1 hr'
      obtain ⟨t, ht⟩ := (hm _).1 ⟨r', hr', rfl⟩
      exact ⟨t, ht, fun e => hne (hi e)⟩
    · rintro ⟨t, ht, hne⟩
      obtain ⟨r', hr', e⟩ := (hm l).2 ⟨t, ht⟩
      exact ⟨r', Finset.mem_erase.2 ⟨fun h => hne (by show l = _; rw [← e, h]), hr'⟩, e⟩
  | some w =>
    obtain ⟨rfl, rfl, hl⟩ := hm
    obtain ⟨ho, hl'⟩ := ha
    refine ⟨rfl, ?_, ?_⟩
    · rw [ho]
      ext ⟨k, l⟩
      constructor
      · rintro ⟨⟨r', h, e⟩, hne⟩
        exact ⟨r', Multiset.mem_filter.2 ⟨h, fun h => hne (e.symm.trans (congrArg cells h))⟩, e⟩
      · rintro ⟨r', h, e⟩
        obtain ⟨h, hne⟩ := Multiset.mem_filter.1 h
        exact ⟨⟨r', h, e⟩, fun h => hne (hi (e.trans h))⟩
    · rw [ho, hl']
      rintro r' ⟨h, hne⟩
      exact Multiset.mem_filter.2 ⟨hl r' h, hne⟩

/-! ### The operations -/

section
variable (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V} (hR : Rowlike I cells)
include hR

theorem tab_add {t : Table V R} {s₀ s : State R} (h : Tab cells t s₀ s) (r : R)
    (hw : (cells r).length = t.width.val) {τ : ℕ} {X : Set (ℕ × List V)}
    (hm : Means cells t.window τ s X) :
    Ret (Table.add K I t r) fun x => ∃ s', Tab cells x.2 s₀ s' ∧ Same t x.2 ∧
      Means cells x.2.window τ s' (X ∪ {(τ, cells r)}) ∧ (x.1 = true ↔ s'.rows ≠ s.rows) := by
  obtain ⟨seen, hok⟩ := h.ok
  by_cases ha : t.added.val < Usize.max
  · refine ((ret_of_spec (table_add_spec K I hR.rows t r ha hok h.check hw
      (h.rows.trans_lt ha) (h.obs.trans_lt ha))).and (add_count K I t r hR.rows hw)).mono ?_
    rintro ⟨b, t'⟩ ⟨⟨s', hA, hok', hj, hsw, hwd, hb, hq⟩, _, hc⟩
    dsimp only at hok' hj hsw hwd hb hq hc ⊢
    have hmax : t.added.val ≤ t'.added.val := by omega
    refine ⟨s', ⟨⟨seen, hok'⟩, hj, ?_, ?_, h.rows₀.trans hmax, h.obs₀.trans hmax⟩, ⟨hsw, hwd, hq⟩,
      means_same hsw (means_added hm hA), hb⟩
    all_goals
      have hr := h.rows; have ho := h.obs
      rw [hc]
      cases hwin : t.window with
      | none =>
        rw [hwin] at hA
        have hA : s' = { s with rows := insert r s.rows } := hA
        subst hA
        first
          | exact (Finset.card_insert_le _ _).trans (by omega)
          | exact ho.trans (by omega)
      | some w =>
        rw [hwin] at hA
        have hobs : s'.obs.card ≤ t.added.val + 1 := by
          rcases hA with ⟨_, rfl⟩ | ⟨e, _⟩
          · omega
          · rw [e, Multiset.card_cons]; omega
        first
          | exact hobs
          | (rw [hwin] at hsw
             cases hw' : t'.window with
             | none => rw [hw'] at hsw; exact hsw.elim
             | some w' =>
               have hW := hok'.window w' hw'
               refine (card_observed ?_).trans hobs
               rw [← hW.active]; exact active_observed hW.holds)
  · exact (add_count K I t r hR.rows hw).mono fun x hx => absurd hx.1 ha

theorem tab_remove {t : Table V R} {s₀ s : State R} (h : Tab cells t s₀ s) (r : R)
    {τ : ℕ} {X : Set (ℕ × List V)} (hm : Means cells t.window τ s X) :
    Ret (Table.remove K I t r) fun x => ∃ s', Tab cells x.2 s₀ s' ∧ Same t x.2 ∧
      Means cells x.2.window τ s' (X \ {x | x.2 = cells r}) ∧ (x.1 = true ↔ s'.rows ≠ s.rows) := by
  obtain ⟨seen, hok⟩ := h.ok
  refine ((ret_of_spec (table_remove_spec K I hR.rows t r hok h.check)).and
    (remove_count K I t r)).mono ?_
  rintro ⟨b, t'⟩ ⟨⟨s', hA, hok', hj, hsw, hwd, he, hb, hq⟩, hc⟩
  dsimp only at hok' hj hsw hwd hb hq hc ⊢
  have ho : s'.obs.card ≤ s.obs.card := by
    cases hwin : t.window with
    | none => rw [hwin] at hA; have hA : s' = _ := hA; subst hA; exact le_rfl
    | some w =>
      rw [hwin] at hA; rw [hA.1]; exact Multiset.card_le_card (Multiset.filter_le _ _)
  refine ⟨s', ⟨⟨seen, hok'⟩, hj, ?_, ?_, by rw [hc]; exact h.rows₀, by rw [hc]; exact h.obs₀⟩,
    ⟨hsw, hwd, hq⟩, means_same hsw (means_removed hR.inj hm hA), ?_⟩
  · rw [he, hc]; exact (Finset.card_erase_le).trans h.rows
  · rw [hc]; exact ho.trans h.obs
  · rw [hb, he]; simp

theorem tab_restore {t : Table V R} {s₀ s : State R} (h : Tab cells t s₀ s)
    (harm : t.journal ≠ none) :
    Ret (Table.restore K I t) fun x => Tab cells x s₀ s₀ ∧ Same t x ∧ x.journal ≠ none := by
  obtain ⟨seen, hok⟩ := h.ok
  refine ((ret_of_spec (restore_spec K I hR.rows t hok h.check harm)).and
    (restore_count K I t)).mono ?_
  rintro t' ⟨⟨hok', hj, hsw, hwd, hjn, hq⟩, hc⟩
  have h₁ : s₀.rows.card ≤ t'.added.val := by rw [hc]; exact h.rows₀
  have h₂ : s₀.obs.card ≤ t'.added.val := by rw [hc]; exact h.obs₀
  exact ⟨⟨⟨seen, hok'⟩, hj, h₁, h₂, h₁, h₂⟩, ⟨hsw, hwd, hq⟩, hjn⟩

end

end EnfflashCore
