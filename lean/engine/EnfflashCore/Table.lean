/-
  Tables (`enfflash/core/src/table.rs`): what their operations do to the rows, the
  observations, the checkpoint and the readers.
-/
import EnfflashCore.TableRows

set_option linter.unusedSimpArgs false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow Model
open enfflash_core enfflash_core.window enfflash_core.table
open Classical

variable {R V : Type}

/-! ### States -/

/-- What a table represents.  Only the rows matter if it is not windowed. -/
@[ext] structure State (R : Type) where
  rows : Finset R
  /-- The observations made, and the rows of those made since the last `advance`. -/
  obs : Obs R
  latest : Set R

/-- The window `w` represents `s`; the rows have `n` values. -/
structure WinOk (cells : R → List V) (n : ℕ) (w : Window R) (s : State R) : Prop where
  holds : Holds w s.obs
  latest : w.latest = s.latest
  active : rowsOf w.active = ↑s.rows
  width : ∀ r ∈ observed s.obs, (cells r).length = n

/-- The table `t` represents `s`, and its readers have seen `seen`. -/
structure Ok (cells : R → List V) (t : Table V R) (s : State R) (seen : List (Set R)) : Prop
    extends RowsOk cells t s.rows seen where
  window : ∀ w, t.window = some w → WinOk cells t.width.val w s

theorem SameClock.refl (w : Window R) : SameClock w w := ⟨rfl, rfl, rfl⟩
theorem SameClock.symm {w w' : Window R} (h : SameClock w w') : SameClock w' w :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
theorem SameClock.trans {w₁ w₂ w₃ : Window R} (h : SameClock w₁ w₂) (h' : SameClock w₂ w₃) :
    SameClock w₁ w₃ :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- The active rows depend only on the observations and the clock. -/
theorem rows_determined {w w' : Window R} {T : Obs R} (h : Holds w T) (h' : Holds w' T)
    (hc : SameClock w w') : rowsOf w.active = rowsOf w'.active := by
  unfold Holds at h'
  rw [hc.1, hc.2.1, hc.2.2] at h'
  ext r
  exact (h.active r).trans (h'.active r).symm

def Op.row' : Op R → R
  | .Add r _ _ _ => r
  | .Remove r _ _ _ _ => r

theorem op_row (op : Op R) : Op.row op = ok (Op.row' op) := by
  cases op <;> rfl

/-- A modification changes whether its row is active at most. -/
theorem active_other {w₀ w : Window R} {T T' : Obs R} {L L' : Set R} {op : Op R}
    (h₀ : Holds w₀ T) (h : Holds w T') (hc : SameClock w₀ w) (hr : Records w₀ T L op T' L')
    {r : R} (hne : r ≠ Op.row' op) : r ∈ rowsOf w₀.active ↔ r ∈ rowsOf w.active := by
  unfold Holds at h
  rw [hc.1, hc.2.1, hc.2.2] at h
  show w₀.active r ≠ none ↔ w.active r ≠ none
  rw [h₀.active r, h.active r]
  cases op with
  | Add r' before en le =>
    obtain ⟨rfl, _⟩ := hr
    have hne : r ≠ r' := hne
    rw [num_cons, if_neg (fun h => hne h.1.symm), add_zero]
  | Remove r' before latest pe pl =>
    obtain ⟨rfl, _⟩ := hr
    have hne : r ≠ r' := hne
    rw [num_forget, if_neg hne]

/-! ### Checkpoints -/

/-- The change `c` led from `s` to `s'`. -/
def Leads (cells : R → List V) (n : ℕ) (w : Option (Window R)) (c : Change R) (s s' : State R) :
    Prop :=
  s.rows.card ≤ Usize.max ∧
  match w, c with
  | none, .Insert r => r ∉ s.rows ∧ s' = { s with rows := insert r s.rows }
  | none, .Remove r => r ∈ s.rows ∧ (cells r).length = n ∧ s' = { s with rows := s.rows.erase r }
  | some w, .Window op => ∃ w₀, SameClock w₀ w ∧ WinOk cells n w₀ s ∧
      Records w₀ s.obs s.latest op s'.obs s'.latest
  | _, _ => False

/-- The changes `j`, the last first, led from `s₀` to `s`. -/
inductive Path (cells : R → List V) (n : ℕ) (w : Option (Window R)) :
    List (Change R) → State R → State R → Prop
  | nil (s : State R) : Path cells n w [] s s
  | cons {c : Change R} {j : List (Change R)} {s₀ s s' : State R} :
      Path cells n w j s₀ s → Leads cells n w c s s' → Path cells n w (c :: j) s₀ s'

/-- The checkpoint of `t`, if there is one, is `s₀`, and `s` its state. -/
def Checkpoint (cells : R → List V) (t : Table V R) (s₀ s : State R) : Prop :=
  ∀ j, t.journal = some j → Path cells t.width.val t.window j s₀ s

/-- The windows are both absent, or have the same clock. -/
def SameWindow : Option (Window R) → Option (Window R) → Prop
  | none, none => True
  | some w, some w' => SameClock w w'
  | _, _ => False

theorem SameWindow.refl (w : Option (Window R)) : SameWindow w w := by
  cases w
  · trivial
  · exact SameClock.refl _

theorem SameWindow.trans : ∀ {w₁ w₂ w₃ : Option (Window R)}, SameWindow w₁ w₂ →
    SameWindow w₂ w₃ → SameWindow w₁ w₃
  | none, none, none, _, _ => trivial
  | some _, some _, some _, h, h' => SameClock.trans h h'

theorem Leads.congr {cells : R → List V} {n : ℕ} {w w' : Option (Window R)} (h : SameWindow w w')
    {c : Change R} {s s' : State R} (hl : Leads cells n w c s s') : Leads cells n w' c s s' := by
  refine ⟨hl.1, ?_⟩
  have hl := hl.2
  cases w <;> cases w'
  · exact hl
  · exact h.elim
  · exact h.elim
  · cases c with
    | Window op =>
      obtain ⟨w₀, hc, hr⟩ := hl
      exact ⟨w₀, hc.trans h, hr⟩
    | Insert => exact hl
    | Remove => exact hl

theorem Path.congr {cells : R → List V} {n : ℕ} {w w' : Option (Window R)} (h : SameWindow w w')
    {j : List (Change R)} {s s' : State R} (hp : Path cells n w j s s') :
    Path cells n w' j s s' := by
  induction hp with
  | nil s => exact .nil s
  | cons _ hl ih => exact .cons ih (hl.congr h)

/-! ### Adding a row -/

/-- `s'` is `s` after adding `r`, in EF: the row is inserted, or observed now. -/
def Added (w : Option (Window R)) (r : R) (s s' : State R) : Prop :=
  match w with
  | none => s' = { s with rows := insert r s.rows }
  | some w => (r ∈ s.latest ∧ s' = s) ∨
      (s'.obs = (w.now.val, r) ::ₘ s.obs ∧ s'.latest = insert r s.latest)

/-- `s'` is `s` after removing `r`, with all its observations. -/
def Removed (w : Option (Window R)) (r : R) (s s' : State R) : Prop :=
  match w with
  | none => s' = { s with rows := s.rows.erase r }
  | some _ => s'.obs = forget s.obs r ∧ s'.latest = s.latest \ {r}

theorem is_active_eq (I : coll.Key R) (w : Window R) (r : R) :
    Window.is_active I w r = ok (decide (r ∈ rowsOf w.active)) := by
  unfold Window.is_active
  cases h : w.active r <;> simp [coll.Counts.get, rowsOf, h]

section
variable (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V} (hC : Cells I cells)
include hC

theorem add_wrong_width (t : Table V R) (r : R) (hw : (cells r).length ≠ t.width.val) :
    Table.add K I t r = ok (false, t) := by
  obtain ⟨c, hc, hcv⟩ := hC r
  have hlen : (Slice.len c).val = (cells r).length := by rw [← hcv]; simp
  have : Slice.len c ≠ t.width := by
    intro e; rw [← hlen, e] at hw; exact hw rfl
  unfold Table.add
  simp [hc, this]
  intro e
  exact absurd (hcv ▸ e) hw

theorem table_add_spec (t : Table V R) (r : R) (ha : t.added.val < Usize.max) {s s₀ : State R} {seen : List (Set R)}
    (h : Ok cells t s seen) (hj : Checkpoint cells t s₀ s)
    (hw : (cells r).length = t.width.val)
    (hs : s.rows.card < Usize.max) (ho : s.obs.card < Usize.max) :
    Table.add K I t r ⦃ x => ∃ s', Added t.window r s s' ∧ Ok cells x.2 s' seen ∧
      Checkpoint cells x.2 s₀ s' ∧ SameWindow t.window x.2.window ∧ x.2.width = t.width ∧
      (x.1 = true ↔ s'.rows ≠ s.rows) ∧ Quiet t x.2 ⦄ := by
  obtain ⟨c, hc, hcv⟩ := hC r
  unfold Table.add
  refine go hc ?_
  have hlen : (Slice.len c).val = (cells r).length := by rw [← hcv]; simp
  have : ¬ (Slice.len c != t.width) = true := by
    simp only [bne_iff_ne, not_not]; exact UScalar.eq_of_val_eq (hlen.trans hw)
  refine go_else this ?_
  refine WP.spec_bind (succ_spec t.added ha le_rfl) ?_
  intro added' _
  have hins : (insert r s.rows).card ≤ Usize.max := (Finset.card_insert_le _ _).trans hs
  cases hwin : t.window with
  | none =>
    refine WP.spec_bind (insert_row_spec K I hC _ r (S := s.rows) (seen := seen)
      ⟨h.rows, h.width, h.index, h.feeds, h.small⟩ hw hins) ?_
    rintro ⟨new, t₁⟩ ⟨hb, hr, hr₁, hr₂, hr₃, hq⟩
    dsimp only at hb hr hr₁ hr₂ hr₃ ⊢
    have hr₂ : t₁.window = t.window := hr₂.trans hwin.symm
    have hq : Quiet t t₁ := fun hc => hq hc
    have hnw : ∀ w, t₁.window = some w → WinOk cells t₁.width.val w ⟨insert r s.rows, s.obs, s.latest⟩ := by
      intro w hw'; rw [hr₂, hwin] at hw'; cases hw'
    by_cases hm : r ∈ s.rows
    · have hb : new = false := hb.trans (by simp [hm])
      refine go_else (by simp [hb]) ?_
      refine (WP.spec_ok _).2 ⟨_, rfl, ⟨hr, hnw⟩, ?_, ?_, hr₁, ?_, hq⟩
      · intro j hj'
        rw [hr₃] at hj'
        dsimp only
        rw [hr₁, hr₂, Finset.insert_eq_of_mem hm]
        exact hj j hj'
      · rw [hr₂, hwin]; trivial
      · simp [hb, Finset.insert_eq_of_mem hm]
    · have hb : new = true := hb.trans (by simp [hm])
      refine go_if hb ?_
      have hne : insert r s.rows ≠ s.rows := fun e => hm (e ▸ Finset.mem_insert_self r s.rows)
      cases hjt : t₁.journal with
      | none =>
        refine (WP.spec_ok _).2 ⟨_, rfl, ⟨hr, hnw⟩, ?_, ?_, hr₁, by simpa [hb] using hne, hq⟩
        · intro j hj'; rw [hjt] at hj'; cases hj'
        · rw [hr₂, hwin]; trivial
      | some j =>
        refine go (x := r) rfl ?_
        refine go (x := Change.Insert r :: j) rfl ?_
        refine (WP.spec_ok _).2 ⟨_, rfl, ⟨⟨hr.rows, hr.width, hr.index, hr.feeds, hr.small⟩, hnw⟩,
          ?_, ?_, hr₁, by simpa [hb] using hne, fun hc => hq hc⟩
        · intro j' hj'
          cases hj'
          dsimp only
          rw [hr₁, hr₂, hwin]
          have := hj j (by rw [← hr₃, hjt])
          rw [hwin] at this
          exact .cons this ⟨h.small, hm, rfl⟩
        · dsimp only; rw [hr₂, hwin]; trivial
  | some w =>
    have hW := h.window w hwin
    refine WP.spec_bind (add_spec I.KeyInst w s.obs r hW.holds
      (ho.trans_le usize_le_u64)) ?_
    rintro ⟨o, w₁⟩ hx
    dsimp only at hx ⊢
    rcases hx with ⟨hl, hx⟩ | ⟨hl, hc₁, hl₁, hh₁, op, ho₁, hrec⟩
    · cases hx
      refine (WP.spec_ok _).2 ⟨s, Or.inl ⟨by rw [← hW.latest]; exact hl, rfl⟩, ?_, ?_, ?_, rfl, by simp,
        fun hc => ⟨hc, rfl⟩⟩
      · exact ⟨⟨h.rows, h.width, h.index, h.feeds, h.small⟩, fun w' hw' => by
          cases hw'; exact hW⟩
      · intro j hj'
        dsimp only at hj' ⊢
        have := hj j hj'
        rwa [hwin] at this
      · exact SameClock.refl _
    · subst ho₁
      refine go (is_active_eq _ _ _) ?_
      -- the new state
      have hobs : ∀ r' ∈ observed ((w.now.val, r) ::ₘ s.obs), (cells r').length = t.width.val := by
        rintro r' ⟨t', ht'⟩
        rcases Multiset.mem_cons.1 ht' with e | ht'
        · cases e; exact hw
        · exact hW.width r' ⟨t', ht'⟩
      have hother : ∀ r' ≠ r, (r' ∈ rowsOf w₁.active ↔ r' ∈ s.rows) := by
        intro r' hne
        have hop : Op.row' op = r := by
          cases op with
          | Add r₁ _ _ _ =>
            have := hrec.1
            have := (Multiset.cons_inj_left _).1 this
            cases this; rfl
          | Remove r₁ _ _ _ _ =>
            exfalso
            have := congrArg Multiset.card hrec.1
            have h2 : (forget s.obs r₁).card ≤ s.obs.card := Multiset.card_le_card (Multiset.filter_le _ _)
            rw [Multiset.card_cons] at this; omega
        have := active_other hW.holds hh₁ hc₁ hrec (r := r') (by rw [hop]; exact hne)
        rw [← this, hW.active]; simp
      have hmono : r ∈ s.rows → r ∈ rowsOf w₁.active := by
        intro hr
        have h1 : num s.obs (InWin w.a.val (w.b.map fun x : U64 => x.val) w.now.val) r ≠ 0 := by
          rw [← hW.holds.active]
          have : r ∈ rowsOf w.active := by rw [hW.active]; simpa using hr
          exact this
        have hh := hh₁
        unfold Holds at hh
        rw [hc₁.1, hc₁.2.1, hc₁.2.2] at hh
        show w₁.active r ≠ none
        rw [hh.active, num_cons]
        omega
      have hjour : ∀ s' : State R, s'.obs = (w.now.val, r) ::ₘ s.obs →
          s'.latest = insert r s.latest → ∀ j, t.journal = some j →
          Path cells t.width.val (some w₁) (Change.Window op :: j) s₀ s' := by
        intro s' h1 h2 j hj'
        have := hj j hj'
        rw [hwin] at this
        refine .cons (this.congr (show SameWindow (some w) (some w₁) from hc₁)) ⟨h.small, w, hc₁, hW, ?_⟩
        rw [h1, h2, ← hW.latest]; exact hrec
      refine WP.spec_bind (Pₘ := fun o => o = t.journal.map (Change.Window op :: ·)) ?_ ?_
      · cases t.journal with
        | none => exact (WP.spec_ok _).2 rfl
        | some j =>
          refine go (x := Change.Window op :: j) rfl ?_
          exact (WP.spec_ok _).2 rfl
      rintro _ rfl
      by_cases ha : r ∈ rowsOf w₁.active
      · refine go_if (by simpa using ha) ?_
        refine WP.spec_mono (insert_row_spec K I hC _ r (S := s.rows) (seen := seen)
          ⟨h.rows, h.width, h.index, h.feeds, h.small⟩ hw hins) ?_
        rintro ⟨b, t₁⟩ ⟨hb, hr, hr₁, hr₂, hr₃, hq⟩
        dsimp only at hb hr hr₁ hr₂ hr₃ hq ⊢
        refine ⟨⟨insert r s.rows, (w.now.val, r) ::ₘ s.obs, insert r s.latest⟩,
          Or.inr ⟨rfl, rfl⟩, ⟨hr, ?_⟩, ?_, ?_, hr₁, ?_, fun hc => hq hc⟩
        · intro w' hw'
          rw [hr₂] at hw'; cases hw'
          rw [hr₁]
          refine ⟨hh₁, by rw [hl₁, hW.latest], ?_, hobs⟩
          ext r'
          by_cases e : r' = r
          · subst e; simpa using ha
          · rw [hother r' e]; simp [e]
        · intro j hj'
          rw [hr₃] at hj'
          obtain ⟨j₀, hj₀, rfl⟩ := Option.map_eq_some_iff.1 hj'
          rw [hr₁, hr₂]
          exact hjour _ rfl rfl j₀ hj₀
        · rw [hr₂]; exact hc₁
        · rw [hb]
          by_cases hm : r ∈ s.rows
          · simp [hm, Finset.insert_eq_of_mem]
          · have hne : insert r s.rows ≠ s.rows := fun e => hm (e ▸ Finset.mem_insert_self r s.rows)
            simp [hm, hne]
      · refine go_else (by simpa using ha) ?_
        refine (WP.spec_ok _).2 ⟨⟨s.rows, (w.now.val, r) ::ₘ s.obs, insert r s.latest⟩,
          Or.inr ⟨rfl, rfl⟩, ⟨⟨h.rows, h.width, h.index, h.feeds, h.small⟩, ?_⟩, ?_, ?_, rfl, by simp,
            fun hc => ⟨hc, rfl⟩⟩
        · intro w' hw'
          cases hw'
          refine ⟨hh₁, by rw [hl₁, hW.latest], ?_, hobs⟩
          ext r'
          by_cases e : r' = r
          · subst e
            exact ⟨fun h => absurd h ha, fun h => absurd (hmono (by simpa using h)) ha⟩
          · rw [hother r' e]; simp
        · intro j hj'
          obtain ⟨j₀, hj₀, rfl⟩ := Option.map_eq_some_iff.1 hj'
          exact hjour _ rfl rfl j₀ hj₀
        · exact hc₁

/-! ### Removing a row -/

theorem table_remove_spec (t : Table V R) (r : R) {s s₀ : State R} {seen : List (Set R)}
    (h : Ok cells t s seen) (hj : Checkpoint cells t s₀ s) :
    Table.remove K I t r ⦃ x => ∃ s', Removed t.window r s s' ∧ Ok cells x.2 s' seen ∧
      Checkpoint cells x.2 s₀ s' ∧ SameWindow t.window x.2.window ∧ x.2.width = t.width ∧
      s'.rows = s.rows.erase r ∧ x.1 = decide (r ∈ s.rows) ∧ Quiet t x.2 ⦄ := by
  unfold Table.remove
  cases hwin : t.window with
  | none =>
    refine WP.spec_bind (remove_row_spec K I hC t r h.toRowsOk) ?_
    rintro ⟨old, t₁⟩ ⟨hb, hr, hr₁, hr₂, hr₃, hq⟩
    dsimp only at hb hr hr₁ hr₂ hr₃ hq ⊢
    have hnw : ∀ w, t₁.window = some w → WinOk cells t₁.width.val w ⟨s.rows.erase r, s.obs, s.latest⟩ := by
      intro w hw'; rw [hr₂, hwin] at hw'; cases hw'
    by_cases hm : r ∈ s.rows
    · have hb : old = true := hb.trans (by simp [hm])
      refine go_if hb ?_
      cases hjt : t₁.journal with
      | none =>
        refine (WP.spec_ok _).2 ⟨_, rfl, ⟨hr, hnw⟩, ?_, ?_, hr₁, rfl, by simp [hb, hm], fun hc => hq hc⟩
        · intro j hj'; rw [hjt] at hj'; cases hj'
        · rw [hr₂, hwin]; trivial
      | some j =>
        refine go (x := r) rfl ?_
        refine go (x := Change.Remove r :: j) rfl ?_
        refine (WP.spec_ok _).2 ⟨_, rfl, ⟨⟨hr.rows, hr.width, hr.index, hr.feeds, hr.small⟩, hnw⟩,
          ?_, ?_, hr₁, rfl, by simp [hb, hm], fun hc => hq hc⟩
        · intro j' hj'
          cases hj'
          dsimp only
          rw [hr₁, hr₂, hwin]
          have := hj j (by rw [← hr₃, hjt])
          rw [hwin] at this
          exact .cons this ⟨h.small, hm, h.width r hm, rfl⟩
        · dsimp only; rw [hr₂, hwin]; trivial
    · have hb : old = false := hb.trans (by simp [hm])
      refine go_else (by simp [hb]) ?_
      refine (WP.spec_ok _).2 ⟨_, rfl, ⟨hr, hnw⟩, ?_, ?_, hr₁, rfl, by simp [hb, hm], fun hc => hq hc⟩
      · intro j hj'
        rw [hr₃] at hj'
        dsimp only
        rw [hr₁, hr₂, Finset.erase_eq_of_notMem hm]
        exact hj j hj'
      · rw [hr₂, hwin]; trivial
  | some w =>
    have hW := h.window w hwin
    refine WP.spec_bind (remove_spec I.KeyInst w s.obs r hW.holds) ?_
    rintro ⟨op, w₁⟩ ⟨hc₁, hl₁, hh₁, hrec⟩
    dsimp only at hc₁ hl₁ hh₁ hrec ⊢
    refine WP.spec_bind (Pₘ := fun o => o = t.journal.map (Change.Window op :: ·)) ?_ ?_
    · cases t.journal with
      | none => exact (WP.spec_ok _).2 rfl
      | some j =>
        refine go (x := Change.Window op :: j) rfl ?_
        exact (WP.spec_ok _).2 rfl
    rintro _ rfl
    refine WP.spec_mono (remove_row_spec K I hC _ r (S := s.rows) (seen := seen)
      ⟨h.rows, h.width, h.index, h.feeds, h.small⟩) ?_
    rintro ⟨b, t₁⟩ ⟨hb, hr, hr₁, hr₂, hr₃, hq⟩
    dsimp only at hb hr hr₁ hr₂ hr₃ hq ⊢
    refine ⟨⟨s.rows.erase r, forget s.obs r, s.latest \ {r}⟩, ⟨rfl, rfl⟩, ⟨hr, ?_⟩, ?_, ?_, hr₁,
      rfl, hb, fun hc => hq hc⟩
    · intro w' hw'
      rw [hr₂] at hw'; cases hw'
      rw [hr₁]
      refine ⟨hh₁, by rw [hl₁, hW.latest], ?_, ?_⟩
      · have h₁ := hW.holds
        have h₂ := hh₁
        unfold Holds at h₁ h₂
        rw [hc₁.1, hc₁.2.1, hc₁.2.2] at h₂
        ext r'
        have e₁ : r' ∈ rowsOf w₁.active ↔ _ := h₂.active r'
        have e₂ : r' ∈ rowsOf w.active ↔ _ := h₁.active r'
        rw [e₁, num_forget, Finset.coe_erase, Set.mem_sdiff, ← hW.active, e₂]
        by_cases e : r' = r <;> simp [e]
      · rintro r' ⟨t', ht'⟩
        exact hW.width r' ⟨t', (mem_forget.1 ht').1⟩
    · intro j hj'
      rw [hr₃] at hj'
      obtain ⟨j₀, hj₀, rfl⟩ := Option.map_eq_some_iff.1 hj'
      rw [hr₁, hr₂]
      have := hj j₀ hj₀
      rw [hwin] at this
      refine .cons (this.congr (show SameWindow (some w) (some w₁) from hc₁))
        ⟨h.small, w, hc₁, hW, ?_⟩
      rw [← hW.latest]; exact hrec
    · rw [hr₂]; exact hc₁

/-! ### Checkpoints -/

omit hC in
theorem arm_spec (t : Table V R) {s : State R} {seen : List (Set R)} (h : Ok cells t s seen) :
    Table.arm K I t ⦃ x => Ok cells x s seen ∧ Checkpoint cells x s s ∧ x.window = t.window ∧
      x.width = t.width ∧ Quiet t x ∧ x.journal ≠ none ⦄ := by
  unfold Table.arm
  refine go (x := []) rfl ?_
  refine (WP.spec_ok _).2 ⟨⟨⟨h.rows, h.width, h.index, h.feeds, h.small⟩, h.window⟩, ?_, rfl, rfl,
    fun hc => ⟨hc, rfl⟩, by simp⟩
  intro j hj
  cases hj
  exact .nil s

omit hC in
theorem disarm_spec (t : Table V R) {s : State R} {seen : List (Set R)} (h : Ok cells t s seen) :
    Table.disarm K I t ⦃ x => Ok cells x s seen ∧ x.journal = none ∧ x.window = t.window ∧
      x.width = t.width ∧ Quiet t x ⦄ := by
  unfold Table.disarm
  exact (WP.spec_ok _).2
    ⟨⟨⟨h.rows, h.width, h.index, h.feeds, h.small⟩, h.window⟩, rfl, rfl, rfl, fun hc => ⟨hc, rfl⟩⟩

/-- Undoing a change returns to the state before it. -/
theorem table_undo_spec (t : Table V R) (c : Change R) {s s' : State R} {seen : List (Set R)}
    (h : Ok cells t s' seen) (hl : Leads cells t.width.val t.window c s s') :
    Table.undo K I t c ⦃ x => Ok cells x s seen ∧ SameWindow t.window x.window ∧
      x.width = t.width ∧ x.journal = t.journal ∧ Quiet t x ⦄ := by
  obtain ⟨hsmall, hl⟩ := hl
  unfold Table.undo
  cases hwin : t.window with
  | none =>
    rw [hwin] at hl
    have hnw : ∀ t₁ : Table V R, t₁.window = t.window → ∀ w, t₁.window = some w →
        WinOk cells t₁.width.val w s := by
      intro t₁ e w hw'; rw [e, hwin] at hw'; cases hw'
    cases c with
    | Insert r =>
      obtain ⟨hm, rfl⟩ := hl
      refine WP.spec_bind (remove_row_spec K I hC t r h.toRowsOk) ?_
      rintro ⟨b, t₁⟩ ⟨_, hr, hr₁, hr₂, hr₃, hq⟩
      dsimp only at hr hr₁ hr₂ hr₃ hq ⊢
      rw [Finset.erase_insert hm] at hr
      refine (WP.spec_ok _).2 ⟨⟨hr, hnw t₁ hr₂⟩, ?_, hr₁, hr₃, fun hc => hq hc⟩
      rw [hr₂, hwin]; trivial
    | Remove r =>
      obtain ⟨hm, hw, rfl⟩ := hl
      refine WP.spec_bind (insert_row_spec K I hC t r h.toRowsOk hw (by
        dsimp only; rw [Finset.insert_erase hm]; exact hsmall)) ?_
      rintro ⟨b, t₁⟩ ⟨_, hr, hr₁, hr₂, hr₃, hq⟩
      dsimp only at hr hr₁ hr₂ hr₃ hq ⊢
      rw [Finset.insert_erase hm] at hr
      refine (WP.spec_ok _).2 ⟨⟨hr, hnw t₁ hr₂⟩, ?_, hr₁, hr₃, fun hc => hq hc⟩
      rw [hr₂, hwin]; trivial
    | Window op => exact hl.elim
  | some w =>
    rw [hwin] at hl
    cases c with
    | Insert r => exact hl.elim
    | Remove r => exact hl.elim
    | Window op =>
      obtain ⟨w₀, hc₀, hW₀, hrec⟩ := hl
      have hW := h.window w hwin
      refine WP.spec_bind (undo_spec I.KeyInst w₀ w s.obs s'.obs op hW₀.holds hW.holds hc₀ (by
        rw [hW₀.latest, hW.latest]; exact hrec)) ?_
      rintro w₁ ⟨hh₁, hc₁, hl₁⟩
      refine go (op_row op) ?_
      refine go (is_active_eq _ _ _) ?_
      have hact : rowsOf w₁.active = ↑s.rows := by
        rw [← hW₀.active]; exact (rows_determined hW₀.holds hh₁ hc₁).symm
      have hother : ∀ r' ≠ Op.row' op, (r' ∈ s.rows ↔ r' ∈ s'.rows) := by
        intro r' hne
        have := active_other hW₀.holds hW.holds hc₀ hrec hne
        rw [hW₀.active, hW.active] at this; simpa using this
      have hcw : SameClock w w₁ := hc₀.symm.trans hc₁
      have hWn : ∀ t₁ : Table V R, t₁.window = some w₁ → t₁.width = t.width → ∀ w', t₁.window = some w' →
          WinOk cells t₁.width.val w' s := by
        intro t₁ e₁ e₂ w' hw'
        rw [e₁] at hw'; cases hw'
        rw [e₂]
        exact ⟨hh₁, by rw [hl₁, hW₀.latest], hact, hW₀.width⟩
      have hT₁ : RowsOk cells { t with window := some w₁ } s'.rows seen :=
        ⟨h.rows, h.width, h.index, h.feeds, h.small⟩
      by_cases ha : Op.row' op ∈ rowsOf w₁.active
      · have hm : Op.row' op ∈ s.rows := by rw [hact] at ha; simpa using ha
        have hins : insert (Op.row' op) s'.rows = s.rows := by
          ext r'
          by_cases e : r' = Op.row' op
          · subst e; simp [hm]
          · rw [Finset.mem_insert, hother r' e]; simp [e]
        have hwid : (cells (Op.row' op)).length = t.width.val := by
          refine hW₀.width _ ?_
          have h1 : Op.row' op ∈ rowsOf w₀.active := by rw [hW₀.active]; simpa using hm
          obtain ⟨t', ht', _⟩ := num_pos.1 ((hW₀.holds.active _).1 h1)
          exact ⟨t', ht'⟩
        refine go_if (by simpa using ha) ?_
        refine WP.spec_bind (insert_row_spec K I hC _ _ hT₁ hwid (by rw [hins]; exact hsmall)) ?_
        rintro ⟨b, t₁⟩ ⟨_, hr, hr₁, hr₂, hr₃, hq⟩
        dsimp only at hr hr₁ hr₂ hr₃ hq ⊢
        rw [hins] at hr
        refine (WP.spec_ok _).2 ⟨⟨hr, hWn t₁ hr₂ hr₁⟩, ?_, hr₁, hr₃, fun hc => hq hc⟩
        rw [hr₂]; exact hcw
      · have hm : Op.row' op ∉ s.rows := by rw [hact] at ha; simpa using ha
        have hers : s'.rows.erase (Op.row' op) = s.rows := by
          ext r'
          by_cases e : r' = Op.row' op
          · subst e; simp [hm]
          · rw [Finset.mem_erase, hother r' e]; simp [e]
        refine go_else (by simpa using ha) ?_
        refine WP.spec_bind (remove_row_spec K I hC _ _ hT₁) ?_
        rintro ⟨b, t₁⟩ ⟨_, hr, hr₁, hr₂, hr₃, hq⟩
        dsimp only at hr hr₁ hr₂ hr₃ hq ⊢
        rw [hers] at hr
        refine (WP.spec_ok _).2 ⟨⟨hr, hWn t₁ hr₂ hr₁⟩, ?_, hr₁, hr₃, fun hc => hq hc⟩
        rw [hr₂]; exact hcw

/-- `restore` returns to the checkpoint, and keeps it. -/
theorem restore_spec (t : Table V R) {s s₀ : State R} {seen : List (Set R)}
    (h : Ok cells t s seen) (hj : Checkpoint cells t s₀ s) (harm : t.journal ≠ none) :
    Table.restore K I t ⦃ x => Ok cells x s₀ seen ∧ Checkpoint cells x s₀ s₀ ∧
      SameWindow t.window x.window ∧ x.width = t.width ∧ x.journal ≠ none ∧ Quiet t x ⦄ := by
  unfold Table.restore
  cases hjt : t.journal with
  | none => exact absurd hjt harm
  | some j =>
    have hp := hj j hjt
    refine WP.spec_bind (Pₘ := fun x => x.2 = [] ∧ Ok cells x.1 s₀ seen ∧
      SameWindow t.window x.1.window ∧ x.1.width = t.width ∧ Quiet t x.1) ?_ ?_
    · unfold Table.restore_loop
      refine loop.spec_decr_nat (fun x => x.1.length)
        (fun x => ∃ s₁, Path cells t.width.val x.2.window x.1 s₀ s₁ ∧ Ok cells x.2 s₁ seen ∧
          SameWindow t.window x.2.window ∧ x.2.width = t.width ∧ Quiet t x.2) _ _ _ ?_ ?_
      · rintro ⟨l, t₁⟩ ⟨s₁, hp₁, h₁, hw₁, hn₁, hq₁⟩
        dsimp only at hp₁ h₁ hw₁ hn₁ hq₁ ⊢
        unfold Table.restore_loop.body
        cases l with
        | nil =>
          refine go (x := (none, [])) rfl ?_
          cases hp₁
          exact (WP.spec_ok _).2 ⟨rfl, h₁, hw₁, hn₁, hq₁⟩
        | cons c l =>
          refine go (x := (some c, l)) rfl ?_
          cases hp₁ with
          | cons hp₂ hl =>
            refine WP.spec_bind (table_undo_spec K I hC t₁ c h₁ (by rw [hn₁]; exact hl)) ?_
            rintro t₂ ⟨h₂, hw₂, hn₂, _, hq₂⟩
            refine (WP.spec_ok _).2 ⟨⟨_, hp₂.congr hw₂, h₂, hw₁.trans hw₂, hn₂.trans hn₁,
              hq₁.trans hq₂⟩, ?_⟩
            simp
      · exact ⟨s, hp, ⟨⟨h.rows, h.width, h.index, h.feeds, h.small⟩, h.window⟩,
          SameWindow.refl _, rfl, fun hc => ⟨hc, rfl⟩⟩
    · rintro ⟨t₁, l⟩ ⟨hl, h₁, hw₁, hn₁, hq₁⟩
      dsimp only at hl h₁ hw₁ hn₁ hq₁ ⊢
      subst hl
      refine (WP.spec_ok _).2 ⟨⟨⟨h₁.rows, h₁.width, h₁.index, h₁.feeds, h₁.small⟩, h₁.window⟩,
        ?_, hw₁, hn₁, by simp, fun hc => hq₁ hc⟩
      intro j' hj'
      cases hj'
      exact .nil s₀

end

end EnfflashCore
