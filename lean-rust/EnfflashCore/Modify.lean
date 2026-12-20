/-
  Adding and removing rows, and undoing it.
-/
import EnfflashCore.Proofs

set_option linter.unusedSimpArgs false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow Model
open enfflash_core enfflash_core.window
open Classical WInv

variable {R : Type}

/-! ### The collections, as multisets -/

theorem coe_push (s : Schedule R) (t : U64) (r : R) (k : U64) :
    (s.push t r k : Multiset R) = if k = t then r ::ₘ ↑(s k) else ↑(s k) := by
  unfold Schedule.push
  by_cases e : k = t
  · subst e
    simp only [Function.update_self, if_true, ← Multiset.coe_add, Multiset.cons_coe]
    rw [Multiset.add_comm]; rfl
  · simp [e]

theorem coe_unpush (s : Schedule R) (t : U64) (r : R) (k : U64) :
    (s.unpush t r k : Multiset R) = if k = t then (s k : Multiset R).erase r else ↑(s k) := by
  unfold Schedule.unpush
  by_cases e : k = t
  · subst e
    simp only [Function.update_self, if_true, Multiset.coe_reverse, ← Multiset.coe_erase]
  · simp [e]

/-- Schedule `r` at `t`, if there is such a time. -/
noncomputable def pushOpt (s : Schedule R) (t : Option U64) (r : R) : Schedule R :=
  match t with
  | none => s
  | some t => s.push t r

noncomputable def unpushOpt (s : Schedule R) (t : Option U64) (r : R) : Schedule R :=
  match t with
  | none => s
  | some t => s.unpush t r

theorem coe_pushOpt (s : Schedule R) {t : Option U64} (r : R) {p : ℕ → Prop}
    (ht : ∀ k : U64, t = some k ↔ p k.val) (k : U64) :
    (pushOpt s t r k : Multiset R) = if p k.val then r ::ₘ ↑(s k) else ↑(s k) := by
  cases t with
  | none => rw [if_neg (fun h => by simpa using (ht k).2 h)]; rfl
  | some t =>
    simp only [pushOpt, coe_push]
    refine if_congr ?_ rfl rfl
    rw [← ht, Option.some.injEq, eq_comm]

theorem coe_unpushOpt (s : Schedule R) {t : Option U64} (r : R) {p : ℕ → Prop}
    (ht : ∀ k : U64, t = some k ↔ p k.val) (hr : ∀ k : U64, p k.val → r ∈ s k) (k : U64) :
    (s k : Multiset R) =
      if p k.val then r ::ₘ ↑(unpushOpt s t r k) else ↑(unpushOpt s t r k) := by
  cases t with
  | none => rw [if_neg (fun h => by simpa using (ht k).2 h)]; rfl
  | some t =>
    simp only [unpushOpt, coe_unpush]
    by_cases hk : p k.val
    · rw [if_pos hk, if_pos (by simpa using ((ht k).2 hk).symm)]
      exact (Multiset.cons_erase (by simpa using hr k hk)).symm
    · rw [if_neg hk, if_neg (fun e => hk ((ht k).1 (by rw [e])))]

theorem cnt_bump {act : Counts R} (nz : ∀ r n, act r = some n → n.val ≠ 0) {r : R} {n : U64}
    (hn : n.val = cnt (act r) + 1) :
    (∀ r', cnt (Function.update act r (some n) r') = cnt (act r') + if r = r' then 1 else 0) ∧
    (∀ r' m, Function.update act r (some n) r' = some m → m.val ≠ 0) := by
  constructor <;> intro r'
  · by_cases e : r' = r
    · subst e; simp [hn]
    · rw [Function.update_of_ne e, if_neg (fun h => e h.symm), add_zero]
  · intro m
    by_cases e : r' = r
    · subst e; simp only [Function.update_self, Option.some.injEq]; rintro rfl; omega
    · rw [Function.update_of_ne e]; exact nz r' m

/-! ### The times at which an observation enters and leaves -/

/-- When an observation made now enters, if it does not at once. -/
def enters (w : Window R) : Option U64 := if w.a = 0#u64 then none else U64.checked_add w.now w.a

/-- When an observation made now leaves. -/
def leaves (w : Window R) : Option U64 :=
  match w.b with
  | none => none
  | some b =>
    match U64.checked_add w.now b with
    | none => none
    | some last => U64.checked_add last 1#u64

theorem checked_add_iff (x y k : U64) : U64.checked_add x y = some k ↔ x.val + y.val = k.val := by
  have h := U64.checked_add_bv_spec x y
  cases hc : U64.checked_add x y with
  | none =>
    rw [hc] at h
    simp only [reduceCtorEq, false_iff]
    intro e
    have : k.val ≤ U64.max := by scalar_tac
    omega
  | some z =>
    rw [hc] at h
    obtain ⟨_, hz, _⟩ := h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact hz.symm
    · intro e; exact UScalar.eq_of_val_eq (by omega)

theorem val_eq_zero (x : U64) : x = 0#u64 ↔ x.val = 0 :=
  ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simpa using h)⟩

theorem enters_iff (w : Window R) (k : U64) :
    enters w = some k ↔ w.now.val + w.a.val = k.val ∧ w.a.val ≠ 0 := by
  unfold enters
  by_cases h : w.a = 0#u64
  · rw [if_pos h]
    have := (val_eq_zero _).1 h
    simp [this]
  · rw [if_neg h, checked_add_iff]
    exact ⟨fun e => ⟨e, fun h' => h ((val_eq_zero _).2 h')⟩, fun e => e.1⟩

theorem leaves_iff (w : Window R) (k : U64) :
    leaves w = some k ↔ LeavesAt (w.b.map fun x : U64 => x.val) k.val w.now.val := by
  unfold leaves LeavesAt
  cases w.b with
  | none => simp
  | some b =>
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    cases hc : U64.checked_add w.now b with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro e
      have h := U64.checked_add_bv_spec w.now b
      rw [hc] at h
      have : k.val ≤ U64.max := by scalar_tac
      simp only at h
      omega
    | some last =>
      have h := (checked_add_iff _ _ _).1 hc
      simp only [checked_add_iff]
      have : (1#u64).val = 1 := by simp
      omega

/-! ### Adding a row -/

theorem add_old (I : coll.Row R) (w : Window R) (r : R) (h : r ∈ w.latest) :
    Window.add I w r = ok (none, w) := by
  unfold Window.add
  simp [coll.dup, coll.Set.insert, h, Set.insert_eq_of_mem]

theorem add_now (I : coll.Row R) (w : Window R) (r : R) (h : r ∉ w.latest) (ha : w.a = 0#u64) :
    Window.add I w r = (do
      let n ← match w.active r with
        | none => ok 1#u64
        | some n => n + 1#u64
      ok (some (Op.Add r (w.active r) (enters w) (leaves w)),
        { w with active := Function.update w.active r (some n),
                 entering := pushOpt w.entering (enters w) r,
                 leaving := pushOpt w.leaving (leaves w) r,
                 latest := insert r w.latest })) := by
  obtain ⟨a, b, now, act, ent, lea, lat⟩ := w
  dsimp only at h ha ⊢
  subst ha
  unfold Window.add enters leaves pushOpt
  cases b with
  | none =>
    cases hr : act r <;>
    simp [coll.dup, coll.Set.insert, coll.Counts.get, coll.Counts.set, coll.Schedule.push, h, hr]
  | some b =>
    cases hc : U64.checked_add now b with
    | none =>
      cases hr : act r <;>
      simp [coll.dup, coll.Set.insert, coll.Counts.get, coll.Counts.set, coll.Schedule.push, h,
        hr, hc, lift]
    | some last =>
      cases hc' : U64.checked_add last 1#u64 <;> cases hr : act r <;>
      simp [coll.dup, coll.Set.insert, coll.Counts.get, coll.Counts.set, coll.Schedule.push, h,
        hr, hc, hc', lift]

theorem add_later (I : coll.Row R) (w : Window R) (r : R) (h : r ∉ w.latest) (ha : w.a ≠ 0#u64) :
    Window.add I w r =
      ok (some (Op.Add r (w.active r) (enters w) (leaves w)),
        { w with entering := pushOpt w.entering (enters w) r,
                 leaving := pushOpt w.leaving (leaves w) r,
                 latest := insert r w.latest }) := by
  obtain ⟨a, b, now, act, ent, lea, lat⟩ := w
  dsimp only at h ha ⊢
  have ha' : ¬ a.val = 0 := fun e => ha ((val_eq_zero _).2 e)
  unfold Window.add enters leaves pushOpt
  cases hca : U64.checked_add now a <;> cases b with
  | none =>
    simp [coll.dup, coll.Set.insert, coll.Counts.get, coll.Counts.set, coll.Schedule.push, h, ha,
      ha', hca, lift]
  | some b =>
    cases hc : U64.checked_add now b with
    | none =>
      simp [coll.dup, coll.Set.insert, coll.Counts.get, coll.Counts.set, coll.Schedule.push, h,
        ha, ha', hca, hc, lift]
    | some last =>
      cases hc' : U64.checked_add last 1#u64 <;>
      simp [coll.dup, coll.Set.insert, coll.Counts.get, coll.Counts.set, coll.Schedule.push, h,
        ha, ha', hca, hc, hc', lift]

/-- What `op` records: it led from the observations `T`, of which `L` are the latest
    rows, to `T'` and `L'`. -/
def Records (w : Window R) (T : Obs R) (L : Set R) (op : Op R) (T' : Obs R) (L' : Set R) : Prop :=
  match op with
  | .Add r before en le =>
    T' = (w.now.val, r) ::ₘ T ∧ L' = insert r L ∧ r ∉ L ∧
    cnt before = num T (InWin w.a.val (w.b.map fun x : U64 => x.val) w.now.val) r ∧
    (∀ n, before = some n → n.val ≠ 0) ∧ en = enters w ∧ le = leaves w
  | .Remove r before latest pe pl =>
    T' = forget T r ∧ L' = L \ {r} ∧ (latest = true ↔ r ∈ L) ∧
    cnt before = num T (InWin w.a.val (w.b.map fun x : U64 => x.val) w.now.val) r ∧
    (∀ n, before = some n → n.val ≠ 0) ∧
    (∀ k : U64, pe k = num T (fun t => EntersAt w.a.val k.val t ∧ w.now.val < k.val) r) ∧
    (∀ k : U64, pl k =
      num T (fun t => LeavesAt (w.b.map fun x : U64 => x.val) k.val t ∧ w.now.val < k.val) r)

/-- The parts of a window that modifications leave alone. -/
def SameClock (w w' : Window R) : Prop := w'.a = w.a ∧ w'.b = w.b ∧ w'.now = w.now

/-- `add` observes a row now, unless it already has been. -/
theorem add_spec (I : coll.Row R) (w : Window R) (T : Obs R) (r : R) (h : Holds w T)
    (hT : T.card < U64.max) :
    Window.add I w r ⦃ x =>
      (r ∈ w.latest ∧ x = (none, w)) ∨
      (r ∉ w.latest ∧ SameClock w x.2 ∧ x.2.latest = insert r w.latest ∧
        Holds x.2 ((w.now.val, r) ::ₘ T) ∧ ∃ op, x.1 = some op ∧
        Records w T w.latest op ((w.now.val, r) ::ₘ T) (insert r w.latest)) ⦄ := by
  by_cases hr : r ∈ w.latest
  · rw [add_old I w r hr, WP.spec_ok]; exact Or.inl ⟨hr, rfl⟩
  have hc := h.cnt_le r
  have hrec : Records w T w.latest (.Add r (w.active r) (enters w) (leaves w))
      ((w.now.val, r) ::ₘ T) (insert r w.latest) :=
    ⟨rfl, rfl, hr, h.h_act r, h.nz r, rfl, rfl⟩
  have hent := coe_pushOpt w.entering r (p := fun k => w.now.val + w.a.val = k ∧ w.a.val ≠ 0)
    (enters_iff w)
  have hlea := coe_pushOpt w.leaving r
    (p := fun k => LeavesAt (w.b.map fun x : U64 => x.val) k w.now.val) (leaves_iff w)
  by_cases ha : w.a = 0#u64
  · rw [add_now I w r hr ha]
    have hn : (match w.active r with
        | none => ok 1#u64
        | some n => n + 1#u64) ⦃ n => n.val = cnt (w.active r) + 1 ⦄ := by
      cases e : w.active r with
      | none => simp [WP.spec_ok]
      | some n =>
        rw [e, cnt_some] at hc
        refine WP.spec_mono (U64.add_spec (x := n) (y := 1#u64) (by simp; omega)) ?_
        intro m hm; simpa using hm
    refine WP.spec_bind hn ?_
    intro n hn
    obtain ⟨h₁, h₂⟩ := cnt_bump h.nz hn
    rw [WP.spec_ok]
    refine Or.inr ⟨hr, ⟨rfl, rfl, rfl⟩, rfl, ?_, _, rfl, hrec⟩
    have ha' := (val_eq_zero _).1 ha
    exact WInv.add h r (fun r' => by rw [h₁]; simp [ha']) h₂ (fun k => by convert hent k) hlea
  · rw [add_later I w r hr ha, WP.spec_ok]
    refine Or.inr ⟨hr, ⟨rfl, rfl, rfl⟩, rfl, ?_, _, rfl, hrec⟩
    have ha' : w.a.val ≠ 0 := fun e => ha ((val_eq_zero _).2 e)
    exact WInv.add h r (fun r' => by simp [ha']) h.nz (fun k => by convert hent k) hlea

/-! ### Removing a row -/

/-- `remove` forgets all observations of a row. -/
theorem remove_spec (I : coll.Row R) (w : Window R) (T : Obs R) (r : R) (h : Holds w T) :
    Window.remove I w r ⦃ x => SameClock w x.2 ∧ x.2.latest = w.latest \ {r} ∧
      Holds x.2 (forget T r) ∧ Records w T w.latest x.1 (forget T r) (w.latest \ {r}) ⦄ := by
  have he : Window.remove I w r = ok
      (.Remove r (w.active r) (decide (r ∈ w.latest)) (Schedule.purge w.entering r).1
        (Schedule.purge w.leaving r).1,
       { w with active := Function.update w.active r none,
                entering := (Schedule.purge w.entering r).2,
                leaving := (Schedule.purge w.leaving r).2, latest := w.latest \ {r} }) := by
    unfold Window.remove
    simp [coll.Schedule.purge, coll.Set.remove, coll.Counts.remove, coll.dup]
    rfl
  rw [he, WP.spec_ok]
  refine ⟨⟨rfl, rfl, rfl⟩, rfl, WInv.remove h r, rfl, rfl, by simp, h.h_act r, h.nz r, ?_, ?_⟩
  · intro k
    rw [← count_rowsAt, ← h.h_ent, Multiset.coe_count]; rfl
  · intro k
    rw [← count_rowsAt, ← h.h_lea, Multiset.coe_count]; rfl

/-! ### Undoing -/

theorem undo_add_eq (I : coll.Row R) (w : Window R) (r : R) (before en le : Option U64) :
    Window.undo I w (.Add r before en le) = ok
      { w with active := if w.a = 0#u64 then Function.update w.active r before else w.active,
               entering := unpushOpt w.entering en r, leaving := unpushOpt w.leaving le r,
               latest := w.latest \ {r} } := by
  obtain ⟨a, b, now, act, ent, lea, lat⟩ := w
  unfold Window.undo unpushOpt
  by_cases ha : a = 0#u64
  · subst ha
    cases before <;> cases en <;> cases le <;>
    simp [coll.Set.remove, coll.Counts.set, coll.Counts.remove, coll.dup, coll.Schedule.unpush]
  · have ha' : ¬ a.val = 0 := fun e => ha ((val_eq_zero _).2 e)
    cases before <;> cases en <;> cases le <;>
    simp [coll.Set.remove, coll.Counts.set, coll.Counts.remove, coll.dup, coll.Schedule.unpush,
      ha, ha']

theorem undo_remove_eq (I : coll.Row R) (w : Window R) (r : R) (before : Option U64)
    (latest : Bool) (pe pl : Purged) :
    Window.undo I w (.Remove r before latest pe pl) = ok
      { w with active := match before with
                 | none => w.active
                 | some n => Function.update w.active r (some n),
               entering := Schedule.restore w.entering r pe,
               leaving := Schedule.restore w.leaving r pl,
               latest := if latest then insert r w.latest else w.latest } := by
  obtain ⟨a, b, now, act, ent, lea, lat⟩ := w
  unfold Window.undo
  cases before <;> cases latest <;>
  simp [coll.Set.insert, coll.Counts.set, coll.dup, coll.Schedule.restore]

theorem match_update {act : Counts R} {r : R} (before : Option U64)
    (h : before = none → act r = none) :
    (match (generalizing := false) before with
      | none => act
      | some n => Function.update act r (some n)) = Function.update act r before := by
  cases before with
  | some n => rfl
  | none =>
    have h₁ := Function.update_eq_self r act
    rw [h rfl] at h₁
    exact h₁.symm

/-- `undo` returns to the observations before the modification. -/
theorem undo_spec (I : coll.Row R) (w₀ w : Window R) (T T' : Obs R) (op : Op R)
    (h₀ : Holds w₀ T) (h : Holds w T') (hc : SameClock w₀ w)
    (hr : Records w₀ T w₀.latest op T' w.latest) :
    Window.undo I w op ⦃ x => Holds x T ∧ SameClock w₀ x ∧ x.latest = w₀.latest ⦄ := by
  obtain ⟨ha, hb, hn⟩ := hc
  unfold Holds at h
  rw [ha, hb, hn] at h
  cases op with
  | Add r before en le =>
    obtain ⟨rfl, hL, hrL, hbe, hbz, rfl, rfl⟩ := hr
    rw [undo_add_eq, WP.spec_ok]
    rw [hL] at h
    have hlat : w.latest \ {r} = w₀.latest := by
      rw [hL]; ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1.resolve_left h.2, fun hx => ⟨Or.inr hx, fun e => hrL (e ▸ hx)⟩⟩
    refine ⟨?_, ⟨ha, hb, hn⟩, hlat⟩
    have hent := coe_unpushOpt w.entering r
      (p := fun k => w₀.now.val + w₀.a.val = k ∧ w₀.a.val ≠ 0) (enters_iff w₀) (by
        rintro k ⟨e, hne⟩
        rw [← Multiset.mem_coe, h.h_ent, rowsAt_cons, if_pos ⟨e, by omega⟩]
        exact Multiset.mem_cons_self _ _)
    have hlea := coe_unpushOpt w.leaving r
      (p := fun k => LeavesAt (w₀.b.map fun x : U64 => x.val) k w₀.now.val) (leaves_iff w₀) (by
        intro k hk
        rw [← Multiset.mem_coe, h.h_lea, rowsAt_cons, if_pos ⟨hk, by
          obtain ⟨b', _, e⟩ := hk; omega⟩]
        exact Multiset.mem_cons_self _ _)
    unfold Holds
    dsimp only
    rw [ha, hb, hn, hlat]
    by_cases hz : w₀.a = 0#u64
    · have hz' := (val_eq_zero _).1 hz
      rw [if_pos hz]
      refine h.of_add h₀.h_latest (fun r' => ?_) (fun r' n => ?_) (fun k => by convert hent k) hlea
      · by_cases e : r' = r
        · subst e
          rw [Function.update_self, hbe, h.h_act, num_cons]
          congr 1
          refine if_congr ?_ rfl rfl
          simp [InWin, hz']
        · rw [Function.update_of_ne e, if_neg (fun h => e h.1.symm), add_zero]
      · by_cases e : r' = r
        · subst e; rw [Function.update_self]; exact hbz n
        · rw [Function.update_of_ne e]; exact h.nz r' n
    · have hz' : w₀.a.val ≠ 0 := fun e => hz ((val_eq_zero _).2 e)
      rw [if_neg hz]
      exact h.of_add h₀.h_latest (fun r' => by simp [hz']) h.nz
        (fun k => by convert hent k) hlea
  | Remove r before latest pe pl =>
    obtain ⟨rfl, hL, hl, hbe, hbz, hpe, hpl⟩ := hr
    rw [undo_remove_eq, WP.spec_ok]
    have hlat : (if latest then insert r w.latest else w.latest) = w₀.latest := by
      rw [hL]
      by_cases hm : r ∈ w₀.latest
      · rw [if_pos (hl.2 hm)]; simp [Set.insert_eq_of_mem hm]
      · rw [if_neg (fun h => hm (hl.1 h))]; simp [hm]
    refine ⟨?_, ⟨ha, hb, hn⟩, hlat⟩
    unfold Holds
    dsimp only
    rw [ha, hb, hn, hlat]
    rw [match_update before (fun hb => by
      rw [← cnt_eq_zero h.nz, h.h_act, num_forget, if_pos rfl])]
    exact h.of_remove h₀.past h₀.h_latest hbe hbz hpe hpl

/-! ### Creating and emptying a window -/

theorem new_spec (I : coll.Row R) (a : U64) (b : Option U64) (hab : ∀ b' ∈ b, a.val ≤ b'.val) :
    Window.new I a b ⦃ w => Holds w 0 ∧ w.a = a ∧ w.b = b ∧ w.now = 0#u64 ⦄ := by
  have he : Window.new I a b = ok ⟨a, b, 0#u64, (fun _ => none), (fun _ => []), (fun _ => []), ∅⟩ := by
    unfold Window.new
    simp [coll.Counts.new, coll.Schedule.new, coll.Set.new]
  have : ∀ b' ∈ b.map (fun x : U64 => x.val), a.val ≤ b' := by
    rintro b' hb'
    obtain ⟨x, hx, rfl⟩ := Option.mem_map.1 hb'
    exact hab x hx
  rw [he, WP.spec_ok]
  exact ⟨WInv.empty _ _ this _, rfl, rfl, rfl⟩

theorem clear_spec (I : coll.Row R) (w : Window R) (T : Obs R) (h : Holds w T) :
    Window.clear I w ⦃ x => Holds x 0 ∧ SameClock w x ∧ x.latest = ∅ ⦄ := by
  have he : Window.clear I w = ok
      ⟨w.a, w.b, w.now, (fun _ => none), (fun _ => []), (fun _ => []), ∅⟩ := by
    unfold Window.clear
    simp [coll.Counts.clear, coll.Schedule.clear, coll.Set.clear]
  rw [he, WP.spec_ok]
  exact ⟨WInv.empty _ _ h.le _, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem is_active_spec (I : coll.Row R) (w : Window R) (r : R) :
    Window.is_active I w r ⦃ x => x = true ↔ r ∈ rowsOf w.active ⦄ := by
  unfold Window.is_active
  cases h : w.active r <;> simp [coll.Counts.get, rowsOf, h, WP.spec_ok]

/-! ### The semantics of EF -/

/-- The active rows of a window are those that EF prescribes for a table with the
    observations `T`. -/
theorem active_rows {Voc : Paper.Vocabulary} (w : Window (List Voc.𝔻)) (T : Obs (List Voc.𝔻))
    (h : Holds w T) :
    rowsOf w.active =
      Paper.window {x | x ∈ T} w.now.val w.a.val (bound (w.b.map fun x : U64 => x.val)) := by
  rw [← active_eq_window]
  ext r
  exact h.active r

end EnfflashCore
