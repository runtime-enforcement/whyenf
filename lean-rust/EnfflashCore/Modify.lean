/-
  Adding and removing rows, and undoing it.
-/
import EnfflashCore.Proofs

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
  · subst e; simp [← Multiset.coe_add, Multiset.add_comm]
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

end EnfflashCore
