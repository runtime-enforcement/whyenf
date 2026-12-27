/-
  **The initial state** (`create_new`): for a program that passes the checks, `create`
  (`trusted/Ef/Engine.lean`) starts the engine on the program copied into the engine's types, with new
  tables, in the initial state of the semantics, if it returns.
-/
import Spec.OnLoaded
import Spec.Final
import Proof.LiftExists
import Proof.Engine

namespace EnfflashVerified.Gen.OnLoaded
open Named Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core Efc.Check LiftExists

variable {V : Type} [Vals V]

variable (H : Host V)

def cellsOf (r : Row V) : List V := r.val

theorem host_rows : Rowlike H.row cellsOf where
  rows := fun r => by exact ⟨_, rfl, deref_val r⟩
  inj := fun a b h => alloc.vec.Vec.ext a b h
  make := fun v => ⟨v, rfl, rfl⟩

theorem blank_sparse {t : table.Table V (Row V)} (h : Blank cellsOf t) (m : Usize) : Blank cellsOf { t with scan_max := m } :=
  ⟨⟨⟨h.ok.rows, h.ok.width, h.ok.index, h.ok.feeds, h.ok.small⟩, h.ok.window⟩, h.window, h.journal, h.changed⟩

theorem new_ok (w : Usize) : ∃ t, table.Table.new H.key H.row w = .ok t ∧ Blank cellsOf t ∧ t.width = w := by
  obtain ⟨t, ht⟩ : ∃ t, table.Table.new H.key H.row w = .ok t := by
    unfold table.Table.new
    rw [show coll.Rows.new H.row.KeyInst = .ok ∅ from rfl]
    exact ⟨_, bind_tc_ok _ _⟩
  have := blank_new H.key H.row cellsOf w
  rw [ht] at this
  exact ⟨t, ht, (ret_ok (p := fun t : table.Table V (Row V) => Blank cellsOf t ∧ t.width = w)).1 this⟩

def relW : Efc.Core.Rel → ℕ
  | .rows w _ => w
  | _ => 0

theorem newTable_ok {r : Efc.Core.Rel} (hr : relSizes r = true) : ∃ t, newTable H r = .ok t ∧ Blank cellsOf t ∧
    t.width.val = relW r := by
  cases r with
  | rows w sp =>
    obtain ⟨u, hu⟩ := usize_ex (show w < big by simpa [relSizes] using hr)
    have hv : u.val = w := by
      have h := hu
      unfold usize at h
      rw [dif_pos (show w < 2 ^ 32 by simpa [relSizes, big] using hr)] at h
      rw [← Option.some.inj h]; exact UScalar.ofNatCore_val_eq _
    obtain ⟨t, h1, h2, h3⟩ := new_ok H u
    cases sp with
    | false =>
      refine ⟨t, ?_, h2, by rw [h3]; exact hv⟩
      simp only [newTable, hu, Result.ofOption, Bool.false_eq_true, ↓reduceIte]
      exact (bind_tc_ok _ _).trans h1
    | true =>
      refine ⟨{ t with scan_max := core.num.Usize.MAX }, ?_, blank_sparse h2 _, by show t.width.val = w; rw [h3]; exact hv⟩
      simp only [newTable, hu, Result.ofOption, ↓reduceIte, table.Table.sparse]
      exact (bind_tc_ok _ _).trans (by rw [h1]; exact bind_tc_ok _ _)
  | test => obtain ⟨t, h1, h2, h3⟩ := new_ok H 0#usize; exact ⟨t, h1, h2, by rw [h3]; rfl⟩
  | check => obtain ⟨t, h1, h2, h3⟩ := new_ok H 0#usize; exact ⟨t, h1, h2, by rw [h3]; rfl⟩

theorem mapM_ok {α β : Type} {f : α → Result β} {P : α → β → Prop} : ∀ {xs : List α},
    (∀ a ∈ xs, ∃ b, f a = .ok b ∧ P a b) → ∃ ys, xs.mapM f = .ok ys ∧ List.Forall₂ P xs ys
  | [], _ => ⟨[], rfl, .nil⟩
  | a :: xs, h => by
    obtain ⟨b, h1, h2⟩ := h a List.mem_cons_self
    obtain ⟨ys, h3, h4⟩ := mapM_ok (xs := xs) fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: ys, by rw [List.mapM_cons, h1, bind_tc_ok, h3, bind_tc_ok]; rfl, .cons h2 h4⟩

theorem liftRels_ex {R : Type} {table : ℕ → table.Table V R} (table' : ℕ → enfflash_core.table.Table V R) {rels : List Efc.Core.Rel}
    {kinds : List (eval.Relation V R)} (h : liftRels table rels = some kinds) :
    ∃ kinds', liftRels table' rels = some kinds' := by
  unfold liftRels at h ⊢
  obtain ⟨ks, h1, -⟩ := mapM_ex (f := fun (x : Efc.Core.Rel × ℕ) => liftRel table' x.2 x.1)
    (l := rels.zip (List.range rels.length)) fun x hx => by
      obtain ⟨k, -, hk⟩ := forall₂_mem_left (mapM_some h) hx
      obtain ⟨r, p⟩ := x
      simp only at hk ⊢
      revert hk
      cases r with
      | rows => exact fun _ => ⟨_, rfl⟩
      | test a c => exact fun hk => ⟨k, hk⟩
      | check f => exact fun hk => ⟨k, hk⟩
  exact ⟨ks, h1⟩

/-- **The initial state.** -/
theorem create_new {l : Loaded} (hok : ok l = true) (hs : sizesOk l = true) :
    ∃ (table : ℕ → table.Table V (Row V)) (prog : engine.Program V) (kinds : List (eval.Relation V (Row V)))
      (ws : List (U32 × U64 × Option U64)), EngineOf table l prog kinds ws ∧
      ∀ S : Sem V, AggArity S l → Ret (create H l) fun r => r.1 = prog ∧
        StateIs (setupOf S cellsOf l prog kinds ws) 0 0 0 ⟨fun _ => ∅, ∅⟩ r.2 := by
  obtain ⟨table0, prog, kinds0, ws, ⟨hp, hk0, hw⟩, -, -, windows, -, hwin⟩ :=
    engineOf_exists H.key H.row cellsOf hok hs
  have hrel : ∀ r ∈ l.rels, relSizes r = true := by
    simp only [sizesOk, Bool.and_eq_true, List.all_eq_true] at hs
    exact hs.1.1.1.1.2
  obtain ⟨tables, ht, hT⟩ := mapM_ok (f := newTable H) fun r hr => newTable_ok H (hrel r hr)
  obtain ⟨t0, ht0, -⟩ := newTable_ok H (r := .check 0) rfl
  obtain ⟨kinds, hk⟩ := liftRels_ex (fun p => tables.getD p t0) hk0
  have hbl : ∀ p < l.rels.length, Blank cellsOf (tables.getD p t0) ∧
      (tables.getD p t0).width.val = (width l.rels p).getD 0 := by
    intro p hlt
    have hlt' : p < tables.length := by rw [← hT.length_eq]; exact hlt
    have := List.forall₂_iff_get.1 hT |>.2 p hlt hlt'
    simp only [List.get_eq_getElem] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
    refine ⟨this.1, this.2.trans ?_⟩
    unfold width; rw [List.getElem?_eq_getElem hlt]
    cases l.rels[p] <;> rfl
  refine ⟨fun p => tables.getD p t0, prog, kinds, ws, ⟨hp, hk, hw⟩, fun S hA => ?_⟩
  unfold create
  refine rgo ht ?_
  refine rgo ht0 ?_
  refine rgo (x := prog) (by rw [hp]; rfl) ?_
  cases hv : vec kinds with
  | none => simp only [hk, Option.bind_eq_bind, Option.bind_some, hv, Result.ofOption]; exact Ret.bind (p := fun _ => False) ret_fail fun _ h => h.elim
  | some vk =>
  refine rgo (x := vk) (by simp only [hk, Option.bind_eq_bind, Option.bind_some, hv, Result.ofOption]) ?_
  cases hv' : vec ws with
  | none => simp only [hw, Option.bind_eq_bind, Option.bind_some, hv', Result.ofOption]; exact Ret.bind (p := fun _ => False) ret_fail fun _ h => h.elim
  | some vw =>
  refine rgo (x := vw) (by simp only [hw, Option.bind_eq_bind, Option.bind_some, hv', Result.ofOption]) ?_
  have hvk := vec_some hv
  have hvw := vec_some hv'
  refine Ret.bind (new_spec' H.key H.row (G := setupOf S cellsOf l prog kinds ws) (windows := vw)
    (host_rows H) (good S cellsOf (fun p => tables.getD p t0) hok hA hp hk ws)
    (by rw [hvw]; exact windowsAre S cellsOf hok hp hw) vk (by rw [hvk]; exact sameKinds_refl kinds) ?_) fun e he => ret_ok.2 ⟨rfl, he⟩
  intro p t hpt
  rw [hvk] at hpt
  rcases liftRels_get hk p.val with ⟨_, h2⟩ | ⟨r, k, h1, h2, h3⟩
  · rw [h2] at hpt; cases hpt
  · rw [h2] at hpt; cases hpt
    cases r with
    | rows w sp =>
      simp only [liftRel, Option.some.injEq] at h3
      cases h3
      exact hbl p.val (List.getElem?_eq_some_iff.1 h1).1
    | test => simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
              obtain ⟨_, _, _, _, he⟩ := h3; cases he
    | check => simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
               obtain ⟨_, _, he⟩ := h3; cases he

end EnfflashVerified.Gen.OnLoaded
