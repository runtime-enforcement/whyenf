/-
  **The start needs no number and no size that the machine does not have** (`start_fits`). `Fits m p`: what `m` returns
  satisfies `p`, and `m` does not fail because a number or a size is too large. (It may fail in another way or run forever:
  that this does not happen is proved elsewhere, with `Ret`.)
-/
import EnfflashCore.EnforcerNew
import Proof.Named.Monotone
import Proof.Named.Bytes.Tables

namespace EnfflashVerified.Size
open Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore

/-- What `m` returns satisfies `p`, and it does not fail because of a size. -/
def Fits {α : Type} (m : Result α) (p : α → Prop) : Prop := (∀ x, m = ok x → p x) ∧ ∀ e, m = .fail e → ¬ Stop e

theorem fits_ok {α : Type} {x : α} {p : α → Prop} (h : p x) : Fits (ok x) p :=
  ⟨fun y hy => by cases Result.ok_injective hy; exact h, fun e he => by simp at he⟩

theorem fits_fail {α : Type} {e : Error} {p : α → Prop} (h : ¬ Stop e) : Fits (.fail e) p :=
  ⟨fun y hy => by simp at hy, fun e' he => by cases Result.fail_injective he; exact h⟩

theorem Fits.mono {α : Type} {m : Result α} {p q : α → Prop} (h : Fits m p) (hpq : ∀ x, p x → q x) : Fits m q :=
  ⟨fun x hx => hpq x (h.1 x hx), h.2⟩

theorem Fits.sbind {α β : Type} {m : Result α} {k : α → Result β} {p : α → Prop} {q : β → Prop} (h : Fits m p)
    (hk : ∀ x, p x → Fits (k x) q) : Fits (Std.bind m k) q := by
  rcases HostMono.res_cases m with ⟨x, hx⟩ | ⟨e, he⟩ | hd
  · have := hk x (h.1 x hx)
    rw [hx, bind_ok]; exact this
  · rw [he, Std.bind_fail]; exact fits_fail (h.2 e he)
  · rw [hd, Std.bind_div]; exact ⟨fun x hx => by simp at hx, fun e he => by simp at he⟩

theorem Fits.bind {α β : Type} {m : Result α} {k : α → Result β} {p : α → Prop} {q : β → Prop} (h : Fits m p)
    (hk : ∀ x, p x → Fits (k x) q) : Fits (do let x ← m; k x) q := h.sbind hk

theorem fgo {α β : Type} {m : Result α} {x : α} {k : α → Result β} {p : β → Prop} (hm : m = ok x) (h : Fits (k x) p) :
    Fits (do let y ← m; k y) p := by subst hm; rw [bind_ok]; exact h

theorem fits_if {β : Type} {c : Prop} [Decidable c] {m m' : Result β} {p : β → Prop} (h : c → Fits m p) (h' : ¬ c → Fits m' p) :
    Fits (if c then m else m') p := by by_cases hc : c <;> simp only [hc, if_true, if_false] <;> [exact h hc; exact h' hc]

theorem Fits.loop {α β : Type} {body : α → Result (ControlFlow α β)} (inv : α → Prop) (μ : α → ℕ) (post : β → Prop)
    (hb : ∀ x, inv x → Fits (body x) fun r => match r with
      | .done y => post y
      | .cont x' => inv x' ∧ μ x' < μ x)
    {x : α} (hx : inv x) : Fits (Std.loop body x) post := by
  generalize hn : μ x = n
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rw [Std.loop.eq_1]
    refine (hb x hx).sbind ?_
    intro r hr
    cases r with
    | cont x' => exact ih _ hr.2 hr.1 rfl
    | done z => exact fits_ok hr

/-! ### The basic operations -/

theorem fits_push {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    Fits (alloc.vec.Vec.push v x) fun v' => v'.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · exact fits_ok (by simp)
  · rename_i hn; exact absurd (by simp; scalar_tac) hn

theorem fits_insert {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α) (h : v.val.length < Usize.max) :
    Fits (alloc.vec.Vec.insert v i x) fun v' => v'.val.length ≤ v.val.length + 1 := by
  unfold alloc.vec.Vec.insert
  split
  · exact fits_ok (by simpa using List.length_insertIdx_le_succ)
  · exact fits_fail (fun h => h)

theorem fits_index {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    Fits (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i) fun _ => i.val < v.val.length := by
  by_cases h : i.val < v.val.length
  · rw [index_eq v i h]; exact fits_ok h
  · have : v.val[i.val]? = none := List.getElem?_eq_none (by omega)
    have e : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .fail .arrayOutOfBounds := by
      rw [alloc.vec.Vec.index_slice_index]
      unfold alloc.vec.Vec.index_usize
      simp [this]
    rw [e]; exact fits_fail (fun h => h)

theorem fits_sidx {α : Type} (v : Slice α) (i : Usize) : Fits (Slice.index_usize v i) fun _ => i.val < v.val.length := by
  unfold Slice.index_usize
  split
  · exact fits_fail (fun h => h)
  · rename_i x h
    exact fits_ok (List.getElem?_eq_some_iff.1 h).1

theorem fits_index_mut {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    Fits (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i) fun x => ∀ y, (x.2 y).val.length = v.val.length := by
  by_cases h : i.val < v.val.length
  · rw [index_mut_eq v i h]; exact fits_ok fun y => by simp
  · have : v.val[i.val]? = none := List.getElem?_eq_none (by omega)
    have e : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .fail .arrayOutOfBounds := by
      rw [alloc.vec.Vec.index_mut_slice_index]
      unfold alloc.vec.Vec.index_mut_usize alloc.vec.Vec.index_usize
      simp [this]
    rw [e]; exact fits_fail (fun h => h)

unseal Result in
theorem ex_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ x, m = ok x ∧ p x := by
  refine Aeneas.Data.Coinductive.DWP.induction (θ := WP.effectWP) (P := fun m _ => ∃ x, m = ok x ∧ p x) ?_ ?_ h
  · intro x _ hx; exact ⟨x, rfl, hx⟩
  · intro e k _ hk; cases e; exact hk.elim

theorem fits_succ (i : Usize) (h : i.val < Usize.max) : Fits (i + 1#usize) fun j => j.val = i.val + 1 := by
  obtain ⟨j, hj, h'⟩ := ex_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by simpa using h))
  rw [hj]; exact fits_ok (by simpa using h')

/-- A loop that counts to the length of a vector or slice. -/
theorem fits_count {β : Type} {body : Usize → Result (ControlFlow Usize β)} (n : ℕ)
    (hb : ∀ i : Usize, i.val ≤ n → Fits (body i) fun r => match r with
      | .done _ => True
      | .cont j => j.val = i.val + 1 ∧ j.val ≤ n)
    : Fits (Std.loop body 0#usize) fun _ => True :=
  Fits.loop (fun i => i.val ≤ n) (fun i => n - i.val) _ (fun i hi => (hb i hi).mono fun r hr => by
    cases r with
    | done _ => trivial
    | cont j => dsimp only at hr ⊢; exact ⟨hr.2, by omega⟩) (by simp)

/-! ### The names of the enforcer -/

theorem slen' {α : Type} (s : Slice α) (i : Usize) : i < Slice.len s ↔ i.val < s.val.length := by
  rw [UScalar.lt_equiv]; simp [Slice.len]

theorem fits_compare (a b : Slice U8) : Fits (enforcer.compare a b) fun _ => True := by
  unfold enforcer.compare enforcer.compare_loop
  refine fits_count a.val.length fun i _ => ?_
  have hm := a.property
  unfold enforcer.compare_loop.body
  refine fits_if (fun h => ?_) fun _ => fits_if (fun _ => fits_ok trivial) fun _ => fits_if (fun _ => fits_ok trivial) fun _ => fits_ok trivial
  have h := (slen' a i).1 h
  refine fits_if (fun h => ?_) fun _ => fits_if (fun _ => fits_ok trivial) fun _ => fits_if (fun _ => fits_ok trivial) fun _ => fits_ok trivial
  refine (fits_sidx a i).bind fun _ _ => (fits_sidx b i).bind fun _ _ => ?_
  refine fits_if (fun _ => fits_ok trivial) fun _ => fits_if (fun _ => fits_ok trivial) fun _ => ?_
  exact (fits_succ i (by omega)).bind fun j hj => fits_ok ⟨hj, by omega⟩

theorem fits_equal (a b : Slice U8) : Fits (enforcer.equal a b) fun _ => True := by
  unfold enforcer.equal
  refine (fits_compare a b).bind fun o _ => ?_
  cases o <;> exact fits_ok trivial

theorem fits_starts (n p : Slice U8) : Fits (enforcer.starts n p) fun _ => True := by
  unfold enforcer.starts enforcer.starts_loop
  refine fits_if (fun _ => fits_ok trivial) fun _ => fits_count p.val.length fun i _ => ?_
  have hm := p.property
  unfold enforcer.starts_loop.body
  refine fits_if (fun h => ?_) fun _ => fits_ok trivial
  have h := (slen' p i).1 h
  refine (fits_sidx n i).bind fun _ _ => (fits_sidx p i).bind fun _ _ => fits_if (fun _ => fits_ok trivial) fun _ => ?_
  exact (fits_succ i (by omega)).bind fun j hj => fits_ok ⟨hj, by omega⟩

theorem fits_hidden (n : Slice U8) : Fits (enforcer.hidden n) fun _ => True := by
  unfold enforcer.hidden
  exact fgo rfl ((fits_starts _ _).bind fun b _ => fits_if (fun _ => fits_ok trivial) fun _ => fgo rfl (fits_starts _ _))

theorem fits_text (s : Slice U8) : Fits (enforcer.text s) fun _ => True := by
  have hm := s.property
  unfold enforcer.text enforcer.text_loop
  refine Fits.loop (fun x => x.2.val ≤ s.val.length ∧ x.1.val.length = x.2.val) (fun x => s.val.length - x.2.val) _ ?_ ⟨by simp, by simp⟩
  rintro ⟨v, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold enforcer.text_loop.body
  refine fits_if (fun h => ?_) fun _ => fits_ok trivial
  have h := (slen' s i).1 h
  refine (fits_sidx s i).bind fun _ _ => (fits_push _ _ (by omega)).bind fun v' hv' => (fits_succ i (by omega)).bind fun j hj => fits_ok ?_
  dsimp only; omega

theorem fits_number (names : alloc.vec.Vec (alloc.vec.Vec U8)) (n : Slice U8) : Fits (enforcer.number names n) fun _ => True := by
  have hm := names.property
  unfold enforcer.number enforcer.number_loop
  refine fits_count names.val.length fun i _ => ?_
  unfold enforcer.number_loop.body
  refine fits_if (fun h => ?_) fun _ => fits_ok trivial
  have h := (lt_len _ i).1 h
  refine (fits_index names i).bind fun _ _ => (fits_equal _ _).bind fun b _ => fits_if (fun _ => fgo rfl (fits_ok trivial)) fun _ => ?_
  exact (fits_succ i (by omega)).bind fun j hj => fits_ok ⟨hj, by omega⟩

/-- The names with their inputs. -/
abbrev Inputs := alloc.vec.Vec (alloc.vec.Vec U8 × enforcer.Input)

theorem fits_search (l : Inputs) (n : Slice U8) : Fits (enforcer.search l n) fun _ => True := by
  have hm := l.property
  unfold enforcer.search enforcer.search_loop
  refine Fits.loop (fun x => x.2.val ≤ l.val.length) (fun x => x.2.val - x.1.val) _ ?_ (by simp)
  rintro ⟨lo, hi⟩ h1
  dsimp only at h1
  unfold enforcer.search_loop.body
  refine fits_if (fun h => ?_) fun _ => fits_ok trivial
  have h : lo.val < hi.val := by scalar_tac
  obtain ⟨a, ha, ha'⟩ := ex_of_spec (UScalar.sub_spec (x := hi) (y := lo) h.le)
  obtain ⟨b, hb, hb'⟩ := UScalar.div_spec a (y := 2#usize) (by simp)
  have hb' : b.val = a.val / 2 := by simpa using hb'
  obtain ⟨m, hm1, hm'⟩ := ex_of_spec (Usize.add_spec (x := lo) (y := b) (by omega))
  refine fgo ha (fgo hb (fgo hm1 ?_))
  refine (fits_index l m).bind fun ⟨v, _⟩ _ => (fits_compare _ _).bind fun o _ => ?_
  cases o with
  | Less =>
    refine (fits_succ m (by omega)).bind fun j hj => fits_ok ?_
    dsimp only; omega
  | Equal => exact fits_ok trivial
  | Greater => refine fits_ok ?_; dsimp only; omega

theorem fits_set (l : Inputs) (n : alloc.vec.Vec U8) (x : enforcer.Input) (h : l.val.length < Usize.max) :
    Fits (enforcer.set l n x) fun l' => l'.val.length ≤ l.val.length + 1 := by
  unfold enforcer.set
  refine (fits_search _ _).bind fun ⟨found, i⟩ _ => fits_if (fun _ => ?_) fun _ => fits_if (fun _ => ?_) fun _ => ?_
  · exact (fits_index_mut l i).bind fun ⟨⟨v, _⟩, back⟩ hb => fits_ok (by have := hb (v, x); dsimp only at this ⊢; omega)
  · exact (fits_text _).bind fun v _ => (fits_push _ _ h).mono fun _ h => h.le
  · exact (fits_text _).bind fun v _ => fits_insert _ _ _ h

section
variable {V R : Type} (K : coll.Key V) (C : load.Constant V) (I : coll.Tuple R V)

/-- **The enforcer from the tables.** -/
theorem fits_new (p : engine.Program V) (e : engine.Engine V R) (t : load.Tables) (log : Bool)
    (h : t.names.val.length + t.declared.val.length + 4 ≤ Usize.max) : Fits (enforcer.Enforcer.new K C I p e t log) fun _ => True := by
  unfold enforcer.Enforcer.new
  refine Fits.bind (p := fun _ => True) (fits_if (fun _ => fits_ok trivial) fun _ => fits_ok trivial) fun _ _ => ?_
  refine Fits.bind (p := fun n => n.val.length = t.names.val.length) ?_ fun names hn => ?_
  · unfold enforcer.Enforcer.new_loop0
    refine Fits.loop (fun x => x.2.val ≤ t.names.val.length ∧ x.1.val.length = x.2.val) (fun x => t.names.val.length - x.2.val) _ ?_ ⟨by simp, by simp⟩
    rintro ⟨v, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    unfold enforcer.Enforcer.new_loop0.body
    refine fits_if (fun h => ?_) fun h => fits_ok ?_
    · have h := (lt_len _ i).1 h
      refine (fits_index _ i).bind fun _ _ => (fits_text _).bind fun _ _ => (fits_push _ _ (by omega)).bind fun v' hv' =>
        (fits_succ i (by omega)).bind fun j hj => fits_ok ?_
      dsimp only; omega
    · have h := (lt_len _ i).not.1 h
      dsimp only; omega
  refine Fits.bind (p := fun x => x.2.2.val.length ≤ t.names.val.length) ?_ fun ⟨hid, seen, inputs⟩ h1 => ?_
  · unfold enforcer.Enforcer.new_loop1
    refine Fits.loop (fun x : alloc.vec.Vec Bool × alloc.vec.Vec Bool × Inputs × Usize => x.2.2.2.val ≤ names.val.length ∧
        x.1.val.length = x.2.2.2.val ∧ x.2.1.val.length = x.2.2.2.val ∧ x.2.2.1.val.length ≤ x.2.2.2.val)
      (fun x => names.val.length - x.2.2.2.val) _ ?_ ⟨by simp, by simp, by simp, by simp⟩
    rintro ⟨a, b, l, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    unfold enforcer.Enforcer.new_loop1.body
    refine fits_if (fun h => ?_) fun h => fits_ok (by dsimp only; omega)
    have h := (lt_len _ i).1 h
    refine (fits_index _ i).bind fun _ _ => (fits_hidden _).bind fun _ _ => (fits_push _ _ (by omega)).bind fun a' ha' =>
      (fits_push _ _ (by omega)).bind fun b' hb' => (fits_set _ _ _ (by omega)).bind fun l' hl' => (fits_succ i (by omega)).bind fun j hj => fits_ok ?_
    dsimp only; omega
  dsimp only at h1 ⊢
  refine fgo rfl ((fits_text _).bind fun tp _ => fgo rfl ((fits_text _).bind fun ts _ => fgo rfl ((fits_text _).bind fun tick _ =>
    fgo rfl ((fits_text _).bind fun otp _ => ?_))))
  refine Fits.bind (p := fun l => l.val.length ≤ t.names.val.length + t.declared.val.length) ?_ fun l1 h2 => ?_
  · unfold enforcer.Enforcer.new_loop2
    refine Fits.loop (fun x => x.2.val ≤ t.declared.val.length ∧ x.1.val.length ≤ t.names.val.length + x.2.val)
      (fun x => t.declared.val.length - x.2.val) _ ?_ ⟨by simp, by simpa using h1⟩
    rintro ⟨l, i⟩ ⟨h3, h4⟩
    dsimp only at h3 h4
    unfold enforcer.Enforcer.new_loop2.body
    refine fits_if (fun h => ?_) fun h => fits_ok (by dsimp only; omega)
    have h := (lt_len _ i).1 h
    refine (fits_index _ i).bind fun ⟨n, k⟩ _ => (fits_equal _ _).bind fun _ _ => ?_
    refine Fits.bind (p := fun l' => l'.val.length ≤ l.val.length + 1) ?_ fun l' hl' => (fits_succ i (by omega)).bind fun j hj => fits_ok (by dsimp only; omega)
    refine fits_if (fun _ => fits_ok (by omega)) fun _ => (fits_equal _ _).bind fun _ _ => ?_
    refine fits_if (fun _ => fits_ok (by omega)) fun _ => (fits_equal _ _).bind fun _ _ => ?_
    refine fits_if (fun _ => fits_ok (by omega)) fun _ => (fits_equal _ _).bind fun _ _ => ?_
    exact fits_if (fun _ => fits_ok (by omega)) fun _ => (fits_number _ _).bind fun _ _ => fits_set _ _ _ (by omega)
  refine (fits_number _ _).bind fun _ _ => (fits_set _ _ _ (by omega)).bind fun l2 h3 => ?_
  refine (fits_number _ _).bind fun _ _ => (fits_set _ _ _ (by omega)).bind fun l3 h4 => ?_
  refine (fits_number _ _).bind fun _ _ => (fits_set _ _ _ (by omega)).bind fun l4 h5 => ?_
  refine (fits_set _ _ _ (by omega)).bind fun l5 _ => ?_
  have hb : ∀ (b : Bool) (v : alloc.vec.Vec U8), Fits (if b then enforcer.number names (alloc.vec.Vec.deref v) else ok none) fun _ => True :=
    fun b v => fits_if (fun _ => fits_number _ _) fun _ => fits_ok trivial
  exact (hb _ _).bind fun _ _ => (hb _ _).bind fun _ _ => (hb _ _).bind fun _ _ => fits_ok trivial

/-! ### The engine -/

theorem fits_has_var (xs : alloc.vec.Vec U32) (x : U32) : Fits (engine.has_var xs x) fun _ => True := by
  have hm := xs.property
  unfold engine.has_var engine.has_var_loop
  refine fits_count xs.val.length fun i _ => ?_
  unfold engine.has_var_loop.body
  refine fits_if (fun h => ?_) fun _ => fits_ok trivial
  have h := (lt_len _ i).1 h
  refine (fits_index _ i).bind fun _ _ => fits_if (fun _ => fits_ok trivial) fun _ => ?_
  exact (fits_succ i (by omega)).bind fun j hj => fits_ok ⟨hj, by omega⟩

theorem fits_distinct (args : alloc.vec.Vec (eval.Arg V)) : Fits (engine.distinct_vars args) fun _ => True := by
  have hm := args.property
  unfold engine.distinct_vars engine.distinct_vars_loop
  refine Fits.loop (fun x => x.2.val ≤ args.val.length ∧ x.1.val.length = x.2.val) (fun x => args.val.length - x.2.val) _ ?_ ⟨by simp, by simp⟩
  rintro ⟨v, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold engine.distinct_vars_loop.body
  refine fits_if (fun h => ?_) fun _ => fits_ok trivial
  have h := (lt_len _ i).1 h
  refine (fits_index _ i).bind fun a _ => ?_
  cases a with
  | Val _ => exact fits_ok trivial
  | Var x =>
    refine (fits_has_var _ _).bind fun _ _ => fits_if (fun _ => fits_ok trivial) fun _ => (fits_push _ _ (by omega)).bind fun v' hv' =>
      (fits_succ i (by omega)).bind fun j hj => fits_ok ?_
    dsimp only; omega

theorem fits_live_source (rels : alloc.vec.Vec (eval.Relation V R)) (d : engine.Def V) : Fits (engine.live_source K I rels d) fun _ => True := by
  unfold engine.live_source
  cases d with
  | Table _ _ _ _ => exact fits_ok trivial
  | Lagged _ _ _ _ _ => exact fits_ok trivial
  | Let _ _ _ => exact fits_ok trivial
  | Agg _ _ _ _ _ body =>
    refine fits_if (fun _ => fits_ok trivial) fun _ => (fits_index _ _).bind fun _ _ => fits_if (fun _ => fits_ok trivial) fun _ => ?_
    refine Fits.bind (p := fun _ => True) (by cases body.filter <;> exact fits_ok trivial) fun _ _ => fits_if (fun _ => ?_) fun _ => fits_ok trivial
    refine (fits_index _ _).bind fun _ _ => (fits_index _ _).bind fun a _ => ?_
    cases a with
    | Eq _ _ => exact fits_ok trivial
    | Pred p args =>
      refine fgo rfl ((fits_index _ _).bind fun r _ => ?_)
      cases r with
      | Test _ _ => exact fits_ok trivial
      | Check _ => exact fits_ok trivial
      | Rows t =>
        refine fgo rfl (fits_if (fun _ => fits_ok trivial) fun _ => (fits_distinct _).bind fun o _ => ?_)
        cases o <;> exact fits_ok trivial

theorem fits_table_mut (rels : alloc.vec.Vec (eval.Relation V R)) (p : U32) :
    Fits (engine.table_mut rels p) fun _ => True := by
  unfold engine.table_mut
  refine fgo rfl ((fits_index_mut _ _).bind fun ⟨r, back⟩ _ => ?_)
  cases r with
  | Rows _ => exact fits_ok trivial
  | Test _ _ => exact fits_fail (fun h => h)
  | Check _ => exact fits_fail (fun h => h)

theorem set_window_ok (t : table.Table V R) (a : U64) (b : Option U64) : ∃ t', table.Table.set_window K I t a b = ok t' := by
  unfold table.Table.set_window window.Window.new
  simp [coll.Counts.new, coll.Schedule.new, coll.Set.new]

/-- **The engine from the program.** -/
theorem fits_engine (prog : engine.Program V) (rels : alloc.vec.Vec (eval.Relation V R)) (ws : alloc.vec.Vec (U32 × U64 × Option U64)) :
    Fits (engine.Engine.new K I prog rels ws) fun _ => True := by
  unfold engine.Engine.new
  refine Fits.bind (p := fun _ => True) ?_ fun rels1 _ => ?_
  · have hm := ws.property
    unfold engine.Engine.new_loop0
    refine Fits.loop (fun x => x.2.val ≤ ws.val.length) (fun x => ws.val.length - x.2.val) _ ?_ (by simp)
    rintro ⟨r, i⟩ h1
    dsimp only at h1
    unfold engine.Engine.new_loop0.body
    refine fits_if (fun h => ?_) fun _ => fits_ok trivial
    have h := (lt_len _ i).1 h
    refine (fits_index _ i).bind fun ⟨p, a, b⟩ _ => (fits_table_mut _ _).bind fun ⟨t, back⟩ _ => ?_
    obtain ⟨t', ht⟩ := set_window_ok K I t a b
    refine fgo ht ((fits_succ i (by omega)).bind fun j hj => fits_ok ?_)
    dsimp only; omega
  have grow : ∀ {α : Type} (n : Usize) {body : alloc.vec.Vec α → Result (ControlFlow (alloc.vec.Vec α) (alloc.vec.Vec α))},
      (∀ out, out.val.length ≤ n.val → Fits (body out) fun r => match r with
        | .done _ => True
        | .cont out' => out'.val.length = out.val.length + 1 ∧ out'.val.length ≤ n.val) →
      Fits (Std.loop body (alloc.vec.Vec.new α)) fun _ => True := fun {_} n {body} hb =>
    Fits.loop (fun x => x.val.length ≤ n.val) (fun x => n.val - x.val.length) _ (fun x hx => (hb x hx).mono fun r hr => by
      cases r with
      | done _ => trivial
      | cont j => dsimp only at hr ⊢; exact ⟨hr.2, by omega⟩) (by simp)
  have hlt : ∀ {α : Type} (out : alloc.vec.Vec α) (n : Usize), alloc.vec.Vec.len out < n → out.val.length < n.val := fun out n h => by scalar_tac
  have hmax : ∀ n : Usize, n.val ≤ Usize.max := fun n => by scalar_tac
  refine Fits.bind (p := fun _ => True) ?_ fun live _ => ?_
  · unfold engine.Engine.new_loop1
    refine grow (alloc.vec.Vec.len prog.defs) fun out _ => ?_
    unfold engine.Engine.new_loop1.body
    refine fits_if (fun h => ?_) fun _ => fits_ok trivial
    have h := hlt _ _ h
    have := hmax (alloc.vec.Vec.len prog.defs)
    refine (fits_index _ _).bind fun d _ => (fits_live_source K I _ _).bind fun o _ => ?_
    refine Fits.bind (p := fun _ => True) ?_ fun l _ => (fits_push _ _ (by omega)).bind fun o' ho' => fits_ok ⟨ho', by omega⟩
    cases o with
    | none => exact fits_ok trivial
    | some p => exact fgo (x := _) rfl (fgo (x := _) rfl (fgo (x := _) rfl (fits_ok trivial)))
  refine Fits.bind (p := fun _ => True) ?_ fun _ _ => Fits.bind (p := fun _ => True) ?_ fun _ _ => Fits.bind (p := fun _ => True) ?_ fun _ _ =>
    fgo (x := _) rfl (fits_ok trivial)
  · unfold engine.no_rows engine.no_rows_loop
    refine grow (alloc.vec.Vec.len rels1) fun out _ => ?_
    unfold engine.no_rows_loop.body
    refine fits_if (fun h => ?_) fun _ => fits_ok trivial
    have h := hlt _ _ h
    have := hmax (alloc.vec.Vec.len rels1)
    exact fgo (x := _) rfl ((fits_push _ _ (by omega)).bind fun o' ho' => fits_ok ⟨ho', by omega⟩)
  · unfold engine.all_true engine.all_true_loop
    refine grow (alloc.vec.Vec.len prog.defs) fun out _ => ?_
    unfold engine.all_true_loop.body
    refine fits_if (fun h => ?_) fun _ => fits_ok trivial
    have h := hlt _ _ h
    have := hmax (alloc.vec.Vec.len prog.defs)
    exact (fits_push _ _ (by omega)).bind fun o' ho' => fits_ok ⟨ho', by omega⟩
  · unfold engine.never engine.never_loop
    refine grow (alloc.vec.Vec.len prog.defs) fun out _ => ?_
    unfold engine.never_loop.body
    refine fits_if (fun h => ?_) fun _ => fits_ok trivial
    have h := hlt _ _ h
    have := hmax (alloc.vec.Vec.len prog.defs)
    exact (fits_push _ _ (by omega)).bind fun o' ho' => fits_ok ⟨ho', by omega⟩

end

/-- A call that ends, and does not fail because of a size, returns. -/
theorem returns {α : Type} {m : Result α} {p q : α → Prop} (h : Ret m p) (h' : Fits m q) : ∃ x, m = ok x ∧ p x := by
  rcases ret_iff.1 h with h | ⟨e, he, hs⟩
  · exact h
  · exact absurd hs (h'.2 e he)

/-! ### The start from the compiler's bytes -/

open Gen Named Efc LiftExists

theorem list_len {α : Type} (enc : α → List UInt8) (k : ℕ) (h : ∀ x, k ≤ (enc x).length) : ∀ xs : List α, (k + 1) * xs.length + 1 ≤ (Efc.Bytes.list enc xs).length
  | [] => by simp [Efc.Bytes.list]
  | a :: xs => by
    have := list_len enc k h xs
    have := h a
    simp only [Efc.Bytes.list, List.length_cons, List.length_append]
    rw [Nat.mul_succ]; omega

theorem str_len (s : String) : 1 ≤ (Efc.Bytes.str s).length := by
  have := list_len (fun b : UInt8 => [b]) 1 (fun _ => le_rfl) s.toByteArray.data.toList
  unfold Efc.Bytes.str; omega

theorem nat_len (k n : ℕ) : 1 ≤ (Efc.Bytes.nat k n).length := by unfold Efc.Bytes.nat; split <;> simp

/-- The names and the declarations are read from at least one byte each. -/
theorem tables_len {sg : Sig} {l : Core.Loaded} (h : (Encode.compiled sg l).tables.length < 2 ^ 32) :
    (Encode.compiled sg l).names.length + (Encode.compiled sg l).declared.length + 4 ≤ Usize.max := by
  have h1 := list_len Efc.Bytes.str 1 str_len (Encode.compiled sg l).names
  have h2 := list_len (fun x : String × Nat => Efc.Bytes.str x.1 ++ Efc.Bytes.nat 4 x.2) 1 (fun x => by
    rw [List.length_append]; have := str_len x.1; omega) (Encode.compiled sg l).declared
  have e : (Encode.compiled sg l).tables = Efc.Bytes.list Efc.Bytes.str (Encode.compiled sg l).names ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++
      Efc.Bytes.list (fun x : String × Nat => Efc.Bytes.str x.1 ++ Efc.Bytes.nat 4 x.2) (Encode.compiled sg l).declared)))))) := rfl
  rw [e] at h
  simp only [List.length_append] at h
  have hb : ∀ b, 1 ≤ (Efc.Bytes.bool b).length := by intro b; cases b <;> decide
  have := hb (Encode.compiled sg l).builtins.1
  have := hb (Encode.compiled sg l).builtins.2.1
  have := hb (Encode.compiled sg l).builtins.2.2
  have h32 : 2 ^ 32 ≤ Usize.max + 1 := by
    have : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits]
    have := pow32_le_usize
    omega
  simp only [Encode.compiled] at *
  omega

variable {V : Type} [Vals V]

/-- The program block gives the engine of one call of `Engine.new`. -/
theorem create_form (H : Host V) (hf : ConstOk H.const) {l : Core.Loaded} {c : Core.Compiled} (hc : c.program = Encode.program l) (hok : Check.ok l = true) (hs : sizesOk l = true)
    (hv : Efc.Fits.loaded l = true) (hb : Bytes.small (Encode.program l) = true) :
    ∃ prog rels ws, Gen.create H c = (do let e ← engine.Engine.new H.key H.row prog rels ws; ok (prog, e)) := by
  obtain ⟨table0, prog, kinds0, ws, ⟨hp, hk0, hw⟩, -, vk0, windows, hvk, hwin⟩ :=
    engineOf_exists H.key H.row OnLoaded.cellsOf hok hs
  have hrel : ∀ r ∈ l.rels, relSizes r = true := by
    simp only [sizesOk, Bool.and_eq_true, List.all_eq_true] at hs
    exact hs.1.1.1.1.2
  obtain ⟨tables, ht, -⟩ := OnLoaded.mapM_ok (f := OnLoaded.newTable H) fun r hr => OnLoaded.newTable_ok H (hrel r hr)
  obtain ⟨t0, ht0, -⟩ := OnLoaded.newTable_ok H (r := .check 0) rfl
  obtain ⟨kinds, hk⟩ := OnLoaded.liftRels_ex (fun p => tables.getD p t0) hk0
  have len : kinds.length = kinds0.length := by
    have h1 := (mapM_some hk).length_eq
    have h2 := (mapM_some hk0).length_eq
    omega
  have hkl : kinds.length ≤ Usize.max := by rw [len, ← hvk]; exact vk0.property
  have hwl : ws.length ≤ Usize.max := by rw [← hwin]; exact windows.property
  obtain ⟨v, e, hsl⟩ := Bytes.vecOf_small hb
  refine ⟨prog, .from kinds hkl, .from ws hwl, ?_⟩
  unfold Gen.create
  rw [hc]
  refine Bytes.go e ?_
  rw [Bytes.load_program H hf hv hsl ht hp (rels := .from kinds hkl) (ws := .from ws hwl) (by rw [hk]; exact dif_pos hkl) (by rw [hw]; exact dif_pos hwl)]
  rcases HostMono.res_cases (engine.Engine.new H.key H.row prog (.from kinds hkl) (.from ws hwl)) with ⟨a, h⟩ | ⟨a, h⟩ | h <;> rw [h] <;> simp [Result.ofOption]

/-- **The start.** -/
theorem start_fits (H : Host V) (hf : ConstOk H.const) {sg : Sig} {l : Core.Loaded} (hok : Check.ok l = true) (hs : sizesOk l = true)
    (hv : Efc.Fits.loaded l = true) (hb : Bytes.small (Encode.program l) = true) (ht : (Encode.compiled sg l).tables.length < 2 ^ 32)
    {v : alloc.vec.Vec U8} {t : load.Tables} (h1 : vecOf (bytes (Encode.compiled sg l).tables) = ok v) (h2 : load.tables v.slice = ok (some t))
    (h3 : Same t (Encode.compiled sg l)) (log : Bool) : Fits (Gen.start H (Encode.compiled sg l) log) fun _ => True := by
  obtain ⟨prog, rels, ws, hc⟩ := create_form H hf (c := Encode.compiled sg l) rfl hok hs hv hb
  have hl := tables_len ht
  have hn : t.names.val.length = (Encode.compiled sg l).names.length := by have := congrArg List.length h3.names; simpa using this
  have hd : t.declared.val.length = (Encode.compiled sg l).declared.length := by have := congrArg List.length h3.declared; simpa using this
  unfold Gen.start
  rw [hc]
  refine Fits.bind (p := fun _ => True) ((fits_engine _ _ _ _ _).bind fun e _ => fits_ok trivial) fun ⟨p, e⟩ _ => ?_
  refine fgo h1 (fgo h2 (fgo (x := t) rfl ?_))
  exact fits_new _ _ _ _ _ _ _ (by omega)

end EnfflashVerified.Size
