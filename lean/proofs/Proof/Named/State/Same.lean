/-
  **The state file loses nothing**: an engine between two time-points can be written (`engine_fits`), and the one that
  `restore` makes of the file is in the same state of the semantics (`engine_same`).
-/
import Proof.Named.State.File
import EnfflashCore.EngineMain

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

/-! ### Tables -/

/-- The values of a row. -/
abbrev cl : (Row V) → List V := fun r => r.val

theorem WinOk.fits {w : window.Window (Row V)} {n : ℕ} {s : EnfflashCore.State (Row V)} (h : WinOk cl n w s) (hrows : ∀ r ∈ s.rows, r.val.length = n) :
    WindowFits w n := by
  have ha : {r | w.active r ≠ none} = (↑s.rows : Set (Row V)) := h.active
  have hobs : ∀ r ∈ observed s.obs, r.val.length = n := h.width
  refine ⟨by rw [ha]; exact s.rows.finite_toSet, fun r n hr => ⟨?_, h.holds.nz r n hr⟩, fun k r hr => ?_, fun k r hr => ?_, ?_, fun r hr => ?_⟩
  · refine hrows r (Finset.mem_coe.1 ?_)
    rw [← ha]; show w.active r ≠ none; rw [hr]; simp
  · refine hobs r (mem_observed (p := fun t => EntersAt w.a.val k.val t ∧ w.now.val < k.val) ?_)
    rw [← h.holds.h_ent k]; exact Multiset.mem_coe.2 hr
  · refine hobs r (mem_observed (p := fun t => LeavesAt (w.b.map fun x : U64 => x.val) k.val t ∧ w.now.val < k.val) ?_)
    rw [← h.holds.h_lea k]; exact Multiset.mem_coe.2 hr
  · refine Set.Finite.subset (s.obs.toFinset.image Prod.snd).finite_toSet fun r hr => ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Multiset.mem_toFinset.2 (h.holds.h_latest r hr), rfl⟩)
  · exact hobs r ⟨_, h.holds.h_latest r hr⟩

theorem Tab.fits {x : RowTable V} {s₀ s : EnfflashCore.State (Row V)} (h : Tab cl x s₀ s) : TableFits x := by
  obtain ⟨seen, hok⟩ := h.ok
  have hrows : ∀ r ∈ s.rows, r.val.length = x.width.val := hok.width
  exact ⟨by rw [hok.rows]; exact hrows, fun w hw => WinOk.fits (hok.window w hw) hrows⟩

section
variable {x x₀ x' : RowTable V}

theorem LikeWindow.winOk {w w' : window.Window (Row V)} (h : LikeWindow w w') {n : ℕ} {s : EnfflashCore.State (Row V)} (hw : WinOk cl n w s) :
    WinOk cl n w' s := by
  refine ⟨?_, by rw [h.latest]; exact hw.latest, by rw [h.active]; exact hw.active, hw.width⟩
  have hh := hw.holds
  unfold Holds at hh ⊢
  rw [h.a, h.b, h.now, h.active, h.latest]
  exact ⟨hh.le, hh.past, hh.h_act, hh.nz, fun k => by rw [h.entering]; exact hh.h_ent k, fun k => by rw [h.leaving]; exact hh.h_lea k, hh.h_latest⟩

theorem LikeTable.sameWindow (h : LikeTable x x₀ x') : SameWindow x.window x'.window := by
  rcases h.window with ⟨h1, h2⟩ | ⟨w, w', h1, h2, hw⟩
  · rw [h1, h2]; trivial
  · rw [h1, h2]; exact ⟨hw.a, hw.b, hw.now⟩

theorem LikeTable.tab (h : LikeTable x x₀ x') (hw : x₀.width = x.width) (hj : x₀.journal = none) {s₀ s : EnfflashCore.State (Row V)}
    (hs : Tab cl x s₀ s) : Tab cl x' s₀ s := by
  obtain ⟨seen₀, hok⟩ := hs.ok
  obtain ⟨seen, hr⟩ := h.ok
  have hadd := h.added
  refine ⟨⟨seen, ⟨by rw [← hok.rows]; exact hr, fun w' hw' => ?_⟩⟩, fun j hj' => ?_, by rw [hadd]; exact hs.rows, by rw [hadd]; exact hs.obs,
    by rw [hadd]; exact hs.rows₀, by rw [hadd]; exact hs.obs₀⟩
  · rcases h.window with ⟨h1, h2⟩ | ⟨w, w'', h1, h2, hlk⟩
    · rw [h2] at hw'; cases hw'
    · rw [h2] at hw'; cases hw'
      rw [h.width, hw]; exact hlk.winOk (hok.window w h1)
  · rw [h.journal, hj] at hj'; cases hj'

theorem LikeTable.rows (h : LikeTable x x₀ x') : x'.rows = x.rows := by
  obtain ⟨seen, hr⟩ := h.ok
  exact hr.rows

theorem LikeTable.plain (h : LikeTable x x₀ x') (hw : x₀.width = x.width) (hj : x₀.journal = none) {A : Set (List V)}
    (hp : Plain cl x A) : Plain cl x' A := by
  obtain ⟨h1, h2, s, hs, hA⟩ := hp
  refine ⟨?_, by rw [h.journal, hj], s, h.tab hw hj hs, hA⟩
  rcases h.window with ⟨-, h2⟩ | ⟨w, w', h3, -⟩
  · exact h2
  · rw [h1] at h3; cases h3

theorem LikeTable.rested (h : LikeTable x x₀ x') (hw : x₀.width = x.width) (hj : x₀.journal = none) {win : Option (ℕ × Option ℕ)} {τ : ℕ} {fl : Option U64}
    {X : Set (ℕ × List V)} {d : engine.Def V} (hr : Rested cl win τ fl X d x) : Rested cl win τ fl X d x' := by
  cases d with
  | Table =>
    obtain ⟨-, h2, s, hs, hm⟩ := hr
    exact ⟨by rw [h.journal, hj], by rw [bounds_same h.sameWindow]; exact h2, s, h.tab hw hj hs, means_same h.sameWindow hm⟩
  | Lagged => obtain ⟨A, hp, hA⟩ := hr; exact ⟨A, h.plain hw hj hp, hA⟩
  | Let => obtain ⟨A, hp⟩ := hr; exact ⟨A, h.plain hw hj hp⟩
  | Agg => obtain ⟨A, hp⟩ := hr; exact ⟨A, h.plain hw hj hp⟩

theorem LikeTable.fresh (h : LikeTable x x₀ x') (hw : x₀.width = x.width) (hj : x₀.journal = none) {S : Sem V} {X : Set (ℕ × List V)}
    {RI : Draft.Interpretation S.voc} {b : Bool} {d : engine.Def V} (hr : RestFresh cl X RI b d x) : RestFresh cl X RI b d x' := by
  cases d with
  | Table => exact hr
  | Lagged => exact h.plain hw hj hr
  | Let => exact h.plain hw hj hr
  | Agg => exact h.plain hw hj hr

end

/-! ### The engine -/

section
variable {G : Setup (Row V) V} (hc : G.cells = cl) (hG : Good G)

theorem ret_u32_of {n : ℕ} (h : n < 2 ^ 32) : ∃ u : U32, u.val = n := ⟨UScalar.ofNatCore n (by simpa using h), by simp⟩

/-- Relations of the same kinds. -/
theorem SameKinds.fit {kinds rs rs₀ : List (Rel V)} (h : SameKinds kinds rs) (h₀ : SameKinds kinds rs₀) {i : ℕ} {r r₀ : Rel V} (hr : rs[i]? = some r)
    (hr₀ : rs₀[i]? = some r₀) : (∃ x x₀, r = .Rows x ∧ r₀ = .Rows x₀) ∨ ((∀ x, r ≠ .Rows x) ∧ (∀ x, r₀ ≠ .Rows x)) := by
  have hl : i < kinds.length := by rw [h.1]; exact (List.getElem?_eq_some_iff.1 hr).1
  have h1 := h.2 i _ _ (List.getElem?_eq_getElem hl) hr
  have h2 := h₀.2 i _ _ (List.getElem?_eq_getElem hl) hr₀
  generalize kinds[i] = k at h1 h2
  cases k <;> cases r <;> cases r₀ <;> simp_all

theorem LikeRels.table {rs rs₀ rs' : List (Rel V)} (h : LikeRels rs rs₀ rs') {i : ℕ} {x' : RowTable V} (hx : rs'[i]? = some (.Rows x')) :
    ∃ x x₀, rs[i]? = some (.Rows x) ∧ rs₀[i]? = some (.Rows x₀) ∧ LikeTable x x₀ x' := by
  have hl := (List.getElem?_eq_some_iff.1 hx).1
  have h1 : i < rs.length := by rw [← h.1]; exact hl
  have h2 : i < rs₀.length := by rw [h.2.1]; exact h1
  obtain ⟨r', hr', hlk⟩ := h.2.2 i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
  rw [hx] at hr'; cases hr'
  rcases hlk with ⟨x, x₀, x'', e1, e2, e3, hlk⟩ | ⟨-, h0, e⟩
  · cases e3
    exact ⟨x, x₀, by rw [List.getElem?_eq_getElem h1, e1], by rw [List.getElem?_eq_getElem h2, e2], hlk⟩
  · exact absurd e.symm (h0 x')

variable {τ : ℕ} {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)} {e : Eng V}
include hc hG

/-- Between time-points no table has a checkpoint. -/
theorem idle_table (h : Idle G τ T E e) {i : ℕ} {x : RowTable V} (hx : e.rels.val[i]? = some (.Rows x)) :
    x.journal = none ∧ ∃ s, Tab cl x s s := by
  have hl : i < G.kinds.length := by rw [h.rest.kinds.1]; exact (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨p, rfl⟩ := ret_u32_of (n := i) (lt_of_lt_of_le hl hG.small)
  have hplain : ∀ {A}, Plain G.cells x A → x.journal = none ∧ ∃ s, Tab cl x s s := by
    rintro A ⟨-, h2, s, hs, -⟩
    rw [hc] at hs; exact ⟨h2, s, hs⟩
  by_cases hd : ∃ d ∈ G.prog.defs.val, defName d = p
  · obtain ⟨d, hd, rfl⟩ := hd
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hd
    have hr := (h.rest.defs j d x hj hx).1
    cases d with
    | Table =>
      obtain ⟨h1, -, s, hs, -⟩ := hr
      rw [hc] at hs; exact ⟨h1, s, hs⟩
    | Lagged => obtain ⟨A, hp, -⟩ := hr; exact hplain hp
    | Let => obtain ⟨A, hp⟩ := hr; exact hplain hp
    | Agg => obtain ⟨A, hp⟩ := hr; exact hplain hp
  · push Not at hd
    exact hplain (h.rest.events p x hd hx)

theorem settled_ret (h : Idle G τ T E e) : Ret (save.settled e) (· = true) := by
  unfold save.settled save.settled_loop
  refine Ret.loop (fun x : Bool × Usize => x.1 = true) (fun x => e.rels.val.length - x.2.val) _ ?_ rfl
  rintro ⟨b, i⟩ hb
  dsimp only at hb ⊢
  subst hb
  unfold save.settled_loop.body
  refine rgo_if (fun hi => ?_) (fun _ => ret_ok.2 rfl)
  have hi := (lt_len _ i).1 hi
  refine rgo (index_eq _ i hi) ?_
  refine Ret.bind (p := (· = true)) ?_ ?_
  · have hx := List.getElem?_eq_getElem hi
    generalize e.rels.val[i.val] = r at hx ⊢
    cases r with
    | Rows x =>
      have := (idle_table hc hG h hx).1
      dsimp only
      rw [this]; exact ret_ok.2 rfl
    | Test a c => exact ret_ok.2 rfl
    | Check a => exact ret_ok.2 rfl
  · rintro _ rfl
    exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨rfl, by dsimp only; omega⟩

variable {τ₀ : ℕ} {T₀ : U32 → Set (ℕ × List V)} {E₀ : U32 → Set (List V)} {e₀ : Eng V}

/-- Tables at the same place have the same width. -/
theorem idle_width (h : Idle G τ T E e) (h₀ : Idle G τ₀ T₀ E₀ e₀) {i : ℕ} {x x₀ : RowTable V} (hx : e.rels.val[i]? = some (.Rows x))
    (hx₀ : e₀.rels.val[i]? = some (.Rows x₀)) : x₀.width = x.width := by
  have hl : i < G.kinds.length := by rw [h.rest.kinds.1]; exact (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨p, rfl⟩ := ret_u32_of (n := i) (lt_of_lt_of_le hl hG.small)
  exact UScalar.eq_of_val_eq (by rw [h.rest.width p x hx, h₀.rest.width p x₀ hx₀])

omit hc in
/-- A relation that is a table in the program is one in the engine. -/
theorem idle_rows (h₀ : Idle G τ₀ T₀ E₀ e₀) {p : U32} (hp : ∃ t, G.kinds[p.val]? = some (.Rows t)) :
    ∃ x, e₀.rels.val[p.val]? = some (.Rows x) ∧ x.width.val = G.ar p := by
  obtain ⟨x, hx⟩ := IsRows.same h₀.rest.kinds hp
  exact ⟨x, hx, h₀.rest.width p x hx⟩

/-- The engine can be written, and read into the place of the other one. -/
theorem engine_fits (h : Idle G τ T E e) (h₀ : Idle G τ₀ T₀ E₀ e₀) (ht : ∀ u, ∀ q ∈ e.timed u, ObligationOk G q)
    (hn : ∀ u, ∀ q ∈ e.counted u, ObligationOk G q) : EngineFits G.prog e e₀ := by
  have hob : ∀ q, ObligationOk G q → Accepts e₀.rels.val G.prog.excuses.val.length q := by
    rintro q ⟨h1, h2, h3⟩
    obtain ⟨x, hx, hw⟩ := idle_rows hG h₀ h1.1
    rw [hc] at h2
    exact ⟨⟨x, hx, by rw [hw]; exact h2.symm⟩, h3⟩
  -- the entry of a definition
  have hdef : ∀ i (hi : i < G.prog.defs.val.length), ∃ t, LiveH G e.live.val i G.prog.defs.val[i] t := by
    intro i hi
    obtain ⟨t, ht, -⟩ := idle_rows hG h (hG.names _ (List.getElem_mem hi))
    exact ⟨t, h.liveOk i _ t (List.getElem?_eq_getElem hi) ht⟩
  refine ⟨?_, ?_, by rw [h.rest.dirtyLen, h₀.rest.dirtyLen], by rw [h.rest.activeLen, h₀.rest.activeLen], by rw [h.filledLen, h₀.filledLen],
    fun u q hq => hob q (ht u q hq), fun u q hq => hob q (hn u q hq), ?_, ?_⟩
  · refine List.forall₂_iff_get.2 ⟨by rw [← h.rest.kinds.1, h₀.rest.kinds.1], fun i h1 h2 => ?_⟩
    have g1 := List.getElem?_eq_getElem h1
    have g2 := List.getElem?_eq_getElem h2
    rcases SameKinds.fit h.rest.kinds h₀.rest.kinds g1 g2 with ⟨x, x₀, e1, e2⟩ | h
    · refine .inl ⟨x, x₀, e1, e2, ?_⟩
      rw [e1] at g1; rw [e2] at g2
      rw [idle_width hc hG h h₀ g1 g2]
    · exact .inr h
  · intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨-, s, hs⟩ := idle_table hc hG h hi
    exact Tab.fits hs
  · by_contra hlt
    obtain ⟨t, h1, -⟩ := hdef e.live.val.length (by omega)
    omega
  · intro i l hi hl
    obtain ⟨t, -, h2⟩ := hdef i hi
    have h2 := h2 l hl
    have hok := hG.defOk _ (List.getElem_mem hi)
    have hg := List.getElem?_eq_getElem hi
    generalize G.prog.defs.val[i] = d at h2 hok hg
    cases d with
    | Agg p f args groups vars c =>
      have h2 : LiveAgg G.S G.cells G.ar G.kinds f args groups.val c l t := h2
      obtain ⟨-, -, hb, -, ha⟩ := hok
      have hsnap := h2.snap
      rw [hc] at hsnap
      obtain ⟨x, hx, hw⟩ := idle_rows hG h₀ h2.source
      refine ⟨⟨hsnap, h2.members.nodup, fun y hy r hr => hsnap r ((h2.members.sub y.1 y.2 hy).2 r hr).1, h2.results.nodup⟩,
        ⟨x, hx, by rw [hw]; exact h2.width⟩, fun d hd => ?_⟩
      exact fits_ret (S := G.S) (by rw [hd]; exact hg) (ha.live h2.clause hb)
    | Table => exact h2.elim
    | Lagged => exact h2.elim
    | Let => exact h2.elim

/-- The interpretation does not change. -/
theorem interp_same (h : Idle G τ T E e) (h₀ : Idle G τ₀ T₀ E₀ e₀) {rs' : List (Rel V)} (hr : LikeRels e.rels.val e₀.rels.val rs') :
    EnfflashCore.interp G rs' = EnfflashCore.interp G e.rels.val := by
  unfold EnfflashCore.interp
  congr 1
  funext p
  unfold nowRows
  by_cases hl : p.val < e.rels.val.length
  · have hl₀ : p.val < e₀.rels.val.length := by rw [hr.2.1]; exact hl
    have hk : p.val < G.kinds.length := by rw [h.rest.kinds.1]; exact hl
    have g1 := List.getElem?_eq_getElem hl
    have g2 := List.getElem?_eq_getElem hl₀
    have k1 := h.rest.kinds.2 _ _ _ (List.getElem?_eq_getElem hk) g1
    have k2 := h₀.rest.kinds.2 _ _ _ (List.getElem?_eq_getElem hk) g2
    obtain ⟨r', hr', hlk⟩ := hr.2.2 _ _ _ g1 g2
    rw [g1, hr']
    rcases hlk with ⟨x, x₀, x', e1, e2, rfl, hlk⟩ | ⟨h1, h2, rfl⟩
    · rw [e1]; dsimp only; rw [hlk.rows]
    · generalize G.kinds[p.val] = k at k1 k2
      generalize e.rels.val[p.val] = a at k1 h1
      generalize e₀.rels.val[p.val] = b at k2 h2
      cases k <;> cases a <;> cases b <;> simp_all
  · have h1 := hr.1
    rw [List.getElem?_eq_none (l := e.rels.val) (by omega), List.getElem?_eq_none (l := rs') (by omega)]

/-- **The restored engine is in the same state.** -/
theorem engine_same (h : Idle G τ T (fun _ => ∅) e) (h₀ : Idle G τ₀ T₀ E₀ e₀) {e' : Eng V} (hlk : LikeEngine G.prog e e₀ e') :
    Idle G τ T (fun _ => ∅) e' := by
  have hr := hlk.rels
  have htab : ∀ {i : ℕ} {x'}, e'.rels.val[i]? = some (.Rows x') →
      ∃ x x₀, e.rels.val[i]? = some (.Rows x) ∧ e₀.rels.val[i]? = some (.Rows x₀) ∧ LikeTable x x₀ x' ∧ x₀.width = x.width ∧ x₀.journal = none := by
    intro i x' hx'
    obtain ⟨x, x₀, h1, h2, h3⟩ := hr.table hx'
    exact ⟨x, x₀, h1, h2, h3, idle_width hc hG h h₀ h1 h2, (idle_table hc hG h₀ h2).1⟩
  refine ⟨⟨⟨by rw [hr.1]; exact h.rest.kinds.1, ?_⟩, ?_, ?_, by rw [hlk.dirty]; exact h.rest.dirtyLen, by rw [hlk.active]; exact h.rest.activeLen,
    ?_, ?_, ?_⟩, fun p l _ hl => absurd hl (Set.notMem_empty _), by rw [hlk.input, hlk.caused, hlk.suppressed]; exact h₀.known,
    by rw [hlk.input, hlk.caused, hlk.suppressed]; exact h₀.lens, by rw [hlk.filled]; exact h.filledLen,
    by rw [hlk.input, hlk.caused, hlk.suppressed, hlk.eventful]; exact h₀.listed, by rw [hlk.eventful]; exact h₀.inRange, ?_⟩
  · intro i k r' hk hr'
    have hl : i < G.kinds.length := (List.getElem?_eq_some_iff.1 hk).1
    have g1 := List.getElem?_eq_getElem (l := e.rels.val) (i := i) (by rw [← h.rest.kinds.1]; exact hl)
    have g2 := List.getElem?_eq_getElem (l := e₀.rels.val) (i := i) (by rw [← h₀.rest.kinds.1]; exact hl)
    obtain ⟨r'', hr'', hh⟩ := hr.2.2 _ _ _ g1 g2
    rw [hr'] at hr''; cases hr''
    rcases hh with ⟨x, x₀, x', e1, e2, rfl, -⟩ | ⟨-, -, rfl⟩
    · have := h.rest.kinds.2 i _ _ hk g1
      rw [e1] at this
      cases k <;> first | trivial | exact this
    · exact h₀.rest.kinds.2 i _ _ hk g2
  · intro p x' hx'
    obtain ⟨x, x₀, h1, h2, h3, h4, -⟩ := htab hx'
    rw [h3.width]; exact h₀.rest.width p x₀ h2
  · intro p x' hd hx'
    obtain ⟨x, x₀, h1, h2, h3, -⟩ := htab hx'
    rw [h3.changed]; exact h₀.rest.quiet p x₀ hd h2
  · intro p x' hx'
    obtain ⟨x, x₀, h1, h2, ⟨⟨seen, hok⟩, -⟩, -⟩ := htab hx'
    rw [hc]
    exact ⟨x.rows, seen, hok, by rw [hok.rows]⟩
  · intro p x' hd hx'
    obtain ⟨x, x₀, h1, h2, h3, h4, h5⟩ := htab hx'
    have := h.rest.events p x hd h1
    rw [hc] at this ⊢
    exact h3.plain h4 h5 this
  · intro i d x' hd hx'
    obtain ⟨x, x₀, h1, h2, h3, h4, h5⟩ := htab hx'
    have := h.rest.defs i d x hd h1
    rw [hlk.dirty, hlk.active, hlk.filled, interp_same hc hG h h₀ hr]
    rw [hc] at this ⊢
    exact ⟨h3.rested h4 h5 this.1, fun b hb hb' => h3.fresh h4 h5 (this.2 b hb hb')⟩
  · intro i d x' hd hx'
    obtain ⟨x, x₀, h1, h2, h3, h4, h5⟩ := htab hx'
    have hl := h.liveOk i d x hd h1
    have hi : i < G.prog.defs.val.length := (List.getElem?_eq_some_iff.1 hd).1
    rw [hlk.live]
    refine ⟨by rw [List.length_take]; exact lt_min hi hl.1, fun l hl' => ?_⟩
    rw [List.getElem?_take, if_pos hi] at hl'
    have hl := hl.2 l hl'
    cases d with
    | Agg p f args groups vars c =>
      have hl : LiveAgg G.S G.cells G.ar G.kinds f args groups.val c l x := hl
      refine (⟨hl.clause, hl.width, hl.source, hl.snap, hl.members, hl.results, ?_⟩ : LiveAgg G.S G.cells G.ar G.kinds f args groups.val c l x')
      have ht := hl.table
      rw [hc] at ht ⊢
      exact h3.plain h4 h5 ht
    | Table => exact hl.elim
    | Lagged => exact hl.elim
    | Let => exact hl.elim

end

end EnfflashVerified.Gen.State
