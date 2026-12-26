/-
  The engine starts in the initial state, and whatever it is given, it causes and suppresses
  what the semantics does (`enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineMain

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

/-! ### The initial state -/

/-- `t` is a new table. -/
structure Blank (cells : R → List V) (t : Table V R) : Prop where
  ok : Ok cells t ⟨∅, 0, ∅⟩ []
  window : t.window = none
  journal : t.journal = none
  changed : t.changed = false

theorem blank_new (K : coll.Key V) (I : coll.Tuple R V) (cells : R → List V) (width : Usize) :
    Ret (Table.new K I width) fun t => Blank cells t ∧ t.width = width := by
  have h := ret_of_spec (table_new_spec K I width cells)
  have hc : Ret (Table.new K I width) fun t => t.changed = false := by
    unfold Table.new
    exact rgo (x := ∅) rfl (ret_ok.2 rfl)
  exact (h.and hc.may).mono fun t ht => ⟨⟨ht.1.1, ht.1.2.1, ht.1.2.2.1, ht.2⟩, ht.1.2.2.2⟩

/-- `windows` gives the windows of the tables of the program. -/
structure WindowsAre (G : Setup R V) (windows : List (U32 × U64 × Option U64)) : Prop where
  given : ∀ w ∈ windows, (∃ xs a r, engine.Def.Table w.1 xs a r ∈ G.prog.defs.val) ∧
    (∀ b ∈ w.2.2, w.2.1.val ≤ b.val) ∧
    G.win w.1 = (w.2.1.val, match w.2.2 with | none => ⊤ | some b => (b.val : ℕ∞))
  others : ∀ p xs a r, engine.Def.Table p xs a r ∈ G.prog.defs.val → (∀ w ∈ windows, w.1 ≠ p) →
    G.win p = (0, ⊤)

/-- `t` is the new table `p`, after setting the windows `ws`. -/
structure NewTable (G : Setup R V) (ws : List (U32 × U64 × Option U64)) (p : U32) (t : Table V R) :
    Prop where
  ok : Ok G.cells t ⟨∅, 0, ∅⟩ []
  journal : t.journal = none
  changed : t.changed = false
  width : t.width.val = G.ar p
  window : match t.window with
    | none => ∀ w ∈ ws, w.1 ≠ p
    | some w => bounds (some w) = G.win p ∧ w.now.val = 0 ∧ ∃ w' ∈ ws, w'.1 = p

theorem NewTable.tab {G : Setup R V} {ws p} {t : Table V R} (h : NewTable G ws p t) :
    Tab G.cells t ⟨∅, 0, ∅⟩ ⟨∅, 0, ∅⟩ :=
  ⟨⟨[], h.ok⟩, fun j hj => absurd (h.journal.symm.trans hj) (by simp),
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

section
variable (K : coll.Key V) (I : coll.Tuple R V) {G : Setup R V}

theorem vec_fill {α : Type} (n : Usize) (x : α) {body : alloc.vec.Vec α → Result (ControlFlow (alloc.vec.Vec α) (alloc.vec.Vec α))}
    (hb : ∀ out, body out = if alloc.vec.Vec.len out < n then (do
      let out1 ← alloc.vec.Vec.push out x
      ok (cont out1)) else ok (done out)) :
    Ret (Std.loop body (alloc.vec.Vec.new α)) fun out => out.val = List.replicate n.val x := by
  refine Ret.loop (fun out : alloc.vec.Vec α => out.val = List.replicate out.val.length x ∧
    out.val.length ≤ n.val) (fun out => n.val - out.val.length) _ ?_ (by simp [alloc.vec.Vec.new])
  rintro out ⟨h₁, h₂⟩
  rw [hb]
  refine rgo_if (fun hlt => ?_) (fun hlt => ?_)
  · have hlt : out.val.length < n.val := by simpa using hlt
    refine (ret_push out x).bind fun out' ho => ret_ok.2 ?_
    dsimp only
    rw [ho]
    refine ⟨⟨?_, by simp; omega⟩, by simp; omega⟩
    rw [List.length_append, List.length_singleton, List.replicate_succ', ← h₁]
  · have hlt : ¬ out.val.length < n.val := by simpa using hlt
    refine ret_ok.2 ?_
    show out.val = _
    exact h₁.trans (by rw [show out.val.length = n.val by omega])

omit I in
theorem has_var_spec (xs : alloc.vec.Vec U32) (x : U32) :
    Ret (engine.has_var xs x) fun b => b = false → x ∉ xs.val := by
  unfold engine.has_var engine.has_var_loop
  refine Ret.loop (fun i : Usize => i.val ≤ xs.val.length ∧ x ∉ xs.val.take i.val) (fun i => xs.val.length - i.val) _ ?_ ⟨by simp, by simp⟩
  rintro i ⟨hi, hx⟩
  unfold engine.has_var_loop.body
  refine rgo_if (fun hlt => ?_) (fun hlt => ?_)
  · have hlt : i.val < xs.val.length := by simpa using hlt
    refine rgo (index_eq _ i hlt) ?_
    refine rgo_if (fun _ => ret_ok.2 fun h => by cases h) (fun hne => ?_)
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by omega, ?_⟩, by omega⟩
    rw [hj, List.take_succ, List.getElem?_eq_getElem hlt, List.mem_append, Option.toList_some,
      List.mem_singleton]
    rintro (h | h)
    · exact hx h
    · exact hne h.symm
  · have hlt : ¬ i.val < xs.val.length := by simpa using hlt
    refine ret_ok.2 fun _ => ?_
    rwa [List.take_of_length_le (by omega)] at hx

omit I in
theorem distinct_vars_spec (args : alloc.vec.Vec (eval.Arg V)) :
    Ret (engine.distinct_vars args) fun o => ∀ out, o = some out →
      args.val = out.val.map .Var ∧ out.val.Nodup := by
  unfold engine.distinct_vars engine.distinct_vars_loop
  refine Ret.loop (fun y : alloc.vec.Vec U32 × Usize => y.2.val ≤ args.val.length ∧
    args.val.take y.2.val = y.1.val.map .Var ∧ y.1.val.Nodup) (fun y => args.val.length - y.2.val) _ ?_ ⟨by simp, by simp [alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.new]⟩
  rintro ⟨out, i⟩ ⟨hi, ht, hn⟩
  dsimp only at hi ht hn
  unfold engine.distinct_vars_loop.body
  refine rgo_if (fun hlt => ?_) (fun hlt => ?_)
  · have hlt : i.val < args.val.length := by simpa using hlt
    refine rgo (index_eq _ i hlt) ?_
    cases ha : args.val[i.val] with
    | Val v => exact ret_ok.2 fun _ h => by cases h
    | Var x =>
      dsimp only
      refine (has_var_spec out x).bind fun b hb => ?_
      refine rgo_if (fun _ => ret_ok.2 fun _ h => by cases h) (fun hbf => ?_)
      have hb := hb (by simpa using hbf)
      refine (ret_push out x).bind fun out' ho => (ret_succ i).bind fun j hj => ret_ok.2 ?_
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [hj, ho, List.take_succ, List.getElem?_eq_getElem hlt, ha, ht]
        simp
      · rw [ho]
        exact List.nodup_append.2 ⟨hn, List.nodup_singleton x, fun a ha' b hb' => by
          rw [List.mem_singleton] at hb'; subst hb'; rintro rfl; exact hb ha'⟩
  · have hlt : ¬ i.val < args.val.length := by simpa using hlt
    refine ret_ok.2 fun out' h => ?_
    cases h
    rw [List.take_of_length_le (by omega)] at ht
    exact ⟨ht, hn⟩

theorem live_source_spec {rels : alloc.vec.Vec (Relation V R)} (d : engine.Def V)
    (hrd : ∀ c ∈ defClauses d, ReadsOk S rels.val rels.val.length c) :
    Ret (engine.live_source K I rels d) fun o => ∀ q cols, o = some (q, cols) →
      ∃ p f args groups vars c t, d = .Agg p f args groups vars c ∧ LiveClause c q cols.val ∧
        rels.val[q.val]? = some (.Rows t) ∧ t.width.val = cols.val.length := by
  unfold engine.live_source
  cases d with
  | Table => exact ret_ok.2 fun _ _ h => by cases h
  | Lagged => exact ret_ok.2 fun _ _ h => by cases h
  | Let => exact ret_ok.2 fun _ _ h => by cases h
  | Agg p f args groups vars c =>
    dsimp only
    refine rgo_if (fun _ => ret_ok.2 fun _ _ h => by cases h) (fun h1 => ?_)
    have h1 : c.guards.val.length = 1 := by simpa using h1
    refine rgo (index_eq _ 0#usize (by simp [h1])) ?_
    refine rgo_if (fun _ => ret_ok.2 fun _ _ h => by cases h) (fun h2 => ?_)
    have h2 : c.guards.val[0].val.length = 1 := by simpa using h2
    refine Ret.bind (p := fun b => b = true → c.filter = .True) ?_ fun b hb => ?_
    · cases c.filter <;> exact ret_ok.2 fun h => by first | rfl | cases h
    refine rgo_if (fun hbt => ?_) (fun _ => ret_ok.2 fun _ _ h => by cases h)
    have hf := hb (by simpa using hbt)
    refine rgo (index_eq _ 0#usize (by simp [h1])) ?_
    refine rgo (index_eq _ 0#usize (by simp [h2])) ?_
    split
    · rename_i q a ha
      refine rgo (x := UScalar.cast .Usize q) rfl ?_
      refine (index_ret rels _ (by
        rw [cast_val]
        have hg : c.guards.val[0] ∈ c.guards.val := List.getElem_mem _
        exact ((hrd c (by simp [defClauses])).guards _ hg q a (by rw [← ha]; exact List.getElem_mem _)).lt)).bind fun r hr => ?_
      rw [cast_val] at hr
      cases r with
      | Test => exact ret_ok.2 fun _ _ h => by cases h
      | Check => exact ret_ok.2 fun _ _ h => by cases h
      | Rows t =>
        refine rgo (x := t.width) rfl ?_
        refine rgo_if (fun _ => ret_ok.2 fun _ _ h => by cases h) (fun h3 => ?_)
        have h3 : t.width.val = a.val.length := by simpa using h3
        refine (distinct_vars_spec a).bind fun o ho => ?_
        cases o with
        | none => exact ret_ok.2 fun _ _ h => by cases h
        | some cols =>
          refine ret_ok.2 fun q' cols' h => ?_
          cases h
          obtain ⟨hac, hnd⟩ := ho cols rfl
          refine ⟨p, f, args, groups, vars, c, t, rfl, ⟨⟨c.guards.val[0], a, ?_, ?_, hac⟩, hf, hnd⟩, hr, ?_⟩
          · obtain ⟨κ, hκ⟩ := List.length_eq_one_iff.1 h1
            simp [hκ]
          · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h2
            have : x = .Pred q a := by simp at ha; simpa [hx] using ha
            rw [hx, this]
          · rw [h3, hac, List.length_map]
    · exact ret_ok.2 fun _ _ h => by cases h

/-- The state of a live aggregation, when the engine starts. -/
def LiveInit (G : Setup R V) (d : engine.Def V) (l : engine.Live R) : Prop :=
  ∃ p f args groups vars c t, d = .Agg p f args groups vars c ∧ LiveClause c l.source l.cols.val ∧
    G.kinds[l.source.val]? = some (.Rows t) ∧ G.ar l.source = l.cols.val.length ∧ l.snap = ∅ ∧
    l.members = [] ∧ l.results = []

variable (hR : Rowlike I G.cells) (hG : Good G)
include hR hG

/-- **`Engine::new`** is the initial state: empty tables, and no duties. -/
theorem new_spec' {windows : alloc.vec.Vec (U32 × U64 × Option U64)} (hw : WindowsAre G windows.val)
    (rels : alloc.vec.Vec (Relation V R)) (hk : SameKinds G.kinds rels.val)
    (hblank : ∀ (p : U32) t, rels.val[p.val]? = some (.Rows t) → Blank G.cells t ∧ t.width.val = G.ar p) :
    Ret (engine.Engine.new K I G.prog rels windows) fun e =>
      StateIs G 0 0 0 ⟨fun _ => ∅, ∅⟩ e := by
  unfold engine.Engine.new
  refine Ret.bind (p := fun rels' : alloc.vec.Vec (Relation V R) => SameKinds G.kinds rels'.val ∧
    ∀ (p : U32) t, rels'.val[p.val]? = some (.Rows t) → NewTable G windows.val p t) ?_ ?_
  · unfold engine.Engine.new_loop0
    refine Ret.vec_loop windows (fun n (rels' : alloc.vec.Vec (Relation V R)) =>
      SameKinds G.kinds rels'.val ∧ ∀ (p : U32) t, rels'.val[p.val]? = some (.Rows t) →
        NewTable G (windows.val.take n) p t) _ ?_ ?_ ?_
    · rintro rels' i hi ⟨hk', hT⟩
      unfold engine.Engine.new_loop0.body
      simp only [(lt_len _ i).2 hi, if_true]
      refine rgo (index_eq _ i hi) ?_
      obtain ⟨⟨xs, a', r', hdw⟩, hab, hwin⟩ := hw.given _ (List.getElem_mem hi)
      have hrw : IsRows rels'.val windows.val[i.val].1 := IsRows.same hk' (hG.names _ hdw)
      have hsucc := mem_take_succ hi
      clear hdw
      generalize windows.val[i.val] = w at hab hwin hsucc hrw ⊢
      obtain ⟨p, a, b⟩ := w
      dsimp only at hab hwin ⊢
      refine (table_mut_ret rels' p hrw).bind ?_
      rintro ⟨t, back⟩ ⟨ht, hback⟩
      dsimp only at ht hback
      have hN := hT p t ht
      refine Ret.bind (p := fun t' : Table V R => NewTable G (windows.val.take (i.val + 1)) p t') ?_ ?_
      · have h := ret_of_spec (set_window_spec K I t a b hab hN.ok)
        have hch : May (Table.set_window K I t a b) fun x => x.changed = t.changed := by
          unfold Table.set_window
          exact (may_true _).bind fun w _ => may_ok.2 rfl
        refine (h.and hch).mono ?_
        rintro t' ⟨⟨hok, hj, hwd, w, hw', rfl, rfl, hnow⟩, hc⟩
        refine ⟨hok, hj.trans hN.journal, hc.trans hN.changed, by rw [hwd]; exact hN.width, ?_⟩
        rw [hw']
        exact ⟨hwin.symm, by rw [hnow]; rfl, _, (hsucc _).2 (Or.inr rfl), rfl⟩
      · intro t' ht'
        refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
        rw [hback]
        have hlt := (List.getElem?_eq_some_iff.1 ht).1
        refine ⟨⟨by rw [List.length_set]; exact hk'.1, fun q r r' hq hr => ?_⟩, fun q t₁ hq => ?_⟩
        · rw [List.getElem?_set] at hr
          split_ifs at hr with h₁
          · cases hr
            have := hk'.2 q r _ hq (by rw [← h₁]; exact ht)
            cases r with
            | Rows => trivial
            | Test => exact this.elim
            | Check => exact this.elim
          · exact hk'.2 q r r' hq hr
        · rw [getElem?_set_u32 _ _ _ _ hlt] at hq
          by_cases e : q = p
          · subst e; rw [if_pos rfl] at hq; cases hq; exact ht'
          · rw [if_neg e] at hq
            have h := hT q t₁ hq
            refine ⟨h.ok, h.journal, h.changed, h.width, ?_⟩
            have h₂ := h.window
            cases hwn : t₁.window with
            | none =>
              rw [hwn] at h₂
              intro w hw'
              rcases (hsucc w).1 hw' with hw' | rfl
              · exact h₂ w hw'
              · exact fun he => e he.symm
            | some w =>
              rw [hwn] at h₂
              obtain ⟨g₁, g₂, w', g₃, g₄⟩ := h₂
              exact ⟨g₁, g₂, w', (hsucc w').2 (Or.inl g₃), g₄⟩
    · rintro rels' i ⟨hk', hT⟩ hi
      unfold engine.Engine.new_loop0.body
      simp only [(lt_len _ i).not.2 hi, if_false]
      rw [List.take_length] at hT
      exact ret_ok.2 ⟨hk', hT⟩
    · refine ⟨hk, fun p t ht => ?_⟩
      obtain ⟨hB, hwd⟩ := hblank p t ht
      exact ⟨hB.ok, hB.journal, hB.changed, hwd, by rw [hB.window]; simp⟩
  rintro rels' ⟨hk', hT⟩
  -- the live aggregations
  refine Ret.bind (p := fun live : alloc.vec.Vec (Option (engine.Live R)) =>
    live.val.length = G.prog.defs.val.length ∧ ∀ (i : ℕ) l,
    live.val[i]? = some (some l) → ∃ d, G.prog.defs.val[i]? = some d ∧ LiveInit G d l) ?_
    fun live ⟨hlen, hlive⟩ => ?_
  · unfold engine.Engine.new_loop1
    refine Ret.loop (fun live : alloc.vec.Vec (Option (engine.Live R)) =>
      live.val.length ≤ G.prog.defs.val.length ∧ ∀ (i : ℕ) l,
        live.val[i]? = some (some l) → ∃ d, G.prog.defs.val[i]? = some d ∧ LiveInit G d l)
      (fun live => G.prog.defs.val.length - live.val.length) _ ?_
      ⟨by simp [alloc.vec.Vec.new], fun _ _ h => by simp [alloc.vec.Vec.new] at h⟩
    rintro live ⟨hle, hli⟩
    unfold engine.Engine.new_loop1.body
    refine rgo_if (fun hlt => ?_) (fun hlt => ret_ok.2 ⟨by
      have hlt : ¬ live.val.length < G.prog.defs.val.length := by simpa using hlt
      omega, hli⟩)
    have hlt : live.val.length < G.prog.defs.val.length := by simpa using hlt
    have hlt' : (alloc.vec.Vec.len live).val < G.prog.defs.val.length := by simpa using hlt
    refine rgo (index_eq _ _ hlt') ?_
    refine (live_source_spec K I G.prog.defs.val[(alloc.vec.Vec.len live).val]
      (hG.reads hk' (List.getElem_mem hlt'))).bind fun o ho => ?_
    refine Ret.bind (p := fun l : Option (engine.Live R) => ∀ l', l = some l' →
        LiveInit G G.prog.defs.val[(alloc.vec.Vec.len live).val] l') ?_ fun l hl => ?_
    · cases o with
      | none => exact ret_ok.2 fun _ h => by cases h
      | some x =>
        obtain ⟨q, cols⟩ := x
        refine rgo rfl (rgo rfl (rgo rfl (ret_ok.2 fun l' h => ?_)))
        cases h
        obtain ⟨p, f, args, groups, vars, c, t, hd, hc, hq, hw⟩ := ho q cols rfl
        have hlq : q.val < G.kinds.length := by rw [hk'.1]; exact (List.getElem?_eq_some_iff.1 hq).1
        have hkq := hk'.2 _ _ _ (List.getElem?_eq_getElem hlq) hq
        cases hkind : G.kinds[q.val] with
        | Rows t' =>
          refine ⟨p, f, args, groups, vars, c, t', hd, hc, by rw [List.getElem?_eq_getElem hlq, hkind],
            ?_, rfl, rfl, rfl⟩
          show G.ar q = cols.val.length
          rw [← (hT q t hq).width, hw]
        | Test => rw [hkind] at hkq; exact hkq.elim
        | Check => rw [hkind] at hkq; exact hkq.elim
    refine (ret_push live l).bind fun live' hl' => ret_ok.2
      ⟨⟨by rw [hl']; simp; omega, fun i l' hi => ?_⟩, by rw [hl']; simp; omega⟩
    rw [hl'] at hi
    rcases getElem?_push hi with ⟨_, hi⟩ | ⟨hi, he⟩
    · exact hli i l' hi
    · refine ⟨_, ?_, hl l' he.symm⟩
      rw [hi]; exact List.getElem?_eq_getElem (by simpa using hlt')
  refine Ret.bind (p := fun v => v.val = List.replicate rels'.val.length ∅) ?_ fun v hv => ?_
  · have := vec_fill (α := coll.Rows R) (alloc.vec.Vec.len rels') ∅
      (body := engine.no_rows_loop.body I.KeyInst (alloc.vec.Vec.len rels'))
      (fun out => by unfold engine.no_rows_loop.body; simp [coll.Rows.new])
    unfold engine.no_rows engine.no_rows_loop
    simpa using this
  refine Ret.bind (p := fun v => v.val = List.replicate G.prog.defs.val.length true) ?_ fun v₁ hv₁ => ?_
  · have := vec_fill (alloc.vec.Vec.len G.prog.defs) true
      (body := engine.all_true_loop.body (alloc.vec.Vec.len G.prog.defs)) (fun out => rfl)
    unfold engine.all_true engine.all_true_loop
    simpa using this
  refine Ret.bind (p := fun v => v.val = List.replicate G.prog.defs.val.length none) ?_ fun v₂ hv₂ => ?_
  · have := vec_fill (α := Option U64) (alloc.vec.Vec.len G.prog.defs) none
      (body := engine.never_loop.body (alloc.vec.Vec.len G.prog.defs)) (fun out => rfl)
    unfold engine.never engine.never_loop
    simpa using this
  refine rgo (x := fun _ => []) rfl (ret_ok.2 ?_)
  have hempty : evSet G.cells v.val = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨s, hs, r, hr, _⟩
    rw [hv, List.getElem?_replicate] at hs
    split_ifs at hs
    cases hs; simp at hr
  -- a table without window
  have hplain : ∀ (p : U32) t, rels'.val[p.val]? = some (.Rows t) → (∀ w ∈ windows.val, w.1 ≠ p) →
      Plain G.cells t ∅ := by
    intro p t ht hp
    have hN := hT p t ht
    have hwn : t.window = none := by
      have := hN.window
      cases h : t.window with
      | none => rfl
      | some w => rw [h] at this; obtain ⟨_, _, w', g₁, g₂⟩ := this; exact absurd g₂ (hp w' g₁)
    exact ⟨hwn, hN.journal, _, hN.tab, by simp⟩
  refine ⟨⟨fun _ => ∅, ⟨⟨hk', fun p t ht => (hT p t ht).width, fun p t _ ht => (hT p t ht).changed,
    by rw [hv₁]; simp, by rw [hv₁]; simp, fun p t ht => tab_hasRows (hT p t ht).tab, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, fun q hq => by simp [alloc.vec.Vec.new] at hq, ?_⟩⟩, ?_, rfl⟩
  · intro p t hp ht
    refine hplain p t ht fun w hw' he => ?_
    obtain ⟨⟨xs, a, r, hd⟩, _⟩ := hw.given w hw'
    exact hp _ hd he
  · intro i d t hd ht
    refine ⟨?_, fun b hb => ?_⟩
    · have hfl : v₂.val[i]?.getD none = none := by
        rw [hv₂, List.getElem?_replicate]; split_ifs <;> rfl
      have hmem := List.mem_of_getElem? hd
      have hother : (∀ p xs a r, d ≠ .Table p xs a r) → ∀ w ∈ windows.val, w.1 ≠ defName d := by
        intro hnt w hw' he
        obtain ⟨⟨xs, a, r, hd'⟩, _⟩ := hw.given w hw'
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hd'
        have : j = i := hG.nodup _ _ _ _ hj hd he
        subst this
        rw [hd] at hj; cases hj; exact hnt _ _ _ _ rfl
      cases d with
      | Table p xs a r =>
        have hN := hT p t ht
        refine ⟨hN.journal, ?_, _, hN.tab, ?_⟩
        · have := hN.window
          cases h : t.window with
          | none => rw [h] at this; exact (hw.others p xs a r hmem this).symm
          | some w => rw [h] at this; exact this.1
        · have := hN.window
          cases h : t.window with
          | none => exact ⟨fun x hx => hx.elim, fun l => ⟨fun ⟨r, hr, _⟩ => by simp at hr, fun ⟨_, h⟩ => h.elim⟩⟩
          | some w =>
            rw [h] at this
            refine ⟨this.2.1, ?_, fun r hr => by simp at hr⟩
            symm; rw [Set.eq_empty_iff_forall_notMem]
            rintro x ⟨r, hr, _⟩; simp at hr
      | Lagged p xs a b c =>
        refine ⟨∅, hplain p t ht (hother (by simp)), ?_⟩
        dsimp only
        rw [hfl]; exact ⟨rfl, rfl⟩
      | Let p xs c => exact ⟨∅, hplain p t ht (hother (by simp))⟩
      | Agg p f a g w c => exact ⟨∅, hplain p t ht (hother (by simp))⟩
    · dsimp only at hb
      rw [hv₁, List.getElem?_replicate] at hb
      split_ifs at hb
      cases hb
  · intro p l _ h; exact h.elim
  · intro x hx
    dsimp only at hx
    rw [hempty] at hx; simp at hx
  · dsimp only; rw [hv, List.length_replicate, hk'.1]; exact ⟨rfl, rfl, rfl⟩
  · dsimp only; rw [hv₂, List.length_replicate]
  · intro x hx
    dsimp only at hx
    rw [hempty] at hx; simp at hx
  · intro i d t hd ht
    refine ⟨by dsimp only; rw [hlen]; exact (List.getElem?_eq_some_iff.1 hd).1, fun l hl => ?_⟩
    obtain ⟨d', hd', p, f, args, groups, vars, c, t', rfl, hc, hk, har, hs, hm, hres⟩ := hlive i l hl
    rw [hd] at hd'; cases hd'
    have hother : ∀ w ∈ windows.val, w.1 ≠ p := by
      intro w hw' he
      obtain ⟨⟨xs, a, r, hd''⟩, _⟩ := hw.given w hw'
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hd''
      have : j = i := hG.nodup _ _ _ _ hj hd he
      subst this
      rw [hd] at hj; cases hj
    refine ⟨hc, har, ⟨t', hk⟩, fun r hr => by rw [hs] at hr; simp at hr, ?_, ?_, ?_⟩
    · rw [hs, hm]
      exact ⟨by simp, fun _ _ h => by simp at h, fun r hr => by simp at hr⟩
    · rw [hm, hres]
      exact ⟨by simp, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
        fun _ _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩⟩
    · rw [hres]
      have : resRows G.cells ([] : List (R × alloc.vec.Vec R)) = ∅ := by
        ext x; simp [resRows]
      rw [this]
      exact hplain p t ht hother
  · refine ⟨fun u o _ => ?_, fun u o _ => ?_, fun u q hq => absurd hq (by simp), fun u q hq => absurd hq (by simp)⟩
    · exact ⟨fun h => h.elim, fun ⟨q, hq, _⟩ => by cases hq⟩
    · exact ⟨fun h => h.elim, fun ⟨q, hq, _⟩ => by cases hq⟩

end

/-! ### Runs -/

/-- What an enforcer is asked to do: react to a time-point, or act at the end of a time. -/
inductive Step (R : Type)
  | react (now : U64) (events : alloc.vec.Vec (U32 × R))
  | act (now : U64) (events : alloc.vec.Vec (U32 × R))

/-- Times do not decrease, and no time-point follows at a time that has ended.  The events
    are events of the program. -/
def StepsOk (G : Setup R V) : ℕ → List (Step R) → Prop
  | _, [] => True
  | t₀, .react now events :: l => t₀ ≤ now.val ∧ (∀ x ∈ events.val, EventOk G x) ∧ StepsOk G now.val l
  | t₀, .act now events :: l => t₀ ≤ now.val ∧ (∀ x ∈ events.val, EventOk G x) ∧ StepsOk G (now.val + 1) l

/-- The events of a time-point in the semantics: those given, and the rows that satisfy tests. -/
def inputOf (G : Setup R V) (events : alloc.vec.Vec (U32 × R)) : Set (U32 × List V) :=
  evsOf G.cells events.val ∪ {x | ∃ f, G.kinds[x.1.val]? = some (.Check f) ∧ x.2 ∈ G.S.test f}

theorem inputOf_is {G : Setup R V} {events : alloc.vec.Vec (U32 × R)}
    (h : ∀ x ∈ events.val, EventOk G x) : InputIs G (inputOf G events) events := by
  refine ⟨⟨?_, ?_⟩, h, ?_⟩
  · intro p f hp r
    constructor
    · rintro (⟨y, hy, he⟩ | ⟨f', hf', hr⟩)
      · obtain ⟨⟨t, ht⟩, _⟩ := (h y hy).1
        have : y.1 = p := congrArg Prod.fst he
        rw [this, hp] at ht; cases ht
      · have hf' : G.kinds[p.val]? = some (.Check f') := hf'
        rw [hp] at hf'; cases hf'; exact hr
    · intro hr; exact Or.inr ⟨f, hp, hr⟩
  · rintro p r (⟨y, hy, he⟩ | ⟨f, hf, _⟩) hn
    · obtain ⟨⟨t, ht⟩, _⟩ := (h y hy).1
      have : y.1 = p := congrArg Prod.fst he
      rw [this, hn] at ht; cases ht
    · have hf : G.kinds[p.val]? = some (.Check f) := hf
      rw [hn] at hf; cases hf
  · intro p r hp
    refine ⟨?_, Or.inl⟩
    rintro (hr | ⟨f, hf, _⟩)
    · exact hr
    · obtain ⟨⟨t, ht⟩, _⟩ := hp
      have hf : G.kinds[p.val]? = some (.Check f) := hf
      rw [ht] at hf; cases hf

/-- For each step, the events caused and suppressed, or none if no time-point is inserted. -/
abbrev Output (V : Type) := List (Option (Set (U32 × List V) × Set (U32 × List V)))

/-- What the engine does. -/
noncomputable def runEngine (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) (G : Setup R V) (funs : F) :
    engine.Engine V R → List (Step R) → Result (Output V)
  | _, [] => ok []
  | e, .react now events :: l => do
    let e' ← engine.Engine.react K I J e G.prog funs now events
    let out ← runEngine K I J G funs e' l
    ok (some (evSet G.cells e'.caused.val, evSet G.cells e'.suppressed.val) :: out)
  | e, .act now events :: l => do
    let (b, e') ← engine.Engine.act K I J e G.prog funs now events
    let out ← runEngine K I J G funs e' l
    ok ((if b then some (evSet G.cells e'.caused.val, evSet G.cells e'.suppressed.val) else none) :: out)

/-- What the semantics does, after `len` time-points. -/
noncomputable def runSpec (G : Setup R V) (X : Ext.XProgram G.S.voc) :
    Ext.XState G.S.voc → ℕ → List (Step R) → Option (Output V)
  | _, _, [] => some []
  | s, len, .react now events :: l =>
    (Ext.mu X s len now.val (inputOf G events)).bind fun x =>
      (runSpec G X x.1 (len + 1) l).map (some x.2 :: ·)
  | s, len, .act now events :: l =>
    (Ext.nu X s len now.val (inputOf G events)).bind fun x =>
      (runSpec G X x.1 (if x.2.isSome then len + 1 else len) l).map (x.2 :: ·)

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {G : Setup R V}
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
  {X : Ext.XProgram G.S.voc} (hX : ProgramIs G X)
include hR hf hG hX

theorem runEngine_spec : ∀ (l : List (Step R)) {t₀ τ len : ℕ} {s : Ext.XState G.S.voc}
    {e : engine.Engine V R}, StateIs G t₀ τ len s e → τ ≤ t₀ → StepsOk G t₀ l →
    Ret (runEngine K I J G funs e l) fun out => runSpec G X s len l = some out
  | [], _, _, _, _, _, _, _, _ => ret_ok.2 rfl
  | .react now events :: l, t₀, τ, len, s, e, h, hτ, ⟨ht, hev, hl⟩ => by
    refine (react_spec K I J hR hf hG hX h now (hτ.trans ht) ht (inputOf_is hev)).bind ?_
    rintro e' ⟨s', C, N, hmu, hst, hC, hN, -⟩
    refine (runEngine_spec l hst (le_refl _) hl).bind fun out ho => ret_ok.2 ?_
    show (Ext.mu X s len now.val (inputOf G events)).bind _ = _
    rw [hmu, hC, hN]
    show (runSpec G X s' (len + 1) l).map _ = _
    rw [ho]; rfl
  | .act now events :: l, t₀, τ, len, s, e, h, hτ, ⟨ht, hev, hl⟩ => by
    refine (act_spec K I J hR hf hG hX h now (hτ.trans ht) ht (inputOf_is hev)).bind ?_
    rintro ⟨b, e'⟩ (⟨hb, hnu, τ', hτ', hst⟩ | ⟨hb, s', C, N, hnu, hst, hC, hN, -⟩)
    · have hb : b = false := hb
      subst hb
      refine (runEngine_spec l hst (by omega) hl).bind fun out ho => ret_ok.2 ?_
      show (Ext.nu X s len now.val (inputOf G events)).bind _ = _
      rw [hnu]
      show (runSpec G X s len l).map _ = _
      rw [ho]; rfl
    · have hb : b = true := hb
      subst hb
      refine (runEngine_spec l hst (by omega) hl).bind fun out ho => ret_ok.2 ?_
      show (Ext.nu X s len now.val (inputOf G events)).bind _ = _
      rw [hnu]
      dsimp only at hC hN ⊢
      rw [hC, hN]
      show (runSpec G X s' (len + 1) l).map _ = _
      rw [ho]; rfl

/-- **The engine is correct.**  Started with new tables and run on any steps, if the engine
    returns, then it has caused and suppressed exactly what the semantics prescribes, and
    inserted the same time-points. -/
theorem engine_correct {windows : alloc.vec.Vec (U32 × U64 × Option U64)}
    (hw : WindowsAre G windows.val) (rels : alloc.vec.Vec (Relation V R))
    (hk : SameKinds G.kinds rels.val)
    (hblank : ∀ (p : U32) t, rels.val[p.val]? = some (.Rows t) → Blank G.cells t ∧ t.width.val = G.ar p)
    (l : List (Step R)) (hl : StepsOk G 0 l) :
    Ret (do
      let e ← engine.Engine.new K I G.prog rels windows
      runEngine K I J G funs e l) fun out =>
        runSpec G X ⟨fun _ => ∅, ∅⟩ 0 l = some out :=
  (new_spec' K I hR hG hw rels hk hblank).bind fun _ he =>
    runEngine_spec K I J hR hf hG hX l he (le_refl _) hl

end

end EnfflashCore
