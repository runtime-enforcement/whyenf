/-
  **One time-point by names and by numbers**: the obligations that are due (`Made.valid_rel`), `μ` (`Made.mu_rel`) and `ν`
  (`Made.nu_rel`) are the same.
-/
import Proof.Named.EfStore

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} [NamesOf M] {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {T : Type} {Ev : String → Prop} {items : List SrcItem} {s0 : Load.St} {l : Efc.Core.Loaded}
  {table : ℕ → table.Table V T} {prog : engine.Program V} {kinds : List (eval.Relation V T)}
  {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

theorem rel_map {α β γ δ : Type*} {Rl : α → β → Prop} {Rl' : γ → δ → Prop} {a : Option α} {b : Option β} {f : α → γ} {g : β → δ}
    (h : Option.Rel Rl a b) (hf : ∀ x y, Rl x y → Rl' (f x) (g y)) : Option.Rel Rl' (a.map f) (b.map g) := by
  cases h with
  | none => exact .none
  | some h => exact .some (hf _ _ h)

/-- `validate` holds for all values of its other variables, as `Draft.due` says it. -/
theorem valid_holds {R : Rels V} {v : Vl M} {φ : FE} : HoldsFrom R v φ ↔ ∀ u : Vl M, (∀ x d, v x = some d → u x = some d) →
    Draft.Val.dom (V := VE M) u = Draft.Val.dom (V := VE M) v ∪ Draft.Filter.fv (V := VE M) (df φ) → Draft.Filter.holds (V := VE M) R u (df φ) := by
  have : Draft.Filter.fv (V := VE M) (df φ) = {x | x ∈ feVars φ} := by ext x; exact mem_filterVars M x φ
  rw [this]; rfl

/-- The rows of the tables at `τ`, as `Draft.due` reads them. -/
def tabRels (M : Meaning V) [NamesOf M] (items : List SrcItem) (Ts : Draft.Tables (VE M)) (τ : ℕ) : Rels V :=
  fun p => {r | ∃ ℓ cols w a c, Draft.Item.table (L := (VE M).toNames) ℓ false p cols w a c ∈ (prg M items).items ∧ r ∈ Draft.window (V := VE M) (Ts p) τ w}

theorem table_prg {ℓ : Option Draft.Label} {b : Bool} {p : String} {cols : List (Draft.Col (VE M).toNames)} {w : Option (ℕ × Option ℕ)}
    {a : Draft.Clause (VE M).toNames} {c : Option (Draft.Clause (VE M).toNames)}
    (h : Draft.Item.table (L := (VE M).toNames) ℓ b p cols w a c ∈ (prg M items).items) :
    ∃ cols' a' c', SrcItem.table b p cols' w a' c' ∈ items := by
  obtain ⟨d, hd, he⟩ := List.mem_map.1 h
  cases d with
  | table b' p' cols' w' a' c' => simp only [di, Draft.Item.table.injEq] at he; obtain ⟨-, rfl, rfl, -, rfl, -, -⟩ := he; exact ⟨_, _, _, hd⟩
  | _ => cases he

theorem mem_name {d : SrcItem} {n : String} (hd : d ∈ items) (hn : nameOf d = some n) : n ∈ items.filterMap nameOf :=
  List.mem_filterMap.2 ⟨d, hd, hn⟩

section
variable (H : Made M S A Ev items s0 sf l table prog kinds ws)
include H

/-- The relation of an event or a definition is not a comparison. -/
theorem Made.not_check {n : String} (hn : Known Ev items n) {p : ℕ} (hp : sf.numbers.find n = some p) (f : ℕ) :
    l.rels[p]? ≠ some (.check f) := by
  have hdef : ∀ df ∈ l.prog.defs, Efc.Check.defName df = p → l.rels[p]? ≠ some (.check f) := fun df hdf he hf => by
    have := (passes H.hok).names df hdf
    rw [he] at this; unfold Efc.Check.width at this; rw [hf] at this; cases this
  rcases hn with hn | hn
  · obtain ⟨w, b, h⟩ := H.evRows n p hn hp
    rw [h]; simp
  · obtain ⟨d, hd, hq⟩ := List.mem_filterMap.1 hn
    obtain ⟨lets, hl⟩ := in_withLets hd
    have he := in_expandItems hl
    have hf : ∀ {p' : ℕ}, sf.numbers.find n = some p' → p' = p := fun h => by rw [hp] at h; exact (Option.some.inj h).symm
    cases d with
    | rule => cases hq
    | sec => cases hq
    | table lag q cols w a r =>
      obtain rfl : q = n := by simpa [nameOf] using hq
      rcases H.load _ he _ rfl with ⟨df, hdf, hof⟩ | h
      · cases df <;> first | exact hof.elim | exact hdef _ hdf (hf hof.2.1)
      · exact h.elim
    | let_ fl q cols c =>
      obtain rfl : q = n := by simpa [nameOf] using hq
      cases fl
      all_goals
        rcases H.load _ he _ rfl with ⟨df, hdf, hof⟩ | h
        · cases df <;> first | exact hof.elim | exact hdef _ hdf (hf hof.2.1)
        · obtain ⟨-, q', args, body, h1, h2, -⟩ := h
          rw [← hf h1, H.rels, Array.getElem?_toList, h2]; simp
    | agg q cols op ts gs rs c =>
      obtain rfl : q = n := by simpa [nameOf] using hq
      obtain ⟨x, hx⟩ := H.defs _ he
      cases op with
      | builtin o =>
        have hx' : ∃ t r, ts = [t] ∧ pyResults cols rs = [r] := by
          simp only [expandItem, defOf] at hx
          split at hx
          · rename_i t r h1; exact ⟨t, r, rfl, h1⟩
          · cases hx
        obtain ⟨t, r, rfl, h1⟩ := hx'
        have hd' : defOf (expandItem lets (.agg q cols (.builtin o) [t] gs rs c)) = .ok (some (.agg
            ⟨none, q, cols, o, te t, gs, r, ec c, none, firstVars c⟩)) := by
          simp only [expandItem, defOf, h1]; rfl
        obtain ⟨df, hdf, h⟩ := H.agg _ he _ hd'
        cases df <;> first | exact h.elim | exact hdef _ hdf (hf h.1)
      | python g =>
        obtain ⟨df, hdf, h⟩ := H.top _ he _ rfl
        cases df <;> first | exact h.elim | exact hdef _ hdf (hf h.1)

theorem Made.fixed_none {n : String} (hn : Known Ev items n) {p : ℕ} (hp : sf.numbers.find n = some p) :
    (readback S l prog kinds ws tpv).fixed (A.rel n) = ∅ := by
  have hv := (u32_some (H.nums.agree.rel n p hp)).1
  unfold readback; dsimp only
  rw [hv]
  rcases liftRels_get H.kinds p with ⟨-, h1⟩ | ⟨r, k, h1, h2, h3⟩
  · rw [h1]
  · rw [h2]
    cases r with
    | check f => exact absurd h1 (H.not_check hn hp f)
    | rows => simp only [liftRel, Option.some.injEq] at h3; subst h3; rfl
    | test =>
      simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h3
      obtain ⟨_, _, _, _, rfl⟩ := h3; rfl

theorem Made.fixed_cmp {op : Efc.EF.Cmp} {p : ℕ} (hc : CmpIs sf op p) (a b : V) :
    [a, b] ∈ (readback S l prog kinds ws tpv).fixed (A.cmp op) ↔ M.fn (opFn op) [a, b] = Vals.of (.int 1) := by
  have hv := (u32_some (H.nums.agree.cmp op p hc)).1
  unfold readback; dsimp only
  rw [hv]
  obtain ⟨f, hf⟩ := H.cmps op p hc
  rcases liftRels_get H.kinds p with ⟨h1, -⟩ | ⟨r, k, h1, h2, h3⟩
  · rw [hf] at h1; cases h1
  · rw [hf] at h1; cases h1
    simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
    obtain ⟨g, hg, rfl⟩ := h3
    rw [h2]
    exact H.tests op p f g hc hf hg a b

/-- A table of the engine is one of the file. -/
theorem Made.table_back {lb : Option Draft.Label} {q : U32} {cols : List (Draft.Col S.voc.toNames)} {w : Option (ℕ × Option ℕ)} {a : Draft.Clause S.voc.toNames}
    {r : Option (Draft.Clause S.voc.toNames)} (h : Draft.Item.table lb false q cols w a r ∈ (readback S l prog kinds ws tpv).prog.items) :
    ∃ n cols' w' a' r', SrcItem.table false n cols' w' a' r' ∈ items ∧ sf.numbers.find n = some q.val := by
  have hd : (q, Draft.Item.table lb false q cols w a r) ∈ defsOf (readback S l prog kinds ws tpv).prog := mem_defs'.2 ⟨h, rfl⟩
  rcases (H.defsAre (tpv := tpv)).sound _ hd with
    ⟨d, hd, hn, hi⟩ | ⟨t, ht, hn, hi⟩
  · obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right (liftProgram_some H.prog).1 hd
    have hn : defName d = q := hn
    cases defLift hl with
    | table h1 h2 h3 h4 =>
      simp only [defName] at hn; subst hn
      obtain ⟨n, cols', w', a', r', h5, h6⟩ := H.tabs _ _ _ _ hd₀
      exact ⟨n, cols', w', a', r', h5, by rw [(u32_some h1).1]; exact h6⟩
    | _ => exact hi.elim
  · exact hi.elim

/-- **What `validate` reads is the same.** -/
theorem Made.tables_rel {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv) {Ts : Draft.Tables (VE M)} {Te : Draft.Tables S.voc}
    (hT : TablesIs S A items Ts Te) (τ : ℕ) :
    RelsN M S A sf sf.orders (Known Ev items) (tabRels M items Ts τ) (Ext.tablesAt X Te τ) := by
  have hO : ∀ Te τ, Ordered ((defsOf X.prog).map fun d => itemDefn Te τ d.1 d.2) := by subst hX; exact H.ordered
  refine ⟨fun n p hn hp r out hrow => ?_, fun op p hc a b => ?_⟩
  · have hv := (u32_some (H.nums.agree.rel n p hp)).1
    have hfx : X.fixed (A.rel n) = ∅ := by subst hX; exact H.fixed_none hn hp
    simp only [Ext.tablesAt, hfx, Set.mem_empty_iff_false, or_false, tabRels, Set.mem_setOf_eq]
    by_cases ht : ∃ cols w a c, SrcItem.table false n cols w a c ∈ items
    · obtain ⟨cols, w, a, c, hd⟩ := ht
      rw [H.no_order hd rfl (by simp)] at hrow
      obtain rfl : out = r := hrow
      obtain ⟨cols', w', cl, rm, hin, hw, -⟩ := H.table_in hX hd
      have hwin : Draft.window (V := S.voc) (Te (A.rel n)) τ w' = Draft.window (V := VE M) (Ts n) τ w := by
        rw [window_winE, window_winE, hw rfl, hT _ _ _ _ _ _ hd]
      constructor
      · rintro ⟨lb, cols2, w2, a2, r2, h1, h2⟩
        have := name_inj X.prog hO (mem_defs'.2 ⟨hin, rfl⟩ : (A.rel n, _) ∈ defsOf X.prog) h1 rfl
        cases this
        exact ⟨none, _, _, _, _, List.mem_map.2 ⟨_, hd, rfl⟩, hwin ▸ h2⟩
      · rintro ⟨lb, cols2, w2, a2, c2, h1, h2⟩
        obtain ⟨_, _, _, h1⟩ := table_prg h1
        have := names_inj H.nodup h1 hd (p := n) rfl rfl
        cases this
        exact ⟨_, _, _, _, _, hin, hwin ▸ h2⟩
    · constructor
      · rintro ⟨lb, cols2, w2, a2, r2, h1, -⟩
        subst hX
        obtain ⟨n', cols', w', a', r', h3, h4⟩ := H.table_back h1
        rw [hv] at h4
        obtain rfl := H.num_inj hp h4
        exact absurd ⟨_, _, _, _, h3⟩ ht
      · rintro ⟨lb, cols2, w2, a2, c2, h1, -⟩
        obtain ⟨_, _, _, h1⟩ := table_prg h1
        exact absurd ⟨_, _, _, _, h1⟩ ht
  · subst hX
    have hv := (u32_some (H.nums.agree.cmp op p hc)).1
    rw [← H.fixed_cmp (tpv := tpv) hc a b]
    simp only [Ext.tablesAt, Set.mem_setOf_eq]
    refine or_iff_right ?_
    rintro ⟨lb, cols2, w2, a2, r2, h1, -⟩
    obtain ⟨n', cols', w', a', r', h3, h4⟩ := H.table_back h1
    obtain ⟨f, hf⟩ := H.cmps op p hc
    rw [hv] at h4
    exact H.not_check (.inr (mem_name h3 rfl)) h4 f hf

/-- The state by names and by numbers. -/
structure StateIsN (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (sf : Load.St)
    (X : Ext.XProgram S.voc) (s : Draft.EState (VE M)) (e : Ext.XState S.voc) : Prop where
  tables : TablesIs S A items s.T e.T
  duties : DutiesIs M S A Ev items sf X s.Ω e.Ω

/-- The same obligations, all due at one time. -/
structure ReqIs (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (sf : Load.St)
    (O : Set (Draft.Obligation (VE M))) (Oe : Set (Ext.Duty S.voc)) : Prop where
  fwd : ∀ o ∈ O, EvN Ev sf o.e.1 ∧ ∃ e ∈ Oe, e.event = num S A o.e ∧ e.sign = o.sign
  bwd : ∀ e ∈ Oe, ∃ o ∈ O, EvN Ev sf o.e.1 ∧ e.event = num S A o.e ∧ e.sign = o.sign

omit H in
theorem ReqIs.union {O O' : Set (Draft.Obligation (VE M))} {Oe Oe' : Set (Ext.Duty S.voc)} (h : ReqIs M S A Ev items sf O Oe)
    (h' : ReqIs M S A Ev items sf O' Oe') : ReqIs M S A Ev items sf (O ∪ O') (Oe ∪ Oe') := by
  constructor
  · rintro o (ho | ho)
    · obtain ⟨a, e, he, b⟩ := h.fwd o ho; exact ⟨a, e, .inl he, b⟩
    · obtain ⟨a, e, he, b⟩ := h'.fwd o ho; exact ⟨a, e, .inr he, b⟩
  · rintro e (he | he)
    · obtain ⟨o, ho, b⟩ := h.bwd e he; exact ⟨o, .inl ho, b⟩
    · obtain ⟨o, ho, b⟩ := h'.bwd e he; exact ⟨o, .inr ho, b⟩

omit H in
theorem ReqIs.empty {O : Set (Draft.Obligation (VE M))} {Oe : Set (Ext.Duty S.voc)} (h : ReqIs M S A Ev items sf O Oe) : O = ∅ ↔ Oe = ∅ := by
  constructor
  · intro h1; refine Set.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨o, ho, -⟩ := h.bwd e he; rw [h1] at ho; exact ho
  · intro h1; refine Set.eq_empty_of_forall_notMem fun o ho => ?_
    obtain ⟨-, e, he, -⟩ := h.fwd o ho; rw [h1] at he; exact he

/-- **The obligations that are due and valid are the same.** -/
theorem Made.valid_rel {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv) {s : Draft.EState (VE M)} {e : Ext.XState S.voc}
    (h : StateIsN M S A Ev items sf X s e) (τ : ℕ) (k : Draft.DKind × ℕ) :
    ReqIs M S A Ev items sf (Draft.due (V := VE M) (prg M items) s τ k) (Ext.required X e τ k) := by
  have hR := H.tables_rel hX h.tables τ
  constructor
  · rintro o ⟨ho, hk, hv⟩
    obtain ⟨⟨d, k'⟩, hd, hoe⟩ := h.duties.fwd o ho
    have hk' : k' = k := by rw [← hk]; exact hoe.due
    subst hk'
    obtain ⟨φ, hφ, hx, -⟩ := hoe.excuse
    rw [hφ] at hv
    exact ⟨hoe.ev, d, ⟨hd, fun ha => (hx _ _ hR).1 ha (valid_holds.2 hv)⟩, hoe.event, hoe.sign⟩
  · rintro d ⟨hd, hna⟩
    obtain ⟨o, ho, hoe⟩ := h.duties.bwd _ hd
    obtain ⟨φ, hφ, hx, -⟩ := hoe.excuse
    refine ⟨o, ⟨ho, hoe.due.symm, ?_⟩, hoe.ev, hoe.event, hoe.sign⟩
    rw [hφ]
    refine valid_holds.1 ?_
    by_contra hc
    exact hna ((hx _ _ hR).2 hc)

/-- **No obligation for the next time-point is ever excused.** -/
theorem Made.next_valid {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv) {s : Draft.EState (VE M)} {e : Ext.XState S.voc}
    (h : StateIsN M S A Ev items sf X s e) (τ n : ℕ) :
    Ext.required X e τ (.tp, n) = {o | (o, (Draft.DKind.tp, n)) ∈ e.Ω} := by
  ext d
  refine ⟨fun hd => hd.1, fun hd => ⟨hd, fun ha => ?_⟩⟩
  obtain ⟨o, ho, hoe⟩ := h.duties.bwd _ hd
  obtain ⟨φ, -, hx, htp⟩ := hoe.excuse
  refine (hx _ _ (H.tables_rel hX h.tables τ)).1 ha ?_
  rw [htp n hoe.due.symm]
  exact fun _ _ _ => holds_bool.2 rfl

/-- The result of a time-point by names and by numbers. -/
structure OutIs (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (sf : Load.St)
    (X : Ext.XProgram S.voc) (a : Draft.EState (VE M) × Set (Fact V) × Set (Fact V))
    (b : Ext.XState S.voc × Set (Draft.REv S.voc) × Set (Draft.REv S.voc)) : Prop where
  state : StateIsN M S A Ev items sf X a.1 b.1
  caused : FactsIs S A Ev sf a.2.1 b.2.1
  suppressed : FactsIs S A Ev sf a.2.2 b.2.2

/-- **`Saturate` does the same by names and by numbers.** -/
theorem Made.saturate_rel {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv)
    (hS : List.Forall₂ (SecIn M S A Ev items sf X) (Draft.sections (prg M items).items none) (Draft.sections X.prog.items none)) {last : Bool} {n τ : ℕ}
    {s : Draft.EState (VE M)} {e : Ext.XState S.voc} (h : StateIsN M S A Ev items sf X s e) {TP : ℕ → Set (Draft.REv (VE M))}
    {D : Set (Fact V)} {De : Set (Draft.REv S.voc)} (hD : EventsIs M S A Ev sf (D ∪ TP n) De)
    {O : Set (Draft.Obligation (VE M))} {Oe : Set (Ext.Duty S.voc)} (hO : ReqIs M S A Ev items sf O Oe) :
    Option.Rel (fun a b => OutIs M S A Ev items sf X (⟨a.1, s.TN, a.2.2.2⟩, a.2.1, a.2.2.1) b)
      (Draft.Saturate (V := VE M) (prg M items) TP last n ⟨s.T, τ, D, Draft.caused O, Draft.suppressed O⟩ s.TN s.Ω)
      (Ext.Saturate X last n e.T e.Ω τ De Oe) := by
  have hfacts : ∀ (sg : Draft.Sign),
      FactsIs S A Ev sf {f | ∃ o ∈ O, o.sign = sg ∧ o.e = f} {f | ∃ o ∈ Oe, o.sign = sg ∧ o.event = f} := by
    intro sg
    refine ⟨?_, ?_⟩
    · rintro f ⟨o, ho, -, rfl⟩; exact (hO.fwd o ho).1
    · ext f
      constructor
      · rintro ⟨d, hd, h1, rfl⟩
        obtain ⟨o, ho, -, h2, h3⟩ := hO.bwd d hd
        exact ⟨o.e, ⟨o, ho, h3 ▸ h1, rfl⟩, h2.symm⟩
      · rintro ⟨_, ⟨o, ho, h1, rfl⟩, rfl⟩
        obtain ⟨-, d, hd, h2, h3⟩ := hO.fwd o ho
        exact ⟨d, hd, by rw [h3]; exact h1, h2⟩
  have hstart : ActsIs M S A Ev items sf X (s.Ω, Draft.caused O, Draft.suppressed O)
      (e.Ω, {f | ∃ o ∈ Oe, o.sign = .plus ∧ o.event = f}, {f | ∃ o ∈ Oe, o.sign = .minus ∧ o.event = f}) :=
    ⟨h.duties, hfacts .plus, hfacts .minus⟩
  have hrun := H.sections_rel (τ := τ) (n := n) (last := last) hX h.tables hD hS hstart
  rw [saturate_eq]
  exact rel_map hrun fun x y hxy =>
    ⟨⟨H.store_rel hX h.tables hD hxy.caused hxy.suppressed, hxy.duties⟩, hxy.caused, hxy.suppressed⟩

/-- **`μ` is the same by names and by numbers.** -/
theorem Made.mu_rel {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv)
    (hS : List.Forall₂ (SecIn M S A Ev items sf X) (Draft.sections (prg M items).items none) (Draft.sections X.prog.items none)) {n τ : ℕ}
    {s : Draft.EState (VE M)} {e : Ext.XState S.voc} (h : StateIsN M S A Ev items sf X s e) {TP : ℕ → Set (Draft.REv (VE M))}
    {D : Set (Fact V)} {De : Set (Draft.REv S.voc)} (hD : EventsIs M S A Ev sf (D ∪ TP n) De) :
    Option.Rel (OutIs M S A Ev items sf X) (Draft.mu (V := VE M) (prg M items) TP s n τ D) (Ext.mu X e n τ De) := by
  have := rel_map (f := fun a => ((⟨a.1, s.TN, a.2.2.2⟩, a.2.1, a.2.2.1) : Draft.EState (VE M) × Set (Fact V) × Set (Fact V))) (g := id)
    (H.saturate_rel (last := false) (τ := τ) hX hS h hD (H.valid_rel hX h τ (.tp, n))) fun a b h => h
  rw [Option.map_id] at this
  exact this

/-- What `ν` gives, by names and by numbers. -/
def NuIs (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (sf : Load.St)
    (X : Ext.XProgram S.voc) (a : Draft.EState (VE M) × Option (Set (Fact V)))
    (b : Ext.XState S.voc × Option (Set (Draft.REv S.voc) × Set (Draft.REv S.voc))) : Prop :=
  StateIsN M S A Ev items sf X a.1 b.1 ∧ Option.Rel (fun C Ce => FactsIs S A Ev sf C Ce.1) a.2 b.2

/-- **`ν` is the same by names and by numbers.** -/
theorem Made.nu_rel {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv)
    (hS : List.Forall₂ (SecIn M S A Ev items sf X) (Draft.sections (prg M items).items none) (Draft.sections X.prog.items none)) {n τ : ℕ}
    {s : Draft.EState (VE M)} {e : Ext.XState S.voc} (h : StateIsN M S A Ev items sf X s e) {TP : ℕ → Set (Draft.REv (VE M))}
    {De : Set (Draft.REv S.voc)} (hD : EventsIs M S A Ev sf (TP n) De) :
    Option.Rel (NuIs M S A Ev items sf X) (Draft.nu (V := VE M) (prg M items) TP s n τ) (Ext.nu X e n τ De) := by
  classical
  have hO := (H.valid_rel hX h τ (.tp, n)).union (H.valid_rel hX h τ (.ts, τ))
  have hn := H.next_valid hX h τ n
  have hcond : (Draft.due (V := VE M) (prg M items) s τ (.tp, n) ∪ Draft.due (V := VE M) (prg M items) s τ (.ts, τ) = ∅) ↔
      (Ext.required X e τ (.ts, τ) = ∅ ∧ {o | (o, (Draft.DKind.tp, n)) ∈ e.Ω} = ∅) := by
    rw [hO.empty, Set.union_empty_iff, ← hn]; exact and_comm
  have hD' : EventsIs M S A Ev sf (∅ ∪ TP n) De := by rw [Set.empty_union]; exact hD
  unfold Draft.nu Ext.nu
  dsimp only
  by_cases hc : Draft.due (V := VE M) (prg M items) s τ (.tp, n) ∪ Draft.due (V := VE M) (prg M items) s τ (.ts, τ) = ∅
  · rw [if_pos hc, if_pos (hcond.1 hc)]
    exact .some ⟨h, .none⟩
  · rw [if_neg hc, if_neg fun h' => hc (hcond.2 h')]
    have hs := H.saturate_rel (last := true) (τ := τ) hX hS h hD' hO
    rw [Set.union_comm (Ext.required X e τ (.tp, n))] at hs
    exact rel_map hs fun a b hab => ⟨hab.state, .some hab.caused⟩

end

end EnfflashVerified.Gen.Ef.EfProof
