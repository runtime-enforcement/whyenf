/-
  The start of a time-point: forgetting the previous events, preparing the definitions,
  receiving the events, and fulfilling the duties (`enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EnginePhases
import EnfflashCore.EngineNotes

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

/-- Only the rows of the events matter. -/
theorem Inv.congrE {G : Setup R V} {H : ℕ → engine.Def V → Table V R → Prop}
    {Fr : Paper.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E E' : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active : List Bool}
    (M : Inv G H Fr E rels dirty active) (h : ∀ p, IsEvent G p → E' p = E p) :
    Inv G H Fr E' rels dirty active := by
  refine ⟨M.kinds, M.width, M.quiet, M.dirtyLen, M.activeLen, M.tabs, ?_, M.defs⟩
  intro p t hn ht
  have hlt := (List.getElem?_eq_some_iff.1 ht).1
  rw [← M.kinds.1] at hlt
  have := M.kinds.2 _ _ _ (List.getElem?_eq_getElem hlt) ht
  have hp : IsEvent G p := by
    refine ⟨?_, hn⟩
    cases hk : G.kinds[p.val] with
    | Rows t' => exact ⟨t', by rw [List.getElem?_eq_getElem hlt, hk]⟩
    | Test a c => rw [hk] at this; exact this.elim
    | Check f => rw [hk] at this; exact this.elim
  rw [h p hp]; exact M.events p t hn ht

theorem evSet_clear {cells : R → List V} {l : List (Finset R)} {n : ℕ} (x : U32 × List V) :
    x ∈ evSet cells (l.set n ∅) ↔ x ∈ evSet cells l ∧ x.1.val ≠ n := by
  unfold evSet
  simp only [Set.mem_setOf_eq]
  rw [List.getElem?_set]
  by_cases e : n = x.1.val
  · subst e
    constructor
    · rintro ⟨s, hs, r, hr, _⟩
      split_ifs at hs with hh
      · cases hs; simp at hr
      · exact absurd rfl hh
    · rintro ⟨_, h⟩; exact absurd rfl h
  · rw [if_neg e]
    exact ⟨fun h => ⟨h, fun h' => e h'.symm⟩, fun h => h.1⟩

theorem evSet_lt {cells : R → List V} {l : List (Finset R)} {x : U32 × List V}
    (h : x ∈ evSet cells l) : x.1.val < l.length := by
  obtain ⟨s, hs, _⟩ := h; exact (List.getElem?_eq_some_iff.1 hs).1

/-- The state of the engine between time-points: `T` are the tables of the semantics, and
    `E` the rows of the events. -/
structure Idle (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) (E : U32 → Set (List V))
    (e : engine.Engine V R) : Prop where
  rest : Rest G (fun _ => τ) T E e.rels.val e.dirty.val e.active.val e.filled.val
  events : ∀ p l, IsEvent G p → l ∈ E p → (p, l) ∈ evSet G.cells e.input.val ∪ evSet G.cells e.caused.val
  known : ∀ x ∈ evSet G.cells e.input.val ∪ evSet G.cells e.caused.val ∪ evSet G.cells e.suppressed.val,
    IsEvent G x.1
  lens : e.input.val.length = G.kinds.length ∧ e.caused.val.length = G.kinds.length ∧
    e.suppressed.val.length = G.kinds.length
  filledLen : e.filled.val.length = G.prog.defs.val.length
  /-- The relations with events are listed in `eventful`. -/
  listed : ∀ x ∈ evSet G.cells e.input.val ∪ evSet G.cells e.caused.val ∪ evSet G.cells e.suppressed.val,
    x.1 ∈ e.eventful.val
  inRange : ∀ q ∈ e.eventful.val, q.val < G.kinds.length
  liveOk : LiveAll G e.live.val e.rels.val

theorem Idle.noted {G : Setup R V} {τ : ℕ} {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)}
    {e : engine.Engine V R} (h : Idle G τ T E e) (n : Option (alloc.vec.Vec (engine.Note V R))) :
    Idle G τ T E { e with notes := n } :=
  ⟨h.rest, h.events, h.known, h.lens, h.filledLen, h.listed, h.inRange, h.liveOk⟩

/-- What the phases at the start of a time-point leave as it is. -/
def SamePlans (e e' : engine.Engine V R) : Prop :=
  e'.filled = e.filled ∧ e'.timed = e.timed ∧ e'.counted = e.counted ∧ e'.len = e.len ∧
    e'.last = e.last ∧ e'.active = e.active

theorem SamePlans.refl (e : engine.Engine V R) : SamePlans e e := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem SamePlans.trans {e₁ e₂ e₃ : engine.Engine V R} (h : SamePlans e₁ e₂) (h' : SamePlans e₂ e₃) :
    SamePlans e₁ e₃ :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

section
variable (K : coll.Key V) (I : coll.Tuple R V) {G : Setup R V}
  (hR : Rowlike I G.cells) (hG : Good G)
include hR hG

/-! ### Forgetting the events -/

omit hR hG in
theorem has_events_spec (e : engine.Engine V R) (p : Usize) (hl : p.val < e.input.val.length ∧
    p.val < e.caused.val.length ∧ p.val < e.suppressed.val.length) :
    Ret (engine.Engine.has_events K I e p) fun b =>
      (b = false → e.input.val[p.val]? = some ∅ ∧ e.caused.val[p.val]? = some ∅ ∧
        e.suppressed.val[p.val]? = some ∅) ∧
      (b = true → ∃ (s : Finset R), s.Nonempty ∧ (e.input.val[p.val]? = some s ∨
        e.caused.val[p.val]? = some s ∨ e.suppressed.val[p.val]? = some s)) := by
  have hz : ∀ s : Finset R, decide ((0#usize).val < s.card) = true ↔ s.Nonempty := by
    intro s; simp [Finset.card_pos]
  have hz' : ∀ s : Finset R, ¬ decide ((0#usize).val < s.card) = true → s = ∅ := by
    intro s h; rw [hz, Finset.not_nonempty_iff_eq_empty] at h; exact h
  unfold engine.Engine.has_events
  refine (index_ret e.input p hl.1).bind fun s₁ h₁ => ?_
  refine rgo (x := decide ((0#usize).val < s₁.card)) rfl ?_
  refine rgo_if (fun hb => ?_) (fun hb => ?_)
  · exact ret_ok.2 ⟨fun h => absurd h (by simp), fun _ => ⟨s₁, (hz _).1 hb, Or.inl h₁⟩⟩
  refine (index_ret e.caused p hl.2.1).bind fun s₂ h₂ => ?_
  refine rgo (x := decide ((0#usize).val < s₂.card)) rfl ?_
  refine rgo_if (fun hb₂ => ?_) (fun hb₂ => ?_)
  · exact ret_ok.2 ⟨fun h => absurd h (by simp), fun _ => ⟨s₂, (hz _).1 hb₂, Or.inr (Or.inl h₂)⟩⟩
  refine (index_ret e.suppressed p hl.2.2).bind fun s₃ h₃ => ?_
  refine ret_ok.2 ⟨fun h => ?_, fun h => ⟨s₃, (hz _).1 h, Or.inr (Or.inr h₃)⟩⟩
  have hb₃ : ¬ decide ((0#usize).val < s₃.card) = true := by rw [h]; simp
  rw [hz' _ hb] at h₁; rw [hz' _ hb₂] at h₂; rw [hz' _ hb₃] at h₃
  exact ⟨h₁, h₂, h₃⟩

theorem forget_one_spec {τ : ℕ} {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)}
    {e : engine.Engine V R} (h : Rest G (fun _ => τ) T E e.rels.val e.dirty.val e.active.val e.filled.val)
    (hL : LiveAll G e.live.val e.rels.val)
    {p : Usize} {q : U32} (hq : q.val = p.val) (hev : IsEvent G q) (hl : p.val < e.input.val.length ∧
      p.val < e.caused.val.length ∧ p.val < e.suppressed.val.length) :
    Ret (engine.Engine.forget_one K I e G.prog p) fun e' => SamePlans e e' ∧ e'.eventful = e.eventful ∧
      LiveAll G e'.live.val e'.rels.val ∧
      e'.input.val = e.input.val.set p.val ∅ ∧ e'.caused.val = e.caused.val.set p.val ∅ ∧
      e'.suppressed.val = e.suppressed.val.set p.val ∅ ∧
      Rest G (fun _ => τ) T (fun q' => if q' = q then ∅ else E q') e'.rels.val e'.dirty.val
        e'.active.val e'.filled.val := by
  obtain ⟨t, ht, hP, _⟩ := h.eventTable hev
  unfold engine.Engine.forget_one
  refine (index_mut_ret e.input p hl.1).bind ?_
  rintro ⟨s₁, b₁⟩ ⟨_, h₁⟩
  refine rgo (x := (∅ : Finset R)) rfl ?_
  refine (index_mut_ret e.caused p hl.2.1).bind ?_
  rintro ⟨s₂, b₂⟩ ⟨_, h₂⟩
  refine rgo (x := (∅ : Finset R)) rfl ?_
  refine (index_mut_ret e.suppressed p hl.2.2).bind ?_
  rintro ⟨s₃, b₃⟩ ⟨_, h₃⟩
  refine rgo (x := (∅ : Finset R)) rfl ?_
  refine (index_mut_ret e.rels p (by rw [← hq]; exact (List.getElem?_eq_some_iff.1 ht).1)).bind ?_
  rintro ⟨r, b₄⟩ ⟨hr, h₄⟩
  dsimp only at h₁ h₂ h₃ h₄ hr ⊢
  rw [← hq, ht] at hr
  have hr : r = .Rows t := (Option.some.inj hr).symm
  subst hr
  refine Ret.bind (p := fun x : _ × _ × _ × _ => x.1 = b₁ ∅ ∧ x.2.1 = b₂ ∅ ∧ x.2.2.1 = b₃ ∅ ∧
    ∃ t', x.2.2.2 = .Rows t' ∧ Plain G.cells t' ∅ ∧ Same t t') ?_ ?_
  · refine (plain_clear K I hR hP).bind fun t' ht' => ret_ok.2 ⟨rfl, rfl, rfl, t', rfl, ht'⟩
  rintro ⟨x₁, x₂, x₃, x₄⟩ ⟨rfl, rfl, rfl, t', rfl, hP', hS⟩
  refine (index_ret G.prog.readers p (by rw [← hq, hG.readersLen]; exact hev.lt)).bind fun rs hrs => ?_
  refine (mark_spec e.dirty rs (by rw [h.dirtyLen]; exact hG.readersOk rs (List.mem_of_getElem? hrs))).bind ?_
  rintro dirty' ⟨hl, hm⟩
  refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, h₁ _, h₂ _, h₃ _, ?_⟩
  · dsimp only
    rw [h₄, ← hq]
    exact hL.set t' (fun j d hd he => absurd he (hev.2 d (List.mem_of_getElem? hd))) (fun j d hd he =>
      absurd he (hev.2 d (List.mem_of_getElem? hd)))
  dsimp only
  rw [h₄, ← hq]
  refine h.event hG (restFresh_isLocal G T) hev ht hS.width hl
    (Or.inr ⟨rs, by rw [hq]; exact hrs, hm⟩) ?_ ?_
  · rw [if_pos rfl]; exact hP'
  · intro q' hne; rw [if_neg hne]

theorem forget_events_spec {τ : ℕ} {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)}
    {e : engine.Engine V R} (h : Idle G τ T E e) :
    Ret (engine.Engine.forget_events K I e G.prog) fun e' => SamePlans e e' ∧
      Idle G τ T (fun _ => ∅) e' ∧ evSet G.cells e'.input.val = ∅ ∧
      evSet G.cells e'.caused.val = ∅ ∧ evSet G.cells e'.suppressed.val = ∅ := by
  unfold engine.Engine.forget_events
  refine Ret.bind (p := fun _ => True) (by cases e.notes <;> exact ret_ok.2 trivial) fun ns _ => ?_
  unfold engine.Engine.forget_events_loop
  simp only [core.mem.replace]
  set ev := e.eventful with hev
  refine Ret.loop (fun y : engine.Engine V R × Usize => SamePlans e y.1 ∧ y.1.eventful.val = [] ∧
    Idle G τ T (fun q => if q ∈ ev.val.take y.2.val then ∅ else E q) { y.1 with eventful := ev } ∧
    ∀ x ∈ evSet G.cells y.1.input.val ∪ evSet G.cells y.1.caused.val ∪ evSet G.cells y.1.suppressed.val,
      x.1 ∈ ev.val.drop y.2.val) (fun y => ev.val.length - y.2.val) _ ?_ ?_
  · rintro ⟨e₁, i⟩ ⟨hS, hE₁, hI, hx⟩
    dsimp only at hS hE₁ hI hx
    unfold engine.Engine.forget_events_loop.body
    by_cases hlt : i.val < ev.val.length
    · simp only [(lt_len _ i).2 hlt, if_true]
      refine rgo (index_eq _ i hlt) ?_
      set q := ev.val[i.val] with hqdef
      refine rgo (x := UScalar.cast .Usize q) rfl ?_
      have hq : q.val = (UScalar.cast .Usize q).val := (cast_val q).symm
      set p := UScalar.cast .Usize q with hpdef
      have htake : ∀ q' : U32, q' ∈ ev.val.take (i.val + 1) ↔ q' ∈ ev.val.take i.val ∨ q' = q := by
        intro q'
        rw [List.take_succ, List.getElem?_eq_getElem hlt, List.mem_append, Option.toList_some,
          List.mem_singleton]
      have hdrop : ∀ q' : U32, q' ∈ ev.val.drop i.val → q' ≠ q → q' ∈ ev.val.drop (i.val + 1) := by
        intro q' h hne
        rw [List.drop_eq_getElem_cons hlt] at h
        rcases List.mem_cons.1 h with h | h
        · exact absurd h hne
        · exact h
      have hneq : ∀ q' : U32, q'.val ≠ p.val → q' ≠ q := fun q' h e => h (by rw [e, hq])
      have hql : p.val < G.kinds.length := by rw [← hq]; exact hI.inRange q (List.getElem_mem hlt)
      have hpl : p.val < e₁.input.val.length ∧ p.val < e₁.caused.val.length ∧ p.val < e₁.suppressed.val.length :=
        ⟨hql.trans_eq hI.lens.1.symm, hql.trans_eq hI.lens.2.1.symm, hql.trans_eq hI.lens.2.2.symm⟩
      refine (has_events_spec K I e₁ p hpl).bind ?_
      rintro b ⟨hbf, hbt⟩
      refine Ret.bind (p := fun e₂ : engine.Engine V R => SamePlans e₁ e₂ ∧ e₂.eventful.val = [] ∧
        Idle G τ T (fun q' => if q' ∈ ev.val.take (i.val + 1) then ∅ else E q') { e₂ with eventful := ev } ∧
        ∀ x ∈ evSet G.cells e₂.input.val ∪ evSet G.cells e₂.caused.val ∪ evSet G.cells e₂.suppressed.val,
          x.1 ∈ ev.val.drop (i.val + 1)) ?_ ?_
      · refine rgo_if (fun hb => ?_) (fun hb => ?_)
        · have hevq : IsEvent G q := by
            obtain ⟨s, ⟨r, hr⟩, hs⟩ := hbt hb
            refine hI.known (q, G.cells r) ?_
            show (q, G.cells r) ∈ evSet G.cells e₁.input.val ∪ evSet G.cells e₁.caused.val ∪
              evSet G.cells e₁.suppressed.val
            rw [← hq] at hs
            rcases hs with hs | hs | hs
            · exact Or.inl (Or.inl ⟨s, hs, r, hr, rfl⟩)
            · exact Or.inl (Or.inr ⟨s, hs, r, hr, rfl⟩)
            · exact Or.inr ⟨s, hs, r, hr, rfl⟩
          refine (forget_one_spec K I hR hG (e := e₁) hI.rest hI.liveOk hq hevq hpl).mono ?_
          rintro e₂ ⟨hS₂, hev₂, hL₂, h₁, h₂, h₃, hM⟩
          have hclr : ∀ x ∈ evSet G.cells e₂.input.val ∪ evSet G.cells e₂.caused.val ∪
              evSet G.cells e₂.suppressed.val, (x ∈ evSet G.cells e₁.input.val ∪
                evSet G.cells e₁.caused.val ∪ evSet G.cells e₁.suppressed.val) ∧ x.1.val ≠ p.val := by
            intro x hx'
            rw [h₁, h₂, h₃] at hx'
            rcases hx' with (h | h) | h
            · exact ⟨Or.inl (Or.inl ((evSet_clear _).1 h).1), ((evSet_clear _).1 h).2⟩
            · exact ⟨Or.inl (Or.inr ((evSet_clear _).1 h).1), ((evSet_clear _).1 h).2⟩
            · exact ⟨Or.inr ((evSet_clear _).1 h).1, ((evSet_clear _).1 h).2⟩
          refine ⟨hS₂, by rw [hev₂]; exact hE₁, ⟨?_, ?_, ?_, ?_, ?_, ?_, hI.inRange, hL₂⟩, ?_⟩
          · refine hM.congrE fun q' _ => ?_
            by_cases hqq : q' = q
            · subst hqq; rw [if_pos rfl, if_pos ((htake _).2 (Or.inr rfl))]
            · rw [if_neg hqq]
              by_cases hl : q' ∈ ev.val.take i.val
              · rw [if_pos hl, if_pos ((htake _).2 (Or.inl hl))]
              · rw [if_neg hl, if_neg (fun h => ((htake _).1 h).elim hl hqq)]
          · intro q' l hq' hl
            split_ifs at hl with hlq
            · exact hl.elim
            · have hne : q'.val ≠ p.val := fun h => hlq ((htake _).2 (Or.inr
                (UScalar.eq_of_val_eq (by rw [h, ← hq]))))
              have := hI.events q' l hq' (by rw [if_neg (fun h => hlq ((htake _).2 (Or.inl h)))]; exact hl)
              show (q', l) ∈ evSet G.cells e₂.input.val ∪ evSet G.cells e₂.caused.val
              rw [h₁, h₂]
              exact this.imp (fun h => (evSet_clear _).2 ⟨h, hne⟩) (fun h => (evSet_clear _).2 ⟨h, hne⟩)
          · intro x hx'
            exact hI.known x (hclr x hx').1
          · show e₂.input.val.length = _ ∧ e₂.caused.val.length = _ ∧ e₂.suppressed.val.length = _
            rw [h₁, h₂, h₃]; simpa using hI.lens
          · show e₂.filled.val.length = _
            rw [hS₂.1]; exact hI.filledLen
          · intro x hx'
            exact List.mem_of_mem_drop (hx x (hclr x hx').1)
          · intro x hx'
            exact hdrop _ (hx x (hclr x hx').1) (hneq _ (hclr x hx').2)
        · have hb : b = false := by simpa using hb
          obtain ⟨h₁, h₂, h₃⟩ := hbf hb
          have hne : ∀ x ∈ evSet G.cells e₁.input.val ∪ evSet G.cells e₁.caused.val ∪
              evSet G.cells e₁.suppressed.val, x.1.val ≠ p.val := by
            rintro x ((⟨s, hs, r, hr, _⟩ | ⟨s, hs, r, hr, _⟩) | ⟨s, hs, r, hr, _⟩) he
            · rw [he, h₁] at hs; cases hs; simp at hr
            · rw [he, h₂] at hs; cases hs; simp at hr
            · rw [he, h₃] at hs; cases hs; simp at hr
          refine ret_ok.2 ⟨.refl _, hE₁, ⟨hI.rest.congrE ?_, ?_, hI.known, hI.lens, hI.filledLen,
            hI.listed, hI.inRange, hI.liveOk⟩, fun x hx' => hdrop _ (hx x hx') (hneq _ (hne x hx'))⟩
          · intro q' hq'
            by_cases hl : q' ∈ ev.val.take i.val
            · rw [if_pos hl, if_pos ((htake _).2 (Or.inl hl))]
            · rw [if_neg hl]
              by_cases hl' : q' ∈ ev.val.take (i.val + 1)
              · rw [if_pos hl']
                symm
                rw [Set.eq_empty_iff_forall_notMem]
                intro l hl₂
                have hqq := ((htake _).1 hl').resolve_left hl
                refine hne (q', l) (Or.inl (hI.events q' l hq' ?_)) (by rw [hqq, hq])
                rw [if_neg hl]; exact hl₂
              · rw [if_neg hl']
          · intro q' l hq' hl
            split_ifs at hl with hlq
            · exact hl.elim
            · exact hI.events q' l hq' (by rw [if_neg (fun h => hlq ((htake _).2 (Or.inl h)))]; exact hl)
      · rintro e₂ ⟨hS₂, hE₂, hI₂, hx₂⟩
        refine (ret_succ i).bind fun j hj => ret_ok.2 ?_
        dsimp only
        rw [hj]
        exact ⟨⟨hS.trans hS₂, hE₂, hI₂, hx₂⟩, by omega⟩
    · simp only [(lt_len _ i).not.2 hlt, if_false]
      have hno : ∀ x ∈ evSet G.cells e₁.input.val ∪ evSet G.cells e₁.caused.val ∪
          evSet G.cells e₁.suppressed.val, False := by
        intro x hx'
        have := hx x hx'
        rw [List.drop_eq_nil_of_le (by omega)] at this
        exact List.not_mem_nil this
      refine ret_ok.2 ⟨hS, ⟨hI.rest.congrE ?_, fun _ _ _ h => h.elim, hI.known, hI.lens, hI.filledLen,
        fun x hx' => (hno x hx').elim, fun q hq => by rw [hE₁] at hq; exact absurd hq List.not_mem_nil, hI.liveOk⟩, ?_, ?_, ?_⟩
      · intro q hq
        show ∅ = if q ∈ ev.val.take i.val then ∅ else E q
        split_ifs with hl
        · rfl
        · symm
          rw [Set.eq_empty_iff_forall_notMem]
          intro l hl₂
          exact hno _ (Or.inl (hI.events q l hq (by rw [if_neg hl]; exact hl₂)))
      · exact Set.eq_empty_iff_forall_notMem.2 fun x h => hno x (Or.inl (Or.inl h))
      · exact Set.eq_empty_iff_forall_notMem.2 fun x h => hno x (Or.inl (Or.inr h))
      · exact Set.eq_empty_iff_forall_notMem.2 fun x h => hno x (Or.inr h)
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, fun x hx' => by simpa using h.listed x hx'⟩
    have : (fun q => if q ∈ ev.val.take (0#usize).val then ∅ else E q) = E := by
      funext q; simp
    rw [this]; exact h.noted ns

/-! ### Preparing the definitions -/

omit hR hG in
theorem in_window_spec (fl : Option U64) (a : U64) (b : Option U64) (now : U64)
    (h : ∀ f ∈ fl, f.val ≤ now.val) :
    Ret (engine.in_window fl a b now) fun x => x = true ↔
      ∃ f ∈ fl, a.val ≤ now.val - f.val ∧ ∀ b' ∈ b, now.val - f.val ≤ b'.val := by
  unfold engine.in_window
  cases fl with
  | none => exact ret_ok.2 (by simp)
  | some f =>
    have hf : f.val ≤ now.val := h f rfl
    refine (ret_of_spec (p := fun g : U64 => g.val = now.val - f.val)
      (WP.spec_mono (U64.sub_spec hf) fun g hg => by omega)).bind fun g hg => ?_
    refine rgo_if (fun hlt => ?_) (fun hlt => ?_)
    · have hlt : g.val < a.val := hlt
      refine ret_ok.2 ?_
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Bool.false_eq_true, false_iff]
      rintro ⟨h₁, _⟩; omega
    · have hlt : ¬ g.val < a.val := hlt
      cases b with
      | none =>
        refine ret_ok.2 ⟨fun _ => ⟨f, rfl, by omega, fun b' hb' => by cases hb'⟩, fun _ => rfl⟩
      | some b =>
        refine ret_ok.2 ?_
        simp only [Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq', decide_eq_true_eq]
        constructor
        · intro hb
          have hb : g.val ≤ b.val := hb
          exact ⟨by omega, by omega⟩
        · rintro ⟨_, hb⟩
          show g.val ≤ b.val
          omega

/-- The invariant while the first `n` definitions have been prepared. -/
abbrev Prep (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) (E : U32 → Set (List V)) (n : ℕ)
    (rels : List (Relation V R)) (dirty active : List Bool) (filled : List (Option U64)) : Prop :=
  Inv G (fun j d t => if j < n then Held G.cells (G.win (defName d)) τ (T (defName d)) d t else
      Rested G.cells (G.win (defName d)) τ (filled[j]?.getD none) (T (defName d)) d t)
    (fun RI b j d t => if j < n then Fresh G.cells (G.win (defName d)) τ (T (defName d)) RI b d t else
      RestFresh G.cells (T (defName d)) RI b d t) E rels dirty active

omit hR hG in
theorem prep_isLocal (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) (n : ℕ) :
    IsLocal (S := G.S) (fun RI b j d (t : Table V R) =>
      if j < n then Fresh G.cells (G.win (defName d)) τ (T (defName d)) RI b d t else
        RestFresh G.cells (T (defName d)) RI b d t) := by
  intro RI RI' b j d t h hF
  split_ifs at hF ⊢ with hj
  · exact fresh_isLocal G τ T RI RI' b j d t h hF
  · exact restFresh_isLocal G T RI RI' b j d t h hF

omit hR hG in
theorem ite_succ {α : Sort*} {j i : ℕ} (h : j ≠ i) (x y : α) :
    (if j < i + 1 then x else y) = if j < i then x else y := by
  by_cases hj : j < i
  · rw [if_pos hj, if_pos (by omega)]
  · rw [if_neg hj, if_neg (by omega)]

omit hR hG in
/-- Without a window, a table to which its changes have been made already stays as it is. -/
theorem means_stable {cells : R → List V} {τ : ℕ} {s : State R} {X : Set (ℕ × List V)}
    {rm ad : Set (List V)} (h : Means cells none τ s X) (hs : Stable X rm ad) :
    Means cells none τ s (updated X τ rm ad) := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun x hx => ?_, fun l => (h₂ l).trans ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · rcases hx with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact h₁ x hx
    · omega
  · by_cases hl : l ∈ rm
    · exact ⟨τ, Or.inr ⟨rfl, hs.2 l hl ⟨k, hk⟩⟩⟩
    · exact ⟨k, Or.inl ⟨hk, hl⟩⟩
  · rcases hk with ⟨hk, _⟩ | ⟨_, hk⟩
    · exact ⟨k, hk⟩
    · exact hs.1 hk

theorem prepare_one_spec {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)} {now : U64}
    {e : engine.Engine V R} (i : Usize) (hi : i.val < G.prog.defs.val.length)
    (hfl : e.filled.val.length = G.prog.defs.val.length)
    (M : Prep G now.val T E i.val e.rels.val e.dirty.val e.active.val e.filled.val)
    (hL : LiveAll G e.live.val e.rels.val) :
    Ret (engine.Engine.prepare_one K I e G.prog now i) fun e' =>
      (∃ v w, e' = { e with rels := v, dirty := w }) ∧
      Prep G now.val T E (i.val + 1) e'.rels.val e'.dirty.val e'.active.val e'.filled.val ∧
      LiveAll G e'.live.val e'.rels.val := by
  unfold engine.Engine.prepare_one
  refine (index_ret G.prog.defs i hi).bind fun d hd => ?_
  have hmem := List.mem_of_getElem? hd
  -- when only the meaning of the table changes
  have hstay : (∀ t, Rested G.cells (G.win (defName d)) now.val (e.filled.val[i.val]?.getD none)
        (T (defName d)) d t → Held G.cells (G.win (defName d)) now.val (T (defName d)) d t ∧
        ∀ b, RestFresh G.cells (T (defName d)) (interp G e.rels.val) b d t →
          Fresh G.cells (G.win (defName d)) now.val (T (defName d)) (interp G e.rels.val) b d t) →
      (∃ v w, e = { e with rels := v, dirty := w }) ∧
      Prep G now.val T E (i.val + 1) e.rels.val e.dirty.val e.active.val e.filled.val ∧
      LiveAll G e.live.val e.rels.val := by
    intro hd'
    refine ⟨⟨_, _, rfl⟩, M.mono rfl fun j d' t hj h => ?_, hL⟩
    by_cases hji : j = i.val
    · subst hji
      rw [hd] at hj; cases hj
      rw [if_neg (by omega)] at h
      obtain ⟨g₁, g₂⟩ := hd' t h
      refine ⟨by rw [if_pos (by omega)]; exact g₁, fun b hb _ => ⟨hb, fun hF => ?_⟩⟩
      rw [if_neg (by omega)] at hF
      rw [if_pos (by omega)]; exact g₂ b hF
    · refine ⟨by rw [ite_succ hji]; exact h, fun b hb _ => ⟨hb, fun hF => ?_⟩⟩
      rw [ite_succ hji]; exact hF
  cases d with
  | Let p xs c => exact ret_ok.2 (hstay fun t h => ⟨h, fun _ h' => h'⟩)
  | Agg p f a g v c => exact ret_ok.2 (hstay fun t h => ⟨h, fun _ h' => h'⟩)
  | Table p xs a r =>
    refine (table_mut_ret e.rels p (M.table hG hmem)).bind ?_
    rintro ⟨t, back⟩ ⟨ht, hback⟩
    dsimp only at ht hback
    obtain ⟨h₁, h₂⟩ := M.defs i.val _ t hd ht
    rw [if_neg (by omega)] at h₁
    obtain ⟨hj, hb, s, hT, hM⟩ := h₁
    obtain ⟨rs, hrs⟩ := M.hasReaders hG ht
    refine (tab_arm K I hR hT).bind ?_
    rintro t₁ ⟨hT₁, hw₁, hwd₁, hj₁, hr₁, hc₁⟩
    have hL₁ : LiveAll G e.live.val (e.rels.val.set p.val (.Rows t₁)) :=
      liveAll_step hG hL hd (by intros; simp) ht t₁
    refine (index_ret e.active i (by rw [M.activeLen]; exact hi)).bind fun b hb' => ?_
    -- the new invariant
    have key : ∀ dirty' : List Bool, dirty'.length = e.dirty.val.length →
        (∀ j : ℕ, j ≠ i.val → dirty'[j]? = e.dirty.val[j]?) →
        (dirty'[i.val]? = some false → e.dirty.val[i.val]? = some false ∧ (b = false ∨ t₁.window = none)) →
        Prep G now.val T E (i.val + 1) (e.rels.val.set p.val (.Rows t₁)) dirty' e.active.val
          e.filled.val := by
      intro dirty' hl ho hi
      refine M.step hG (prep_isLocal G now.val T _) ht hwd₁
        (fun hp => hc₁.trans (M.quiet p t hp ht)) hl rfl hrs (fun _ _ => Or.inl hr₁) (tab_hasRows hT₁)
        ?_ ?_ (fun h => absurd rfl (h _ hmem)) (fun _ _ => rfl)
      · intro j d' t' hd' hne _
        have hji : j ≠ i.val := by rintro rfl; rw [hd] at hd'; cases hd'; exact hne rfl
        refine ⟨fun h => by rw [ite_succ hji]; exact h, fun h => ⟨by rw [← ho j hji]; exact h, rfl,
          fun b _ h => by rw [ite_succ hji]; exact h⟩⟩
      · intro j d' hd' he
        have : j = i.val := hG.nodup _ _ _ _ hd' hd he
        subst this
        rw [hd] at hd'; cases hd'
        have hM₁ : Means G.cells t₁.window now.val s (T p) := by rw [hw₁]; exact hM
        have hb₁ : bounds t₁.window = G.win p := by rw [hw₁]; exact hb
        refine ⟨by rw [if_pos (by omega)]; exact ⟨hj₁, hb₁, s, s, hT₁, hM₁⟩, fun b' hdi hb'' => ?_⟩
        obtain ⟨g₁, hbw⟩ := hi hdi
        rw [hb'] at hb''; cases hb''
        have := h₂ b g₁ hb'
        rw [if_neg (by omega)] at this
        obtain ⟨g₂, g₃⟩ := this
        rw [if_pos (by omega)]
        refine ⟨hj₁, hb₁, ⟨s, s, hT₁, hM₁, ?_⟩, g₂⟩
        rcases hbw with rfl | hwn
        · obtain ⟨e₁, e₂⟩ := g₂ rfl
          rw [e₁, e₂]
          have : updated (T p) now.val (∅ : Set (List V)) ∅ = T p := by
            ext x; simp [updated]
          show Means G.cells t₁.window now.val s (updated (T p) now.val ∅ ∅)
          rw [this]; exact hM₁
        · show Means G.cells t₁.window now.val s (updated (T p) now.val _ _)
          rw [hwn] at hM₁ ⊢
          exact means_stable hM₁ g₃
    refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
    · refine rgo (x := core.option.Option.is_some t₁.window) rfl ?_
      refine rgo_if (fun hw => ?_) (fun hw => ?_)
      · refine (index_mut_ret e.dirty i (by rw [M.dirtyLen]; exact hi)).bind ?_
        rintro ⟨_, b₂⟩ ⟨hdi, h₂'⟩
        refine ret_ok.2 ⟨⟨_, _, rfl⟩, ?_, ?_⟩
        · dsimp only at h₂' hdi ⊢
          rw [hback, h₂']
          refine key _ (by simp) (fun j hj => List.getElem?_set_ne (Ne.symm hj)) (fun h => ?_)
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hdi).1] at h; cases h
        · show LiveAll G e.live.val (back t₁).val
          rw [hback]; exact hL₁
      · have hwn : t₁.window = none := by
          cases hwin : t₁.window with
          | none => rfl
          | some w => rw [hwin] at hw; simp [core.option.Option.is_some] at hw
        refine ret_ok.2 ⟨⟨_, _, rfl⟩, ?_, ?_⟩
        · dsimp only
          rw [hback]
          exact key _ rfl (fun _ _ => rfl) (fun h => ⟨h, Or.inr hwn⟩)
        · show LiveAll G e.live.val (back t₁).val
          rw [hback]; exact hL₁
    · refine ret_ok.2 ⟨⟨_, _, rfl⟩, ?_, ?_⟩
      · dsimp only
        rw [hback]
        exact key _ rfl (fun _ _ => rfl) (fun h => ⟨h, Or.inl (by simpa using hbf)⟩)
      · show LiveAll G e.live.val (back t₁).val
        rw [hback]; exact hL₁
  | Lagged p xs a b c =>
    refine (index_ret e.filled i (by rw [hfl]; exact hi)).bind fun fl hfl' => ?_
    have hgd : e.filled.val[i.val]?.getD none = fl := by rw [hfl']; rfl
    obtain ⟨t₀, ht₀⟩ := M.table hG hmem
    obtain ⟨h₁, _⟩ := M.defs i.val _ t₀ hd ht₀
    rw [if_neg (by omega), hgd] at h₁
    have hle : ∀ f ∈ fl, f.val ≤ now.val := by
      obtain ⟨A, _, hf⟩ := h₁
      intro f hf'; cases hf'; exact hf.1
    refine (in_window_spec fl a b now hle).bind fun x hx => ?_
    refine rgo_if (fun hxt => ?_) (fun hxf => ?_)
    · refine ret_ok.2 (hstay ?_)
      rintro t ⟨A, hA, hf⟩
      obtain ⟨f, hff, hwin⟩ := hx.1 hxt
      cases hff
      rw [hgd] at hf
      obtain ⟨hle, hX⟩ := hf
      have : Plain G.cells t {l | ∃ k, (k, l) ∈ T p ∧ k ≤ now.val ∧ a.val ≤ now.val - k ∧
          ∀ b' ∈ b, now.val - k ≤ b'.val} := by
        convert hA using 1
        ext l
        rw [show T p = _ from hX]
        constructor
        · rintro ⟨k, ⟨_, hl⟩, _⟩; exact hl
        · intro hl; exact ⟨f.val, ⟨rfl, hl⟩, hle, hwin⟩
      exact ⟨this, fun _ h => ⟨this, h⟩⟩
    · refine (index_mut_ret e.dirty i (by rw [M.dirtyLen]; exact hi)).bind ?_
      rintro ⟨_, bd⟩ ⟨hdi, hbd⟩
      dsimp only at hbd hdi
      have hlt : i.val < e.dirty.val.length := (List.getElem?_eq_some_iff.1 hdi).1
      refine (table_mut_ret e.rels p (M.table hG hmem)).bind ?_
      rintro ⟨t, back⟩ ⟨ht, hback⟩
      dsimp only at ht hback
      obtain ⟨h₂, _⟩ := M.defs i.val _ t hd ht
      rw [if_neg (by omega), hgd] at h₂
      obtain ⟨A, hA, hf⟩ := h₂
      refine (plain_clear K I hR hA).bind ?_
      rintro t₁ ⟨hP, hS⟩
      have hempty : Plain G.cells { t₁ with changed := false } {l | ∃ k, (k, l) ∈ T p ∧ k ≤ now.val ∧
          a.val ≤ now.val - k ∧ ∀ b' ∈ b, now.val - k ≤ b'.val} := by
        have : {l | ∃ k, (k, l) ∈ T p ∧ k ≤ now.val ∧ a.val ≤ now.val - k ∧
            ∀ b' ∈ b, now.val - k ≤ b'.val} = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro l ⟨k, hk, _, hk₁, hk₂⟩
          cases fl with
          | none => rw [show T p = ∅ from hf.1] at hk; exact hk
          | some f =>
            rw [show T p = _ from hf.2] at hk
            obtain ⟨rfl, _⟩ := hk
            exact hxf (hx.2 ⟨f, rfl, hk₁, hk₂⟩)
        rw [this]
        exact hP.take (fun _ _ h => tab_unchanged h) rfl rfl
      -- the definition is to be filled again
      have M' : Prep G now.val T E i.val e.rels.val (bd true).val e.active.val e.filled.val := by
        refine M.mono (by rw [hbd, List.length_set]) fun j d' t' hd' h => ⟨h, fun b' hb₁ _ => ?_⟩
        have hji : j ≠ i.val := by
          rintro rfl; rw [hbd, List.getElem?_set_self hlt] at hb₁; cases hb₁
        rw [hbd, List.getElem?_set_ne (Ne.symm hji)] at hb₁
        exact ⟨hb₁, id⟩
      refine (replace_spec K I hR hG (prep_isLocal G now.val T (i.val + 1)) (e := { e with dirty := bd true })
        M' hd ht hback hS.width
        hS.quiet ?_ ?_ ?_ ?_ (fun v w => { e with rels := v, dirty := w })
        (fun _ _ => ⟨rfl, rfl, rfl⟩) (H' := fun j d t => if j < i.val + 1 then
          Held G.cells (G.win (defName d)) now.val (T (defName d)) d t else
          Rested G.cells (G.win (defName d)) now.val (e.filled.val[j]?.getD none) (T (defName d)) d t)).mono ?_
      · rw [if_pos (by omega)]; exact hempty
      · intro b' hb₁ _
        have hb₁ : (bd true).val[i.val]? = some false := hb₁
        rw [hbd, List.getElem?_set_self hlt] at hb₁; cases hb₁
      · exact hempty.rows.1
      · intro j d' t' hji _
        exact ⟨fun h => by rw [ite_succ hji]; exact h, fun _ h => by rw [ite_succ hji]; exact h⟩
      · rintro e' ⟨⟨v, w, rfl⟩, ⟨t₂, hr⟩, hM₂⟩
        have hr : v.val = e.rels.val.set p.val (.Rows t₂) := hr
        refine ⟨⟨_, _, rfl⟩, hM₂, ?_⟩
        show LiveAll G e.live.val v.val
        rw [hr]; exact liveAll_step hG hL hd (by intros; simp) ht t₂

theorem prepare_spec {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)} {now : U64}
    {e : engine.Engine V R} (hfl : e.filled.val.length = G.prog.defs.val.length)
    (M : Rest G (fun _ => now.val) T E e.rels.val e.dirty.val e.active.val e.filled.val)
    (hL : LiveAll G e.live.val e.rels.val) :
    Ret (engine.Engine.prepare K I e G.prog now) fun e' =>
      (∃ v w, e' = { e with rels := v, dirty := w }) ∧
      Mid G now.val T E e'.live.val e'.rels.val e'.dirty.val e'.active.val := by
  unfold engine.Engine.prepare engine.Engine.prepare_loop
  refine Ret.vec_loop G.prog.defs (fun n (e' : engine.Engine V R) =>
    (∃ v w, e' = { e with rels := v, dirty := w }) ∧
    Prep G now.val T E n e'.rels.val e'.dirty.val e'.active.val e'.filled.val ∧
    LiveAll G e'.live.val e'.rels.val) _ ?_ ?_
    ⟨⟨_, _, rfl⟩, by simpa [Prep] using M, hL⟩
  · rintro e₁ i h ⟨⟨v, w, rfl⟩, hM, hL₁⟩
    unfold engine.Engine.prepare_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine (prepare_one_spec K I hR hG i h (by exact hfl) hM hL₁).bind ?_
    rintro e₂ ⟨⟨v', w', rfl⟩, hM₂, hL₂⟩
    exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ⟨_, _, rfl⟩, hM₂, hL₂⟩
  · rintro e₁ i ⟨hS, hM, hL₁⟩ h
    unfold engine.Engine.prepare_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    refine ret_ok.2 ⟨hS, hM.monoT rfl fun j d t hd ht h => ?_⟩
    have hj := (List.getElem?_eq_some_iff.1 hd).1
    rw [if_pos hj] at h
    exact ⟨⟨h, hL₁ j d t hd ht⟩, fun b hb _ => ⟨hb, fun hF => by rw [if_pos hj] at hF; exact hF⟩⟩

end

end EnfflashCore
