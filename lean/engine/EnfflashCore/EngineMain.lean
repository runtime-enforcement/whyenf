/-
  The engine does what the specification does: `react` is `μ`, and `act` is `ν`
  (`enfflash/core/src/engine.rs`, `Ext.lean`).
-/
import EnfflashCore.EngineCommit

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

/-- The program of the engine is the program `X` of the semantics. -/
structure ProgramIs (G : Setup R V) (X : Ext.XProgram G.S.voc) : Prop where
  defs : DefsAre G X.prog
  excuses : ExcusesAre G X
  sections : List.Forall₂ (SectionIs G.S X) G.prog.sections.val (Draft.sections X.prog.items none)
  rules : ∀ s ∈ G.prog.sections.val, ∀ r ∈ s.rules.val, RuleOk G r

/-- The state `s` of the semantics after `len` time-points, the last one at or before `τ`,
    is that of the engine.  Only the duties due from `t₀` on matter. -/
structure StateIs (G : Setup R V) (t₀ τ len : ℕ) (s : Ext.XState G.S.voc) (e : engine.Engine V R) :
    Prop where
  idle : ∃ E, Idle G τ s.T E e
  duties : DutiesAre G t₀ len s.Ω e.timed e.counted
  len : e.len.val = len

theorem StateIs.noted {G : Setup R V} {t₀ τ len : ℕ} {s : Ext.XState G.S.voc} {e : engine.Engine V R}
    (h : StateIs G t₀ τ len s e) (n : Option (alloc.vec.Vec (engine.Note V R))) : StateIs G t₀ τ len s { e with notes := n } :=
  ⟨h.idle.imp fun _ h => h.noted n, h.duties, h.len⟩

/-- The events `D` of the semantics are those given to the engine, and the rows that satisfy
    tests. -/
structure InputIs (G : Setup R V) (D : Set (U32 × List V)) (events : alloc.vec.Vec (U32 × R)) : Prop where
  ok : InputOk G D
  given : ∀ x ∈ events.val, EventOk G x
  events : ∀ p r, IsEvent G p → ((p, r) ∈ D ↔ (p, r) ∈ evsOf G.cells events.val)

theorem agenda_take {T : Type} (a : coll.Agenda T) (u : U64) :
    Ret (coll.Agenda.take a u) fun x => x.1.val = a u ∧ x.2 = Function.update a u [] := by
  unfold coll.Agenda.take
  split_ifs with h
  · exact ret_ok.2 ⟨by simp, rfl⟩
  · exact ret_fail

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {G : Setup R V}
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
  {X : Ext.XProgram G.S.voc} (hX : ProgramIs G X)
include hR hf hG hX

theorem sections_spec {t₀ : ℕ} {last : Bool} {len : ℕ} {T : Draft.Tables G.S.voc}
    {D : Set (U32 × List V)} (hD : InputOk G D) {e : engine.Engine V R} {x : Ext.Acts G.S.voc}
    (now : U64) (h : Full G t₀ now.val last len T D e x) (hc : Clean G e) :
    Ret (engine.Engine.saturate_loop K I J e G.prog funs now 0#usize) fun y => ∃ e' x',
      y = (e', G.prog.defs, G.prog.sections, G.prog.readers, G.prog.excuses) ∧
      Ext.runSections X last len T now.val D (Draft.sections X.prog.items none) x = some x' ∧ SameInput e e' ∧
      Full G t₀ now.val last len T D e' x' ∧ Clean G e' := by
  have hlen := hX.sections.length_eq
  unfold engine.Engine.saturate_loop
  refine Ret.vec_loop G.prog.sections (fun n (e' : engine.Engine V R) => ∃ x',
    Ext.runSections X last len T now.val D (Draft.sections X.prog.items none) x =
      Ext.runSections X last len T now.val D ((Draft.sections X.prog.items none).drop n) x' ∧ SameInput e e' ∧
    Full G t₀ now.val last len T D e' x' ∧ Clean G e') _ ?_ ?_ ⟨x, rfl, .refl e, h, hc⟩
  · rintro e₁ i hi ⟨x₁, hx₁, hS, hF, hc₁⟩
    unfold engine.Engine.saturate_loop.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine noting_spec K I e₁ (note_spec K I e₁ _) fun ns => ?_
    refine rgo (index_eq _ i hi) ?_
    have hF := hF.noted ns
    have hc₁ : Clean G { e₁ with notes := ns } := hc₁
    have hi' : i.val < (Draft.sections X.prog.items none).length := by rw [← hlen]; exact hi
    refine (run_spec K I J hR hf hG hX.defs hD now hF hc₁ _ (hX.rules _ (List.getElem_mem hi))
      (hX.sections.get hi hi')).bind ?_
    rintro e₂ ⟨x₂, hx₂, hS₂, hF₂, hc₂⟩
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, x₂, ?_, hS.trans hS₂, hF₂, hc₂⟩
    rw [hx₁, List.drop_eq_getElem_cons hi']
    show (Ext.runSection X last len (Draft.sections X.prog.items none)[i.val] T now.val D x₁).bind _ = _
    have hx₂ : Ext.runSection X last len (Draft.sections X.prog.items none)[i.val] T now.val D x₁ = some x₂ := hx₂
    rw [hx₂]; rfl
  · rintro e₁ i ⟨x₁, hx₁, hS, hF, hc₁⟩ hi
    unfold engine.Engine.saturate_loop.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    refine ret_ok.2 ⟨e₁, x₁, rfl, ?_, hS, hF, hc₁⟩
    rw [hx₁, hlen, List.drop_length]; rfl

/-- `saturate` is `Saturate`. -/
theorem saturate_spec {t₀ : ℕ} {last : Bool} {len : ℕ} {T : Draft.Tables G.S.voc}
    {Ω : Ext.Duties G.S.voc} {E : U32 → Set (List V)} {e : engine.Engine V R} (now : U64)
    (hI : Idle G now.val T E e) (hΩ : DutiesAre G t₀ (len + 1) Ω e.timed e.counted)
    (hlast : e.last = last) (hlen : e.len.val = len)
    {D : Set (U32 × List V)} {events : alloc.vec.Vec (U32 × R)} (hD : InputIs G D events)
    (due : alloc.vec.Vec (engine.Obligation V R)) (hdue : ∀ q ∈ due.val, ObligationOk G q) :
    Ret (engine.Engine.saturate K I J e G.prog funs now events due) fun e' => ∃ s' C N,
      Ext.Saturate X last len T Ω now.val D (dutiesOf G due.val) = some (s', C, N) ∧
      StateIs G t₀ now.val (len + 1) s' e' ∧ evSet G.cells e'.caused.val = C ∧
      evSet G.cells e'.suppressed.val = N ∧
      evSet G.cells e'.input.val = evsOf G.cells events.val := by
  unfold engine.Engine.saturate
  refine (forget_events_spec K I hR hG hI).bind ?_
  rintro e₁ ⟨hS₁, hI₁, hin₁, hca₁, hsu₁⟩
  refine (prepare_spec K I hR hG hI₁.filledLen hI₁.rest hI₁.liveOk).bind ?_
  rintro e₂ ⟨⟨v, w, rfl⟩, hM₂⟩
  have hrun : Run G now.val T (evSet G.cells e₁.input.val) { e₁ with rels := v, dirty := w } ∅ ∅ := by
    refine ⟨hM₂.congrE fun p _ => ?_, hca₁, hsu₁, fun x hx => by simp at hx, hI₁.lens.2, fun x hx => ?_, hI₁.inRange⟩
    · rw [hin₁]; ext l; simp [evRows]
    · have hx : x ∈ evSet G.cells e₁.input.val ∪ ∅ ∪ ∅ := hx
      rw [hin₁] at hx; simp at hx
  refine (receive_spec K I hR hG hrun (by exact hI₁.lens.1) events hD.given).bind ?_
  rintro e₃ ⟨hS₃, hl₃, hin₃, hM₃⟩
  have hin₃ : evSet G.cells e₃.input.val = evsOf G.cells events.val := by
    rw [hin₃]; dsimp only; rw [hin₁, Set.empty_union]
  have hM₃ : Run G now.val T D e₃ ∅ ∅ := hM₃.congrD fun p r hp => by rw [hin₃]; exact hD.events p r hp
  refine (fulfil_spec K I hR hG hM₃ due hdue).bind ?_
  rintro e₄ ⟨hS₄, hM₄⟩
  refine (refresh_spec K I J hR hf hG hM₄.mid).bind ?_
  rintro e₅ ⟨⟨v₅, w₅, a₅, l₅, rfl⟩, hM₅, hc₅⟩
  -- the state of the semantics after fulfilling the duties
  have hfull : Full G t₀ now.val last len T D { e₄ with rels := v₅, dirty := w₅, active := a₅, live := l₅ }
      (Ω, duEvents .plus (dutiesOf G due.val), duEvents .minus (dutiesOf G due.val)) := by
    refine ⟨⟨hM₅, hM₄.caused, hM₄.suppressed, hM₄.events, hM₄.lens, hM₄.listed, hM₄.inRange⟩, ?_, ?_, ?_⟩
    · dsimp only
      rw [hS₄.2.2.1, hS₄.2.2.2.1, hS₃.2.1, hS₃.2.2.1, hS₁.2.1, hS₁.2.2.1]; exact hΩ
    · dsimp only
      rw [hS₄.2.2.2.2.2, hS₃.2.2.2.2.1, hS₁.2.2.2.2.1]; exact hlast
    · dsimp only
      rw [hS₄.2.2.2.2.1, hS₃.2.2.2.1, hS₁.2.2.2.1]; exact hlen
  refine (sections_spec K I J hR hf hG hX hD.ok now hfull hc₅).bind ?_
  rintro _ ⟨e₆, x, rfl, hx, hS₆, hF, hc₆⟩
  have hint := interp_eq hG hX.defs hF.run.mid hc₆ (hD.ok.events hF.run.events)
  have hfl₆ : e₆.filled.val.length = G.prog.defs.val.length := by
    rw [hS₆.2]; dsimp only
    rw [hS₄.2.1, hS₃.1]; exact hI₁.filledLen
  refine (commit_engine_spec K I hR hG J hf hF.run.mid hc₆ hfl₆).bind ?_
  rintro e₇ ⟨⟨v₇, w₇, f₇, rfl⟩, hl₇, hL₇, hrest⟩
  refine (ret_add_u64 e₆.len 1#u64).bind fun l hl => ret_ok.2 ?_
  refine ⟨⟨Ext.commit X T now.val D x.2.1 x.2.2, x.1⟩, x.2.1, x.2.2, ?_, ⟨⟨evRows D x.2.2 x.2.1, ?_⟩, ?_, ?_⟩,
    hF.run.caused, hF.run.suppressed, by dsimp only; rw [hS₆.1.trans hS₄.1]; exact hin₃⟩
  · unfold Ext.Saturate
    have hx : Ext.runSections X last len T now.val D (Draft.sections X.prog.items none)
        (Ω, {e | ∃ o ∈ dutiesOf G due.val, o.sign = .plus ∧ o.event = e},
          {e | ∃ o ∈ dutiesOf G due.val, o.sign = .minus ∧ o.event = e}) = some x := hx
    rw [hx]; rfl
  · have hin₆ : e₆.input = e₃.input := hS₆.1.trans hS₄.1
    refine ⟨hrest _ ?_, ?_, ?_, ?_, hl₇.trans hfl₆, ?_, hF.run.inRange, hL₇⟩
    · intro d hd
      show Ext.commit X T now.val D x.2.1 x.2.2 (defName d) = _
      rw [commit_defs hX.defs T now.val D x.2.1 x.2.2 d hd, ← hint]
    · intro p l hp hl
      dsimp only
      rw [hin₆, hin₃, hF.run.caused]
      rcases hl with ⟨hl, _⟩ | hl
      · exact Or.inl ((hD.events p l hp).1 hl)
      · exact Or.inr hl
    · dsimp only
      rw [hin₆, hin₃, hF.run.caused, hF.run.suppressed, Set.union_assoc]
      rintro y (⟨z, hz, rfl⟩ | hy)
      · exact (hD.given z hz).1
      · exact hF.run.events y hy
    · dsimp only
      rw [hin₆]
      exact ⟨hl₃.trans hI₁.lens.1, hF.run.lens⟩
    · dsimp only
      rw [hF.run.caused, hF.run.suppressed]; exact hF.run.listed
  · exact hF.duties
  · show l.val = len + 1
    rw [hl]; show e₆.len.val + 1 = len + 1; rw [hF.len]

/-! ### The enforcer -/

omit hR hf hG hX in
/-- Taking the duties due at `u` out of the plans. -/
theorem DutiesAre.takeCounted {t₀ : ℕ} {Ω : Ext.Duties G.S.voc} {at_ atp : coll.Agenda (engine.Obligation V R)}
    {u : U64} (h : DutiesAre G t₀ u.val Ω at_ atp) :
    DutiesAre G t₀ (u.val + 1) Ω at_ (Function.update atp u []) := by
  refine ⟨h.timed, fun w o hw => ?_, h.timedOk, fun w q hq => ?_⟩
  · have : w ≠ u := by rintro rfl; omega
    rw [Function.update_of_ne this]; exact h.counted w o (by omega)
  · by_cases hw : w = u
    · subst hw; rw [Function.update_self] at hq; cases hq
    · rw [Function.update_of_ne hw] at hq; exact h.countedOk w q hq

omit hR hf hG hX in
theorem DutiesAre.takeTimed {t₀ n₀ : ℕ} {Ω : Ext.Duties G.S.voc} {at_ atp : coll.Agenda (engine.Obligation V R)}
    {u : U64} (h : DutiesAre G t₀ n₀ Ω at_ atp) (ht : t₀ ≤ u.val) :
    DutiesAre G (u.val + 1) n₀ Ω (Function.update at_ u []) atp := by
  refine ⟨fun w o hw => ?_, h.counted, fun w q hq => ?_, h.countedOk⟩
  · have : w ≠ u := by rintro rfl; omega
    rw [Function.update_of_ne this]; exact h.timed w o (by omega)
  · by_cases hw : w = u
    · subst hw; rw [Function.update_self] at hq; cases hq
    · rw [Function.update_of_ne hw] at hq; exact h.timedOk w q hq

omit hR hf hG hX in
/-- What was due earlier does not matter any more. -/
theorem DutiesAre.later {t₀ t₁ n₀ n₁ : ℕ} {Ω : Ext.Duties G.S.voc}
    {at_ atp : coll.Agenda (engine.Obligation V R)} (h : DutiesAre G t₀ n₀ Ω at_ atp) (ht : t₀ ≤ t₁)
    (hn : n₀ ≤ n₁) : DutiesAre G t₁ n₁ Ω at_ atp :=
  ⟨fun w o hw => h.timed w o (ht.trans hw), fun w o hw => h.counted w o (hn.trans hw), h.timedOk, h.countedOk⟩

omit hR hf hG hX in
theorem needed_required {s : Ext.XState G.S.voc} {τ : ℕ} {k : Draft.DKind × ℕ}
    {l : List (engine.Obligation V R)} (h : ∀ o, (o, k) ∈ s.Ω ↔ o ∈ dutiesOf G l) :
    needed X s.T τ (dutiesOf G l) = Ext.required X s τ k := by
  ext o
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [h]

theorem advance_idle {τ : ℕ} {T : Draft.Tables G.S.voc} {E : U32 → Set (List V)}
    {e : engine.Engine V R} (h : Idle G τ T E e) {now : U64} (hτ : τ ≤ now.val) :
    Ret (engine.Engine.advance K I e G.prog now) fun e' =>
      (∃ v w, e' = { e with rels := v, dirty := w }) ∧ Idle G now.val T E e' := by
  refine (advance_all_spec K I hR hG hτ h.rest h.liveOk).mono ?_
  rintro _ ⟨⟨v, w, rfl⟩, hM, hL⟩
  exact ⟨⟨_, _, rfl⟩, hM, h.events, h.known, h.lens, h.filledLen, h.listed, h.inRange, hL⟩

/-- **`react` is `μ`.**  If the engine is in the state `s`, then after reacting to a
    time-point at `now` with the events `D`, if it returns at all, it is in the state that `μ`
    returns, and it has caused and suppressed the same events. -/
theorem react_spec {t₀ τ len : ℕ} {s : Ext.XState G.S.voc} {e : engine.Engine V R}
    (h : StateIs G t₀ τ len s e) (now : U64) (hτ : τ ≤ now.val) (ht : t₀ ≤ now.val)
    {D : Set (U32 × List V)} {events : alloc.vec.Vec (U32 × R)} (hD : InputIs G D events) :
    Ret (engine.Engine.react K I J e G.prog funs now events) fun e' => ∃ s' C N,
      Ext.mu X s len now.val D = some (s', C, N) ∧ StateIs G now.val now.val (len + 1) s' e' ∧
      evSet G.cells e'.caused.val = C ∧ evSet G.cells e'.suppressed.val = N ∧
      evSet G.cells e'.input.val = evsOf G.cells events.val := by
  obtain ⟨⟨E, hI⟩, hΩ, hl⟩ := h
  subst hl
  unfold engine.Engine.react
  refine (advance_idle K I J hR hf hG hX hI hτ).bind ?_
  rintro _ ⟨⟨v, w, rfl⟩, hI₁⟩
  refine (agenda_take e.counted e.len).bind ?_
  rintro ⟨due, a⟩ ⟨hdue, ha⟩
  dsimp only at hdue ha ⊢
  subst ha
  have hok : ∀ q ∈ due.val, ObligationOk G q := by rw [hdue]; exact hΩ.countedOk e.len
  let e₀ : engine.Engine V R := { e with rels := v, dirty := w, counted := Function.update e.counted e.len [] }
  refine (required_spec K I J hR hf hG hX.defs hX.excuses (e := e₀) hI₁.rest due hok).bind ?_
  rintro due' ⟨hO, hok'⟩
  refine (saturate_spec K I J hR hf hG hX (e := { e₀ with last := false }) (Ω := s.Ω) now
    ⟨hI₁.rest, hI₁.events, hI₁.known, hI₁.lens, hI₁.filledLen, hI₁.listed, hI₁.inRange, hI₁.liveOk⟩
    (hΩ.takeCounted.later ht (le_refl _)) rfl rfl hD due' hok').mono ?_
  rintro e' ⟨s', C, N, hs, hst, hC, hN, hin⟩
  refine ⟨s', C, N, ?_, hst, hC, hN, hin⟩
  unfold Ext.mu
  rw [hO, needed_required (k := (.tp, e.len.val))] at hs
  · exact hs
  · intro o; rw [hΩ.counted e.len o (le_refl _), hdue]; rfl

/-- The end of `act`, when a time-point is inserted. -/
theorem act_go_spec {t₀ : ℕ} {s : Ext.XState G.S.voc} {E : U32 → Set (List V)}
    {e : engine.Engine V R} (now : U64) (hI : Idle G now.val s.T E e)
    (hΩ : DutiesAre G t₀ (e.len.val + 1) s.Ω e.timed e.counted)
    {D : Set (U32 × List V)} {events : alloc.vec.Vec (U32 × R)} (hD : InputIs G D events)
    (required next : alloc.vec.Vec (engine.Obligation V R))
    (hreq : dutiesOf G required.val = Ext.required X s now.val (.ts, now.val))
    (hreq' : ∀ q ∈ required.val, ObligationOk G q)
    (hnext : ∀ o, (o, (Draft.DKind.tp, e.len.val)) ∈ s.Ω ↔ o ∈ dutiesOf G next.val)
    (hnext' : ∀ q ∈ next.val, ObligationOk G q)
    (hne : ¬ (Ext.required X s now.val (.ts, now.val) = ∅ ∧
      {o | (o, (Draft.DKind.tp, e.len.val)) ∈ s.Ω} = ∅)) :
    Ret (do
      let next1 ← engine.Engine.required K I J e G.prog funs next
      let (required1, _) ← engine.append K I.KeyInst required next1
      let self2 ← engine.Engine.saturate K I J { e with last := true } G.prog funs now events required1
      ok (true, self2)) fun y => y.1 = true ∧ ∃ s' C N,
        Ext.nu X s e.len.val now.val D = some (s', some (C, N)) ∧
        StateIs G t₀ now.val (e.len.val + 1) s' y.2 ∧
        evSet G.cells y.2.caused.val = C ∧ evSet G.cells y.2.suppressed.val = N ∧
        evSet G.cells y.2.input.val = evsOf G.cells events.val := by
  refine (required_spec K I J hR hf hG hX.defs hX.excuses hI.rest next hnext').bind ?_
  rintro next₁ ⟨hO, hok⟩
  refine (append_spec K I required next₁ hreq' hok).bind ?_
  rintro ⟨all, _⟩ ⟨hall, hallok⟩
  dsimp only at hall hallok
  refine (saturate_spec K I J hR hf hG hX (e := { e with last := true }) (Ω := s.Ω) now
    ⟨hI.rest, hI.events, hI.known, hI.lens, hI.filledLen, hI.listed, hI.inRange, hI.liveOk⟩ hΩ rfl rfl hD all hallok).bind ?_
  rintro e' ⟨s', C, N, hs, hst, hC, hN, hin⟩
  refine ret_ok.2 ⟨rfl, s', C, N, ?_, hst, hC, hN, hin⟩
  rw [hall, hO, hreq, needed_required hnext] at hs
  unfold Ext.nu
  rw [if_neg hne]
  have hs : Ext.Saturate X true e.len.val s.T s.Ω now.val D (Ext.required X s now.val (.ts, now.val) ∪
    Ext.required X s now.val (.tp, e.len.val)) = some (s', C, N) := hs
  rw [hs]; rfl

omit hR hf hG hX in
theorem vec_len_zero {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.len v = 0#usize ↔ v.val = [] := by
  constructor
  · intro h
    have : (alloc.vec.Vec.len v).val = 0 := by rw [h]; rfl
    exact List.length_eq_zero_iff.1 (by simpa using this)
  · intro h; exact UScalar.eq_of_val_eq (by simp [h])

omit hR hf hG hX in
theorem dutiesOf_empty {l : List (engine.Obligation V R)} : dutiesOf G l = ∅ ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons q l =>
      have : dutyOf G q ∈ dutiesOf G (q :: l) := ⟨q, by simp, rfl⟩
      rw [h] at this; exact this.elim
  · rintro rfl
    rw [Set.eq_empty_iff_forall_notMem]; rintro o ⟨q, hq, _⟩; cases hq

/-- **`act` is `ν`.**  At the end of `now`, the engine inserts a time-point exactly if `ν`
    does, and it then causes and suppresses the same events. -/
theorem act_spec {t₀ τ len : ℕ} {s : Ext.XState G.S.voc} {e : engine.Engine V R}
    (h : StateIs G t₀ τ len s e) (now : U64) (hτ : τ ≤ now.val) (ht : t₀ ≤ now.val)
    {D : Set (U32 × List V)} {events : alloc.vec.Vec (U32 × R)} (hD : InputIs G D events) :
    Ret (engine.Engine.act K I J e G.prog funs now events) fun y =>
      (y.1 = false ∧ Ext.nu X s len now.val D = some (s, none) ∧
        ∃ τ' ≤ now.val, StateIs G (now.val + 1) τ' len s y.2) ∨
      (y.1 = true ∧ ∃ s' C N, Ext.nu X s len now.val D = some (s', some (C, N)) ∧
        StateIs G (now.val + 1) now.val (len + 1) s' y.2 ∧
        evSet G.cells y.2.caused.val = C ∧ evSet G.cells y.2.suppressed.val = N ∧
        evSet G.cells y.2.input.val = evsOf G.cells events.val) := by
  obtain ⟨⟨E, hI⟩, hΩ, hl⟩ := h
  subst hl
  unfold engine.Engine.act
  refine (agenda_take e.timed now).bind ?_
  rintro ⟨due, a⟩ ⟨hdue, ha⟩
  refine (agenda_take e.counted e.len).bind ?_
  rintro ⟨next, a₁⟩ ⟨hnext, ha₁⟩
  dsimp only at hdue ha hnext ha₁ ⊢
  subst ha ha₁
  have hdok : ∀ q ∈ due.val, ObligationOk G q := by rw [hdue]; exact hΩ.timedOk now
  have hnok : ∀ q ∈ next.val, ObligationOk G q := by rw [hnext]; exact hΩ.countedOk e.len
  have hdΩ : ∀ o, (o, (Draft.DKind.ts, now.val)) ∈ s.Ω ↔ o ∈ dutiesOf G due.val := by
    intro o; rw [hΩ.timed now o ht, hdue]; rfl
  have hnΩ : ∀ o, (o, (Draft.DKind.tp, e.len.val)) ∈ s.Ω ↔ o ∈ dutiesOf G next.val := by
    intro o; rw [hΩ.counted e.len o (le_refl _), hnext]; rfl
  have hnset : {o | (o, (Draft.DKind.tp, e.len.val)) ∈ s.Ω} = dutiesOf G next.val := Set.ext hnΩ
  have hΩ₁ := hΩ.takeCounted.takeTimed ht
  -- nothing due at the next time-point
  have hΩ₀ : next.val = [] → DutiesAre G (now.val + 1) e.len.val s.Ω (Function.update e.timed now [])
      (Function.update e.counted e.len []) := by
    intro hnil
    have : Function.update e.counted e.len [] = e.counted := by
      rw [Function.update_eq_self_iff, ← hnext, hnil]
    rw [this]; exact hΩ.takeTimed ht
  -- the engine after moving the tables, and the duties that are required
  have hadv : ∀ k : engine.Engine V R → alloc.vec.Vec (engine.Obligation V R) →
      Result (Bool × engine.Engine V R), ∀ post : Bool × engine.Engine V R → Prop,
      (∀ e₁ required, Idle G now.val s.T E e₁ → e₁.len = e.len →
        e₁.timed = Function.update e.timed now [] → e₁.counted = Function.update e.counted e.len [] →
        dutiesOf G required.val = Ext.required X s now.val (.ts, now.val) →
        (∀ q ∈ required.val, ObligationOk G q) → Ret (k e₁ required) post) →
      Ret (do
        let self1 ← engine.Engine.advance K I { e with
          timed := Function.update e.timed now [], counted := Function.update e.counted e.len [] } G.prog now
        let required ← engine.Engine.required K I J self1 G.prog funs due
        k self1 required) post := by
    intro k post hk
    refine (advance_idle K I J hR hf hG hX (e := { e with
      timed := Function.update e.timed now [], counted := Function.update e.counted e.len [] })
      ⟨hI.rest, hI.events, hI.known, hI.lens, hI.filledLen, hI.listed, hI.inRange, hI.liveOk⟩ hτ).bind ?_
    rintro _ ⟨⟨v, w, rfl⟩, hI₁⟩
    refine (required_spec K I J hR hf hG hX.defs hX.excuses hI₁.rest due hdok).bind ?_
    rintro required ⟨hO, hok⟩
    exact hk _ _ hI₁ rfl rfl rfl (hO.trans (needed_required hdΩ)) hok
  -- whether a time-point is inserted
  have hrest : ∀ e₁ required, Idle G now.val s.T E e₁ → e₁.len = e.len →
      e₁.timed = Function.update e.timed now [] → e₁.counted = Function.update e.counted e.len [] →
      dutiesOf G required.val = Ext.required X s now.val (.ts, now.val) →
      (∀ q ∈ required.val, ObligationOk G q) →
      (required.val = [] ∧ next.val = [] → Ext.nu X s e.len.val now.val D = some (s, none) ∧
        StateIs G (now.val + 1) now.val e.len.val s e₁) ∧
      (¬ (required.val = [] ∧ next.val = []) → Ret (do
        let next1 ← engine.Engine.required K I J e₁ G.prog funs next
        let (required1, _) ← engine.append K I.KeyInst required next1
        let self2 ← engine.Engine.saturate K I J { e₁ with last := true } G.prog funs now events required1
        ok (true, self2)) fun y => y.1 = true ∧ ∃ s' C N,
          Ext.nu X s e.len.val now.val D = some (s', some (C, N)) ∧
          StateIs G (now.val + 1) now.val (e.len.val + 1) s' y.2 ∧
          evSet G.cells y.2.caused.val = C ∧ evSet G.cells y.2.suppressed.val = N ∧
        evSet G.cells y.2.input.val = evsOf G.cells events.val) := by
    intro e₁ required hI₁ hl₁ ht₁ hc₁ hreq hrok
    have hcond : (Ext.required X s now.val (.ts, now.val) = ∅ ∧
        {o | (o, (Draft.DKind.tp, e.len.val)) ∈ s.Ω} = ∅) ↔ required.val = [] ∧ next.val = [] := by
      rw [← hreq, hnset, dutiesOf_empty, dutiesOf_empty]
    constructor
    · intro hnil
      refine ⟨?_, ⟨_, hI₁⟩, ?_, by rw [hl₁]⟩
      · unfold Ext.nu; rw [if_pos (hcond.2 hnil)]
      · rw [ht₁, hc₁]; exact hΩ₀ hnil.2
    · intro hne
      have := act_go_spec K I J hR hf hG hX (t₀ := now.val + 1) (s := s) now hI₁
        (by rw [ht₁, hc₁, hl₁]; exact hΩ₁) hD required next hreq hrok (by rw [hl₁]; exact hnΩ) hnok
        (by rw [hl₁]; exact fun h => hne (hcond.1 h))
      rw [← hl₁]; exact this
  have hdone : ∀ e₁ required, Idle G now.val s.T E e₁ → e₁.len = e.len →
      e₁.timed = Function.update e.timed now [] → e₁.counted = Function.update e.counted e.len [] →
      dutiesOf G required.val = Ext.required X s now.val (.ts, now.val) →
      (∀ q ∈ required.val, ObligationOk G q) →
      Ret (if alloc.vec.Vec.len required = 0#usize then
          if alloc.vec.Vec.len next = 0#usize then ok (false, e₁)
          else do
            let next1 ← engine.Engine.required K I J e₁ G.prog funs next
            let (required1, _) ← engine.append K I.KeyInst required next1
            let self2 ← engine.Engine.saturate K I J { e₁ with last := true } G.prog funs now events required1
            ok (true, self2)
        else do
          let next1 ← engine.Engine.required K I J e₁ G.prog funs next
          let (required1, _) ← engine.append K I.KeyInst required next1
          let self2 ← engine.Engine.saturate K I J { e₁ with last := true } G.prog funs now events required1
          ok (true, self2)) fun y =>
        (y.1 = false ∧ Ext.nu X s e.len.val now.val D = some (s, none) ∧
          ∃ τ' ≤ now.val, StateIs G (now.val + 1) τ' e.len.val s y.2) ∨
        (y.1 = true ∧ ∃ s' C N, Ext.nu X s e.len.val now.val D = some (s', some (C, N)) ∧
          StateIs G (now.val + 1) now.val (e.len.val + 1) s' y.2 ∧
          evSet G.cells y.2.caused.val = C ∧ evSet G.cells y.2.suppressed.val = N ∧
        evSet G.cells y.2.input.val = evsOf G.cells events.val) := by
    intro e₁ required hI₁ hl₁ ht₁ hc₁ hreq hrok
    obtain ⟨g₁, g₂⟩ := hrest e₁ required hI₁ hl₁ ht₁ hc₁ hreq hrok
    refine rgo_if (fun h₁ => ?_) (fun h₁ => ?_)
    · refine rgo_if (fun h₂ => ?_) (fun h₂ => ?_)
      · obtain ⟨g₃, g₄⟩ := g₁ ⟨(vec_len_zero _).1 h₁, (vec_len_zero _).1 h₂⟩
        exact ret_ok.2 (Or.inl ⟨rfl, g₃, _, le_refl _, g₄⟩)
      · exact (g₂ fun h => h₂ ((vec_len_zero _).2 h.2)).mono fun y hy => Or.inr hy
    · exact (g₂ fun h => h₁ ((vec_len_zero _).2 h.1)).mono fun y hy => Or.inr hy
  refine rgo_if (fun h₁ => ?_) (fun h₁ => ?_)
  · refine rgo_if (fun h₂ => ?_) (fun h₂ => ?_)
    · -- no effect is due
      have hd := (vec_len_zero _).1 h₁
      have hn := (vec_len_zero _).1 h₂
      refine ret_ok.2 (Or.inl ⟨rfl, ?_, τ, hτ, ⟨E, hI.rest, hI.events, hI.known, hI.lens, hI.filledLen, hI.listed, hI.inRange, hI.liveOk⟩,
        hΩ₀ hn, rfl⟩)
      unfold Ext.nu
      rw [if_pos]
      refine ⟨?_, by rw [hnset, dutiesOf_empty]; exact hn⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro o ⟨ho, _⟩
      rw [hdΩ, dutiesOf_empty.2 hd] at ho; exact ho
    · exact hadv _ _ hdone
  · exact hadv _ _ hdone

end

end EnfflashCore
