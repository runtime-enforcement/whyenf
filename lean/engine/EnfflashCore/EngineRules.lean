/-
  Rules and sections (`apply`, `pass` and `run` in `enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineNotes

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

theorem ret_add_u64 (a b : U64) : Ret (a + b) fun c => c.val = a.val + b.val := by
  by_cases h : a.val + b.val ≤ U64.max
  · exact ret_of_spec (WP.spec_mono (U64.add_spec (x := a) (y := b) h) fun c hc => hc)
  · have hu : (a + b) = fail .integerOverflow := by
      show UScalar.add a b = _
      have hb : ¬ UScalar.inBounds .U64 (a.val + b.val) := by
        intro hb
        have : a.val + b.val < 2 ^ UScalarTy.U64.numBits := by simpa [UScalar.inBounds] using hb
        apply h
        have h2 : U64.max = 2 ^ UScalarTy.U64.numBits - 1 := by simp [U64.max, U64.numBits]
        omega
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
      rw [dif_neg (fun hc => hb (UScalar.check_bounds_imp_inBounds hc))]; rfl
    rw [hu]; exact ret_fail

theorem due_of_ret (w : engine.When) (last : Bool) (now len : U64) : Ret (engine.due_of w last now len) fun _ => True := by
  unfold engine.due_of
  cases w with
  | Now => exact ret_ok.2 trivial
  | Delay n x =>
    have h : Ret (do let i ← now + n; ok (engine.Due.Time i)) fun _ => True :=
      (ret_add_u64 now n).bind fun _ _ => ret_ok.2 trivial
    exact rgo_if (fun _ => rgo_if (fun _ => ret_ok.2 trivial) fun _ => h) fun _ => h
  | Next n x => exact (ret_add_u64 len n).bind fun _ _ => ret_ok.2 trivial

/-! ### Duties -/

/-- The duty that an obligation stands for. -/
def dutyOf (G : Setup R V) (q : engine.Obligation V R) : Ext.Duty G.S.voc :=
  ⟨(q.event, G.cells q.row), signOf q.cause, q.excuse.val, envVal q.env⟩

/-- An obligation is about an event, with the right number of arguments, and has an excuse of the program. -/
def ObligationOk (G : Setup R V) (q : engine.Obligation V R) : Prop :=
  IsEvent G q.event ∧ (G.cells q.row).length = G.ar q.event ∧ q.excuse.val < G.prog.excuses.val.length

/-- The plans of the engine are the duties `Ω` due from the time `t₀` and the time-point
    `n₀` on.  The others do not matter any more. -/
structure DutiesAre (G : Setup R V) (t₀ n₀ : ℕ) (Ω : Ext.Duties G.S.voc)
    (at_ atp : coll.Agenda (engine.Obligation V R)) : Prop where
  timed : ∀ (u : U64) o, t₀ ≤ u.val → ((o, (Draft.DKind.ts, u.val)) ∈ Ω ↔ ∃ q ∈ at_ u, dutyOf G q = o)
  counted : ∀ (u : U64) o, n₀ ≤ u.val → ((o, (Draft.DKind.tp, u.val)) ∈ Ω ↔ ∃ q ∈ atp u, dutyOf G q = o)
  timedOk : ∀ u, ∀ q ∈ at_ u, ObligationOk G q
  countedOk : ∀ u, ∀ q ∈ atp u, ObligationOk G q

theorem agenda_push {G : Setup R V} {a : coll.Agenda (engine.Obligation V R)} {w : U64}
    {q : engine.Obligation V R} (u : U64) (o : Ext.Duty G.S.voc) :
    (∃ q' ∈ Function.update a w (a w ++ [q]) u, dutyOf G q' = o) ↔
      (∃ q' ∈ a u, dutyOf G q' = o) ∨ (u = w ∧ o = dutyOf G q) := by
  by_cases h : u = w
  · subst h
    rw [Function.update_self]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, true_and]
    exact or_congr_right eq_comm
  · rw [Function.update_of_ne h]; simp [h]

theorem agenda_push_ok {G : Setup R V} {a : coll.Agenda (engine.Obligation V R)} {w : U64}
    {q : engine.Obligation V R} (h : ∀ u, ∀ q ∈ a u, ObligationOk G q) (hq : ObligationOk G q) :
    ∀ u, ∀ q' ∈ Function.update a w (a w ++ [q]) u, ObligationOk G q' := by
  intro u q' hq'
  by_cases e : u = w
  · subst e
    rw [Function.update_self] at hq'
    rcases List.mem_append.1 hq' with h' | h'
    · exact h _ q' h'
    · cases List.mem_singleton.1 h'; exact hq
  · rw [Function.update_of_ne e] at hq'; exact h _ q' hq'

/-! ### The effects of a rule -/

/-- What a rule does for the valuations `Vs` (see `Ext.Update`). -/
def upd {S : Sem V} (last : Bool) (len τ : ℕ) (α : Draft.Sign) (p : U32)
    (ts : List (Draft.Term S.voc.toNames)) (delay next : Option ℕ) (exc : ℕ) (Vs : Set (Draft.Val S.voc))
    (x : Ext.Acts S.voc) : Ext.Acts S.voc :=
  let A : Set (Draft.REv S.voc) := {e | ∃ v ∈ Vs, ∃ a, Draft.evalList? v ts = some a ∧ e = (p, a)}
  let duties : Set (Ext.Duty S.voc) :=
    {o | ∃ v ∈ Vs, ∃ a, Draft.evalList? v ts = some a ∧ o = ⟨(p, a), α, exc, v⟩}
  match delay, next with
  | some N, _ =>
    if last = true ∧ N = 0 then Ext.happen α A x
    else (x.1 ∪ {o | ∃ d ∈ duties, o = (d, (.ts, τ + N))}, x.2)
  | none, some N => (x.1 ∪ {o | ∃ d ∈ duties, o = (d, (.tp, len + N))}, x.2)
  | none, none => Ext.happen α A x

theorem upd_union {S : Sem V} (last : Bool) (len τ : ℕ) (α : Draft.Sign) (p : U32)
    (ts : List (Draft.Term S.voc.toNames)) (delay next : Option ℕ) (exc : ℕ) (A B : Set (Draft.Val S.voc))
    (x : Ext.Acts S.voc) :
    upd last len τ α p ts delay next exc (A ∪ B) x =
      upd last len τ α p ts delay next exc B (upd last len τ α p ts delay next exc A x) := by
  have h₁ : {e : Draft.REv S.voc | ∃ v ∈ A ∪ B, ∃ a, Draft.evalList? v ts = some a ∧ e = (p, a)} =
      {e | ∃ v ∈ A, ∃ a, Draft.evalList? v ts = some a ∧ e = (p, a)} ∪
      {e | ∃ v ∈ B, ∃ a, Draft.evalList? v ts = some a ∧ e = (p, a)} := by
    ext e; simp only [Set.mem_union, Set.mem_setOf_eq, or_and_right, exists_or]
  have h₂ : ∀ k : Draft.DKind × ℕ, {o : Ext.Duty S.voc × (Draft.DKind × ℕ) | ∃ d ∈ {o : Ext.Duty S.voc |
      ∃ v ∈ A ∪ B, ∃ a, Draft.evalList? v ts = some a ∧ o = ⟨(p, a), α, exc, v⟩}, o = (d, k)} =
      {o | ∃ d ∈ {o : Ext.Duty S.voc |
        ∃ v ∈ A, ∃ a, Draft.evalList? v ts = some a ∧ o = ⟨(p, a), α, exc, v⟩}, o = (d, k)} ∪
      {o | ∃ d ∈ {o : Ext.Duty S.voc |
        ∃ v ∈ B, ∃ a, Draft.evalList? v ts = some a ∧ o = ⟨(p, a), α, exc, v⟩}, o = (d, k)} := by
    intro k; ext o; simp only [Set.mem_union, Set.mem_setOf_eq, or_and_right, exists_or]
  unfold upd
  dsimp only
  rw [h₁]
  cases delay with
  | some N =>
    dsimp only
    split_ifs
    · cases α <;> simp only [Ext.happen, Set.union_assoc]
    · rw [h₂, Set.union_assoc]
  | none =>
    cases next with
    | some N => dsimp only; rw [h₂, Set.union_assoc]
    | none => dsimp only; cases α <;> simp only [Ext.happen, Set.union_assoc]

theorem upd_none {S : Sem V} (last : Bool) (len τ : ℕ) (α : Draft.Sign) (p : U32)
    (ts : List (Draft.Term S.voc.toNames)) (delay next : Option ℕ) (exc : ℕ) (A : Set (Draft.Val S.voc))
    (x : Ext.Acts S.voc) (h : ∀ v ∈ A, Draft.evalList? v ts = none) :
    upd last len τ α p ts delay next exc A x = x := by
  have h₁ : {e : Draft.REv S.voc | ∃ v ∈ A, ∃ a, Draft.evalList? v ts = some a ∧ e = (p, a)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro e ⟨v, hv, a, ha, _⟩; rw [h v hv] at ha; cases ha
  have h₂ : {o : Ext.Duty S.voc | ∃ v ∈ A, ∃ a, Draft.evalList? v ts = some a ∧
      o = ⟨(p, a), α, exc, v⟩} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro e ⟨v, hv, a, ha, _⟩; rw [h v hv] at ha; cases ha
  obtain ⟨Ω, C, N⟩ := x
  unfold upd
  dsimp only
  rw [h₁, h₂]
  cases delay with
  | some N =>
    dsimp only
    split_ifs
    · cases α <;> simp [Ext.happen]
    · simp
  | none =>
    cases next with
    | some N => simp
    | none => cases α <;> simp [Ext.happen]

/-- When the effects of a rule take place. -/
def WhenIs : engine.When → Option ℕ → Option ℕ → ℕ → Prop
  | .Now, none, none, _ => True
  | .Delay n x, some m, _, e => m = n.val ∧ e = x.val
  | .Next n x, none, some m, e => m = n.val ∧ e = x.val
  | _, _, _, _ => False

/-- `it` is the rule `r` in the semantics. -/
def RuleIs (S : Sem V) (X : Ext.XProgram S.voc) (r : engine.Rule V) (it : Draft.Item S.voc.toNames) : Prop :=
  match it with
  | .rule _ α p ts delay next c _ => α = signOf r.cause ∧ p = r.event ∧ ts = Terms.abs S r.args ∧
      WhenIs r.when delay next (X.excuse it) ∧ ClauseIs S r.trigger c
  | _ => False

structure RuleOk (G : Setup R V) (r : engine.Rule V) : Prop where
  clause : ClauseOk G.S r.trigger
  event : IsEvent G r.event
  args : (Terms.abs G.S r.args).length = G.ar r.event
  terms : TermsOk G.S r.args
  reads : ReadsOk G.S G.kinds G.kinds.length r.trigger
  excuse : ∀ n i, r.when = .Delay n i ∨ r.when = .Next n i → i.val < G.prog.excuses.val.length

/-- The state of the engine at a time-point at `τ`, when the semantics has done `x`. -/
structure Full (G : Setup R V) (t₀ τ : ℕ) (last : Bool) (len : ℕ) (T : U32 → Set (ℕ × List V))
    (D : Set (U32 × List V)) (e : engine.Engine V R) (x : Ext.Acts G.S.voc) : Prop where
  run : Run G τ T D e x.2.1 x.2.2
  duties : DutiesAre G t₀ (len + 1) x.1 e.timed e.counted
  last : e.last = last
  len : e.len.val = len

theorem Full.noted {G : Setup R V} {t₀ τ : ℕ} {last : Bool} {len : ℕ} {T : U32 → Set (ℕ × List V)}
    {D : Set (U32 × List V)} {e : engine.Engine V R} {x : Ext.Acts G.S.voc} (h : Full G t₀ τ last len T D e x)
    (n : Option (alloc.vec.Vec (engine.Note V R))) : Full G t₀ τ last len T D { e with notes := n } x :=
  ⟨h.run.noted n, h.duties, h.last, h.len⟩

/-- `e'` has the same input as `e`, and the same times of lagged tables. -/
def SameInput (e e' : engine.Engine V R) : Prop := e'.input = e.input ∧ e'.filled = e.filled

theorem SameInput.refl (e : engine.Engine V R) : SameInput e e := ⟨rfl, rfl⟩
theorem SameInput.trans {e₁ e₂ e₃ : engine.Engine V R} (h : SameInput e₁ e₂) (h' : SameInput e₂ e₃) :
    SameInput e₁ e₃ := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {G : Setup R V}
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
  {X : Ext.XProgram G.S.voc}
include hR hf hG

theorem apply_for_spec {t₀ : ℕ} {last : Bool} {len : ℕ} {T : U32 → Set (ℕ × List V)}
    {D : Set (U32 × List V)} {e : engine.Engine V R} {x : Ext.Acts G.S.voc} (now : U64)
    (h : Full G t₀ now.val last len T D e x) (r : engine.Rule V) (hr : RuleOk G r) (env : Env V)
    {delay next : Option ℕ} {exc : ℕ} (hwhen : WhenIs r.when delay next exc) :
    Ret (engine.Engine.apply_for K I J e G.prog funs now r env) fun y =>
      let x' := upd last len now.val (signOf r.cause) r.event (Terms.abs G.S r.args) delay next exc
        {envVal env} x
      SameInput e y.2 ∧ Full G t₀ now.val last len T D y.2 x' ∧
        (y.1 = false → x'.2 = x.2 ∧ y.2.dirty = e.dirty) ∧ Grows y.1 e y.2 := by
  unfold engine.Engine.apply_for
  refine (terms_spec K hf env r.args hr.terms _).bind ?_
  rintro ⟨b, args⟩ hb
  cases b with
  | false =>
    refine ret_ok.2 ?_
    have hb : Draft.evalList? (V := G.S.voc) (envVal env) (Terms.abs G.S r.args) = none := hb
    dsimp only
    rw [upd_none _ _ _ _ _ _ _ _ _ _ _ (by rintro v rfl; exact hb)]
    exact ⟨.refl e, h, fun _ => ⟨rfl, rfl⟩, by simp [Grows]⟩
  | true =>
    obtain ⟨l, hl, hv⟩ := hb
    have hv : args.val = l := by simpa using hv
    obtain ⟨row, hrow, hcells⟩ := hR.make args
    refine rgo hrow ?_
    rw [hv] at hcells
    refine noting_spec K I e ?_ fun ns => ?_
    · refine (due_of_ret _ _ _ _).bind fun due _ => (excuse_of_ret _).bind fun exc _ => ?_
      refine rgo (x := row) rfl ?_
      exact (env_copy_spec K env).bind fun env' _ => note_spec K I e _
    -- from here on, `e` is the engine with the note
    replace h := h.noted ns
    show Ret _ fun y : Bool × engine.Engine V R => SameInput { e with notes := ns } y.2 ∧ Full G t₀ now.val last len T D y.2 (upd last len now.val
      (signOf r.cause) r.event (Terms.abs G.S r.args) delay next exc {envVal env} x) ∧ (y.1 = false → (upd last len now.val
      (signOf r.cause) r.event (Terms.abs G.S r.args) delay next exc {envVal env} x).2 = x.2 ∧
        y.2.dirty = ({ e with notes := ns } : engine.Engine V R).dirty) ∧ Grows y.1 { e with notes := ns } y.2
    generalize ({ e with notes := ns } : engine.Engine V R) = e at h ⊢
    have hlen : (G.cells row).length = G.ar r.event := by
      rw [hcells, evalList?_length (Voc := G.S.voc) hl]; exact hr.args
    have hA : {e : Draft.REv G.S.voc | ∃ v ∈ ({envVal env} : Set (Draft.Val G.S.voc)), ∃ a,
        Draft.evalList? v (Terms.abs G.S r.args) = some a ∧ e = (r.event, a)} =
        {(r.event, G.cells row)} := by
      ext e
      constructor
      · rintro ⟨v, rfl, a, ha, rfl⟩; rw [hl] at ha; cases ha; rw [hcells]; rfl
      · rintro rfl; exact ⟨_, rfl, l, hl, by rw [hcells]⟩
    have hduty : ∀ k : Draft.DKind × ℕ, {o : Ext.Duty G.S.voc × (Draft.DKind × ℕ) | ∃ d ∈ {o : Ext.Duty G.S.voc |
        ∃ v ∈ ({envVal env} : Set (Draft.Val G.S.voc)), ∃ a,
          Draft.evalList? v (Terms.abs G.S r.args) = some a ∧
          o = ⟨(r.event, a), signOf r.cause, exc, v⟩}, o = (d, k)} =
        {(⟨(r.event, G.cells row), signOf r.cause, exc, envVal env⟩, k)} := by
      intro k; ext o
      constructor
      · rintro ⟨_, ⟨v, rfl, a, ha, rfl⟩, rfl⟩; rw [hl] at ha; cases ha; rw [hcells]; rfl
      · rintro rfl; exact ⟨_, ⟨_, rfl, l, hl, by rw [hcells]⟩, rfl⟩
    -- causing or suppressing an event now
    have hnow : Ret (engine.Engine.happen K I e G.prog r.cause r.event row) fun y =>
        let x' := Ext.happen (Voc := G.S.voc) (signOf r.cause) {(r.event, G.cells row)} x
        SameInput e y.2 ∧ Full G t₀ now.val last len T D y.2 x' ∧
          (y.1 = false → x'.2 = x.2 ∧ y.2.dirty = e.dirty) ∧ Grows y.1 e y.2 := by
      refine (happen_spec K I hR hG h.run r.cause hr.event row hlen).mono ?_
      rintro ⟨b, e'⟩ ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇, h₈, h₉, h₁₀⟩
      dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ ⊢
      cases hc : r.cause with
      | true =>
        rw [hc] at h₇ h₈
        refine ⟨⟨h₁, h₂⟩, ⟨h₇, by rw [h₃, h₄]; exact h.duties, h₆.trans h.last, by rw [h₅]; exact h.len⟩,
          fun hb => ⟨?_, h₉ hb⟩, h₁₀⟩
        have hin : (r.event, G.cells row) ∈ x.2.1 := h₈.1 hb
        show (x.2.1 ∪ {(r.event, G.cells row)}, x.2.2) = x.2
        rw [Set.union_eq_self_of_subset_right (by rintro _ rfl; exact hin)]
      | false =>
        rw [hc] at h₇ h₈
        refine ⟨⟨h₁, h₂⟩, ⟨h₇, by rw [h₃, h₄]; exact h.duties, h₆.trans h.last, by rw [h₅]; exact h.len⟩,
          fun hb => ⟨?_, h₉ hb⟩, h₁₀⟩
        have hin : (r.event, G.cells row) ∈ x.2.2 := h₈.1 hb
        show (x.2.1, x.2.2 ∪ {(r.event, G.cells row)}) = x.2
        rw [Set.union_eq_self_of_subset_right (by rintro _ rfl; exact hin)]
    -- planning a duty
    have hobl : ∀ i : Usize, i.val < G.prog.excuses.val.length → Ret (engine.obligation K I r row i env) fun q =>
        dutyOf G q = ⟨(r.event, G.cells row), signOf r.cause, i.val, envVal env⟩ ∧ ObligationOk G q := by
      intro i hi
      unfold engine.obligation
      refine (env_copy_spec K env).bind fun env' he => ret_ok.2 ⟨?_, hr.event, hlen, hi⟩
      unfold dutyOf; rw [he]
    cases hw : r.when with
    | Now =>
      rw [hw] at hwhen
      have hdn : delay = none ∧ next = none := by
        cases delay <;> cases next <;> first | exact ⟨rfl, rfl⟩ | exact hwhen.elim
      obtain ⟨rfl, rfl⟩ := hdn
      simp only [upd, hA]
      exact hnow
    | Delay n i =>
      rw [hw] at hwhen
      obtain ⟨rfl, rfl⟩ : delay = some n.val ∧ exc = i.val := by
        cases delay with
        | none => cases next <;> exact hwhen.elim
        | some m => exact ⟨by rw [hwhen.1], hwhen.2⟩
      simp only [upd, hA, hduty]
      have hlater : ¬ (last = true ∧ n.val = 0) → Ret (do
          let i₁ ← now + n
          let o ← engine.obligation K I r row i env
          let a ← coll.Agenda.push e.timed i₁ o
          ok (false, { e with timed := a })) fun y =>
            SameInput e y.2 ∧ Full G t₀ now.val last len T D y.2
              (if last = true ∧ n.val = 0 then Ext.happen (Voc := G.S.voc) (signOf r.cause) {(r.event, G.cells row)} x else
                (x.1 ∪ {(⟨(r.event, G.cells row), signOf r.cause, i.val, envVal env⟩, (.ts, now.val + n.val))}, x.2)) ∧
            (y.1 = false → (if last = true ∧ n.val = 0 then Ext.happen (Voc := G.S.voc) (signOf r.cause) {(r.event, G.cells row)} x else
                (x.1 ∪ {(⟨(r.event, G.cells row), signOf r.cause, i.val, envVal env⟩, (.ts, now.val + n.val))}, x.2)).2 = x.2 ∧
              y.2.dirty = e.dirty) ∧ Grows y.1 e y.2 := by
        intro hne
        rw [if_neg hne]
        refine (ret_add_u64 now n).bind fun u hu => ?_
        refine (hobl i (hr.excuse n i (.inl hw))).bind fun q hq => ?_
        refine rgo rfl (ret_ok.2 ⟨⟨rfl, rfl⟩, ⟨⟨h.run.mid, h.run.caused, h.run.suppressed, h.run.events, h.run.lens, h.run.listed, h.run.inRange⟩,
          ⟨?_, ?_, agenda_push_ok h.duties.timedOk hq.2, h.duties.countedOk⟩, h.last, h.len⟩,
          fun _ => ⟨rfl, rfl⟩, by simp [Grows]⟩)
        · intro w o hw'
          rw [agenda_push, ← h.duties.timed w o hw', hq.1]
          refine or_congr_right ?_
          rw [Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq, ← hu]
          constructor
          · rintro ⟨rfl, _, e⟩; exact ⟨UScalar.eq_of_val_eq e, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        · intro w o hw'
          rw [← h.duties.counted w o hw']
          constructor
          · rintro (h | h)
            · exact h
            · cases h
          · exact Or.inl
      refine rgo_if (fun hl₁ => ?_) (fun hl₁ => hlater (fun h' => hl₁ (h.last.trans h'.1)))
      refine rgo_if (fun hl₂ => ?_) (fun hl₂ => hlater (fun h' => hl₂ (UScalar.eq_of_val_eq h'.2)))
      have : last = true ∧ n.val = 0 := ⟨h.last.symm.trans hl₁, by rw [hl₂]; rfl⟩
      rw [if_pos this]
      exact hnow
    | Next n i =>
      rw [hw] at hwhen
      obtain ⟨rfl, rfl, rfl⟩ : delay = none ∧ next = some n.val ∧ exc = i.val := by
        cases delay with
        | some m => cases next <;> exact hwhen.elim
        | none =>
          cases next with
          | none => exact hwhen.elim
          | some m => obtain ⟨h₁, h₂⟩ := hwhen; subst h₁ h₂; simp
      simp only [upd, hduty]
      refine (ret_add_u64 e.len n).bind fun u hu => ?_
      rw [h.len] at hu
      refine (hobl i (hr.excuse n i (.inr hw))).bind fun q hq => ?_
      refine rgo rfl (ret_ok.2 ⟨⟨rfl, rfl⟩, ⟨⟨h.run.mid, h.run.caused, h.run.suppressed, h.run.events, h.run.lens, h.run.listed, h.run.inRange⟩,
        ⟨?_, ?_, h.duties.timedOk, agenda_push_ok h.duties.countedOk hq.2⟩, h.last, h.len⟩,
        fun _ => ⟨trivial, rfl⟩, by simp [Grows]⟩)
      · intro w o hw'
        rw [← h.duties.timed w o hw']
        constructor
        · rintro (h | h)
          · exact h
          · cases h
        · exact Or.inl
      · intro w o hw'
        rw [agenda_push, ← h.duties.counted w o hw', hq.1]
        refine or_congr_right ?_
        rw [Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq, ← hu]
        constructor
        · rintro ⟨rfl, _, e⟩; exact ⟨UScalar.eq_of_val_eq e, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

end

/-! ### Rules, passes and sections -/

/-- The events `D` of a time-point: those of the input, and the rows that satisfy tests. -/
structure InputOk (G : Setup R V) (D : Set (U32 × List V)) : Prop where
  checks : ∀ (p : U32) f, G.kinds[p.val]? = some (Relation.Check f) → ∀ r, (p, r) ∈ D ↔ r ∈ G.S.test f
  known : ∀ (p : U32) r, (p, r) ∈ D → G.kinds[p.val]? ≠ none

theorem InputOk.events {G : Setup R V} {D C N : Set (U32 × List V)} (h : InputOk G D)
    (hC : ∀ x ∈ C ∪ N, IsEvent G x.1) :
    EventsAre G (evRows D N C) fun p => {r | (p, r) ∈ (D \ N) ∪ C} := by
  intro p hp
  have hno : ¬ IsEvent G p → ∀ r, (p, r) ∉ C ∧ (p, r) ∉ N := fun hne r =>
    ⟨fun h => hne (hC _ (Or.inl h)), fun h => hne (hC _ (Or.inr h))⟩
  cases hk : G.kinds[p.val]? with
  | none =>
    have hne : ¬ IsEvent G p := by rintro ⟨⟨t, ht⟩, _⟩; rw [hk] at ht; cases ht
    show {r | _} = ∅
    rw [Set.eq_empty_iff_forall_notMem]
    rintro r (hr | hr)
    · exact h.known p r hr.1 hk
    · exact (hno hne r).1 hr
  | some r =>
    cases r with
    | Rows t => rfl
    | Test a c => trivial
    | Check f =>
      have hne : ¬ IsEvent G p := by rintro ⟨⟨t, ht⟩, _⟩; rw [hk] at ht; cases ht
      show {r | _} = _
      ext r
      constructor
      · rintro (hr | hr)
        · exact (h.checks p f hk r).1 hr.1
        · exact absurd hr (hno hne r).1
      · intro hr; exact Or.inl ⟨(h.checks p f hk r).2 hr, (hno hne r).2⟩

theorem repeat_stable {α : Type} {f : α → α} {x : α} {k : ℕ} (h : f^[k + 1] x = f^[k] x) :
    Draft.repeatUntilUnchanged f x = some (f^[k] x) := by
  have hex : ∃ k, f^[k + 1] x = f^[k] x := ⟨k, h⟩
  unfold Draft.repeatUntilUnchanged
  rw [dif_pos hex]
  have h₁ := Nat.find_spec hex
  have hle : Nat.find hex ≤ k := Nat.find_min' hex h
  have stay : ∀ n, f^[Nat.find hex + n] x = f^[Nat.find hex] x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
      exact (Function.iterate_succ_apply' f _ x).symm.trans h₁
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
  rw [h₁, hn, stay]

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {G : Setup R V}
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
  {X : Ext.XProgram G.S.voc} (hX : DefsAre G X.prog)
include hR hf hG hX

theorem apply_spec {t₀ : ℕ} {last : Bool} {len : ℕ} {T : Draft.Tables G.S.voc}
    {D : Set (U32 × List V)} (hD : InputOk G D) {e : engine.Engine V R} {x : Ext.Acts G.S.voc}
    (now : U64) (h : Full G t₀ now.val last len T D e x) (hc : Clean G e) (r : engine.Rule V)
    (hr : RuleOk G r) {it : Draft.Item G.S.voc.toNames} (hit : RuleIs G.S X r it) :
    Ret (engine.Engine.apply K I J e G.prog funs now r) fun y =>
      let x' := Ext.Update X last len T now.val D it x
      SameInput e y.2 ∧ Full G t₀ now.val last len T D y.2 x' ∧ Clean G y.2 ∧
        (y.1 = false → x'.2 = x.2) ∧ Grows y.1 e y.2 := by
  cases it with
  | rule ℓ α p ts delay next c φ =>
    obtain ⟨rfl, rfl, rfl, hwhen, hcl⟩ := hit
    have hrels := h.run.mid.relsOk hG
    have hint := interp_eq hG hX h.run.mid hc (hD.events h.run.events)
    unfold engine.Engine.apply
    refine (clause_spec K I hR hf hrels r.trigger hr.clause (hr.reads.rels h.run.mid.kinds)).bind fun envs henvs => ?_
    refine Ret.bind (p := fun y : engine.Engine V R × Bool =>
      let x' := Ext.Update X last len T now.val D
        (.rule ℓ (signOf r.cause) r.event (Terms.abs G.S r.args) delay next c φ) x
      SameInput e y.1 ∧ Full G t₀ now.val last len T D y.1 x' ∧
        (y.2 = false → x'.2 = x.2 ∧ y.1.dirty = e.dirty) ∧ Grows y.2 e y.1) ?_ ?_
    · unfold engine.Engine.apply_loop
      have hupd : Ext.Update X last len T now.val D
          (.rule ℓ (signOf r.cause) r.event (Terms.abs G.S r.args) delay next c φ) x =
          upd last len now.val (signOf r.cause) r.event (Terms.abs G.S r.args) delay next
            (X.excuse (.rule ℓ (signOf r.cause) r.event (Terms.abs G.S r.args) delay next c φ))
            {v | InVals envs.val v} x := by
        have : {v | InVals envs.val v} =
            c.sem (V := G.S.voc) (Draft.Interp (V := G.S.voc) X.prog ⟨T, now.val, D, x.2.1, x.2.2⟩) ∅ := by
          ext v; rw [← hint, hcl]; exact henvs v
        rw [this]; rfl
      rw [hupd]
      refine Ret.loop (fun y : engine.Engine V R × Bool × Usize =>
        let x' := upd last len now.val (signOf r.cause) r.event (Terms.abs G.S r.args) delay next
            (X.excuse (.rule ℓ (signOf r.cause) r.event (Terms.abs G.S r.args) delay next c φ))
            {v | InVals (envs.val.take y.2.2.val) v} x
        y.2.2.val ≤ envs.val.length ∧ SameInput e y.1 ∧ Full G t₀ now.val last len T D y.1 x' ∧
          (y.2.1 = false → x'.2 = x.2 ∧ y.1.dirty = e.dirty) ∧ Grows y.2.1 e y.1)
        (fun y => envs.val.length - y.2.2.val) _ ?_ ?_
      · rintro ⟨e₁, b, i⟩ ⟨hi, hS, hF, hb, hgr⟩
        dsimp only at hi hS hF hb hgr
        unfold engine.Engine.apply_loop.body
        by_cases hlt : i.val < envs.val.length
        · simp only [(lt_len _ i).2 hlt, if_true]
          refine rgo (index_eq _ i hlt) ?_
          refine (apply_for_spec K I J hR hf hG now hF r hr envs.val[i.val] hwhen).bind ?_
          rintro ⟨b₂, e₂⟩ ⟨hS₂, hF₂, hb₂, hgr₂⟩
          dsimp only at hS₂ hF₂ hb₂ hgr₂
          have hset : {v | InVals (envs.val.take (i.val + 1)) v} =
              {v | InVals (envs.val.take i.val) v} ∪ {envVal envs.val[i.val]} := by
            ext v
            show (∃ e ∈ envs.val.take (i.val + 1), envVal e = v) ↔ (∃ e ∈ envs.val.take i.val, envVal e = v) ∨ v = _
            constructor
            · rintro ⟨e, he, rfl⟩
              rcases (mem_take_succ hlt _).1 he with he | rfl
              · exact Or.inl ⟨e, he, rfl⟩
              · exact Or.inr rfl
            · rintro (⟨e, he, rfl⟩ | rfl)
              · exact ⟨e, (mem_take_succ hlt _).2 (Or.inl he), rfl⟩
              · exact ⟨_, (mem_take_succ hlt _).2 (Or.inr rfl), rfl⟩
          rw [← upd_union, ← hset] at hF₂ hb₂
          refine Ret.bind (p := fun b₃ => b₃ = (b || b₂)) ?_ ?_
          · cases b <;> exact ret_ok.2 rfl
          rintro _ rfl
          refine (ret_succ i).bind fun j hj => ret_ok.2 ?_
          dsimp only
          rw [hj]
          refine ⟨⟨by omega, hS.trans hS₂, hF₂, fun hbb => ?_, hgr.trans hgr₂⟩, by omega⟩
          rw [Bool.or_eq_false_iff] at hbb
          exact ⟨(hb₂ hbb.2).1.trans (hb hbb.1).1, (hb₂ hbb.2).2.trans (hb hbb.1).2⟩
        · simp only [(lt_len _ i).not.2 hlt, if_false]
          rw [List.take_of_length_le (by omega)] at hF hb
          exact ret_ok.2 ⟨hS, hF, hb, hgr⟩
      · dsimp only
        rw [upd_none _ _ _ _ _ _ _ _ _ _ _ (by rintro v ⟨e, he, _⟩; simp at he)]
        exact ⟨by simp, .refl e, h, fun _ => ⟨rfl, rfl⟩, by simp [Grows]⟩
    · rintro ⟨e₁, b⟩ ⟨hS, hF, hb, hgr⟩
      dsimp only at hS hF hb hgr
      refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · refine (refresh_spec K I J hR hf hG hF.run.mid).bind ?_
        rintro e₂ ⟨⟨rels, dirty, active, live, rfl⟩, hM₂, hc₂⟩
        refine ret_ok.2 ⟨hS.trans ⟨rfl, rfl⟩, ⟨⟨hM₂, hF.run.caused, hF.run.suppressed, hF.run.events, hF.run.lens, hF.run.listed, hF.run.inRange⟩,
          hF.duties, hF.last, hF.len⟩, hc₂, fun hbf => ?_, hgr⟩
        have hbf : b = false := hbf
        have hbt : b = true := hbt
        rw [hbf] at hbt; cases hbt
      · have hbf : b = false := by simpa using hbf
        refine ret_ok.2 ⟨hS, hF, ?_, fun _ => (hb hbf).1, hgr⟩
        intro j d hd hnl; show e₁.dirty.val[j]? ≠ _; rw [(hb hbf).2]; exact hc j d hd hnl
  | _ => exact hit.elim

theorem pass_spec {t₀ : ℕ} {last : Bool} {len : ℕ} {T : Draft.Tables G.S.voc}
    {D : Set (U32 × List V)} (hD : InputOk G D) {e : engine.Engine V R} {x : Ext.Acts G.S.voc}
    (now : U64) (h : Full G t₀ now.val last len T D e x) (hc : Clean G e) (s : engine.Section V)
    (hs : ∀ r ∈ s.rules.val, RuleOk G r) {rs : List (Draft.Item G.S.voc.toNames)}
    (hrs : List.Forall₂ (RuleIs G.S X) s.rules.val rs) :
    Ret (engine.Engine.pass K I J e G.prog funs now s) fun y =>
      let x' := Ext.pass X last len rs T now.val D x
      SameInput e y.2 ∧ Full G t₀ now.val last len T D y.2 x' ∧ Clean G y.2 ∧
        (y.1 = false → x'.2 = x.2) ∧ Grows y.1 e y.2 := by
  have hlen := hrs.length_eq
  unfold engine.Engine.pass engine.Engine.pass_loop
  refine Ret.loop (fun y : engine.Engine V R × Bool × Usize =>
    let x' := Ext.pass X last len (rs.take y.2.2.val) T now.val D x
    y.2.2.val ≤ s.rules.val.length ∧ SameInput e y.1 ∧ Full G t₀ now.val last len T D y.1 x' ∧
      Clean G y.1 ∧ (y.2.1 = false → x'.2 = x.2) ∧ Grows y.2.1 e y.1)
    (fun y => s.rules.val.length - y.2.2.val) _ ?_ ?_
  · rintro ⟨e₁, b, i⟩ ⟨hi, hS, hF, hc₁, hb, hgr⟩
    dsimp only at hi hS hF hb hc₁ hgr
    unfold engine.Engine.pass_loop.body
    by_cases hlt : i.val < s.rules.val.length
    · simp only [(lt_len _ i).2 hlt, if_true]
      refine noting_spec K I e₁ (note_spec K I e₁ _) fun ns => ?_
      refine rgo (index_eq _ i hlt) ?_
      have hF := hF.noted ns
      have hc₁ : Clean G { e₁ with notes := ns } := hc₁
      have hlt' : i.val < rs.length := by rw [← hlen]; exact hlt
      refine (apply_spec K I J hR hf hG hX hD now hF hc₁ _ (hs _ (List.getElem_mem hlt))
        (it := rs[i.val]) (hrs.get hlt hlt')).bind ?_
      rintro ⟨b₂, e₂⟩ ⟨hS₂, hF₂, hc₂, hb₂, hgr₂⟩
      dsimp only at hS₂ hF₂ hb₂ hc₂ hgr₂
      have hstep : Ext.pass X last len (rs.take (i.val + 1)) T now.val D x =
          Ext.Update X last len T now.val D rs[i.val] (Ext.pass X last len (rs.take i.val) T now.val D x) := by
        unfold Ext.pass
        rw [← List.take_append_getElem hlt', List.foldl_append]; rfl
      rw [← hstep] at hF₂ hb₂
      refine Ret.bind (p := fun b₃ => b₃ = (b || b₂)) ?_ ?_
      · cases b <;> exact ret_ok.2 rfl
      rintro _ rfl
      refine (ret_succ i).bind fun j hj => ret_ok.2 ?_
      dsimp only
      rw [hj]
      refine ⟨⟨by omega, hS.trans hS₂, hF₂, hc₂, fun hbb => ?_, hgr.trans hgr₂⟩, by omega⟩
      rw [Bool.or_eq_false_iff] at hbb
      exact (hb₂ hbb.2).trans (hb hbb.1)
    · simp only [(lt_len _ i).not.2 hlt, if_false]
      rw [List.take_of_length_le (by omega)] at hF hb
      exact ret_ok.2 ⟨hS, hF, hc₁, hb, hgr⟩
  · exact ⟨by simp, .refl e, h, hc, fun _ => rfl, by simp [Grows]⟩

/-- `s'` is the section `s` in the semantics. -/
def SectionIs (S : Sem V) (X : Ext.XProgram S.voc) (s : engine.Section V)
    (s' : Draft.SecKind × List (Draft.Item S.voc.toNames)) : Prop :=
  s'.1 = (if s.fixpoint then .fixpoint else .once) ∧ List.Forall₂ (RuleIs S X) s.rules.val s'.2

theorem run_spec {t₀ : ℕ} {last : Bool} {len : ℕ} {T : Draft.Tables G.S.voc}
    {D : Set (U32 × List V)} (hD : InputOk G D) {e : engine.Engine V R} {x : Ext.Acts G.S.voc}
    (now : U64) (h : Full G t₀ now.val last len T D e x) (hc : Clean G e) (s : engine.Section V)
    (hs : ∀ r ∈ s.rules.val, RuleOk G r) {s' : Draft.SecKind × List (Draft.Item G.S.voc.toNames)}
    (hss : SectionIs G.S X s s') :
    Ret (engine.Engine.run K I J e G.prog funs now s) fun e' =>
      ∃ x', Ext.runSection X last len s' T now.val D x = some x' ∧ SameInput e e' ∧
        Full G t₀ now.val last len T D e' x' ∧ Clean G e' := by
  obtain ⟨hk, hrs⟩ := hss
  set f := Ext.pass X last len s'.2 T now.val D with hfdef
  unfold engine.Engine.run
  refine (pass_spec K I J hR hf hG hX hD now h hc s hs hrs).bind ?_
  rintro ⟨b, e₁⟩ ⟨hS, hF, hc₁, hb, _⟩
  dsimp only at hS hF hc₁ hb
  unfold engine.Engine.run_loop
  refine Ret.loop (fun y : engine.Engine V R × Bool => ∃ j, SameInput e y.1 ∧
    Full G t₀ now.val last len T D y.1 (f^[j + 1] x) ∧ Clean G y.1 ∧
    (y.2 = false → (f (f^[j] x)).2 = (f^[j] x).2) ∧ (s.fixpoint = false → j = 0))
    (fun y => 2 * (Usize.max - y.1.eventful.val.length) + if y.2 then 1 else 0) _ ?_
    ⟨0, hS, hF, hc₁, hb, fun _ => rfl⟩
  rintro ⟨e₂, b₂⟩ ⟨j, hS₂, hF₂, hc₂, hb₂, hj⟩
  dsimp only at hS₂ hF₂ hc₂ hb₂ hj
  unfold engine.Engine.run_loop.body
  have honce : s.fixpoint = false → Ext.runSection X last len s' T now.val D x = some (f^[j + 1] x) := by
    intro hfx
    rw [hj hfx]
    unfold Ext.runSection
    rw [hk, hfx]; rfl
  refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
  · refine rgo_if (fun hfx => ?_) (fun hfx => ?_)
    · refine (pass_spec K I J hR hf hG hX hD now hF₂ hc₂ s hs hrs).bind ?_
      rintro ⟨b₃, e₃⟩ ⟨hS₃, hF₃, hc₃, hb₃, hgr⟩
      dsimp only at hS₃ hF₃ hc₃ hb₃ hgr
      -- something happened in the last pass; if in this one too, there is another event, and at most `Usize.max` fit
      have hmax := e₃.eventful.property
      have hbt : b₂ = true := hbt
      refine ret_ok.2 ⟨⟨j + 1, hS₂.trans hS₃, ?_, hc₃, hb₃, fun h => by rw [hfx] at h; cases h⟩, by
        have h₁ : e₃.eventful.val.length ≤ Usize.max := hmax
        unfold Grows at hgr
        dsimp only
        rw [hbt]
        cases b₃ <;> simp at hgr ⊢ <;> omega⟩
      rw [Function.iterate_succ_apply']; exact hF₃
    · exact ret_ok.2 ⟨_, honce (by simpa using hfx), hS₂, hF₂, hc₂⟩
  · have hbf : b₂ = false := by simpa using hbf
    by_cases hfx : s.fixpoint = true
    · refine ret_ok.2 ⟨_, ?_, hS₂, hF₂, hc₂⟩
      have hst := Ext.pass_stable X last len s'.2 T now.val D _ (hb₂ hbf)
      unfold Ext.runSection
      rw [hk, if_pos hfx]
      refine repeat_stable ?_
      rw [Function.iterate_succ_apply' f (j + 1), Function.iterate_succ_apply' f j]
      exact hst
    · exact ret_ok.2 ⟨_, honce (by simpa using hfx), hS₂, hF₂, hc₂⟩

end

end EnfflashCore
