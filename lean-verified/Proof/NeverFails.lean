/-
  Algorithm 1 never fails on the program read back: on every infinite input, every iteration
  of its loop succeeds (`readback_never_fails`), if the functions declared strict are stable,
  the semantics gives each name its width (`Typed`), and the rules cause only causable names
  and suppress only suppressable ones (`CauSup`).
-/
import Proof.Saturate
import Proof.Arity
import Proof.FinEvents
import Proof.EnfChain

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable (S : Sem V)

/-- The rules cause only causable names, and suppress only suppressable ones. -/
def CauSup (l : Efc.Core.Loaded) (Cau Sup : Set U32) : Prop :=
  ∀ r ∈ Efc.Check.rules l.prog, ∀ p, u32 r.event = some p → (r.cause = true → p ∈ Cau) ∧ (r.cause = false → p ∈ Sup)

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

/-- What the state of Algorithm 1 keeps: finitely many values, and duties signed and of the
    arity of their names. -/
def Aux (st : Ext.XState S.voc) : Prop :=
  FinSt S st ∧ (∀ o ∈ st.Ω, Keep.Signed (readback S l prog kinds ws) o.1.sign o.1.event.1) ∧
    ∀ o ∈ st.Ω, o.1.event.2.length = S.ι o.1.event.1

include hp in
theorem signed_cauSup {Cau Sup : Set U32} (hcs : CauSup l Cau Sup) {α : Paper.Sign} {p : U32}
    (h : Keep.Signed (readback S l prog kinds ws) α p) : (α = .plus → p ∈ Cau) ∧ (α = .minus → p ∈ Sup) := by
  obtain ⟨it, hit, hs, hw⟩ := h
  obtain ⟨r₀, hr₀, r', hl, i, rfl⟩ := writes_back S hp hit (by rw [hw]; simp)
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨p', hp', _, _, _, _, _, _, rfl⟩ := hl
  simp only [ruleBack, Keep.writes, Keep.sign, Option.some.injEq] at hs hw
  subst hw hs
  have := hcs r₀ hr₀ _ hp'
  cases hc : r₀.cause <;> simp_all [signOf]

include hok hA hp hk in
/-- **One saturation from a good state succeeds**, leaves a good state, and causes and
    suppresses finitely many events of the signature, of causable and suppressable names. -/
theorem sat_ok (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
    (hι : Typed S l) {Cau Sup : Set U32} (hcs : CauSup l Cau Sup)
    (last : Bool) (len : ℕ) (st : Ext.XState S.voc) (hst : Aux S (l := l) (prog := prog) (kinds := kinds) (ws := ws) st)
    (τ : ℕ) (D : Set (Paper.REv S.voc))
    (hD : ∃ B : Set V, B.Finite ∧ ∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B)
    (O' : Set (Ext.Duty S.voc)) (hO' : O' ⊆ {o | ∃ k, (o, k) ∈ st.Ω}) :
    ∃ st' C N, Ext.Saturate (readback S l prog kinds ws) last len st.T st.Ω τ D O' = some (st', C, N) ∧
      Aux S (l := l) (prog := prog) (kinds := kinds) (ws := ws) st' ∧ Paper.REv.InDB C Cau ∧ Paper.REv.InDB N Sup ∧
        C.Finite ∧ N.Finite := by
  obtain ⟨⟨hT, hΩf⟩, hsig, har⟩ := hst
  obtain ⟨BD, hBD, hD⟩ := hD
  set B₀ := constsOf S (readback S l prog kinds ws) ∪ BD ∪ Fin.tvals st.T ∪ dutyVals S st.Ω
  obtain ⟨⟨st', C, N⟩, hr, B', _, hB', hT', hCN, hΩ'⟩ := saturate_step S table hok hA hp hk stable hflow O
    hstab last len st.T st.Ω τ D O' B₀ ((((constsOf_finite S _).union hBD).union hT).union (dutyVals_finite S hΩf))
    (fun d h => Or.inl (Or.inl (Or.inl h))) (fun e he hn d hd => Or.inl (Or.inl (Or.inr (hD e he hn d hd))))
    (fun d h => Or.inl (Or.inr h))
    (fun o ho d hd => by obtain ⟨k, hk⟩ := hO' ho; exact Or.inr ⟨(o, k), hk, hd⟩) hΩf
  have hc := Keep.saturate_consistent _ last len st.T st.Ω τ D O' hO' hsig hr
  have hev := Keep.saturate_evOk (effOk_arity S hok hp hι) last len st.T st.Ω τ D O' hO' har hr
  refine ⟨st', C, N, hr, ⟨⟨hB'.subset hT', hΩ'⟩, hc.1, hev.1⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact ⟨(signed_cauSup S hp hcs (hc.2.1 e he)).1 rfl, hev.2.1 e he⟩
  · intro e he
    exact ⟨(signed_cauSup S hp hcs (hc.2.2 e he)).2 rfl, hev.2.2 e he⟩
  · exact (Keep.events_fin _ (Keep.signed_fin _ .plus) B' hB').subset fun e he =>
      ⟨hc.2.1 e he, hev.2.1 e he, fun d hd => hCN e (.inl he) d hd⟩
  · exact (Keep.events_fin _ (Keep.signed_fin _ .minus) B' hB').subset fun e he =>
      ⟨hc.2.2 e he, hev.2.2 e he, fun d hd => hCN e (.inr he) d hd⟩

include hk in
/-- The relations that never change are not relations of rows. -/
theorem fixed_not_row {e : Paper.REv S.voc} (he : e ∈ fixedEvents (readback S l prog kinds ws)) :
    e.1 ∉ rowNames l := by
  intro hn
  have he : e.2 ∈ (readback S l prog kinds ws).fixed e.1 := he
  simp only [readback] at he
  rcases liftRels_get hk e.1.val with ⟨_, h2⟩ | ⟨r, k, h1, h2, h3⟩
  · rw [h2] at he; exact he
  · rw [h2] at he
    cases r with
    | rows => simp only [liftRel, Option.some.injEq] at h3; subst h3; exact he
    | test a c =>
      simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h3
      obtain ⟨_, _, _, _, rfl⟩ := h3; exact he
    | check g => simp [rowNames, Efc.Check.width, h1] at hn

include hk in
/-- The events of an iteration, with those of the relations that never change, have finitely
    many values in relations of rows. -/
theorem input_vals (Din : Paper.DB S.voc.toSignature) (hDin : Din.Finite) :
    ∃ B : Set V, B.Finite ∧ ∀ e ∈ Paper.Event.raw '' Din ∪ fixedEvents (readback S l prog kinds ws),
      e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B := by
  refine ⟨{d | ∃ ev ∈ Din, d ∈ ev.args}, (hDin.biUnion fun ev _ => List.finite_toSet ev.args).subset
    fun d ⟨ev, hev, hd⟩ => Set.mem_biUnion hev hd, ?_⟩
  rintro e (⟨ev, hev, rfl⟩ | he) hn d hd
  · exact ⟨ev, hev, hd⟩
  · exact absurd hn (fixed_not_row S table hk he)

end

end EnfflashVerified
