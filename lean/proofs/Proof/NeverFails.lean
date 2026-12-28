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
import Spec.Env

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

open EnfflashVerified.EfNew (Trace runA proLoop iter proRange)

section
variable {Voc : Draft.Vocabulary} (X : Ext.XProgram Voc) (Cau Sup : Set Voc.ℰ)

/-- An iteration of the inner loop at which `ν` acts. -/
theorem proLoop_act {ts : List ℕ} {t : ℕ} {σ σ₁ : Trace Voc.toSignature} {st st' : Ext.XState Voc} {C N : Set (Draft.REv Voc)}
    (hnu : Ext.nu X st σ.len t (fixedEvents X (true, σ.len, t)) = some (st', some (C, N))) (hC : Draft.InDB ∅ Cau C)
    (hσ : σ.snoc? t (toDB C) = some σ₁) :
    proLoop (enforcer X Cau Sup) (t :: ts) (some st, σ) = proLoop (enforcer X Cau Sup) ts (some st', σ₁) := by
  have h1 : (enforcer X Cau Sup).ν (some st) σ.len t = (some st', some (Draft.shown ∅ Cau C hC)) := by
    simp only [enforcer, hnu, dif_pos hC]
  simp only [EfNew.proLoop, h1, shown_empty, hσ, Option.bind_some]

/-- An iteration of the inner loop at which `ν` does nothing. -/
theorem proLoop_skip {ts : List ℕ} {t : ℕ} {σ : Trace Voc.toSignature} {st st' : Ext.XState Voc}
    (hnu : Ext.nu X st σ.len t (fixedEvents X (true, σ.len, t)) = some (st', none)) :
    proLoop (enforcer X Cau Sup) (t :: ts) (some st, σ) = proLoop (enforcer X Cau Sup) ts (some st', σ) := by
  have h1 : (enforcer X Cau Sup).ν (some st) σ.len t = (some st', none) := by simp only [enforcer, hnu]
  simp only [EfNew.proLoop, h1]

/-- An iteration of the outer loop at which `μ` succeeds. -/
theorem iter_act {ρ : Trace Voc.toSignature} {k : ℕ} {σ σ₁ : Trace Voc.toSignature} {st st' : Ext.XState Voc}
    {C N : Set (Draft.REv Voc)}
    (hmu : Ext.mu X st σ.len (ρ.τ k) (raw '' ρ.D k ∪ fixedEvents X (false, σ.len, ρ.τ k)) = some (st', C, N))
    (hC : Draft.InDB ∅ Cau C) (hN : Draft.InDB ∅ Sup N) (hσ : σ.snoc? (ρ.τ k) ((ρ.D k \ toDB N) ∪ toDB C) = some σ₁) :
    iter (enforcer X Cau Sup) ρ k (some st, σ) = proLoop (enforcer X Cau Sup) (proRange ρ k) (some st', σ₁) := by
  have h1 : (enforcer X Cau Sup).μ (some st) σ.len (ρ.τ k) (ρ.D k) =
      (some st', Draft.shown ∅ Cau C hC, Draft.shown ∅ Sup N hN) := by
    simp only [enforcer, raw_eq, hmu, dif_pos (And.intro hC hN)]
  simp only [EfNew.iter, h1, shown_empty, hσ, Option.bind_some]

end

variable {V : Type} [Vals V]

variable (S : Sem V)

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
variable {In : Set (Draft.Event S.voc.toSignature)}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

/-- What the state of Algorithm 1 keeps: finitely many values, and duties signed and of the
    arity of their names. -/
def Aux (st : Ext.XState S.voc) : Prop :=
  FinSt S st ∧ (∀ o ∈ st.Ω, Keep.Due (readback S l prog kinds ws tpv) o.1.sign o.1.event) ∧
    ∀ o ∈ st.Ω, o.1.event.2.length = S.ι o.1.event.1

include hp in
theorem signed_cauSup {Cau Sup : Set U32} (hcs : CauSup l Cau Sup) {α : Draft.Sign} {p : U32}
    (h : Keep.Signed (readback S l prog kinds ws tpv) α p) : (α = .plus → p ∈ Cau) ∧ (α = .minus → p ∈ Sup) := by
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
    (last : Bool) (len : ℕ) (st : Ext.XState S.voc) (hst : Aux S (l := l) (prog := prog) (kinds := kinds) (ws := ws) (tpv := tpv) st)
    (τ : ℕ) (D : Set (Draft.REv S.voc))
    (hD : ∃ B : Set V, B.Finite ∧ ∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B)
    (O' : Set (Ext.Duty S.voc)) (hO' : O' ⊆ {o | ∃ k, (o, k) ∈ st.Ω}) :
    ∃ st' C N, Ext.Saturate (readback S l prog kinds ws tpv) last len st.T st.Ω τ D O' = some (st', C, N) ∧
      Aux S (l := l) (prog := prog) (kinds := kinds) (ws := ws) (tpv := tpv) st' ∧ Draft.InDB ∅ Cau C ∧ Draft.InDB ∅ Sup N ∧
        C.Finite ∧ N.Finite := by
  obtain ⟨⟨hT, hΩf⟩, hsig, har⟩ := hst
  obtain ⟨BD, hBD, hD⟩ := hD
  set B₀ := constsOf S (readback S l prog kinds ws tpv) ∪ BD ∪ Fin.tvals st.T ∪ dutyVals S st.Ω
  obtain ⟨⟨st', C, N⟩, hr, B', _, hB', hT', hCN, hΩ'⟩ := saturate_step S table hok hA hp hk stable hflow O
    hstab last len st.T st.Ω τ D O' B₀ ((((constsOf_finite S _).union hBD).union hT).union (dutyVals_finite S hΩf))
    (fun d h => Or.inl (Or.inl (Or.inl h))) (fun e he hn d hd => Or.inl (Or.inl (Or.inr (hD e he hn d hd))))
    (fun d h => Or.inl (Or.inr h))
    (fun o ho d hd => by obtain ⟨k, hk⟩ := hO' ho; exact Or.inr ⟨(o, k), hk, hd⟩) hΩf
  have hc := Keep.saturate_consistent _ last len st.T st.Ω τ D O' hO' hsig hr
  have hev := Keep.saturate_evOk (effOk_arity S hok hp hι) last len st.T st.Ω τ D O' hO' har hr
  refine ⟨st', C, N, hr, ⟨⟨hB'.subset hT', hΩ'⟩, hc.1, hev.1⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact fun _ => ⟨(signed_cauSup S hp hcs (hc.2.1 e he)).1 rfl, hev.2.1 e he⟩
  · intro e he
    exact fun _ => ⟨(signed_cauSup S hp hcs (hc.2.2 e he)).2 rfl, hev.2.2 e he⟩
  · exact (Keep.events_fin _ (Keep.signed_fin _ .plus) B' hB').subset fun e he =>
      ⟨hc.2.1 e he, hev.2.1 e he, fun d hd => hCN e (.inl he) d hd⟩
  · exact (Keep.events_fin _ (Keep.signed_fin _ .minus) B' hB').subset fun e he =>
      ⟨hc.2.2 e he, hev.2.2 e he, fun d hd => hCN e (.inr he) d hd⟩

include hk in
/-- The relations that never change are not relations of rows. -/
theorem fixed_not_row {e : Draft.REv S.voc} (he : e.2 ∈ (readback S l prog kinds ws tpv).fixed e.1) :
    e.1 ∉ rowNames l := by
  intro hn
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
/-- The events of an iteration, with those of the relations that never change and `_tp`,
    have finitely many values in relations of rows. -/
theorem input_vals (Din : Draft.DB S.voc.toSignature) (hDin : Din.Finite) (n : Ext.Place) :
    ∃ B : Set V, B.Finite ∧ ∀ e ∈ raw '' Din ∪ fixedEvents (readback S l prog kinds ws tpv) n,
      e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B := by
  have hfin : {d | ∃ ev ∈ Din, d ∈ ev.args}.Finite :=
    (hDin.biUnion fun ev _ => List.finite_toSet ev.args).subset
      fun d ⟨ev, hev, hd⟩ => Set.mem_biUnion hev hd
  refine ⟨{d | ∃ ev ∈ Din, d ∈ ev.args} ∪ {tpv n}, hfin.union (Set.finite_singleton _), ?_⟩
  rintro e (⟨ev, hev, rfl⟩ | he | he) hn d hd
  · exact .inl ⟨ev, hev, hd⟩
  · exact absurd hn (fixed_not_row S table (prog := prog) (ws := ws) (tpv := tpv) hk he)
  · obtain ⟨_, _, he2⟩ := he
    rw [he2, List.mem_singleton] at hd
    exact .inr hd

section loops
variable (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
  (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
  (hι : Typed S l) {Cau Sup : Set U32} (hcs : CauSup l Cau Sup)
open EnfflashVerified.Trace

include hok hA hp hk hflow hstab hι hcs in
theorem proLoop_ok : ∀ (ts : List ℕ), ts.Pairwise (· ≤ ·) → ∀ (σ : Trace S.voc.toSignature)
    (st : Ext.XState S.voc) (t₁ : ℕ) (tps : List (TP S.voc × Draft.DB S.voc.toSignature)),
    InvW (readback S l prog kinds ws tpv) Cau In σ st t₁ tps → Aux S (l := l) (prog := prog) (kinds := kinds) (ws := ws) (tpv := tpv) st →
    (∀ t ∈ ts, t₁ ≤ t) →
    ∃ st' σ', proLoop (enforcer (readback S l prog kinds ws tpv) Cau Sup) ts (some st, σ) = some (some st', σ') ∧
      Aux S (l := l) (prog := prog) (kinds := kinds) (ws := ws) (tpv := tpv) st'
  | [], _, σ, st, _, _, _, ha, _ => ⟨st, σ, rfl, ha⟩
  | t :: ts, hpw, σ, st, t₁, tps, hI, ha, hle => by
    have hp' := List.pairwise_cons.1 hpw
    set X := readback S l prog kinds ws tpv
    by_cases hc : Ext.required X st t (.ts, t) = ∅ ∧ {o | (o, (Draft.DKind.tp, σ.len)) ∈ st.Ω} = ∅
    · have hnu : Ext.nu X st σ.len t (fixedEvents X (true, σ.len, t)) = some (st, none) := by
        unfold Ext.nu; rw [if_pos hc]
      obtain ⟨st', σ', h, ha'⟩ := proLoop_ok ts hp'.2 σ st t₁ tps hI ha
        (fun t' ht' => hle t' (List.mem_cons_of_mem _ ht'))
      refine ⟨st', σ', ?_, ha'⟩
      rw [proLoop_skip X Cau Sup hnu]; exact h
    · obtain ⟨st', C, N, hsat, ha', hC, _, hCf, _⟩ := sat_ok S table hok hA hp hk stable hflow O hstab hι hcs
        true σ.len st ha t (fixedEvents X (true, σ.len, t))
        (by simpa using input_vals S table hk ∅ Set.finite_empty (true, σ.len, t))
        _ (Set.union_subset (required_sub X _ _ _) (required_sub X _ _ _))
      have hnu : Ext.nu X st σ.len t (fixedEvents X (true, σ.len, t)) = some (st', some (C, N)) := by
        unfold Ext.nu; rw [if_neg hc, hsat]; rfl
      obtain ⟨σ₁, hσ₁⟩ := snoc_ok X Cau hI (hle t List.mem_cons_self) (Keep.toDB_fin hCf)
      have hI₁ := nu_inv X Cau hI (hle t List.mem_cons_self) hnu hσ₁ hC
      obtain ⟨st'', σ', h, ha''⟩ := proLoop_ok ts hp'.2 σ₁ st' t _ hI₁ ha' (fun t' ht' => hp'.1 t' ht')
      refine ⟨st'', σ', ?_, ha''⟩
      rw [proLoop_act X Cau Sup hnu hC hσ₁]; exact h

include hok hA hp hk hflow hstab hι hcs in
theorem iter_ok {ρ : Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (k : ℕ)
    (σ0 : Trace S.voc.toSignature) (st0 : Ext.XState S.voc) (t₁ : ℕ)
    (tps : List (TP S.voc × Draft.DB S.voc.toSignature)) (hI : InvW (readback S l prog kinds ws tpv) Cau In σ0 st0 t₁ tps)
    (ha : Aux S (l := l) (prog := prog) (kinds := kinds) (ws := ws) (tpv := tpv) st0) (ht : t₁ ≤ ρ.τ k)
    (hIn : ∀ k, ρ.D k ⊆ In) :
    ∃ st σ, iter (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k (some st0, σ0) = some (some st, σ) ∧
      Aux S (l := l) (prog := prog) (kinds := kinds) (ws := ws) (tpv := tpv) st := by
  set X := readback S l prog kinds ws tpv
  obtain ⟨st', C, N, hsat, ha', hC, hN, hCf, _⟩ := sat_ok S table hok hA hp hk stable hflow O hstab hι hcs
    false σ0.len st0 ha (ρ.τ k) (raw '' ρ.D k ∪ fixedEvents X (false, σ0.len, ρ.τ k))
    (input_vals S table hk _ (D_fin ρ k) (false, σ0.len, ρ.τ k)) _ (required_sub X _ _ _)
  have hmu : Ext.mu X st0 σ0.len (ρ.τ k) (raw '' ρ.D k ∪ fixedEvents X (false, σ0.len, (ρ.τ k))) = some (st', C, N) := hsat
  obtain ⟨σ1, hσ1⟩ := snoc_ok X Cau hI ht (((D_fin ρ k).diff).union (Keep.toDB_fin hCf))
  have hI₁ := mu_inv X Cau hI ht hmu hσ1 (hIn k) hC
  obtain ⟨hpw, hr⟩ := proRange_spec hρ k
  obtain ⟨st'', σ', h, ha''⟩ := proLoop_ok S table hok hA hp hk stable hflow O hstab hι hcs _ hpw σ1 st' _ _
    hI₁ ha' (fun t ht => (hr t ht).1)
  refine ⟨st'', σ', ?_, ha''⟩
  rw [iter_act X Cau Sup hmu hC hN hσ1]; exact h

include hok hA hp hk hflow hstab hι hcs in
/-- **Algorithm 1 never fails on the program read back**: on every infinite input, every
    iteration of its loop succeeds, if the functions declared strict are stable, the semantics
    gives each name its width, and the rules cause only causable names and suppress only
    suppressable ones. -/
theorem readback_never_fails {ρ : Trace S.voc.toSignature} (hρ : ρ.length = ⊤) :
    ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ) := by
  have key : ∀ k, ∃ st σ t₁ tps, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ) ∧
      InvW (readback S l prog kinds ws tpv) Cau (EnfflashVerified.Trace.inputs ρ) σ st t₁ tps ∧ Aux S (l := l) (prog := prog) (kinds := kinds) (ws := ws) (tpv := tpv) st ∧
        t₁ ≤ ρ.τ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨fun _ => ∅, ∅⟩, Trace.empty, 0, [], rfl, ⟨⟨rfl, rfl, rfl⟩, rfl, by simp⟩,
        ⟨finSt_init S, by simp, by simp⟩, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨st0, σ0, t₁, tps, hr, hI, ha, ht⟩ := ih
      obtain ⟨st, σ, h, ha'⟩ := iter_ok S table hok hA hp hk stable hflow O hstab hι hcs hρ k σ0 st0 t₁ tps hI ha ht (fun k _ h => ⟨k, h⟩)
      obtain ⟨t₁', x, ext, hI', ht'⟩ := iter_inv (readback S l prog kinds ws tpv) Cau Sup hρ k hI ht (fun k _ h => ⟨k, h⟩) h
      refine ⟨st, σ, t₁', _, ?_, hI', ha', ht'⟩
      simp only [EfNew.runA, hr, Option.bind_some]
      exact h
  intro k
  obtain ⟨st, σ, _, _, h, _⟩ := key k
  exact ⟨st, σ, h⟩

end loops

end

end EnfflashVerified
