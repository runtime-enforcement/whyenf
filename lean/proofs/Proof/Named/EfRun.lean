/-
  **The run by names and by numbers**: Algorithm 1 with the `μ` and `ν` of the file (`fileEnforcer`) gives the same trace as with
  those of the program that the engine runs (`Loop.ideal`), on the same log (`run_ef`).
-/
import Proof.Named.EfSecs
import Proof.Named.EfSig
import Proof.Named.Tool.Setup
import Proof.Named.Tool.Ideal

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)
open Draft (DB DBOf REv Signature Enforcer)
open EnfflashVerified.EfNew (Trace runA proLoop proRange iter)

variable {V : Type} [Vals V]

/-! ### The enforcer of a file -/

/-- `_tp(n)` at time-point `n`. -/
def tpF (M : Meaning V) [NamesOf M] : ℕ → Set (REv (VE M)) := fun n => {("_tp", [Vals.of (.int n)])}

/-- The events of `C` that the output may show. -/
def shownF (M : Meaning V) (E : Finset (String × ℕ)) (A : Set (voc M E).ℰ) (C : Set (Fact V)) : DBOf (voc M E).toSignature A :=
  ⟨{ev | ev.e ∈ A ∧ (ev.e.1.1, ev.args) ∈ C}, fun _ h => h.1⟩

/-- EF's `μ` and `ν` of a file, with the events of the log as signature. (The state `none`: a `fixpoint` section did not end.) -/
noncomputable def fileEnforcer (M : Meaning V) [NamesOf M] (E : Finset (String × ℕ)) (s : Source) :
    Enforcer (voc M E).toSignature (Causable M E (sigOf s)) (Suppressable M E (sigOf s)) where
  𝒮 := Option (Draft.EState (VE M))
  s₀ := some ⟨fun _ => ∅, fun _ => ∅, ∅⟩
  μ st n τ D := match st.bind (Draft.mu (V := VE M) (prg M s.items) (tpF M) · n τ ((fun ev => (ev.e.1.1, ev.args)) '' D)) with
    | some (st, C, S) => (some st, shownF M E _ C, shownF M E _ S)
    | none => (none, shownF M E _ ∅, shownF M E _ ∅)
  ν st n τ := match st.bind (Draft.nu (V := VE M) (prg M s.items) (tpF M) · n τ) with
    | some (st, C) => (some st, C.map (shownF M E _))
    | none => (none, none)

/-! ### The log and the output -/

section
variable {M : Meaning V} [NamesOf M] {E : Finset (String × ℕ)} {s : Source} {l : Efc.Core.Loaded} {T : Type} {table : ℕ → table.Table V T}
  {prog : engine.Program V} {kinds : List (eval.Relation V T)} {ws : List (U32 × U64 × Option U64)} {S : Sem V} {A : EFNames V}
  {s0 sf : Load.St} (F : Facts s l) (H : Made M S A (EvOf s l) s.items s0 sf l table prog kinds ws) (hn : l.names = sf.names.toList)

/-- The value of `_tp`. -/
def tpv : Ext.Place → V := fun a => Vals.of (Efc.EF.domToEf (.int a.2.1))

include H hn in
theorem Made.name_of {n : String} (h : EvN (EvOf s l) sf n) : l.names[(A.rel n).val]? = some n := by
  obtain ⟨-, p, hp⟩ := h
  rw [(u32_some (H.nums.agree.rel n p hp)).1, hn, Array.getElem?_toList]
  exact H.nums.ok.numName n p hp

include F H hn in
/-- An event of the log is no comparison. -/
theorem Made.cmp_not {op : Efc.EF.Cmp} {p : ℕ} (hc : CmpIs sf op p) {n : String} (h : l.names[(A.cmp op).val]? = some n)
    (he : Efc.Arity.isEvent (sig s) n = true ∨ (n = "_tp" ∧ l.builtins.2.2 = true)) : False := by
  obtain ⟨f, hf⟩ := H.cmps op p hc
  rw [(u32_some (H.nums.agree.cmp op p hc)).1] at h
  obtain ⟨⟨w, sp, hr⟩, -⟩ := inputs_of F.inputs h he
  rw [hf] at hr; cases hr

include F H hn in
/-- **The events that the program gets are those of the file's enforcer.** -/
theorem Made.events_is {D : DB (voc M E).toSignature} {De : Set (U32 × List V)} (hD : ∀ ev ∈ D, IsEvent (sig s) ev.e.1.1 ev.e.1.2)
    (hDe : ∀ x, x ∈ De → ∃ ev ∈ D, Gen.OnLoaded.Is M E l ev x)
    (hrd : ∀ ev ∈ D, ∀ x, Gen.OnLoaded.Is M E l ev x → Gen.rd l ev.e.1.1 → x ∈ De) (N : Ext.Place) :
    EventsIs M S A (EvOf s l) sf ((fun ev => (ev.e.1.1, ev.args)) '' D ∪ {("_tp", [Vals.of (.int N.2.1)])})
      (De ∪ fixedEvents (readback S l prog kinds ws tpv) N) := by
  have hnotTp : "_tp" ∉ s.events.map (·.1) := fun h =>
    F.reserved _ (List.mem_append_left _ (List.mem_append_left _ h)) (by simp)
  have hie : ∀ ev ∈ D, Efc.Arity.isEvent (sig s) ev.e.1.1 = true := fun ev hev => by
    obtain ⟨q, hq, -⟩ := Gen.isEvent_pred F.builtins (hD ev hev); exact Gen.OnLoaded.isEvent_iff.2 ⟨q, hq⟩
  constructor
  · intro n hN r
    have hnm := H.name_of hn hN
    obtain ⟨hEv, p, hp⟩ := id hN
    have hfx := H.fixed_none (tpv := tpv) (.inl hEv) hp
    constructor
    · rintro (h | h | h)
      · obtain ⟨ev, hev, h1, h2⟩ := hDe _ h
        rw [hnm] at h1
        exact .inl ⟨ev, hev, Prod.ext (Option.some.inj h1).symm h2⟩
      · have h : r ∈ (readback S l prog kinds ws tpv).fixed (A.rel n) := h
        rw [hfx] at h; exact h.elim
      · obtain ⟨-, h2, h3⟩ : l.builtins.2.2 = true ∧ l.names[(A.rel n).val]? = some "_tp" ∧ r = [tpv N] := h
        rw [hnm] at h2; cases h2
        exact .inr (by rw [h3]; rfl)
    · rintro (⟨ev, hev, h⟩ | h)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine .inl (hrd ev hev _ ⟨hnm, rfl⟩ ?_)
        have hres := fun (m : String) (hm : m ∈ ["tp", "ts", "_tp", "tick", "~tp"]) (he : ev.e.1.1 = m) (h : ev.e.1.1 ∈ s.events.map (·.1)) =>
          F.reserved _ (List.mem_append_left _ (List.mem_append_left _ h)) (he ▸ hm)
        rcases mem_eventNames.1 hEv with h | ⟨h, hb⟩ | ⟨h, hb⟩ | ⟨h, hb⟩
        · exact ⟨fun he => (hres "tp" (by simp) he h).elim, fun he => (hres "ts" (by simp) he h).elim⟩
        · exact ⟨fun _ => hb, fun he => by rw [h] at he; exact absurd he (by decide)⟩
        · exact ⟨fun he => (by rw [h] at he; exact absurd he (by decide)), fun _ => hb⟩
        · exact ⟨fun he => (by rw [h] at he; exact absurd he (by decide)), fun he => (by rw [h] at he; exact absurd he (by decide))⟩
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases mem_eventNames.1 hEv with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hb⟩
        · exact (hnotTp h).elim
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact .inr (.inr ⟨hb, hnm, rfl⟩)
  · intro op p hc a b
    rw [← H.fixed_cmp (tpv := tpv) hc a b]
    constructor
    · rintro (h | h | h)
      · obtain ⟨ev, hev, h1, -⟩ := hDe _ h
        exact (H.cmp_not F hn hc h1 (.inl (hie ev hev))).elim
      · exact h
      · obtain ⟨h1, h2, -⟩ : l.builtins.2.2 = true ∧ l.names[(A.cmp op).val]? = some "_tp" ∧ [a, b] = [tpv N] := h
        exact (H.cmp_not F hn hc h2 (.inr ⟨rfl, h1⟩)).elim
    · intro h; exact .inr (.inl h)

include H hn in
/-- The output shows the same events. -/
theorem Made.shown_eq {Cs : Set (Fact V)} {Ce : Set (REv S.voc)} (h : FactsIs S A (EvOf s l) sf Cs Ce) {ok : Efc.Enftype → Bool}
    (hok : ok Efc.Enftype.obs = false) :
    (shownF M E (allowed M E (sigOf s) ok) Cs).1 = (Gen.OnLoaded.visible M E l (allowed M E (sig s) ok) Ce).1 := by
  ext ev
  show (ev.e ∈ allowed M E (sigOf s) ok ∧ (ev.e.1.1, ev.args) ∈ Cs) ↔
    ev.e ∈ allowed M E (sig s) ok ∧ hidden ev.e.1.1 = false ∧ ∃ x ∈ Ce, Gen.OnLoaded.Is M E l ev x
  rw [allowed_sig M E s hok]
  refine and_congr_right fun ha => ?_
  constructor
  · intro hc
    exact ⟨(allowed_name ha).1, _, (H.fact_mem h (h.ev _ hc) _).2 hc, H.name_of hn (h.ev _ hc), rfl⟩
  · rintro ⟨-, x, hx, h1, h2⟩
    rw [h.eq] at hx
    obtain ⟨⟨n, r⟩, hc, rfl⟩ := hx
    have h3 := H.name_of hn (h.ev _ hc)
    have h1 : l.names[(A.rel n).val]? = some ev.e.1.1 := h1
    rw [h3] at h1
    obtain rfl := Option.some.inj h1
    have h2 : ev.args = r := h2
    rw [h2]; exact hc

/-! ### Algorithm 1 -/

variable {inN : ℕ → Set (U32 × List V)} {Cau Sup : Set U32}

section
variable {Sig : Signature} {Cs Ss : Set Sig.ℰ} {F : Enforcer Sig Cs Ss} {st st' : F.𝒮} {σ : Trace Sig} {t : ℕ} {ts : List ℕ}

theorem pro_none (h : F.ν st σ.len t = (st', none)) : proLoop F (t :: ts) (st, σ) = proLoop F ts (st', σ) := by
  simp only [proLoop, h]

theorem pro_some {C : DBOf Sig Cs} (h : F.ν st σ.len t = (st', some C)) :
    proLoop F (t :: ts) (st, σ) = (σ.snoc? t C.1).bind fun σ' => proLoop F ts (st', σ') := by
  simp only [proLoop, h]

theorem iter_mu {ρ : Trace Sig} {i : ℕ} {C : DBOf Sig Cs} {N : DBOf Sig Ss} (h : F.μ st σ.len (ρ.τ i) (ρ.D i) = (st', C, N)) :
    iter F ρ i (st, σ) = (σ.snoc? (ρ.τ i) ((ρ.D i \ N.1) ∪ C.1)).bind fun σ' => proLoop F (proRange ρ i) (st', σ') := by
  simp only [iter, h]
end

/-- Algorithm 1 with the program by numbers. -/
noncomputable abbrev byNum (M : Meaning V) (E : Finset (String × ℕ)) (s : Source) (l : Efc.Core.Loaded) {S : Sem V}
    (inN : ℕ → Set (U32 × List V)) (X : Ext.XProgram S.voc) (Cau Sup : Set U32) :
    Enforcer (voc M E).toSignature (Causable M E (sig s)) (Suppressable M E (sig s)) :=
  Gen.OnLoaded.Loop.ideal M E (sig s) l inN X Cau Sup

theorem byNum_none {X : Ext.XProgram S.voc} : ∀ (ts : List ℕ) (σ : Trace (voc M E).toSignature) (b : Option (Ext.XState S.voc × ℕ))
    (σ' : Trace (voc M E).toSignature), proLoop (byNum M E s l inN X Cau Sup) ts ((none : Option (Ext.XState S.voc × ℕ)), σ) = some (b, σ') → b = none
  | [], σ, b, σ', h => by cases h; rfl
  | t :: ts, σ, b, σ', h => by
    rw [pro_none (F := byNum M E s l inN X Cau Sup) (st := (none : Option (Ext.XState S.voc × ℕ)))
      (st' := (none : Option (Ext.XState S.voc × ℕ))) rfl] at h
    exact byNum_none ts σ b σ' h

section
variable {X : Ext.XProgram S.voc} {e e1 : Ext.XState S.voc} {j : ℕ} {σ : Trace (voc M E).toSignature} {t : ℕ}
  {Ce Ne : Set (REv S.voc)} {a a1 : Draft.EState (VE M)} {C N : Set (Fact V)} {D : DB (voc M E).toSignature}

theorem num_nu0 (h : Ext.nu X e σ.len t (fixedEvents X (true, σ.len, t)) = none) :
    (byNum M E s l inN X Cau Sup).ν (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ.len t = ((none : Option (Ext.XState S.voc × ℕ)), none) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h]
  try rfl
theorem num_nu1 (h : Ext.nu X e σ.len t (fixedEvents X (true, σ.len, t)) = some (e1, none)) :
    (byNum M E s l inN X Cau Sup).ν (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ.len t = ((some (e1, j) : Option (Ext.XState S.voc × ℕ)), none) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h]
  try rfl
theorem num_nu2 (h : Ext.nu X e σ.len t (fixedEvents X (true, σ.len, t)) = some (e1, some (Ce, Ne))) (hC : Draft.InDB (V := S.voc) ∅ Cau Ce) :
    (byNum M E s l inN X Cau Sup).ν (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ.len t =
      ((some (e1, j) : Option (Ext.XState S.voc × ℕ)), some (Gen.OnLoaded.visible M E l _ Ce)) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h, if_pos hC]
  try rfl
theorem num_nu3 (h : Ext.nu X e σ.len t (fixedEvents X (true, σ.len, t)) = some (e1, some (Ce, Ne))) (hC : ¬ Draft.InDB (V := S.voc) ∅ Cau Ce) :
    (byNum M E s l inN X Cau Sup).ν (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ.len t = ((none : Option (Ext.XState S.voc × ℕ)), none) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h, if_neg hC]
  try rfl
theorem num_mu0 (h : Ext.mu X e σ.len t (inN j ∪ fixedEvents X (false, σ.len, t)) = none) :
    (byNum M E s l inN X Cau Sup).μ (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ.len t D =
      ((none : Option (Ext.XState S.voc × ℕ)), Gen.OnLoaded.visible M E l _ ∅, Gen.OnLoaded.visible M E l _ ∅) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h]
  try rfl
theorem num_mu1 (h : Ext.mu X e σ.len t (inN j ∪ fixedEvents X (false, σ.len, t)) = some (e1, Ce, Ne)) (hC : Draft.InDB (V := S.voc) ∅ Cau Ce ∧ Draft.InDB (V := S.voc) ∅ Sup Ne) :
    (byNum M E s l inN X Cau Sup).μ (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ.len t D =
      ((some (e1, j + 1) : Option (Ext.XState S.voc × ℕ)), Gen.OnLoaded.visible M E l _ Ce, Gen.OnLoaded.visible M E l _ Ne) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h, if_pos hC]
  try rfl
theorem num_mu2 (h : Ext.mu X e σ.len t (inN j ∪ fixedEvents X (false, σ.len, t)) = some (e1, Ce, Ne)) (hC : ¬ (Draft.InDB (V := S.voc) ∅ Cau Ce ∧ Draft.InDB (V := S.voc) ∅ Sup Ne)) :
    (byNum M E s l inN X Cau Sup).μ (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ.len t D =
      ((none : Option (Ext.XState S.voc × ℕ)), Gen.OnLoaded.visible M E l _ ∅, Gen.OnLoaded.visible M E l _ ∅) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h, if_neg hC]
  try rfl

theorem name_nu {o : Option (Set (Fact V))} (h : Draft.nu (V := VE M) (prg M s.items) (tpF M) a σ.len t = some (a1, o)) :
    (fileEnforcer M E s).ν (some a : Option (Draft.EState (VE M))) σ.len t = ((some a1 : Option (Draft.EState (VE M))), o.map (shownF M E _)) := by
  simp only [fileEnforcer, Option.bind_some, h]
theorem name_mu (h : Draft.mu (V := VE M) (prg M s.items) (tpF M) a σ.len t ((fun ev => (ev.e.1.1, ev.args)) '' D) = some (a1, C, N)) :
    (fileEnforcer M E s).μ (some a : Option (Draft.EState (VE M))) σ.len t D = ((some a1 : Option (Draft.EState (VE M))), shownF M E _ C, shownF M E _ N) := by
  simp only [fileEnforcer, Option.bind_some, h]
end

include F H hn in
theorem Made.pro_ef (hS : List.Forall₂ (SecIn M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv)) (Draft.sections (V := VE M) (prg M s.items).items none)
      (Draft.sections (readback S l prog kinds ws tpv).prog.items none)) :
    ∀ (ts : List ℕ) (a : Draft.EState (VE M)) (e : Ext.XState S.voc) (j : ℕ) (σ : Trace (voc M E).toSignature) (b' : Ext.XState S.voc × ℕ)
      (σ' : Trace (voc M E).toSignature), StateIsN M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv) a e →
      proLoop (byNum M E s l inN (readback S l prog kinds ws tpv) Cau Sup) ts ((some (e, j) : Option (Ext.XState S.voc × ℕ)), σ) =
        some ((some b' : Option (Ext.XState S.voc × ℕ)), σ') →
      ∃ a', proLoop (fileEnforcer M E s) ts ((some a : Option (Draft.EState (VE M))), σ) = some ((some a' : Option (Draft.EState (VE M))), σ') ∧
        StateIsN M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv) a' b'.1 := by
  intro ts
  induction ts with
  | nil =>
    intro a e j σ b' σ' h hr
    have hr : some ((some (e, j) : Option (Ext.XState S.voc × ℕ)), σ) = some (some b', σ') := hr
    cases hr; exact ⟨a, rfl, h⟩
  | cons t ts ih =>
    intro a e j σ b' σ' h hr
    have hev : EventsIs M S A (EvOf s l) sf (tpF M σ.len) (fixedEvents (readback S l prog kinds ws tpv) (true, σ.len, t)) := by
      have := H.events_is (E := E) F hn (D := ∅) (De := ∅) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (true, σ.len, t)
      rw [Set.image_empty, Set.empty_union] at this
      exact (congrArg (EventsIs M S A (EvOf s l) sf _) (Set.empty_union (fixedEvents (readback S l prog kinds ws tpv) (true, σ.len, t)))).mp this
    have hnu := H.nu_rel (TP := tpF M) (n := σ.len) (τ := t) rfl hS h hev
    cases h2 : Ext.nu (readback S l prog kinds ws tpv) e σ.len t (fixedEvents (readback S l prog kinds ws tpv) (true, σ.len, t)) with
    | none => rw [pro_none (num_nu0 h2)] at hr; cases byNum_none _ _ _ _ hr
    | some y =>
      cases h1 : Draft.nu (V := VE M) (prg M s.items) (tpF M) a σ.len t with
      | none => rw [h1, h2] at hnu; cases hnu
      | some x =>
        rw [h1, h2] at hnu
        obtain ⟨a1, C⟩ := x
        obtain ⟨e1, C2⟩ := y
        cases hnu with
        | some hxy =>
        obtain ⟨h3, h4⟩ := hxy
        cases C2 with
        | none =>
          cases C with
          | some => cases h4
          | none =>
            rw [pro_none (num_nu1 h2)] at hr
            obtain ⟨a', h5, h6⟩ := ih a1 e1 j σ b' σ' h3 hr
            exact ⟨a', by rw [pro_none (name_nu h1)]; exact h5, h6⟩
        | some C2 =>
          cases C with
          | none => cases h4
          | some C =>
            obtain ⟨Ce, Ne⟩ := C2
            cases h4 with
            | some hC =>
            by_cases hin : Draft.InDB (V := S.voc) ∅ Cau Ce
            · rw [pro_some (num_nu2 h2 hin)] at hr
              obtain ⟨σ1, h7, h8⟩ := Option.bind_eq_some_iff.1 hr
              obtain ⟨a', h5, h6⟩ := ih a1 e1 j σ1 b' σ' h3 h8
              refine ⟨a', ?_, h6⟩
              rw [pro_some (name_nu h1), H.shown_eq hn hC rfl, h7]
              exact h5
            · rw [pro_none (num_nu3 h2 hin)] at hr; cases byNum_none _ _ _ _ hr

include F H hn in
/-- **Algorithm 1 gives the same trace by names and by numbers.** -/
theorem Made.run_ef (hS : List.Forall₂ (SecIn M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv)) (Draft.sections (V := VE M) (prg M s.items).items none)
      (Draft.sections (readback S l prog kinds ws tpv).prog.items none)) {ρ : Trace (voc M E).toSignature}
    (hρ : ∀ i, ∀ ev ∈ ρ.D i, IsEvent (sig s) ev.e.1.1 ev.e.1.2)
    (hin : ∀ i x, x ∈ inN i → ∃ ev ∈ ρ.D i, Gen.OnLoaded.Is M E l ev x)
    (hrd : ∀ i, ∀ ev ∈ ρ.D i, ∀ x, Gen.OnLoaded.Is M E l ev x → Gen.rd l ev.e.1.1 → x ∈ inN i)
    (hrun : ∀ k, ∃ xs σ, runA (byNum M E s l inN (readback S l prog kinds ws tpv) Cau Sup) ρ k =
      some ((some (xs, k) : Option (Ext.XState S.voc × ℕ)), σ)) :
    ∀ (k : ℕ) (xs : Ext.XState S.voc) (σ : Trace (voc M E).toSignature),
      runA (byNum M E s l inN (readback S l prog kinds ws tpv) Cau Sup) ρ k = some ((some (xs, k) : Option (Ext.XState S.voc × ℕ)), σ) →
      ∃ a : Draft.EState (VE M), runA (fileEnforcer M E s) ρ k = some ((some a : Option (Draft.EState (VE M))), σ) ∧
        StateIsN M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv) a xs := by
  intro k
  induction k with
  | zero =>
    intro xs σ h
    have h : some ((some ((⟨fun _ => ∅, ∅⟩ : Ext.XState S.voc), 0) : Option (Ext.XState S.voc × ℕ)), Trace.empty) = some (some (xs, 0), σ) := h
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨fun _ => ∅, fun _ => ∅, ∅⟩, rfl, ?_⟩
    first
      | exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ h => h.elim, fun _ h => h.elim⟩
      | exact ⟨fun _ _ _ _ _ _ _ => rfl, ⟨fun _ h => h.elim, fun _ h => h.elim⟩⟩
  | succ k ih =>
    intro xs σ h
    obtain ⟨xs0, σ0, h0⟩ := hrun k
    obtain ⟨a0, h1, h2⟩ := ih xs0 σ0 h0
    rw [runA, h0] at h
    replace h : iter (byNum M E s l inN (readback S l prog kinds ws tpv) Cau Sup) ρ k
      ((some (xs0, k) : Option (Ext.XState S.voc × ℕ)), σ0) = some ((some (xs, k + 1) : Option (Ext.XState S.voc × ℕ)), σ) := h
    have hs : runA (fileEnforcer M E s) ρ (k + 1) = iter (fileEnforcer M E s) ρ k ((some a0 : Option (Draft.EState (VE M))), σ0) := by
      rw [runA, h1]; rfl
    rw [hs]
    have hmu := H.mu_rel (TP := tpF M) (n := σ0.len) (τ := ρ.τ k) rfl hS h2 (H.events_is F hn (hρ k) (hin k) (hrd k) (false, σ0.len, ρ.τ k))
    cases h4 : Ext.mu (readback S l prog kinds ws tpv) xs0 σ0.len (ρ.τ k) (inN k ∪ fixedEvents (readback S l prog kinds ws tpv) (false, σ0.len, (ρ.τ k))) with
    | none =>
      rw [iter_mu (num_mu0 h4)] at h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      cases byNum_none _ _ _ _ h
    | some y =>
      cases h3 : Draft.mu (V := VE M) (prg M s.items) (tpF M) a0 σ0.len (ρ.τ k) ((fun ev => (ev.e.1.1, ev.args)) '' ρ.D k) with
      | none => rw [h3] at hmu; erw [h4] at hmu; cases hmu
      | some x =>
        rw [h3] at hmu; erw [h4] at hmu
        obtain ⟨a1, C1, N1⟩ := x
        obtain ⟨e1, C2, N2⟩ := y
        cases hmu with
        | some hxy =>
        by_cases hdb : Draft.InDB (V := S.voc) ∅ Cau C2 ∧ Draft.InDB (V := S.voc) ∅ Sup N2
        · rw [iter_mu (num_mu1 h4 hdb)] at h
          obtain ⟨σ1, h5, h6⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨a', h7, h8⟩ := H.pro_ef F hn hS _ a1 e1 (k + 1) σ1 _ σ hxy.state h6
          refine ⟨a', ?_, h8⟩
          rw [iter_mu (name_mu h3), H.shown_eq hn hxy.caused rfl, H.shown_eq hn hxy.suppressed rfl, h5]
          exact h7
        · rw [iter_mu (num_mu2 h4 hdb)] at h
          obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
          cases byNum_none _ _ _ _ h

end

end EnfflashVerified.Gen.Ef.EfProof
