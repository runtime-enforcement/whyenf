/-
  **The compiler and the engine enforce the policy**: `Ideal.Enforces` (`Proof/Named/IdealHost.lean`), from the end
  theorem `endToEnd`, given lemma 4 (`EngineIdeal`): the engine as an enforcer runs as the ideal
  enforcer of its program.
-/
import Proof.Glue
import Proof.Named.Interp
import Proof.Named.IdealOut
import Proof.Named.Create

namespace EnfflashVerified.Gen.OnLoaded
open Named Paper Paper.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore

variable {V : Type} [Vals V]

variable (V) in
/-- Lemma 4: as long as the engine's calls return, the engine runs as `ideal`. -/
def EngineIdeal : Prop :=
  ∀ (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Efc.Sig) (l : Efc.Core.Loaded)
    (ord : ℕ → DB (voc M E).toSignature → List (Paper.Event (voc M E).toSignature))
    {G : Setup (Row V) V} (_ : G.cells = fun r => r.val)
    (_ : Lawful H.calls H.funs G.S) (_ : EnfflashCore.Good G) {X : Ext.XProgram G.S.voc} (_ : ProgramIs G X)
    (_ : Ret (create H l) fun r => r.1 = G.prog ∧ StateIs G 0 0 0 ⟨fun _ => ∅, ∅⟩ r.2)
    (Cau Sup : Set U32)
    (_ : ∀ C, REv.InDB (Voc := G.S.voc) C Cau → Legal M E l (Causable M E sg) C)
    (_ : ∀ C, REv.InDB (Voc := G.S.voc) C Sup → Legal M E l (Suppressable M E sg) C)
    (_ : ∀ n (xs : List (U32 × List V)) (ev : alloc.vec.Vec (U32 × (Row V))),
      (∀ x ∈ xs, ∃ m p, l.names[x.1.val]? = some m ∧ sg.find? m = some (.pred p) ∧ p.arity = x.2.length) →
      ev.val.map (fun y => (y.1, y.2.val)) = xs ++ EnfflashVerified.outTpEv l n.2.1 → InputIs G ({x | x ∈ xs} ∪ fixedEvents X n) ev)
    (_ : l.names.Nodup) (_ : l.names.length < 2 ^ 32)
    (_ : ∀ n D, D.Finite → ∀ ev, ev ∈ ord n D ↔ ev ∈ D)
    {ρ : Trace (voc M E).toSignature} (_ : ρ.length = ⊤)
    (_ : ∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2)
    (_ : ∀ k, ∃ xs σ, (ideal M E sg l X Cau Sup).run ρ k = some (some xs, σ)) (k : ℕ),
    ∃ s σ, (enforcer M E H sg l ord).run ρ k = some (s, σ) ∧ s ≠ .illegal ∧
      (s ≠ .stopped → ∃ xs, (ideal M E sg l X Cau Sup).run ρ k = some (some xs, σ))

/-! ### The output of Algorithm 1 has events of the input and causable ones -/

section
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup) {P : Paper.Event Sig → Prop}

/-- All events of a finite trace satisfy `P`. -/
def AllP (P : Paper.Event Sig → Prop) (σ : Trace Sig) : Prop :=
  ∃ L, σ.seq = .fin L ∧ ∀ a ∈ L, ∀ ev ∈ a.2, P ev

theorem AllP.snoc {σ σ' : Trace Sig} (h : AllP P σ) {t : ℕ} {D : DB Sig} (hs : σ.snoc? t D = some σ')
    (hD : ∀ ev ∈ D, P ev) : AllP P σ' := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨_, snoc_seq hL hs, fun a ha => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha
  · rw [List.mem_singleton.1 ha]; exact hD

theorem proLoop_all (hC : ∀ ev : Paper.Event Sig, ev.e ∈ Cau → P ev) : ∀ (ts : List ℕ) st st', AllP P st.2 →
    E.proLoop ts st = some st' → AllP P st'.2
  | [], st, st', h, hr => by cases hr; exact h
  | t :: ts, (s, σ), st', h, hr => by
    simp only [proLoop] at hr
    split at hr
    · rename_i s' _
      exact proLoop_all hC ts (s', σ) st' h hr
    · rename_i s' C' _
      obtain ⟨σ', h1, h2⟩ := Option.bind_eq_some_iff.1 hr
      exact proLoop_all hC ts _ st' (h.snoc h1 fun ev hev => hC ev (C'.2 ev hev)) h2

theorem run_all (hC : ∀ ev : Paper.Event Sig, ev.e ∈ Cau → P ev) {ρ : Trace Sig} (hρ : ∀ i, ∀ ev ∈ ρ.D i, P ev) :
    ∀ k st, E.run ρ k = some st → AllP P st.2
  | 0, st, h => by cases h; exact ⟨[], rfl, by simp⟩
  | k + 1, st, h => by
    obtain ⟨⟨s, σ⟩, h0, h1⟩ := Option.bind_eq_some_iff.1 h
    have ih := run_all hC hρ k _ h0
    simp only [iter] at h1
    obtain ⟨σ', h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    refine proLoop_all E hC _ _ _ (ih.snoc h2 fun ev hev => ?_) h3
    rcases hev with hev | hev
    · exact hρ k ev hev.1
    · exact hC ev ((E.μ s σ (ρ.τ k) (ρ.D k)).2.1.2 ev hev)

theorem out_all (hC : ∀ ev : Paper.Event Sig, ev.e ∈ Cau → P ev) {ρ σo : Trace Sig} (hl : ρ.length = ⊤)
    (hρ : ∀ i, ∀ ev ∈ ρ.D i, P ev) (hout : E.out ρ = some σo) : ∀ i, ∀ ev ∈ σo.D i, P ev := by
  obtain ⟨f, hseq⟩ : ∃ f, ρ.seq = .inf f := by
    cases hs : ρ.seq with
    | fin l' => simp [Trace.length, hs, Seq.length] at hl
    | inf f => exact ⟨f, rfl⟩
  simp only [Enforcer.out, hseq] at hout
  split_ifs at hout with hall hex
  cases hout
  intro i ev hev
  obtain ⟨st, h⟩ := Option.isSome_iff_exists.1 (hall (i + 1))
  obtain ⟨L, hL, hP⟩ := run_all E hC hρ _ _ h
  have hi := (E.run_spec ρ _ _ h).1
  have e1 := E.limitElem_spec ρ hall i _ _ h (by omega)
  rw [hL] at e1
  have hD : hex.choose.D i = (E.limitElem ρ hall i).2 := by
    unfold Trace.D; rw [hex.choose_spec]; rfl
  rw [hD] at hev
  exact hP _ (List.mem_of_getElem? e1) ev hev

end

/-! ### The input by numbers -/

theorem numTrace {M : Meaning V} {E : Finset (String × ℕ)} {S : Sem V} {l : Efc.Core.Loaded} (hnd : l.names.Nodup)
    {ρ : Trace (voc M E).toSignature} (hρ : ρ.length = ⊤)
    (har : ∀ i, ∀ ev ∈ ρ.D i, ∀ x, Is M E l ev x → S.voc.ι x.1 = x.2.length) :
    ∃ ρN : Trace S.voc.toSignature, IsNum M E l ρ ρN := by
  obtain ⟨f, hseq⟩ : ∃ f, ρ.seq = .inf f := by
    cases hs : ρ.seq with
    | fin l' => simp [Trace.length, hs, Seq.length] at hρ
    | inf f => exact ⟨f, rfl⟩
  have hD : ∀ i, ρ.D i = (f i).2 := fun i => by unfold Trace.D; rw [hseq]; rfl
  have hτ : ∀ i, ρ.τ i = (f i).1 := fun i => by unfold Trace.τ; rw [hseq]; rfl
  have hinj : Function.Injective (Paper.Event.raw (Voc := S.voc)) := by
    intro a b h
    exact Paper.Event.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hfin : ∀ i, (numD M E l (ρ.D i)).Finite := fun i => by
    have hf : (ρ.D i).Finite := ρ.finite i (f i) (by rw [hseq]; rfl) |> fun h => by rw [hD]; exact h
    refine (hf.image fun ev => (toU32 (l.names.idxOf ev.e.1.1), ev.args)).subset ?_
    rintro x ⟨ev, hev, h1, h2⟩
    refine ⟨ev, hev, Prod.ext ?_ h2⟩
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h1
    show toU32 (l.names.idxOf ev.e.1.1) = x.1
    rw [← he, hnd.idxOf_getElem _ hlt]; unfold toU32; rw [u32_val]; rfl
  refine ⟨⟨.inf fun i => (ρ.τ i, {ev | ev.raw ∈ numD M E l (ρ.D i)}), ?_, ?_, ?_⟩, rfl, rfl, fun i => ?_⟩
  · rintro i p hp
    simp only [Seq.get?, Option.some.injEq] at hp; subst hp
    exact Set.Finite.preimage hinj.injOn (hfin i)
  · intro i p q hp hq
    simp only [Seq.get?, Option.some.injEq] at hp hq; subst hp hq
    simp only [hτ]
    exact ρ.mono i (f i) (f (i + 1)) (by rw [hseq]; rfl) (by rw [hseq]; rfl)
  · intro _ t
    obtain ⟨i, p, hp, hlt⟩ := ρ.progress hρ t
    refine ⟨i, _, rfl, ?_⟩
    rw [hseq] at hp; simp only [Seq.get?, Option.some.injEq] at hp; subst hp
    simp only [hτ]; exact hlt
  · ext x
    constructor
    · rintro ⟨ev, hev, rfl⟩; exact hev
    · intro hx
      obtain ⟨ev, hev, his⟩ := hx
      exact ⟨⟨x.1, x.2, (har i ev hev x his).symm⟩, ⟨ev, hev, his⟩, rfl⟩

/-! ### The events of the policy -/

/-- The events of the signature and those of the formula. -/
def evE (sg : Efc.Sig) (L : List Efc.Item) : Finset (String × ℕ) :=
  ((sg.filterMap fun x => match x.2 with | .pred p => some (x.1, p.arity) | _ => none) ++
    L.filterMap fun | .ev e n | .letd e n => some (e, n) | _ => none).toFinset

theorem evE_sig {sg : Efc.Sig} {L : List Efc.Item} {n : String} {p : Efc.Pred} (h : sg.find? n = some (.pred p)) :
    (n, p.arity) ∈ evE sg L := by
  unfold Efc.Sig.find? at h
  obtain ⟨⟨g', e⟩, hfd, he⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hfd
  have hg : g' = n := by simpa using List.find?_some hfd
  simp only at he; subst he; subst hg
  exact List.mem_toFinset.2 (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hm, rfl⟩))

theorem evE_item {sg : Efc.Sig} {L : List Efc.Item} {e : String} {n : ℕ} (h : .ev e n ∈ L ∨ .letd e n ∈ L) :
    (e, n) ∈ evE sg L := by
  refine List.mem_toFinset.2 (List.mem_append_right _ (List.mem_filterMap.2 ?_))
  rcases h with h | h
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, rfl⟩

theorem isEvent_iff {sg : Efc.Sig} {n : String} :
    Efc.Arity.isEvent sg n = true ↔ ∃ q, sg.find? n = some (.pred q) := by
  unfold Efc.Arity.isEvent
  cases h : sg.find? n with
  | none => simp
  | some e => cases e <;> simp

theorem sigEvWith_iff {sg : Efc.Sig} {n : String} {ok : Efc.Enftype → Bool} :
    Efc.Arity.sigEvWith sg n ok = true ↔ ∃ q, sg.find? n = some (.pred q) ∧ ok q.enftype = true := by
  unfold Efc.Arity.sigEvWith
  cases h : sg.find? n with
  | none => simp
  | some e => cases e <;> simp

/-! ### The theorem -/

open Efc in
/-- What `Compiles` says, step by step. -/
theorem compiles_iff {py : Option String} {fs : Bool} {sg : Efc.Sig} {f : Efc.Formula} {l : Efc.Core.Loaded} :
    Compiles py fs sg f l ↔ ∃ f0 nf t o, verifiedFront fs sg f = .ok (f0, nf) ∧
      verifiedBuild fs sg f f0 py t = .ok o ∧ o.l = l := by
  unfold Compiles compileWith
  constructor
  · rintro ⟨t, o, h, hl⟩
    split at h
    · cases h
    · rename_i f0 nf h1
      cases t with
      | error e => cases h
      | ok t => exact ⟨f0, nf, t, o, h1, h, hl⟩
  · rintro ⟨f0, nf, t, o, h1, h2, hl⟩
    refine ⟨.ok t, o, ?_, hl⟩
    rw [h1]; exact h2

open Efc in
/-- **`Ideal.Enforces`**, given lemma 4. -/
theorem enforces_of (h4 : EngineIdeal V) : Ideal.Enforces V := by
  intro py fs sg f l hcomp M hM hge hfloat
  obtain ⟨f0, -, t, o, -, hbuild, rfl⟩ := compiles_iff.1 hcomp
  obtain ⟨hfOk, hfv, hfsecs, hlen, hin, hb, -, hnames⟩ := verifiedBuild_parts hbuild
  have hin' := hin
  unfold Fragment.inFragment at hin'
  rw [hb] at hin'
  simp only [Fragment.checks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hin'
  obtain ⟨-, -, -, -, hstatic, -, -, hnamesOk, htpA, hchecks, -, -, harity, hown, -, hnapart, hkept, heff, hint, hnoObl,
    -, hsizes, hsigAr, -, hinputs, hcalls, hcnums, hsigNamed, hsanA, hfnok, huses, ⟨⟨hok, -⟩, -⟩, -⟩ := hin'
  let I := interpOf M o.l
  let S := semOf sg f0 o I
  let tpv : Ext.Place → V := fun a => Vals.of (EF.domToEf (.int a.2.1))
  have hIOk : InterpOk sg I := interpOk hM
  have hP := fnParts hfnok
  have hU := usesParts huses
  have hnd := names_nodup hU.names hnapart
  have hV : VocFull S sg f0 o := vocFull_of harity (vocOk_semOf hP hIOk hcnums hchecks)
  obtain ⟨N0, hN0, φ0, hφ0, hcl0, hsound⟩ := endToEnd fs sg f0 py t o hb hin I
  obtain ⟨r, hrA, hrI, hlink⟩ := front_link' (S := S) N0 hfOk hN0.var hlen
  let N : Names String V := { N0 with var := r }
  obtain ⟨φ', hφ'⟩ := formula_some_secs (S := S) N f hfsecs
  -- the policy by names
  have hit : items f ⊆ items f0 := by
    obtain ⟨merge, hf⟩ := hfOk
    exact fun _ h => front_items hf ▸ Front.firstPass_items merge f h
  let E := evE sg (items f0)
  have hNum0 : NumOk M E S N0 (items f0) := numOk_of hN0 hM hN0.letAr fun e n h => evE_item h
  have hNum : NumOk M E S N (items f) := by
    have h := hNum0.sub hit
    exact ⟨h.dom, h.ev, h.letd, h.fn, h.agg, h.top⟩
  have hKn : ∀ e ∈ evsOfItems (items f), e ∈ fNames f0 := by
    rintro e ⟨n, h | h⟩
    · exact items_known f0 _ (hit h)
    · exact (items_known f0 _ (hit h)).1
  let Q : Num :=
    { var := r, ev := N0.ev, X := {x | x ∈ F.allVars f}, K := evsOfItems (items f), varInj := hrI
      evInj := fun e he e' he' => hN0.ev e (hKn e he) e' (hKn e' he') }
  obtain ⟨φ, hφ, hRF⟩ := formula_rf (Q := Q) (N := N) rfl rfl f ⟨hNum, fun _ h => h, fun _ h => h⟩ hφ'
  have hcl : φ.fv = ∅ := by
    have h1 := (rf_fv hRF).1
    rw [formula_closed_f _ hfv hφ'] at h1
    exact Set.image_eq_empty.1 h1.symm
  refine ⟨E, fun n p h => evE_sig h, φ, hφ, hcl, numOf sg f0 o, num_ofOk hP hM hcalls, ?_⟩
  intro H hB ord hord ρ hρ hsigρ
  -- the engine
  obtain ⟨table, prog, kinds, ws, hE, hcreate⟩ := create_new H hok hsizes
  have hnew := hcreate S hV.agg
  have hG := good S cellsOf table hok hV.agg hE.prog hE.rels ws
  have hX := programIs (tpv := tpv) S cellsOf table (ws := ws) hok hV.agg hE.prog hE.rels
  -- its effects
  let Cau : Set U32 := {p | (∃ n, o.l.names[p.val]? = some n ∧ Arity.sigEvWith sg n Enftype.isCausable = true) ∨ Internal o p}
  let Sup : Set U32 := {p | ∃ n, o.l.names[p.val]? = some n ∧ Arity.sigEvWith sg n Enftype.isSuppressable = true}
  have hCS : CauSup o.l Cau Sup := by
    intro rl hrl p hp
    have h := List.all_eq_true.1 heff rl hrl
    have hv := (u32_some hp).1
    cases hn : o.l.names[rl.event]? with
    | none => rw [hn] at h; cases h
    | some n =>
      rw [hn] at h
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · simp only [hc, ↓reduceIte, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inl ⟨n, by rw [hv]; exact hn, h⟩
        · exact .inr ⟨n, by rw [hv]; exact hn, h⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨n, by rw [hv]; exact hn, h⟩
  have hCauS : ∀ p ∈ Cau, SigEvent sg o p ∨ Internal o p := by
    rintro p (⟨n, hn, h⟩ | h)
    · obtain ⟨q, hq, -⟩ := sigEvWith_iff.1 h
      exact .inl ⟨n, hn, isEvent_iff.2 ⟨q, hq⟩⟩
    · exact .inr h
  have hLeg : ∀ (ok : Enftype → Bool) (x : U32 × List V) (n : String), o.l.names[x.1.val]? = some n →
      Arity.sigEvWith sg n ok = true → x.2.length = S.voc.ι x.1 → ∃ ev, Is M E o.l ev x ∧ ev.e ∈ allowed M E sg ok := by
    intro ok x n hn h hl
    obtain ⟨q, hq, hokq⟩ := sigEvWith_iff.1 h
    have hty : S.voc.ι x.1 = q.arity := hV.typed x.1 q.arity (sigArity_of hsigAr hn hq)
    exact ⟨⟨⟨(n, q.arity), evE_sig hq⟩, x.2, hl.trans hty⟩, ⟨hn, rfl⟩, q, hq, hokq⟩
  have hCau : ∀ C, REv.InDB (Voc := S.voc) C Cau → Legal M E o.l (Causable M E sg) C := by
    intro C hC x hx
    obtain ⟨h | h, hl⟩ := hC x hx
    · obtain ⟨n, hn, h⟩ := h; exact .inr (hLeg _ x n hn h hl)
    · obtain ⟨n, hn, h⟩ := h; exact .inl ⟨n, hn, h⟩
  have hSup : ∀ C, REv.InDB (Voc := S.voc) C Sup → Legal M E o.l (Suppressable M E sg) C := by
    intro C hC x hx
    obtain ⟨⟨n, hn, h⟩, hl⟩ := hC x hx
    exact .inr (hLeg _ x n hn h hl)
  -- the input by numbers
  have hArN : ∀ i, ∀ ev ∈ ρ.D i, ∀ x, Is M E o.l ev x → S.voc.ι x.1 = x.2.length := by
    rintro i ev hev x ⟨h1, h2⟩
    obtain ⟨q, hq, ha⟩ := hsigρ i ev hev
    rw [← h2, ev.arity]
    exact (hV.typed x.1 q.arity (sigArity_of hsigAr h1 hq)).trans ha
  obtain ⟨ρN, hN⟩ := numTrace (S := S) hnd hρ hArN
  let Adm : Trace S.voc.toSignature → Prop := fun ρ => ∀ k, ∀ ev ∈ ρ.D k, SigEvent sg o ev.e
  have hAdm : AdmOk S sg o Adm := ⟨fun _ h => h⟩
  have hAdmN : Adm ρN := by
    intro i ev hev
    have hx : ev.raw ∈ numD M E o.l (ρ.D i) := by rw [← hN.2.2 i]; exact ⟨ev, hev, rfl⟩
    obtain ⟨ev', hev', h1, -⟩ := hx
    obtain ⟨q, hq, -⟩ := hsigρ i ev' hev'
    exact ⟨_, h1, isEvent_iff.2 ⟨q, hq⟩⟩
  -- Algorithm 1 by numbers
  obtain ⟨hgood, σo, hout, hsat0⟩ := hsound table prog kinds ws tpv hE Cau Sup Adm hIOk hAdm (tpOrd_int hge) hCS hCauS
    hfloat hcl0 ρN hN.1 hAdmN
  obtain ⟨hrun, σ', hσ', hpre, hτ', hprov, hev'⟩ := ideal_out (readback S o.l prog kinds ws tpv) Cau Sup hCau hSup hnd
    hρ hN hgood hout
  have hprovN : ∀ i, ∀ ev ∈ σo.D i, SigEvent sg o ev.e ∨ Internal o ev.e :=
    out_all _ (fun ev h => hCauS _ h) hN.1 (fun i ev h => .inl (hAdmN i ev h)) hout
  have hSR : SR Q σ'.toStr σo.toStr := by
    refine ⟨hτ'.symm, fun i n hn args => ?_⟩
    have hn0 := hKn n hn
    have hplain : Arity.isInternal (EF.san n) = false := by simpa using List.all_eq_true.1 hnoObl n hn0
    cases hie : Arity.isEvent sg n with
    | true =>
      have hmem : n ∈ o.l.names := by
        have := List.all_eq_true.1 hsigNamed n hn0; simpa [hie] using this
      have hsan : EF.san n = n := by
        have := List.all_eq_true.1 hkept n hn0; simpa [hie] using this
      have hp := hN0.evNum n hn0 (o.l.names.idxOf n) (by rw [hsan]; exact List.getElem?_idxOf hmem)
      rw [hsan] at hplain
      exact hev' i n (N0.ev n) args (by rw [hp]; exact List.getElem?_idxOf hmem) hplain
    | false =>
      constructor
      · rintro ⟨ev, hev, rfl, -⟩
        exfalso
        have : ∃ q, sg.find? ev.e.1.1 = some (.pred q) := by
          rcases hprov i ev hev with ⟨j, hj⟩ | ⟨q, hq, -⟩
          · obtain ⟨q, hq, -⟩ := hsigρ j ev hj; exact ⟨q, hq⟩
          · exact ⟨q, hq⟩
        rw [isEvent_iff.2 this] at hie; cases hie
      · rintro ⟨ev, hev, he, -⟩
        exfalso
        rcases hprovN i ev hev with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
        · rw [he] at hm
          obtain rfl := hN0.evName n hn0 m hm
          have := List.all_eq_true.1 hsanA n hn0
          rw [h, hie] at this; cases this
        · rw [he] at hm
          obtain rfl := hN0.evName n hn0 m hm
          rw [hplain] at h; cases h
  refine ⟨σ', fun i => ⟨hσ', ?_⟩, fun k => ?_⟩
  · refine (rf_sat hRF hSR Val.empty Val.empty (fun _ _ => rfl) i).2 ?_
    exact (hlink (fun a b h => by rw [hN0.dom, hN0.dom]; exact hfloat a b h) φ' φ0 hφ' hφ0 σo.toStr Val.empty i).2 (hsat0 i).2
  · have hsz : o.l.names.length < 2 ^ 32 := by
      obtain ⟨-, -, h3, h4', -⟩ := StaticFacts.static_facts hstatic
      rw [hU.names, Array.length_toList]
      exact lt_of_le_of_lt (h3 "") (h4' "")
    obtain ⟨s, σ, h1, h2, h3⟩ := h4 M E H sg o.l ord (G := setupOf S cellsOf o.l prog kinds ws) rfl
      (lawful_of hB) hG hX hnew Cau Sup hCau hSup
      (fun n xs ev hxs hev => input_is S cellsOf (ws := ws) hE.prog hE.rels hinputs hsigAr htpA hnd n xs ev hxs hev)
      hnd hsz hord hρ hsigρ hrun k
    refine ⟨s, σ, h1, h2, fun hs i x hx => ?_⟩
    obtain ⟨xs, hr⟩ := h3 hs
    exact hpre k _ σ hr i x hx

end EnfflashVerified.Gen.OnLoaded
