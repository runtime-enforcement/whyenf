/-
  **The compiler and the tool enforce the policy** (`enforces`, stated in `trusted/Enforces.lean`): the tool runs
  Algorithm 1 as long as the functions return (`turns_inv`), Algorithm 1 enforces the policy (`endToEnd`), and the tool
  with the real functions differs only once a function goes wrong (`turns_real`). A resumed enforcer is at the same place
  (`resume_ok`), so stopping changes no output, and neither do the notes for `--label` (`turns_same`).
-/
import Proof.Named.Tool.Setup
import Proof.Named.Tool.Real
import Proof.Named.Tool.Twin
import Proof.Named.Tool.Resume
import Proof.Named.Bytes.Final

namespace EnfflashVerified.Named
open Paper Paper.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore Efc OnLoaded
open Bytes (load_encode load_tables small)
open Classical

/-- **The compiler and the tool enforce the policy.** -/
theorem enforces : Enforces := by
  intro py fs sg f c hcompc
  suffices h : _ from ⟨(enforces_traces py fs sg f c hcompc).1, h⟩
  intro M hM hfloat
  obtain ⟨l, hcomp, hchk⟩ := compiles_checked.1 hcompc
  obtain ⟨rfl, hfits, hck1, hck2, hck3, hck4, hck5⟩ := checked_ok hchk
  obtain ⟨v, t, hv, ht, hsame⟩ := load_tables hck1 hck2 hck3 rfl hck5
  obtain ⟨f0, -, t0, o, -, hbuild, rfl⟩ := OnLoaded.compiles_iff.1 hcomp
  obtain ⟨hfOk, hfv, hfsecs, hlen, hin, hb, -, hnames⟩ := verifiedBuild_parts hbuild
  have hin' := hin
  unfold Fragment.inFragment at hin'
  rw [hb] at hin'
  simp only [Fragment.checks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hin'
  obtain ⟨-, -, -, -, hstatic, -, -, hnamesOk, htpA, -, -, -, harity, hown, -, hnapart, hkept, heff, hint, hnoObl,
    hbuiltins, hsizes, hsigAr, -, hinputs, hcalls, hsigNamed, hsanA, hfnok, huses, ⟨⟨hok, -⟩, -⟩, -⟩ := hin'
  let I := interpOf M o.l
  let S := semOf sg f0 o I
  let tpv : ℕ → V := fun n => EF.domToEf (.int n)
  have hIOk : InterpOk sg I tpv := interpOk hM
  have hP := fnParts hfnok
  have hU := usesParts huses
  have hnd := names_nodup hU.names hnapart
  have hV : VocFull S sg f0 o := vocFull_of harity (vocOk_semOf hP hIOk)
  obtain ⟨N0, hN0, φ0, hφ0, hcl0, hsound⟩ := endToEnd fs sg f0 py t0 o hb hin I
  obtain ⟨r, hrA, hrI, hlink⟩ := front_link' (S := S) N0 hfOk hN0.var hlen
  let N : Names String V := { N0 with var := r }
  obtain ⟨φ', hφ'⟩ := formula_some_secs (S := S) N f hfsecs
  have hbi := hbuiltins
  unfold Sizes.builtinsOk at hbi
  simp only [Bool.and_eq_true] at hbi
  obtain ⟨⟨-, hbE⟩, hbR⟩ := hbi
  -- the policy by names
  have hit : items f ⊆ items f0 := fun _ h => front_items hfOk ▸ Front.simpFirst_items f h
  let E := evT sg (items f0)
  have hNum0 : NumOk M E S N0 (items f0) := numOk_of hN0 hM hN0.letAr fun e n h => Finset.mem_union_left _ (evE_item h)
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
  refine ⟨E, fun n k h => evT_event h, φ, hφ, hcl, ⟨(OnLoaded.numOf sg f0 o).fn, (OnLoaded.numOf sg f0 o).op⟩, ?_, ?_⟩
  · have hnum := num_ofOk hP hM hcalls
    refine ⟨?_, ?_⟩
    · intro k x hk
      simp only [Encode.compiled, List.getElem?_map, Option.map_eq_some_iff] at hk
      obtain ⟨n, hn, rfl⟩ := hk
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcalls n (List.mem_of_getElem? hn))
      obtain ⟨fn, hfn, rfl⟩ := sigArity_some ha
      show (OnLoaded.numOf sg f0 o).fn k = _
      rw [hnum.fn k n hn, ha, hM.arity n fn hfn]; rfl
    · intro k x hk
      simp only [Encode.compiled, List.getElem?_map, Option.map_eq_some_iff] at hk
      obtain ⟨op, hn, rfl⟩ := hk
      exact hnum.opOf k op hn
  intro H hB inp hinp
  have hB' : OnLoaded.Behaves M H o.l (OnLoaded.numOf sg f0 o) := ⟨hB.call, hB.check, fun f rows X hX out ho r => by
    rw [hB.aggregate f rows X hX out ho r]
    refine exists_congr fun op => and_congr_left fun _ => ?_
    simp only [Encode.compiled, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨a, op', h, rfl, rfl⟩; exact h
    · intro h; exact ⟨_, op, h, rfl, rfl⟩⟩
  -- the ideal host
  let H' : Host := idealHost M H o.l (OnLoaded.numOf sg f0 o)
  have hBI : Ideal.Behaves M H' o.l (OnLoaded.numOf sg f0 o) := idealHost_behaves M H o.l hB'
  -- the engine
  obtain ⟨table, prog, kinds, ws, hE, hcreate⟩ := create_new H' hok hsizes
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
      Arity.sigEvWith sg n ok = true → x.2.length = S.voc.ι x.1 → ∃ ev, OnLoaded.Is M E o.l ev x ∧ ev.e ∈ allowed M E sg ok := by
    intro ok x n hn h hl
    obtain ⟨q, hq, hokq⟩ := sigEvWith_iff.1 h
    have hty : S.voc.ι x.1 = q.arity := hV.typed x.1 q.arity (sigArity_of hsigAr hn hq)
    exact ⟨⟨⟨(n, q.arity), Finset.mem_union_left _ (evE_sig hq)⟩, x.2, hl.trans hty⟩, ⟨hn, rfl⟩, q, hq, hokq⟩
  have hCau : ∀ C, REv.InDB (Voc := S.voc) C Cau → OnLoaded.Legal M E o.l (Causable M E sg) C := by
    intro C hC x hx
    obtain ⟨h | h, hl⟩ := hC x hx
    · obtain ⟨n, hn, h⟩ := h; exact .inr (hLeg _ x n hn h hl)
    · obtain ⟨n, hn, h⟩ := h; exact .inl ⟨n, hn, h⟩
  have hSup : ∀ C, REv.InDB (Voc := S.voc) C Sup → OnLoaded.Legal M E o.l (Suppressable M E sg) C := by
    intro C hC x hx
    obtain ⟨⟨n, hn, h⟩, hl⟩ := hC x hx
    exact .inr (hLeg _ x n hn h hl)
  -- the names
  have hsz : o.l.names.length < 2 ^ 32 := by
    obtain ⟨-, -, h3, h4', -⟩ := StaticFacts.static_facts hstatic
    rw [hU.names, Array.length_toList]
    exact lt_of_le_of_lt (h3 "") (h4' "")
  have h32 : o.l.names.length ≤ U32.max := by scalar_tac
  have hTpOwn : "_tp" ∈ o.l.names → Arity.isEvent sg "_tp" = false := by
    intro hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have hi' : o.sf.names[i]? = some "_tp" := by rw [← Array.getElem?_toList, ← hU.names]; exact hi
    have hown' : i ∈ Arity.ownNumsD f0 o.sf o.l o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0) := by
      have : Arity.numOfF o.sf.numbers.find (fun n => o.sf.names.size + (StaticCheck.relD o.sf sg o.tnf' o.pg f0).idxOf n) "_tp" = i := by
        unfold Arity.numOfF; rw [find_of_names hnapart hi']
      unfold Arity.ownNumsD; simp only [List.mem_append]
      exact .inr (List.mem_singleton.2 this.symm)
    cases he : Arity.isEvent sg "_tp" with
    | false => rfl
    | true =>
      exfalso
      refine own_not_sig hown hown' rfl ⟨"_tp", ?_, he⟩
      rw [toU32_val (lt_trans (List.getElem?_eq_some_iff.1 hi).1 hsz)]; exact hi
  -- the log by numbers
  have hArN : ∀ n, ∀ ev ∈ dbAt M E sg inp n, ∀ x, OnLoaded.Is M E o.l ev x → S.voc.ι x.1 = x.2.length := by
    rintro i ev hev x ⟨h1, h2⟩
    obtain ⟨q, hq, ha⟩ := isEvent_arity hbE hsigAr hev.1 (List.mem_of_getElem? h1)
    rw [← h2, ev.arity]
    exact (hV.typed x.1 q.arity (sigArity_of hsigAr h1 hq)).trans ha
  obtain ⟨ρN, hN⟩ := numLog (S := S) (hinp := hinp) hnd hArN
  let Adm : Trace S.voc.toSignature → Prop := fun ρ => ∀ k, ∀ ev ∈ ρ.D k, SigEvent sg o ev.e
  have hAdm : AdmOk S sg o Adm := ⟨fun _ h => h⟩
  have hAdmN : Adm ρN := by
    intro i ev hev
    have hx : ev.raw ∈ inSet M E sg o.l inp (place inp i) := by
      have := hN.2.2.1 i; dsimp only at this; rw [← this]; exact ⟨ev, hev, rfl⟩
    obtain ⟨ev', hev', ⟨h1, -⟩, -⟩ := hx
    obtain ⟨q, hq, -⟩ := isEvent_pred hbE hev'.1
    exact ⟨_, h1, isEvent_iff.2 ⟨q, hq⟩⟩
  -- Algorithm 1 by numbers
  obtain ⟨hgood, σo, hout, hsat0⟩ := hsound table prog kinds ws tpv hE Cau Sup Adm hIOk hAdm hCS hCauS
    hfloat hcl0 ρN hN.1 hAdmN
  obtain ⟨hrun, σ', hσ', hpre, hτ', hprov, hev'⟩ := Loop.ideal_out (readback S o.l prog kinds ws tpv) Cau Sup hCau hSup hnd
    (log_length M E sg hinp) hN hgood hout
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
      exact hev' i n (N0.ev n) args (by rw [hp]; exact List.getElem?_idxOf hmem) hplain (rd_of hbR hn0)
    | false =>
      constructor
      · rintro ⟨ev, hev, rfl, -⟩
        exfalso
        have : ∃ q, sg.find? ev.e.1.1 = some (.pred q) := by
          rcases hprov i ev hev with ⟨j, hj⟩ | ⟨q, hq, -⟩
          · obtain ⟨q, hq, -⟩ := isEvent_pred hbE hj.1; exact ⟨q, hq⟩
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
  -- the tool with the ideal host
  obtain ⟨tp, htp⟩ := isBuiltin_ex h32 o.l.builtins.1 tpBytes
  obtain ⟨ts, hts⟩ := isBuiltin_ex h32 o.l.builtins.2.1 tsBytes
  obtain ⟨otp, hotp⟩ := isBuiltin_ex h32 o.l.builtins.2.2 outTpBytes
  have hstart : ∀ log, Ret (start H' (Encode.compiled sg o.l) log) (Started o.l (setupOf S cellsOf o.l prog kinds ws) (decls t.declared.val) tp ts otp) := by
    intro log
    refine started (G := setupOf S cellsOf o.l prog kinds ws) hv ht hsame rfl rfl ?_ h32 ?_ htp hts hotp
    · unfold RunCheck.namesOk at hnamesOk
      exact (beq_iff_eq.1 hnamesOk).trans (liftRels_length hE.rels).symm
    · rw [load_encode hfloat H' rfl hok hsizes hfits hck4]; exact hnew
  have hS : Setting M E H' sg (Encode.compiled sg o.l) o.l (setupOf S cellsOf o.l prog kinds ws) (readback S o.l prog kinds ws tpv)
      Cau Sup (DutiesOk S o.l prog kinds ws tpv) (decls t.declared.val) tp ts otp :=
    { cells := rfl
      law := lawful_of hBI
      good := hG
      prog := hX
      cau := hCau
      sup := hSup
      input := fun n xs ev hxs hev => input_is S cellsOf (ws := ws) hE.prog hE.rels hinputs hsigAr htpA hnd n xs ev hxs hev
      init := ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩
      keepMu := fun s len t D s' C N hs h => keep_mu hok hE.prog hV.typed hCS hs h
      keepNu := fun s len t D s' C N hs h => keep_nu hok hE.prog hV.typed hCS hs h
      nd := hnd
      h32 := h32
      names := rfl
      sig := fun n k h hn => isEvent_arity hbE hsigAr h hn
      noTp := by
        rintro ev ⟨q, hq, -⟩ hm he
        rw [he] at hq hm
        have := hTpOwn hm
        rw [isEvent_iff.2 ⟨q, hq⟩] at this; cases this
      noBuiltin := by
        obtain ⟨⟨p1, h1, -, h1'⟩, ⟨p2, h2, -, h2'⟩, -⟩ := builtin_facts hbE
        rintro ev ⟨q, hq, hq'⟩
        constructor
        · intro he; rw [he, h1] at hq; cases hq; rw [h1'] at hq'; cases hq'
        · intro he; rw [he, h2] at hq; cases hq; rw [h2'] at hq'; cases hq'
      events := fun n k h => evT_event h
      decls := by
        have := hsame.declared
        unfold decls
        rw [List.map_map]
        refine this.trans ?_
        simp only [Encode.compiled, List.map_map]; rfl
      tp := htp
      ts := hts
      otp := hotp }
  have hres := fun log => @resume_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inp hinp hS (hstart log) hfloat
  have hT := fun log stops => turns_inv hS (hinp := hinp) (hstart log) hrun (hres log) stops
  have hend : ∀ log stops n, turns H' (Encode.compiled sg o.l) log stops inp n ≠ .error (.failed none) := by
    intro log stops n h
    rcases hT log stops n with ⟨d, _, _, _, _, hd, -⟩ | ⟨s, hs, hok⟩
    · rw [h] at hd; cases hd
    · rw [h] at hs; cases hs; obtain ⟨e, -, he⟩ := hok; cases he
  -- what the real tool does while it runs or when it refuses, the one with the ideal host does
  have hreal : ∀ log stops n, turns H (Encode.compiled sg o.l) log stops inp n = turns H' (Encode.compiled sg o.l) log stops inp n ∨
      ∃ why, turns H (Encode.compiled sg o.l) log stops inp n = .error (.failed why) := fun log stops n => by
    rcases turns_real rfl (funsLe_any hB') stops (hend log stops) n with h | ⟨why, h, -⟩
    · exact .inl h
    · exact .inr ⟨why, h⟩
  have hok : ∀ log stops n d, turns H (Encode.compiled sg o.l) log stops inp n = .ok d → turns H' (Encode.compiled sg o.l) log stops inp n = .ok d := by
    intro log stops n d hd
    rcases hreal log stops n with h | ⟨_, h⟩
    · exact h.symm.trans hd
    · cases hd.symm.trans h
  refine ⟨σ', fun i => ⟨hσ', ?_⟩, fun log stops n => ⟨fun d hd => ?_, fun d d' hd hd' => ?_, fun m r hr => ?_, fun hr => ?_, fun errs why hrep hw => ?_⟩⟩
  · refine (rf_sat hRF hSR Val.empty Val.empty (fun _ _ => rfl) i).2 ?_
    exact (hlink hfloat φ' φ0 hφ' hφ0 σo.toStr Val.empty i).2 (hsat0 i).2
  · rcases hT log stops n with ⟨d', xs, σ, _, _, hd', hI⟩ | ⟨s, hs, -⟩
    · cases (hok _ _ _ _ hd).symm.trans hd'
      exact hI.correct hrun hpre
    · cases (hok _ _ _ _ hd).symm.trans hs
  · have h := turns_same hS (hinp := hinp) (hres log) (hres false) (hstart log) (hstart false) hrun stops (fun _ => 0) n d d' (hok _ _ _ _ hd) (hok _ _ _ _ hd')
    exact ⟨h.begun, h.outs⟩
  · rcases hreal log stops n with h | ⟨_, h⟩
    · rcases hT log stops n with ⟨d', _, _, _, _, hd', -⟩ | ⟨s, hs, hok⟩
      · cases hr.symm.trans (h.trans hd')
      · cases hr.symm.trans (h.trans hs); exact hok
    · cases hr.symm.trans h
  · rcases hreal log stops n with h | ⟨_, h⟩
    · rcases hT log stops n with ⟨d', _, _, _, _, hd', -⟩ | ⟨s, hs, hok⟩
      · cases hr.symm.trans (h.trans hd')
      · cases hr.symm.trans (h.trans hs); exact hok
    · cases hr.symm.trans h
  · rcases turns_real rfl (funsLe_reports hB' hrep) stops (hend log stops) n with h | ⟨_, h, h' | ⟨h', -⟩⟩
    · rcases hT log stops n with ⟨d', _, _, _, _, hd', -⟩ | ⟨s, hs, hok⟩
      · cases hw.symm.trans (h.trans hd')
      · cases hw.symm.trans (h.trans hs)
        obtain ⟨e, he, rfl⟩ := hok
        refine ⟨e, rfl, .inr ?_⟩
        cases e <;> first | exact .inl rfl | exact .inr rfl | exact he.elim
    · cases hw.symm.trans h
      obtain ⟨e, he, rfl⟩ := h'; exact ⟨e, rfl, .inl he⟩
    · exact h'.elim

end EnfflashVerified.Named
