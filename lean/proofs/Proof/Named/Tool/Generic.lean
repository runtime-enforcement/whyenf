/-
  **The compiler and the tool enforce the policy, for any type of values** (`Gen.enforces`; `Upto.lean` has it for the
  first entries of a log, and `Proof/New/Final.lean` gets `Enforces` of `trusted/Spec/Tool.lean` from that): the tool runs
  Algorithm 1 as long as the functions return (`turns_inv`), Algorithm 1 enforces the policy (`endToEnd`), and the tool
  with the real functions differs only once a function goes wrong (`turns_real`). A resumed enforcer is at the same place
  (`resume_ok`), so stopping changes no output, and neither do the notes for `--label` (`turns_same`).
-/
import Proof.Named.Tool.Runs
import Proof.Named.Bytes.Final
import Proof.Named.Tool.Size

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore Efc OnLoaded
open Bytes (load_encode load_tables small)
open Classical

variable {V : Type} [Vals V]

/-- What is known of the tool on the log `inp`, with the values `tpv` for the numbers of time-points, right at the places `P`:
    it runs a program `X` (`Setting`), and if `tpv` orders the time-points, `X` enforces `φ`. -/
def Ready (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Efc.Sig) (c : Core.Compiled) (φ : UFormula (voc M E))
    (inp : ℕ → Entry V) (hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) (tpv : Ext.Place → V) (P : Ext.Place → Prop) : Prop :=
  ∃ (l : Core.Loaded) (num : OnLoaded.Numbers) (G : Setup (Row V) V) (X : Ext.XProgram G.S.voc) (Cau Sup : Set U32) (W : Ext.XState G.S.voc → Prop)
    (ds : List (List U8 × Usize)) (tp ts otp : Option U32),
    num.dom = Dom.ofC c ∧ OnLoaded.Behaves M H l num ∧ Setting M E (idealHost M H l num) sg c l G X Cau Sup W ds tp ts otp P ∧
    (∀ log, Ret (start (idealHost M H l num) c log) (Started l G ds tp ts otp)) ∧
    -- the start does not fail
    (∀ log, ∃ e, start (idealHost M H l num) c log = .ok e) ∧
    ∃ ρN : Trace G.S.voc.toSignature,
      Loop.IsNum (rd l) l (fun j => inSet M E sg l inp (place inp j)) (logTrace M E sg inp hinp) ρN ∧
      (TpOrd X Cau Sup tpv (fun a b => M.fn "geq" [a, b] = Vals.of (.int 1)) (· = ρN) →
        ∃ σ' : Trace (voc M E).toSignature, (∀ v i, φ.satTr σ' v i) ∧ Known M E sg c inp σ' ∧
          (∀ k, ∃ xs σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (some (xs, k), σ)) ∧
          ∀ k s σ, runA (algo M E sg l X Cau Sup inp) (logTrace M E sg inp hinp) k = some (s, σ) → Prefix σ σ')

/-- **What an accepted policy gives for the tool.** -/
theorem tool_ready {py : Option String} {fs : Bool} {sg : Efc.Sig} {f : Efc.Formula} {c : Core.Compiled} (hcompc : Compiles py fs sg f c)
    {M : Meaning V} (hM : M.Ok sg) (hfloat : ConstsOk V) :
    ∃ E : Finset (String × ℕ), (∀ n k, IsEvent sg n k → (n, k) ∈ E) ∧ ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
    ∃ num : Named.Numbers, num.Of c ∧ ∀ H : Host V, Behaves M H c num → H.Ok →
      ∀ (inp : ℕ → Entry V) (hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) (tpv : Ext.Place → V) (P : Ext.Place → Prop),
        (∀ n, P n → tpv n = Vals.of (.int n.2.1)) → Ready M E H sg c φ inp hinp tpv P := by
  obtain ⟨l, hcomp, hchk⟩ := compiles_checked.1 hcompc
  obtain ⟨rfl, hfits, hck1, hck2, hck3, hck4, hck5⟩ := checked_ok hchk
  obtain ⟨v, t, hv, ht, hsame⟩ := load_tables hck1 hck2 hck3 rfl hck5
  obtain ⟨f0, -, t0, o, -, hbuild, rfl⟩ := OnLoaded.compiles_iff.1 hcomp
  obtain ⟨hfOk, hfv, hfsecs, hlen, hin, hb, -, hnames⟩ := verifiedBuild_parts hbuild
  have hin' := hin
  unfold Fragment.inFragment at hin'
  rw [hb] at hin'
  simp only [Fragment.checks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hin'
  obtain ⟨-, -, -, -, hstatic, -, -, hnamesOk, htpA, hchecks, -, -, harity, hown, -, hnapart, hkept, heff, hint, hnoObl,
    hbuiltins, hsizes, hsigAr, -, hinputs, hcalls, hcnums, hcallAr, hsigNamed, hsanA, hfnok, huses, ⟨⟨hok, -⟩, hmean⟩, hrule⟩ := hin'
  let I := interpOf M
  let S := semOf sg f0 o I
  have hIOk : InterpOk sg I := interpOk hM
  have hP := fnParts hfnok
  have hU := usesParts huses
  have hnd := names_nodup hU.names hnapart
  have hV : VocFull S sg f0 o := vocFull_of harity (vocOk_semOf hP hIOk hcnums hcallAr hchecks hmean hrule)
  obtain ⟨N0, hN0, φ0, hφ0, hcl0, hsound⟩ := endToEnd fs sg f0 py t0 o hb hin I
  obtain ⟨r, hrA, hrI, hlink⟩ := front_link' (S := S) N0 hfOk hN0.var hlen
  let N : Names String V := { N0 with var := r }
  obtain ⟨φ', hφ'⟩ := formula_some_secs (S := S) N f hfsecs
  have hbi := hbuiltins
  unfold Sizes.builtinsOk at hbi
  simp only [Bool.and_eq_true] at hbi
  obtain ⟨⟨-, hbE⟩, hbR⟩ := hbi
  -- the policy by names
  have hit : items f ⊆ items f0 := by
    obtain ⟨merge, hf⟩ := hfOk
    exact fun _ h => front_items hf ▸ Front.firstPass_items merge f h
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
  intro H hB hHok inp hinp tpv P hPt
  have hB' : OnLoaded.Behaves M H o.l (OnLoaded.numOf sg f0 o) := ⟨hB.call, hB.check, fun f rows X out ho r => by
    rw [hB.aggregate f rows X out ho r]
    refine exists_congr fun op => and_congr_left fun _ => ?_
    simp only [Encode.compiled, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨a, op', h, rfl, rfl⟩; exact h
    · intro h; exact ⟨_, op, h, rfl, rfl⟩⟩
  -- the ideal host
  let H' : (Host V) := idealHost M H o.l (OnLoaded.numOf sg f0 o)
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
  have hCau : ∀ C, InDB (V := S.voc) ∅ Cau C → OnLoaded.Legal M E o.l (Causable M E sg) C := by
    intro C hC x hx
    obtain ⟨h | h, hl⟩ := hC x hx (Set.notMem_empty _)
    · obtain ⟨n, hn, h⟩ := h; exact .inr (hLeg _ x n hn h hl)
    · obtain ⟨n, hn, h⟩ := h; exact .inl ⟨n, hn, h⟩
  have hSup : ∀ C, InDB (V := S.voc) ∅ Sup C → OnLoaded.Legal M E o.l (Suppressable M E sg) C := by
    intro C hC x hx
    obtain ⟨⟨n, hn, h⟩, hl⟩ := hC x hx (Set.notMem_empty _)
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
    have hown' : i ∈ Arity.ownNumsD sg f0 o.sf o.l o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0) := by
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
    have hx : raw ev ∈ inSet M E sg o.l inp (place inp i) := by
      have := hN.2.2.1 i; dsimp only at this; rw [← this]; exact ⟨ev, hev, rfl⟩
    obtain ⟨ev', hev', ⟨h1, -⟩, -⟩ := hx
    obtain ⟨q, hq, -⟩ := isEvent_pred hbE hev'.1
    exact ⟨_, h1, isEvent_iff.2 ⟨q, hq⟩⟩
  -- the tool with the ideal host
  obtain ⟨tp, htp⟩ := isBuiltin_ex h32 o.l.builtins.1 tpBytes
  obtain ⟨ts, hts⟩ := isBuiltin_ex h32 o.l.builtins.2.1 tsBytes
  obtain ⟨otp, hotp⟩ := isBuiltin_ex h32 o.l.builtins.2.2 outTpBytes
  have hstart : ∀ log, Ret (start H' (Encode.compiled sg o.l) log) (Started o.l (setupOf S cellsOf o.l prog kinds ws) (decls t.declared.val) tp ts otp) := by
    intro log
    refine started (G := setupOf S cellsOf o.l prog kinds ws) hv ht hsame rfl rfl ?_ h32 ?_ htp hts hotp
    · unfold RunCheck.namesOk at hnamesOk
      exact (beq_iff_eq.1 hnamesOk).trans (liftRels_length hE.rels).symm
    · rw [load_encode H' hHok.const rfl hok hsizes hfits hck4]; exact hnew
  have hS : Setting M E H' sg (Encode.compiled sg o.l) o.l (setupOf S cellsOf o.l prog kinds ws) (readback S o.l prog kinds ws tpv)
      Cau Sup (DutiesOk S o.l prog kinds ws tpv) (decls t.declared.val) tp ts otp P :=
    { host := ⟨hHok.const, hHok.insp⟩
      cells := rfl
      law := lawful_of hBI
      good := hG
      prog := hX
      cau := hCau
      sup := hSup
      typed := fun x n q hn hq => hV.typed x q.arity (sigArity_of hsigAr hn hq)
      input := fun n hn xs ev hxs hev => by
        have h := input_is S cellsOf (ws := ws) hE.prog hE.rels hinputs hsigAr htpA hnd n xs ev hxs hev
        have e : fixedEvents (readback S o.l prog kinds ws tpv) n =
            fixedEvents (readback S o.l prog kinds ws (fun a => Vals.of (Efc.EF.domToEf (.int a.2.1)))) n := by
          simp only [fixedEvents, readback, hPt n hn]; rfl
        exact (congrArg (fun F => InputIs _ ({x | x ∈ xs} ∪ F) ev) e).mpr h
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
  refine ⟨o.l, OnLoaded.numOf sg f0 o, setupOf S cellsOf o.l prog kinds ws, readback S o.l prog kinds ws tpv, Cau, Sup,
    DutiesOk S o.l prog kinds ws tpv, decls t.declared.val, tp, ts, otp, by simp [Dom.ofC, OnLoaded.numOf, Encode.compiled], hB', hS, hstart, fun log => (Size.returns (hstart log)
      (Size.start_fits H' hHok.const hok hsizes hfits hck4 (of_decide_eq_true hck5) hv ht hsame log)).imp fun _ h => h.1, ρN, hN, fun hTP => ?_⟩
  -- Algorithm 1 by numbers
  obtain ⟨hgood, σo, hout, hsat0⟩ := hsound table prog kinds ws tpv hE Cau Sup (· = ρN) hIOk ⟨fun ρ h => by rw [h]; exact hAdmN⟩ hTP hCS hCauS
    hfloat hcl0 ρN hN.1 rfl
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
      · rintro ⟨_, ⟨ev, hev, rfl⟩, he, -⟩
        exfalso
        obtain rfl : ev.e.1.1 = n := congrArg Prod.fst he
        have : ∃ q, sg.find? ev.e.1.1 = some (.pred q) := by
          rcases hprov i ev hev with ⟨j, hj⟩ | ⟨_, -, ⟨q, hq, -⟩, -⟩
          · obtain ⟨q, hq, -⟩ := isEvent_pred hbE hj.1; exact ⟨q, hq⟩
          · exact ⟨q, hq⟩
        rw [isEvent_iff.2 this] at hie; cases hie
      · rintro ⟨ev, hev, he'⟩
        exfalso
        have he : ev.e = N0.ev n := (congrArg Prod.fst he').symm
        rcases hprovN i ev hev with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
        · rw [he] at hm
          rw [hN0.evName n hn0 m hm] at h
          have := List.all_eq_true.1 hsanA n hn0
          rw [h, hie] at this; cases this
        · rw [he] at hm
          rw [hN0.evName n hn0 m hm] at h
          rw [hplain] at h; cases h
  refine ⟨σ', fun v i => ⟨hσ', ?_⟩, fun i ev hev => ?_, hrun, hpre⟩
  swap
  · rcases hprov i ev hev with ⟨j, hj⟩ | ⟨C, hC, ha, -, x, hx, he⟩
    · exact .inl ⟨_, hj⟩
    · refine .inr ⟨List.mem_of_getElem? he.1, ha, fun q hq => ?_⟩
      rw [← hS.typed x.1 _ q he.1 hq]
      exact ev.arity.symm.trans ((congrArg List.length he.2).trans (hC x hx (Set.notMem_empty _)).2)
  let w := toB Q Q.X (fun _ => Vals.of (.int 0)) v
  refine (rf_sat hRF hSR v w (vr_toB _ v) i).2 ?_
  exact (hlink (fun a b h => by rw [hN0.dom, hN0.dom]; exact hfloat a b h)
    (fun hm a b => by rw [((hNum0.sub hit).fn _ hm).2, hN0.dom]; exact hM.eq a b) φ' φ0 hφ' hφ0 σo.toStr w i).2 (hsat0 w i).2

/-- **The compiler and the tool enforce the policy**, for values with a different one for each natural number. -/
theorem enforces {py : Option String} {fs : Bool} {sg : Efc.Sig} {f : Efc.Formula} {c : Core.Compiled} (hcompc : Compiles py fs sg f c)
    {M : Meaning V} (hM : M.Ok sg) (hfloat : ConstsOk V) (hge : M.Geq) :
    ∃ E : Finset (String × ℕ), (∀ n k, IsEvent sg n k → (n, k) ∈ E) ∧ ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
    ∃ num : Named.Numbers, num.Of c ∧ ∀ H : Host V, Behaves M H c num → H.Ok →
      ∀ inp : ℕ → Entry V, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) →
        ∃ σ' : Trace (voc M E).toSignature, (∀ v i, φ.satTr σ' v i) ∧ Runs M E H sg c (Dom.ofC c) inp σ' := by
  obtain ⟨E, hE, φ, hφ, hcl, num, hnum, h⟩ := tool_ready hcompc hM hfloat
  refine ⟨E, hE, φ, hφ, hcl, num, hnum, fun H hB hH inp hinp => ?_⟩
  obtain ⟨l, num', G, X, Cau, Sup, W, ds, tp, ts, otp, hdom, hB', hS, hstart, -, ρN, -, h⟩ :=
    h H hB hH inp hinp (fun a => Vals.of (EF.domToEf (.int a.2.1))) (fun _ => True) (fun _ _ => rfl)
  obtain ⟨σ', hsat, -, hrun, hpre⟩ := h (tpOrd_int (X := X) (Cau := Cau) (Sup := Sup) (Adm := (· = ρN)) hge)
  exact ⟨σ', hsat, hdom ▸ runs_of hB' hS (fun _ => trivial) hstart hinp hrun hpre⟩

end EnfflashVerified.Gen
