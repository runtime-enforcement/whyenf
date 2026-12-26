/-
  **The tool runs `.ef` programs as Algorithms 1 and 2 say** (`runsEF`, stated in `trusted/RunsEF.lean`): the tool runs Algorithm 1
  with the program by numbers (`runs_of`, as for policies), which never fails (`readback_never_fails`) and gives the same trace as
  the program by names (`run_ef`).
-/
import Proof.Named.EfRun
import Proof.Named.Tool.Runs
import Proof.Named.Bytes.Final
import Proof.Named.Old
import Proof.Final

namespace EnfflashVerified.Named.EfProof
open Paper Paper.Enforcer Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core EnfflashCore Gen.OnLoaded
open Efc Gen
open Bytes (load_encode load_tables)

/-- Both signatures of a file give the same `Runs`. -/
theorem runs_sig {M : Meaning} {E : Finset (String × ℕ)} {H : Host} {s : Source} {c : Core.Compiled} {inp : ℕ → Entry}
    {σ' : Trace (voc M E).toSignature} (h : Runs M E H (sig s) c inp σ') : Runs M E H (sigOf s) c inp σ' := by
  intro log stops n
  obtain ⟨h1, h2, h3, h4, h5⟩ := h log stops n
  refine ⟨fun d hd => correct_sig (h1 d hd), h2, fun m r hr => ?_, h4, h5⟩
  have := h3 m r hr
  cases r <;> first | exact this | exact (wrong_sig _).1 this

theorem Checked.flow {s : Source} {l : Core.Loaded} (h : Checked s l) : Check.flowOk l (Check.stableOf (sig s) l) = true := by
  have b := h.loaded
  simp only [loadedConds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at b
  exact b.2.1

/-- **The tool runs `.ef` programs as Algorithms 1 and 2 say.** -/
theorem runsEF : RunsEF := by
  rintro s c ⟨l, hload, hchk⟩
  have hC := checked hload
  have F := hC.facts
  obtain ⟨rfl, hfits, hck1, hck2, hck3, hck4, hck5⟩ := checked_ok hchk
  obtain ⟨v, t, hv, ht, hsame⟩ := load_tables hck1 hck2 hck3 rfl hck5
  refine ⟨⟨v, t, hv, ht, hsame⟩, fun M hM0 hfloat => ?_⟩
  have hM := ok_sig hM0
  let sg := sig s
  let E := evT sg []
  refine ⟨E, fun n k h => evT_event ((isEvent_sig s n k).2 h), ⟨(efNum sg l).fn, (efNum sg l).op⟩, efNum_of sg l, ?_⟩
  intro H hB inp hinp
  have hHok := host_gen hfloat H
  have hB' : OnLoaded.Behaves M.gen H.gen l (efNum sg l) := ⟨hB.call, hB.check, fun f rows X hX out ho r => by
    rw [hB.aggregate f rows X hX out ho r]
    refine exists_congr fun op => and_congr_left fun _ => ?_
    simp only [Encode.compiled, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨a, op', h, rfl, rfl⟩; exact h
    · intro h; exact ⟨_, op, h, rfl, rfl⟩⟩
  let H' : Gen.Host V := idealHost M.gen H.gen l (efNum sg l)
  have hBI : Ideal.Behaves M.gen H' l (efNum sg l) := idealHost_behaves M.gen H.gen l hB'
  let S : Sem V := efSem M sg l
  have hAg : AggArity S l := efAgg F.fns
  have hTy : Typed S l := efTyped M sg l
  have hnd := F.apart
  have hbE := F.builtins
  -- the engine
  obtain ⟨table, prog, kinds, ws, hE, hcreate⟩ := create_new H' F.hok F.sizes
  have hnew := hcreate S hAg
  have hG := good S cellsOf table F.hok hAg hE.prog hE.rels ws
  have hX := programIs (tpv := tpv) S cellsOf table (ws := ws) F.hok hAg hE.prog hE.rels
  -- its effects
  let Cau : Set U32 := {p | ∃ n, l.names[p.val]? = some n ∧ (Arity.sigEvWith sg n Enftype.isCausable = true ∨ hidden n = true)}
  let Sup : Set U32 := {p | ∃ n, l.names[p.val]? = some n ∧ Arity.sigEvWith sg n Enftype.isSuppressable = true}
  have hCS : CauSup l Cau Sup := by
    intro rl hrl p hp
    have h := List.all_eq_true.1 F.effects rl hrl
    have hv := (u32_some hp).1
    cases hn : l.names[rl.event]? with
    | none => rw [hn] at h; cases h
    | some n =>
      rw [hn] at h
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · simp only [hc, ↓reduceIte, Bool.or_eq_true] at h
        exact ⟨n, by rw [hv]; exact hn, h⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨n, by rw [hv]; exact hn, h⟩
  have hLeg : ∀ (ok : Enftype → Bool) (x : U32 × List V) (n : String), l.names[x.1.val]? = some n →
      Arity.sigEvWith sg n ok = true → x.2.length = S.voc.ι x.1 → ∃ ev, OnLoaded.Is M.gen E l ev x ∧ ev.e ∈ Gen.allowed M.gen E sg ok := by
    intro ok x n hn h hl
    obtain ⟨q, hq, hokq⟩ := sigEvWith_iff.1 h
    have hty : S.voc.ι x.1 = q.arity := hTy x.1 q.arity (sigArity_of F.sigAr hn hq)
    exact ⟨⟨⟨(n, q.arity), Finset.mem_union_left _ (evE_sig hq)⟩, x.2, hl.trans hty⟩, ⟨hn, rfl⟩, q, hq, hokq⟩
  have hCau : ∀ C, REv.InDB (Voc := S.voc) C Cau → OnLoaded.Legal M.gen E l (Gen.Causable M.gen E sg) C := by
    intro C hC x hx
    obtain ⟨⟨n, hn, h | h⟩, hl⟩ := hC x hx
    · exact .inr (hLeg _ x n hn h hl)
    · exact .inl ⟨n, hn, h⟩
  have hSup : ∀ C, REv.InDB (Voc := S.voc) C Sup → OnLoaded.Legal M.gen E l (Gen.Suppressable M.gen E sg) C := by
    intro C hC x hx
    obtain ⟨⟨n, hn, h⟩, hl⟩ := hC x hx
    exact .inr (hLeg _ x n hn h hl)
  -- the names
  have h32 : l.names.length ≤ U32.max := by have := F.names32; scalar_tac
  have hres : ∀ {ok : Enftype → Bool} {e : (voc M E).ℰ}, ok Enftype.obs = false → e ∈ allowed M E sg ok →
      e.1.1 ∉ ["tp", "ts", "_tp", "tick", "~tp"] := fun {ok e} hok he => by
    have he : e ∈ allowed M E (sig s) ok := he
    rw [allowed_sig M E s hok] at he
    refine F.reserved _ (List.mem_append_left _ ?_)
    unfold Efc.EfLoad.names
    simp only [List.mem_append]
    first | exact .inl (allowed_name he).2 | exact .inl (.inl (allowed_name he).2)
  -- the log by numbers
  have hArN : ∀ n, ∀ ev ∈ Gen.dbAt M.gen E sg (genLog inp) n, ∀ x, OnLoaded.Is M.gen E l ev x → S.voc.ι x.1 = x.2.length := by
    rintro i ev hev x ⟨h1, h2⟩
    obtain ⟨q, hq, ha⟩ := isEvent_arity hbE F.sigAr hev.1 (List.mem_of_getElem? h1)
    rw [← h2, ev.arity]
    exact (hTy x.1 q.arity (sigArity_of F.sigAr h1 hq)).trans ha
  obtain ⟨ρN, hN⟩ := Gen.numLog (S := S) (inp := genLog inp) (hinp := hinp) hnd hArN
  -- Algorithm 1 by numbers never fails
  obtain ⟨O, hO⟩ := efStable hM l
  have hall := readback_never_fails S table F.hok hAg hE.prog hE.rels (Check.stableOf sg l) hC.flow O hO hTy hCS (tpv := tpv)
    (ws := ws) hN.1
  obtain ⟨σo, hout, -⟩ := out_some _ Cau Sup hN.1 hall
  obtain ⟨hrun, σ', -, hpre, -⟩ := Loop.ideal_out (readback S l prog kinds ws tpv) Cau Sup hCau hSup hnd
    (Gen.log_length M.gen E sg (inp := genLog inp) hinp) hN (fun k st h => by obtain ⟨st', σ, h'⟩ := hall k; rw [h'] at h; cases h; rfl) hout
  -- and by names
  obtain ⟨s0, sf, pg, hMade, hConv, hStep, hSecs, hex, -, hnames⟩ := made_of hM hC hE.prog hE.rels hE.windows
  have hSec := secs_in (tpv := tpv) F hMade hStep hConv hSecs hex
  have hef := hMade.run_ef F hnames (E := E) (Cau := Cau) (Sup := Sup) (ρ := Gen.logTrace M.gen E sg (genLog inp) hinp)
    (inN := fun j => Gen.inSet M.gen E sg l (genLog inp) (Gen.place (genLog inp) j)) hSec (fun i ev h => h.1)
    (fun i x ⟨ev, h1, h2, _⟩ => ⟨ev, h1, h2⟩) (fun i ev h x h1 h2 => ⟨ev, h, h1, .inr h2⟩) hrun
  refine ⟨Gen.logTrace M.gen E sg (genLog inp) hinp, ⟨Gen.place (genLog inp), Gen.place_mono (inp := genLog inp) hinp, fun n => ⟨?_, fun h => ⟨_, Gen.place_cnt (inp := genLog inp) hinp h⟩⟩, fun j => ?_⟩,
    σ', fun k => ?_, runs_sig ?_⟩
  · rintro ⟨j, rfl⟩; exact Gen.place_ev (inp := genLog inp) hinp j
  · rw [← dbAt_sig]; rfl
  · obtain ⟨xs, σ, h⟩ := hrun k
    obtain ⟨a, h1, -⟩ := hef k xs σ h
    obtain ⟨hk, L, hL⟩ := Enforcer.run_spec _ _ k _ h1
    have hp := hpre k _ σ h
    refine ⟨a, L, σ, h1, hL, by rw [← flen_of_fin hL]; exact hk, fun i x hx => hp i x (by rw [hL]; exact hx)⟩
  -- the tool
  obtain ⟨tp, htp⟩ := isBuiltin_ex h32 l.builtins.1 tpBytes
  obtain ⟨ts, hts⟩ := isBuiltin_ex h32 l.builtins.2.1 tsBytes
  obtain ⟨otp, hotp⟩ := isBuiltin_ex h32 l.builtins.2.2 outTpBytes
  have hstart : ∀ log, Ret (Gen.start H' (Encode.compiled sg l) log)
      (Gen.Started l (setupOf S cellsOf l prog kinds ws) (decls t.declared.val) tp ts otp) := by
    intro log
    refine Gen.started (G := setupOf S cellsOf l prog kinds ws) hv ht hsame rfl rfl ?_ h32 ?_ htp hts hotp
    · have := F.namesOk
      unfold RunCheck.namesOk at this
      exact (beq_iff_eq.1 this).trans (liftRels_length hE.rels).symm
    · rw [load_encode H' hHok.const rfl F.hok F.sizes hfits hck4]; exact hnew
  have hS : Gen.Setting M.gen E H' sg (Encode.compiled sg l) l (setupOf S cellsOf l prog kinds ws) (readback S l prog kinds ws tpv)
      Cau Sup (DutiesOk S l prog kinds ws tpv) (decls t.declared.val) tp ts otp (fun _ => True) :=
    { host := ⟨hHok.const, hHok.insp⟩
      cells := rfl
      law := efLawful hBI
      good := hG
      prog := hX
      cau := hCau
      sup := hSup
      typed := fun x n q hn hq => hTy x q.arity (sigArity_of F.sigAr hn hq)
      input := fun n _ xs ev hxs hev =>
        input_is S cellsOf (ws := ws) hE.prog hE.rels F.inputs F.sigAr (outTp_unary hC) hnd n xs ev hxs hev
      init := ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩
      keepMu := fun s len t D s' C N hs h => keep_mu F.hok hE.prog hTy hCS hs h
      keepNu := fun s len t D s' C N hs h => keep_nu F.hok hE.prog hTy hCS hs h
      nd := hnd
      h32 := h32
      names := rfl
      sig := fun n k h hn => isEvent_arity hbE F.sigAr h hn
      noTp := fun ev h _ he => hres rfl h (by rw [he]; simp)
      noBuiltin := fun ev h => ⟨fun he => hres rfl h (by rw [he]; simp), fun he => hres rfl h (by rw [he]; simp)⟩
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
  exact runs_gen (Gen.runs_of (inp := genLog inp) hB' hS (fun _ => trivial) hstart hinp hrun hpre)

end EnfflashVerified.Named.EfProof
