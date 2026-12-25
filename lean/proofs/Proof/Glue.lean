/-
  **Step 8: `Verified`** (`Spec/Verified.lean`), from the end theorem `endToEnd`, the front end
  (`front_link`), and the driver's simulation of Algorithm 1 (`driver_sim`).

  This part: what the driver gives the engine is an input of the engine (`input_is`), for any
  list of events of the signature followed by `_tp(n)`.
-/
import Proof.DriverRun
import Proof.Hide
import Proof.TextFront
import Proof.NotInternal
import Proof.FrontLink
import Proof.Front.First
import Proof.EndFinal
import Proof.Engine
import Spec.Verified

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

section
variable {R : Type} (S : Sem V) (cells : R → List V) {sg : Sig} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {table : ℕ → table.Table V R} {kinds : List (eval.Relation V R)}
  {ws : List (U32 × U64 × Option U64)}

theorem isEvent_of (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds) {p : U32}
    (hrow : ∃ w sp, l.rels[p.val]? = some (.rows w sp)) (hdef : ∀ d ∈ l.prog.defs, Efc.Check.defName d ≠ p.val) :
    IsEvent (setupOf S cells l prog kinds ws) p := by
  refine ⟨?_, fun d hd he => ?_⟩
  · obtain ⟨w, sp, hr⟩ := hrow
    show ∃ t, kinds[p.val]? = some (.Rows t)
    rcases liftRels_get hk p.val with ⟨h1, _⟩ | ⟨r, k, h1, h2, h3⟩
    · rw [h1] at hr; cases hr
    · rw [h1] at hr; cases hr; simp only [liftRel, Option.some.injEq] at h3; subst h3; exact ⟨_, h2⟩
  · obtain ⟨d₀, h₀, hl⟩ := forall₂_mem_right (liftProgram_some hp).1 hd
    have := liftDef_name hl
    apply hdef d₀ h₀
    rw [← he, this]; cases d₀ <;> rfl

theorem inputs_of (h : Sizes.inputsOk sg l = true) {p : ℕ} {n : String} (hn : l.names[p]? = some n)
    (he : Arity.isEvent sg n = true ∨ (n = "_tp" ∧ l.builtins.2.2 = true)) :
    (∃ w sp, l.rels[p]? = some (.rows w sp)) ∧ ∀ d ∈ l.prog.defs, Efc.Check.defName d ≠ p := by
  unfold Sizes.inputsOk at h
  have hm : (n, p) ∈ l.names.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simpa using hn
  have h' := List.all_eq_true.1 h _ hm
  have hor : (Arity.isEvent sg n || (n == "_tp" && l.builtins.2.2)) = true := by
    rcases he with he | ⟨rfl, hb⟩ <;> simp [*]
  simp only at h'
  rw [hor, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  obtain ⟨h1, h2⟩ := h'
  refine ⟨?_, fun d hd => by simpa using List.all_eq_true.1 h2 d hd⟩
  revert h1
  cases hr : l.rels[p]? with
  | none => simp
  | some r => cases r <;> simp

theorem sigArity_of (h : Sizes.sigArity sg l = true) {p : ℕ} {m : String} {q : Pred} (hn : l.names[p]? = some m)
    (hf : sg.find? m = some (.pred q)) : Efc.Check.width l.rels p = some q.arity := by
  unfold Sizes.sigArity at h
  have hm : (m, p) ∈ l.names.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simpa using hn
  have h' := List.all_eq_true.1 h _ hm
  simp only [hf, Bool.and_eq_true, beq_iff_eq] at h'
  exact h'.1

/-- **The driver's input to the engine is an input of the engine** (`InputIs`): any list of
    events of the signature, of their arities, followed by `_tp(n)`. -/
theorem input_is (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (hins : Sizes.inputsOk sg l = true) (hsa : Sizes.sigArity sg l = true) (htpA : RunCheck.tpArOk l = true)
    (hnd : l.names.Nodup) (n : ℕ) (xs : List (U32 × List V)) (ev : alloc.vec.Vec (U32 × R))
    (hxs : ∀ x ∈ xs, ∃ m q, l.names[x.1.val]? = some m ∧ sg.find? m = some (.pred q) ∧ q.arity = x.2.length)
    (hev : ev.val.map (fun y => (y.1, cells y.2)) = xs ++ outTpEv l n) :
    InputIs (setupOf S cells l prog kinds ws)
      ({x | x ∈ xs} ∪ fixedEvents (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))) n) ev := by
  have hX1 : ∀ x ∈ xs, IsEvent (setupOf S cells l prog kinds ws) x.1 ∧
      x.2.length = (setupOf S cells l prog kinds ws).ar x.1 := by
    intro x hx
    obtain ⟨m, q, hm, hf, ha⟩ := hxs x hx
    have hie : Arity.isEvent sg m = true := by simp [Arity.isEvent, hf]
    obtain ⟨hrow, hdef⟩ := inputs_of hins hm (.inl hie)
    refine ⟨isEvent_of S cells hp hk hrow hdef, ?_⟩
    show _ = (Efc.Check.width l.rels x.1.val).getD 0
    rw [sigArity_of hsa hm hf]; simp [ha]
  have hTp : ∀ x ∈ outTpEv l n, IsEvent (setupOf S cells l prog kinds ws) x.1 ∧
      x.2.length = (setupOf S cells l prog kinds ws).ar x.1 ∧ l.names[x.1.val]? = some "_tp" ∧
      l.builtins.2.2 = true ∧ x.2 = [Efc.EF.domToEf (.int n)] := by
    intro x hx
    unfold outTpEv at hx
    split at hx
    · rename_i hb
      rw [Option.mem_toList, Option.map_eq_some_iff] at hx
      obtain ⟨p, hp', rfl⟩ := hx
      unfold number at hp'
      split at hp'
      · rename_i hm
        have hv := (u32_some hp').1
        have hn : l.names[p.val]? = some "_tp" := by rw [hv]; exact List.getElem?_idxOf hm
        obtain ⟨hrow, hdef⟩ := inputs_of hins hn (.inr ⟨rfl, hb⟩)
        refine ⟨isEvent_of S cells hp hk hrow hdef, ?_, hn, hb, rfl⟩
        have hw : Efc.Check.width l.rels p.val = some 1 := by
          unfold RunCheck.tpArOk at htpA
          have := List.all_eq_true.1 htpA p.val
            (List.mem_range.2 (List.getElem?_eq_some_iff.1 hn).1)
          simp only [hn, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
          exact this
        show _ = (Efc.Check.width l.rels p.val).getD 0
        rw [hw]; rfl
      · cases hp'
    · cases hx
  have hOut : ∀ x, x ∈ (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))).outTp n ↔ x ∈ outTpEv l n := by
    intro x
    constructor
    · rintro ⟨hb, hn, h2⟩
      have hm : "_tp" ∈ l.names := List.mem_of_getElem? hn
      have hidx : l.names.idxOf "_tp" = x.1.val := by
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hn
        rw [← he]; exact hnd.idxOf_getElem _ hlt
      unfold outTpEv number
      rw [if_pos hb, if_pos hm, hidx, u32_val]
      obtain ⟨a, b⟩ := x
      simp only at h2; subst h2
      simp
    · intro hx
      obtain ⟨-, -, hn, hb, h2⟩ := hTp x hx
      exact ⟨hb, hn, h2⟩
  have hRows : ∀ p, IsEvent (setupOf S cells l prog kinds ws) p → ∀ f,
      kinds[p.val]? ≠ some (.Check f) := by
    rintro p ⟨⟨t, ht⟩, -⟩ f hf
    have : kinds[p.val]? = some (.Rows t) := ht
    rw [this] at hf; cases hf
  have hfix : ∀ (p : U32) r, r ∈ (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))).fixed p ↔
      ∃ f, kinds[p.val]? = some (.Check f) ∧ r ∈ S.test f := by
    intro p r
    show r ∈ (match kinds[p.val]? with | some (.Check f) => S.test f | _ => ∅) ↔ _
    cases hk' : kinds[p.val]? with
    | none => simp
    | some k => cases k <;> simp
  have hmem : ∀ x, x ∈ evsOf cells ev.val ↔ x ∈ xs ∨ x ∈ outTpEv l n := by
    intro x
    unfold evsOf
    rw [← List.mem_append, ← hev, List.mem_map]
    simp only [Set.mem_setOf_eq]
  have hD : ∀ x, x ∈ ({x | x ∈ xs} ∪ fixedEvents (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))) n) ↔
      x ∈ xs ∨ x.2 ∈ (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))).fixed x.1 ∨
        x ∈ (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))).outTp n := fun _ => Iff.rfl
  have hRows' : ∀ p, IsEvent (setupOf S cells l prog kinds ws) p → ∀ f,
      ¬ (setupOf S cells l prog kinds ws).kinds[p.val]? = some (.Check f) := hRows
  refine ⟨⟨fun p f hpf r => ?_, fun p r hpr => ?_⟩, fun x hx => ?_, fun p r hpe => ?_⟩
  · have hpf' : kinds[p.val]? = some (.Check f) := hpf
    rw [hD]
    constructor
    · rintro (h | h | h)
      · exact absurd hpf (hRows' _ (hX1 _ h).1 f)
      · obtain ⟨f', hf', hr⟩ := (hfix p r).1 h
        rw [hpf'] at hf'; cases hf'; exact hr
      · exact absurd hpf (hRows' _ (hTp _ ((hOut _).1 h)).1 f)
    · intro hr; exact .inr (.inl ((hfix p r).2 ⟨f, hpf', hr⟩))
  · rcases (hD _).1 hpr with h | h | h
    · obtain ⟨⟨t, ht⟩, -⟩ := (hX1 _ h).1
      show kinds[p.val]? ≠ none
      rw [show kinds[p.val]? = _ from ht]; simp
    · obtain ⟨f', hf', -⟩ := (hfix p r).1 h
      show kinds[p.val]? ≠ none
      rw [hf']; simp
    · obtain ⟨⟨t, ht⟩, -⟩ := (hTp _ ((hOut _).1 h)).1
      show kinds[p.val]? ≠ none
      rw [show kinds[p.val]? = _ from ht]; simp
  · have hx' : (x.1, cells x.2) ∈ xs ++ outTpEv l n := by rw [← hev]; exact List.mem_map_of_mem hx
    rcases List.mem_append.1 hx' with h | h
    · exact hX1 _ h
    · exact ⟨(hTp _ h).1, (hTp _ h).2.1⟩
  · show _ ↔ (p, r) ∈ evsOf cells ev.val
    rw [hmem, hD]
    constructor
    · rintro (h | h | h)
      · exact .inl h
      · obtain ⟨f', hf', -⟩ := (hfix p r).1 h
        exact absurd hf' (hRows p hpe f')
      · exact .inr ((hOut _).1 h)
    · rintro (h | h)
      · exact .inl h
      · exact .inr (.inr ((hOut _).2 h))

end

/-! ### The front end, Algorithm 1's output, the hidden events -/

/-- **The formula given means what the typed copy of its simplification does** (`simpFirst_sem`,
    `front_equiv`), with numbers `r` for the variables of both. -/
theorem front_link' {S : Sem V} (N0 : Names String V) {f : Efc.Formula} {f0 : Efc.TyFormula}
    (hfront : Efc.frontOk (Efc.simpFirst f) f0 = true)
    (hinj0 : ∀ x ∈ Efc.F.allVars f0, ∀ y ∈ Efc.F.allVars f0, N0.var x.1 = N0.var y.1 → x.1 = y.1)
    (hlen : (Efc.F.allVars f).length + (Efc.F.allVars f0).length < 4294967296) :
    ∃ r : String → U32, (∀ x ∈ Efc.F.allVars f0, r x.1 = N0.var x.1) ∧
      (∀ x ∈ Efc.F.allVars f, ∀ y ∈ Efc.F.allVars f, r x = r y → x = y) ∧
      ((∀ a b : Float, a.toBits = b.toBits → a = b) → ∀ (φ ψ : UFormula S.voc),
        formula { N0 with var := r } f = some φ → formula (Front.liftN N0) f0 = some ψ →
        ∀ σ v i, φ.sat σ v i ↔ ψ.sat σ v i) := by
  have hvars : Efc.F.allVars (Efc.erase f0) = (Efc.F.allVars f0).map Prod.fst := formula_vars_mapV _ f0
  obtain ⟨r, hrA, hrI⟩ := fresh_ext (Efc.F.allVars f) (Efc.F.allVars (Efc.erase f0)) N0.var (fun x hx y hy e => by
      rw [hvars, List.mem_map] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      exact hinj0 x hx y hy e) (by rw [hvars, List.length_map]; norm_num; exact hlen)
  refine ⟨r, fun x hx => hrA x.1 (by rw [hvars]; exact List.mem_map_of_mem hx),
    fun x hx y hy e => hrI x (.inr hx) y (.inr hy) e, fun hfl φ ψ hφ hψ => ?_⟩
  obtain ⟨φ1, hφ1, -, h1⟩ := Front.simpFirst_sem (N := { N0 with var := r })
    (fun x hx y hy e => hrI x (.inr hx) y (.inr hy) e) (fun a b h => congrArg N0.dom (Front.dom_beq_eq hfl h)) hφ
  obtain ⟨ψ', hψ', he⟩ := Front.front_equiv (N := { N0 with var := r })
    (X := {x | x ∈ Efc.F.allVars (Efc.erase f0) ∨ x ∈ Efc.F.allVars f}) (fun x hx y hy e => hrI x hx y hy e) hfl
    (fun x hx => .inr (Front.simpFirst_vars f hx)) (fun x hx => .inl hx) hfront hφ1
  rw [Front.formula_erase] at hψ hψ'
  have hc := formula_var_congr (S := S) N0 r (Efc.erase f0) hrA
  have : some ψ' = some ψ := hψ'.symm.trans (hc.trans hψ)
  cases this
  exact fun σ v i => (h1 σ v i).symm.trans (he.2 σ v i)

theorem formula_closed_f {S : Sem V} (N : Names String V) {f : Efc.Formula} (hc : (Efc.fv f).isEmpty = true)
    {φ : UFormula S.voc} (hφ : formula N f = some φ) : φ.fv = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx, -⟩ := Front.formula_efv (N := N) (fun a b e => congrArg N.var e) f hφ y hy
  rw [List.isEmpty_iff.1 hc] at hx; cases hx

theorem out_inf {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup) {ρ σo : Trace Sig}
    (hρ : ρ.length = ⊤) (h : E.out ρ = some σo) : (∀ k, (E.run ρ k).isSome) ∧ σo.length = ⊤ := by
  obtain ⟨f, hseq⟩ : ∃ f, ρ.seq = .inf f := by
    cases hs : ρ.seq with
    | fin l' => simp [Trace.length, hs, Seq.length] at hρ
    | inf f => exact ⟨f, rfl⟩
  simp only [Enforcer.out, hseq] at h
  split_ifs at h with hall hex
  cases h
  exact ⟨hall, by simp [Trace.length, hex.choose_spec, Seq.length]⟩

theorem raw_hide {S : Sem V} {o : Fragment.Out} (A : Set (Event S.voc.toSignature)) :
    Event.raw '' {ev | ev ∈ A ∧ ev.e ∉ {p | Internal o p}} = visible o.l (Event.raw '' A) := by
  ext x
  constructor
  · rintro ⟨ev, ⟨hA, hn⟩, rfl⟩
    refine ⟨⟨ev, hA, rfl⟩, fun n hn' => ?_⟩
    cases h : Arity.isInternal n
    · rfl
    · exact absurd ⟨n, hn', h⟩ hn
  · rintro ⟨⟨ev, hA, rfl⟩, hv⟩
    refine ⟨ev, ⟨hA, fun ⟨n, hn, hi⟩ => ?_⟩, rfl⟩
    rw [hv n hn] at hi; cases hi

theorem names_nodup {o : Fragment.Out} (hU : o.l.names = o.sf.names.toList) (hA : Arity.namesApart o.sf = true) :
    o.l.names.Nodup := by
  rw [hU, List.nodup_iff_injective_get]
  intro i j hij
  have hi : o.sf.names[i.val]? = some (o.sf.names.toList.get i) := by
    rw [← Array.getElem?_toList]; exact List.getElem?_eq_getElem i.2
  have hj : o.sf.names[j.val]? = some (o.sf.names.toList.get i) := by
    rw [← Array.getElem?_toList, hij]; exact List.getElem?_eq_getElem j.2
  have := (find_of_names hA hi).symm.trans (find_of_names hA hj)
  exact Fin.ext (Option.some.inj this)

/-! ### `Verified` -/

theorem verified : Verified := by
  intro text sig py fs sg f f0 nf t o hsig hparse hfront hbuild I S
  obtain ⟨hfOk, hfv, hfsecs, hlen, hin, hb, -, hnames⟩ := verifiedBuild_parts hbuild
  have hin' := hin
  unfold Fragment.inFragment at hin'
  rw [hb] at hin'
  simp only [Fragment.checks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hin'
  obtain ⟨-, -, -, -, -, -, -, hnamesOk, htpA, -, -, -, harity, hown, -, hnapart, hkept, heff, hint, hnoObl,
    -, -, hsigAr, -, hinputs, -, hsigNamed, -, hfnok, huses, ⟨⟨hok, -⟩, -⟩, -⟩ := hin'
  obtain ⟨N0, hN0, φ0, hφ0, hcl0, hsound⟩ := endToEnd fs sg f0 py t o hb hin I
  obtain ⟨r, hrA, hrI, hlink⟩ := front_link' (S := S) N0 hfOk hN0.var hlen
  obtain ⟨φ, hφ⟩ := formula_some_secs (S := S) ({ N0 with var := r } : Names String V) f hfsecs
  have hU := usesParts huses
  refine ⟨{ N0 with var := r }, ⟨hN0.ev, hN0.evName, hN0.evNum,
    fun x hx y hy h => hN0.var x hx y hy (by rw [← hrA x hx, ← hrA y hy]; exact h), hN0.fn, hN0.agg, hN0.top,
    hN0.dom, hN0.letAr⟩, hrI, hnames, ?_, φ, hφ, formula_closed_f _ hfv hφ, ?_⟩
  · -- the numbers of the formula's events of the signature
    intro e he hev
    have he0 := (hnames e).1 he
    have hmem : e ∈ o.l.names := by
      have := List.all_eq_true.1 hsigNamed e he0; simpa [hev] using this
    have hsan : EF.san e = e := by
      have := List.all_eq_true.1 hkept e he0; simpa [hev] using this
    have hp := hN0.evNum e he0 (o.l.names.idxOf e) (by rw [hsan]; exact List.getElem?_idxOf hmem)
    show number o.l e = some (N0.ev e)
    unfold number; rw [if_pos hmem, ← hp, u32_val]
  intro R F K Tup J cells funs hRow hLaw table prog kinds ws hE hblank rels windows hrels hwin Adm hIOk hAdm
    hfloat inp ρ hρlen hAdmρ hSees
  let tpv : ℕ → V := fun n => Efc.EF.domToEf (.int n)
  let Cau : Set U32 := {p | SigEvent sg o p ∨ Internal o p}
  have hCS : CauSup o.l Cau Set.univ := by
    intro rl hrl p hp
    refine ⟨fun hc => ?_, fun _ => trivial⟩
    have h := List.all_eq_true.1 heff rl hrl
    have hv := (u32_some hp).1
    cases hn : o.l.names[rl.event]? with
    | none => rw [hn] at h; cases h
    | some n =>
      rw [hn] at h
      simp only [hc, ↓reduceIte, Bool.or_eq_true] at h
      rcases h with h | h
      · left
        refine ⟨n, by rw [hv]; exact hn, ?_⟩
        cases hf : sg.find? n with
        | none => simp [Arity.sigEvWith, hf] at h
        | some e => cases e <;> simp_all [Arity.sigEvWith, Arity.isEvent]
      · right; exact ⟨n, by rw [hv]; exact hn, h⟩
  obtain ⟨hgood, σo, hout, hsat0⟩ := hsound table prog kinds ws tpv hE Cau Set.univ Adm hIOk hAdm hCS
    (fun p hp => hp) hfloat hcl0 ρ hρlen hAdmρ
  obtain ⟨hall, hσo⟩ := out_inf _ hρlen hout
  -- the engine
  have hV : VocFull S sg f0 o := vocFull_of harity (vocOk_semOf (fnParts hfnok) hIOk)
  have hG := good S cells table hok hV.agg hE.prog hE.rels ws
  have hX := programIs (tpv := tpv) S cells table (ws := ws) hok hV.agg hE.prog hE.rels
  have hW : WindowsAre (setupOf S cells o.l prog kinds ws) windows.val := by
    rw [hwin]; exact windowsAre S cells hok hE.prog hE.windows
  have hnew : Ret (engine.Engine.new K Tup prog rels windows) fun e =>
      StateIs (setupOf S cells o.l prog kinds ws) 0 0 0 ⟨fun _ => ∅, ∅⟩ e := by
    refine new_spec' K Tup hRow hG hW rels (by rw [hrels]; exact sameKinds_refl kinds) ?_
    intro p t hpt
    rw [hrels] at hpt
    rcases liftRels_get hE.rels p.val with ⟨_, h2⟩ | ⟨r, k, h1, h2, h3⟩
    · rw [h2] at hpt; cases hpt
    · rw [h2] at hpt; cases hpt
      cases r with
      | rows w sp =>
        simp only [liftRel, Option.some.injEq] at h3
        cases h3
        exact hblank p.val (List.getElem?_eq_some_iff.1 h1).1
      | test => simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
                obtain ⟨_, _, _, _, he⟩ := h3; cases he
      | check => simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
                 obtain ⟨_, _, he⟩ := h3; cases he
  have hnd := names_nodup hU.names hnapart
  -- what the driver gives the engine
  obtain ⟨ν, hνm, hνt, hνs⟩ := hSees
  have hxs : ∀ j, ∀ x ∈ numbered o.l (inp (ν j)) ++ tpTs o.l (ν j) (ρ.τ j),
      ∃ m q, o.l.names[x.1.val]? = some m ∧ sg.find? m = some (.pred q) ∧ q.arity = x.2.length := by
    intro j x hx
    have hx' : x ∈ Event.raw '' ρ.D j := by rw [(hνs j).2]; exact hx
    obtain ⟨ev, hev, rfl⟩ := hx'
    obtain ⟨m, hm, hie⟩ := hAdm.sig ρ hAdmρ j ev hev
    obtain ⟨q, hq⟩ : ∃ q, sg.find? m = some (.pred q) := by
      cases hf : sg.find? m with
      | none => simp [Arity.isEvent, hf] at hie
      | some e => cases e <;> simp_all [Arity.isEvent]
    refine ⟨m, q, hm, hq, ?_⟩
    have := hV.typed ev.e q.arity (sigArity_of hsigAr hm hq)
    show q.arity = ev.args.length
    rw [ev.arity]; exact this.symm
  have hSim : SimOK (G := setupOf S cells o.l prog kinds ws) o.l Cau Set.univ
      (X := readback S o.l prog kinds ws tpv) ρ inp ν :=
    { len := hρlen
      run := fun k => by
        obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (hall k)
        exact ⟨st, hst, hgood k st hst⟩
      mono := hνm
      tick := hνt
      τ := fun j => (hνs j).1
      D := fun j => (hνs j).2
      input := fun j n ev hev => by
        have h := input_is S cells (ws := ws) hE.prog hE.rels hinputs hsigAr htpA hnd n _ ev (hxs j) hev
        rw [← (hνs j).2] at h
        exact h
      inputA := fun n ev hev => by
        have h := input_is S cells (ws := ws) hE.prog hE.rels hinputs hsigAr htpA hnd n [] ev (by simp)
          (by rw [List.nil_append]; exact hev)
        have he : {x | x ∈ ([] : List (U32 × List V))} = (∅ : Set (U32 × List V)) := by ext; simp
        rwa [he, Set.empty_union] at h }
  have hds := driver_sim K Tup J hRow hLaw hG hX o.l Cau Set.univ hSim hout rels windows hnew
  -- the output, without the obligations' events
  have hφH : ∀ e ∈ φ.names, e ∉ {p | Internal o p} :=
    names_notInternal (N := { N0 with var := r }) hφ (fun n hn => (hnames n).1 hn)
      (fun n hn => notInternal_of_plain hN0 hnoObl hn)
  refine ⟨hideTrace σo {p | Internal o p} hσo, (hide_spec _ _ _).1, fun i => ?_, fun k => (hds k).mono ?_⟩
  · rw [hide_sat φ σo _ hσo hφH]
    obtain ⟨hl, hs⟩ := hsat0 i
    exact ⟨hl, (hlink hfloat φ φ0 hφ hφ0 σo.toStr Val.empty i).2 hs⟩
  · rintro outs ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    obtain ⟨a, b⟩ := h2 j hj
    refine ⟨((hide_spec σo _ hσo).2 j).1.trans a, ?_⟩
    rw [((hide_spec σo _ hσo).2 j).2, raw_hide]; exact b

end EnfflashVerified
