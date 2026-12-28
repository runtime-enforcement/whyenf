/-
  **The end theorem** (`endToEnd : EndToEnd`, stated in `Spec/Final.lean`): `readback_sound_static`
  with its checks read off `Fragment.inFragment` and its compiler's results off `Fragment.build`.
-/
import Proof.EndStatic
import Spec.Final
import Proof.NamesOf
import Proof.Translate

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

theorem endToEnd {V : Type} [Vals V] : EndToEnd V := by
  intro fs sg f0 py tnf o hb hin I S
  unfold Fragment.inFragment at hin
  rw [hb] at hin
  simp only [Fragment.checks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hin
  obtain ⟨⟨hcl, hsecs⟩, ⟨hapart, hposA⟩, hmr, hextra, hstatic, hnameOk, hnever, hnamesOk, htpA, hchecks, hcmps, htpOk,
    harity, hown, -, hnapart, -, -, hint, -, -, -, -, hletAr, -, -, hcnums, hcallAr, -, -, hfnok, huses, ⟨⟨hok, hflow⟩, hm⟩, hr⟩ := hin
  have hP := fnParts hfnok
  obtain ⟨⟨⟨b, allowTable, held⟩, m, f, d⟩, hmr'⟩ := Option.isSome_iff_exists.1 hmr
  obtain ⟨lf', pg', t', l0, sf0⟩ := o
  simp only [Fragment.build] at hb
  cases hlf : Efc.lformulaChecked fs false f0 (sg.usedNames f0) with
  | error e => simp [hlf, Bind.bind, Except.bind] at hb
  | ok lf' =>
  simp only [hlf, Bind.bind, Except.bind] at hb
  cases hcf : EF.compileFront sg py lf' tnf with
  | error e => simp [hcf, Bind.bind, Except.bind] at hb
  | ok pg' =>
  simp only [hcf, Bind.bind, Except.bind] at hb
  cases hrv : EF.revalidate sg tnf true with
  | error e => simp [hrv, Bind.bind, Except.bind] at hb
  | ok t' =>
  simp only [hrv, Bind.bind, Except.bind] at hb
  cases hsf : (Load.loadGo pg').run {} with
  | error e => simp [hsf, Bind.bind, Except.bind] at hb
  | ok ls =>
  simp only [hsf, Bind.bind, Except.bind] at hb
  cases hL : Load.load pg' with
  | error e => simp [hL, Bind.bind, Except.bind] at hb
  | ok l' =>
  obtain ⟨l0, sf0⟩ := ls
  simp only [hL, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq, Fragment.Out.mk.injEq] at hb
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hb
  have hL' : Load.load pg' = .ok l0 := by
    unfold Load.load at hL ⊢
    split at hL
    · cases hL
    · rename_i hc
      rw [if_neg hc, hsf]; rfl
  obtain ⟨s0, sf', -, -, hoksf, -, -, -, -, -, -, -, -, -, -, hrun'⟩ := LoadProof.load_full hL'
  have hsf' : sf' = sf0 := by rw [hsf] at hrun'; cases hrun'; rfl
  subst hsf'
  obtain ⟨φ, hφ⟩ := formula_some_secs (S := S) (Front.liftN (strNames (fragNames (V := V) sg f0 ⟨lf', pg', t', l0, sf'⟩) l0.operators)) f0 hsecs
  refine ⟨strNames (fragNames (V := V) sg f0 ⟨lf', pg', t', l0, sf'⟩) l0.operators,
    namesOk_of (o := ⟨lf', pg', t', l0, sf'⟩) hoksf hstatic hnameOk hP (usesParts huses) hnapart harity hletAr, φ, hφ,
    formula_closed _ (List.isEmpty_iff.1 hcl) hφ, ?_⟩
  intro R table prog kinds ws tpv hE Cau Sup Adm hI hAd0 hTp hcs hCau hfloat
  have hV : VocFull S sg f0 ⟨lf', pg', t', l0, sf'⟩ := vocFull_of harity (vocOk_semOf hP hI hcnums hcallAr hchecks hm hr)
  have hC := cmpsOk_semOf hP hI
  have hAd := admFull_of (V := V) (f0 := f0) hown hnamesOk hAd0
  obtain ⟨hLN, hLNi⟩ := cau_lets (V := V) hown hint hCau
  obtain ⟨O, hstab⟩ := hV.stable
  exact readback_sound_static S table hok hV.agg hE.prog hE.rels (Check.stableOf sg l0) hflow O hstab
    hV.typed hcs hr hm Adm (N := strNames (fragNames (V := V) sg f0 ⟨lf', pg', t', l0, sf'⟩) l0.operators) hlf hcf hrv hmr' hφ
    hV.lets hLN hAd.lets hLNi hAd.inl hfloat rfl hV.ops (fun x hx => hV.obls x hx true) (fun x hx => hV.obls x hx false)
    hextra hL' hsf hstatic hnameOk rfl hE.windows I.cmp hC.eq hC.fn hnever hnamesOk hAd.rels hcmps
    hchecks hC.test hV.checks hV.tests htpA hAd.checks hTp htpOk hAd.tp hAd.obls hapart hposA

end EnfflashVerified
