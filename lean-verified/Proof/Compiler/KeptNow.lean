/-
  **A kept `.now` let means its switch** (`kept_now_means`), whatever its kind: the compiler's
  facts on it (`KindOf`, and what `rebuildNow` checks for the sign of its obligation) and how it
  is loaded (a definition or a filter) pick the theorem of `KeptLet.lean` that applies.
-/
import Proof.Compiler.KeptLet
import Proof.Compiler.Kinds

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

theorem kept_now_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {x : String} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {body : UFormula S.voc}
    (hb : formula N (((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (t.toFormula true)) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    {φf φ : UFormula S.voc} (hφf : formula N t.filter = some φf) (hφ : formula N (EF.triggerFormula t) = some φ)
    -- the compiler's item
    {ff held ex : Bool} {d0 : EF.LetDef} (hkind : KindOf sg letMap args ff held ex (.now t) (.let_ d0))
    (hname : d0.name = EF.san x)
    (hB : ∀ n n', (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n') → n' ≤ B)
    -- what `rebuildNow` checks
    (sgn : Sign)
    (hsupp : sgn = .minus → EF.switchBinds args t = true ∧
      (ff = false → EF.filterWeaker false t.filter = true ∧
        (t.guards.all (·.all EF.exactGuard) = true ∨ ex = true)) ∧
      (ff = true → EF.filterWeaker false (EF.triggerFormula t) = true))
    (hexc : ex = true → sgn = .minus)
    -- its item in the program, loaded
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList)
    (hload : (∃ cd ∈ l.prog.defs, DefOf s0 sf (.let_ d') cd) ∨ FilterOf s0 sf (.let_ d'))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    {Γ : Set (Logic.Obl S.voc)}
    (hΓ : ∀ o ∈ Γ, ∃ x, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a x, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a x, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) body := by
  have hfil : d'.isFilter = d0.isFilter := by
    have := congrArg EF.LetDef.isFilter (href.1 d0.clause); simpa using this
  -- a filter let is not loaded as a definition
  have hfo : d0.isFilter = true → FilterOf s0 sf (.let_ d') := by
    intro hf
    rcases hload with ⟨cd, -, hcd⟩ | hfo
    · cases cd <;> simp only [DefOf] at hcd
      rw [hfil, hf] at hcd; exact absurd hcd.1 (by simp)
    · exact hfo
  rcases hkind with ⟨hff, hw, hc0, hif, hpar⟩ | ⟨hff, hpa, hpar, hexf, n, n', hsn⟩
  · -- a forced filter let
    cases sgn with
    | plus =>
      exact kept_filter_switch_plus S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hb hdisj hw hφ
        hc0 hpar hname href hok0 hoksf hAg hR hrels (hfo hif) hS hΓ hinj hinj' hev
    | minus =>
      obtain ⟨hbinds, -, hwf⟩ := hsupp rfl
      exact kept_filter_switch_minus S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hbinds hb
        (hwf hff) hφ hc0 hpar hname href hok0 hoksf hAg hR hrels (hfo hif) hS hΓ hinj hinj' hev hxo
  cases ex with
  | true =>
    -- an exact snow clause: a suppressed filter let
    obtain rfl := hexc rfl
    obtain ⟨hbinds, hwf, -⟩ := hsupp rfl
    simp only [if_true] at hsn
    exact kept_snowx_filter_switch_minus S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hbinds hb
      hsn (hwf hff).1 hφf hpar hname href hok0 hoksf hAg hR hrels (hfo (hexf rfl)) hS hΓ hinj hinj' hev hxo
  | false =>
    simp only [Bool.false_eq_true, if_false] at hsn
    have hex : sgn = .minus → EF.filterWeaker false t.filter = true ∧
        t.guards.all (·.all EF.exactGuard) = true ∧ EF.switchBinds args t = true := by
      intro hs
      obtain ⟨hbinds, hwf, -⟩ := hsupp hs
      obtain ⟨h1, h2⟩ := hwf hff
      exact ⟨h1, by simpa using h2, hbinds⟩
    rcases hload with ⟨cd, hd, hcd⟩ | hfo'
    · -- loaded as a definition
      cases cd with
      | let_ p cols cbody =>
        exact kept_now_switch_means S table hok hA hp hk stable hflow hm hAr hN hC hσ hF htok hres hb hdisj
          hsn (hB _ _ hsn) hpa hpar hname href hok0 hoksf hAg hR hd hcd hS hΓ hinj hinj' hev hxo sgn hex hφf
      | _ => simp [DefOf] at hcd
    · -- a filter let with a snow clause
      cases sgn with
      | plus =>
        exact kept_snow_filter_switch_plus S table hok hA hp hk stable hflow hm hAr hN hC hσ hF htok hres hb
          hdisj hsn (hB _ _ hsn) hpa hpar hname href hok0 hoksf hAg hR hrels hfo' hS hΓ hinj hinj' hev
      | minus =>
        obtain ⟨hwf, hexg, hbinds⟩ := hex rfl
        exact kept_snow_filter_switch_minus S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hbinds
          hb hsn hwf hexg hφf hpar hname href hok0 hoksf hAg hR hrels hfo' hS hΓ hinj hinj' hev hxo

end EnfflashVerified
