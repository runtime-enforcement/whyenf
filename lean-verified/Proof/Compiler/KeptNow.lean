/-
  **A kept `.now` let means its switch** (`kept_now_means`), whatever its kind: the compiler's
  facts on it (`KindOf`, and what `rebuildNow` checks for the sign of its obligation) and how it
  is loaded (a definition or a filter) pick the theorem of `KeptLet.lean` that applies.
-/
import Proof.Compiler.KeptLet
import Proof.Compiler.KeptTable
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
    (hB : ff = false → ex = false → ∃ n n', (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n') ∧ n' ≤ B)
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
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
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
    obtain ⟨n0, n0', hsn0, hB0⟩ := hB hff rfl
    rcases hload with ⟨cd, hd, hcd⟩ | hfo'
    · -- loaded as a definition
      cases cd with
      | let_ p cols cbody =>
        exact kept_now_switch_means S table hok hA hp hk stable hflow hm hAr hN hC hσ hF htok hres hb hdisj
          hsn0 hB0 hpa hpar hname href hok0 hoksf hAg hR hd hcd hS hΓ hinj hinj' hev hxo sgn hex hφf
      | _ => simp [DefOf] at hcd
    · -- a filter let with a snow clause
      cases sgn with
      | plus =>
        exact kept_snow_filter_switch_plus S table hok hA hp hk stable hflow hm hAr hN hC hσ hF htok hres hb
          hdisj hsn0 hB0 hpa hpar hname href hok0 hoksf hAg hR hrels hfo' hS hΓ hinj hinj' hev
      | minus =>
        obtain ⟨hwf, hexg, hbinds⟩ := hex rfl
        exact kept_snow_filter_switch_minus S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hbinds
          hb hsn hwf hexg hφf hpar hname href hok0 hoksf hAg hR hrels hfo' hS hΓ hinj hinj' hev hxo

end EnfflashVerified

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **A kept `once` table means its switch**, in the direction of its obligation. -/
theorem kept_once_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {x : String} {iv : Efc.Interval} {t : Efc.Enf.Trigger} (htok : TOk (S := S) N t)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) ((Enf.Switch.once iv t).toFormula true)) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ zs.map N.var)
    (hzs : ∀ z ∈ zs, z ∈ (Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x))
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    {d0 d' : EF.TableDef} (hkind : KindOf sg letMap args false false false (.once iv t) (.table d0))
    (hname : d0.name = EF.san x)
    (sgn : Sign) (hsupp : sgn = .minus → EF.tableExact (.once iv t) = true ∧ EF.tableBinds args (.once iv t) = true)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.table p cols add rm))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hwin : ∀ p', u32 p = some p' → winOf ws p' = winNat d'.window)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) body := by
  obtain ⟨hrm0, -, hw0, hcolsd, hta⟩ := hkind
  simp only [Bool.false_eq_true, if_false] at hta
  cases sgn with
  | plus =>
    exact kept_once_switch_plus S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hb hdisj hta hrm0
      hw0 hcolsd hname href hok0 hoksf hAg hR hd hdef hS hτ hτA hwin hΓ hinj hinj' hev
  | minus =>
    obtain ⟨hx, hbinds⟩ := hsupp rfl
    simp only [EF.tableExact, Bool.and_eq_true] at hx
    exact kept_once_switch_minus S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hb hzs hta hrm0
      hx.1 hx.2 hbinds hφf hw0 hcolsd hname href hok0 hoksf hAg hR hd hdef hS hτ hτA hwin hΓ hinj hinj' hev hxo

/-- **A kept `since` table means its switch**, in the direction of its obligation. -/
theorem kept_since_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {held : Bool}
    {x : String} {iv : Efc.Interval} {lt rt : Efc.Enf.Trigger}
    (hltok : TOk (S := S) N lt) (hrtok : TOk (S := S) N rt)
    (hresl : ∀ n ∈ Efc.fNames (lt.toFormula false), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (hresr : ∀ n ∈ Efc.fNames (rt.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {body : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) ((Enf.Switch.since iv lt rt).toFormula true)) = some body)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ zs.map N.var)
    (hzs : ∀ z ∈ zs, z ∈ (Efc.fv (rt.toFormula true)).filter (fun x => !(args.map (·.1)).contains x))
    {φn φr : UFormula S.voc} (hφn : formula N (EF.simplifyNeg lt.filter) = some φn)
    (hφr : formula N rt.filter = some φr)
    {d0 d' : EF.TableDef} (hkind : KindOf sg letMap args false held false (.since iv lt rt) (.table d0))
    (hname : d0.name = EF.san x)
    (sgn : Sign) (hsupp : sgn = .minus → EF.tableExact (.since iv lt rt) = true ∧
      EF.tableBinds args (.since iv lt rt) = true)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) (hdef : DefOf s0 sf (.table d') (.table p cols add rm))
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hSr : ∀ rm', d'.remove = some rm' → ∀ i, SameAt M σA σP i (EF.clauseNames rm'))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hwin : ∀ p', u32 p = some p' → winOf ws p' = winNat d'.window)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) body := by
  obtain ⟨-, hw0, hvars, hgvars, hcolsd, hwf, hex, ⟨rm0, htl, hrm0⟩, hta⟩ := hkind
  cases sgn with
  | plus =>
    exact kept_since_switch_plus S table hok hA hp hk stable hflow hm hAr hN hC hσ hltok hrtok hresl hresr hb hdisj
      hvars hgvars hwf hex htl hφn hrm0 hta hw0 hcolsd hname href hok0 hoksf hAg hR hd hdef hS hSr hτ hτA hwin
      hΓ hinj hinj' hev
  | minus =>
    obtain ⟨hx, hbinds⟩ := hsupp rfl
    simp only [EF.tableExact, EF.tableBinds, Bool.and_eq_true] at hx hbinds
    exact kept_since_switch_minus S table hok hA hp hk stable hflow hm hAr hN hC hσ hltok hrtok hresl hresr hb hzs
      hvars hgvars htl hφn hrm0 hta hx.1 hx.2 hbinds hφr hw0 hcolsd hname href hok0 hoksf hAg hR hd hdef hS hSr
      hτ hτA hwin hΓ hinj hinj' hev hxo

end EnfflashVerified
