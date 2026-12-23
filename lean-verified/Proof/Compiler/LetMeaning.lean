/-
  **A `.now` let of the compiler's items means its switch**, whether the program keeps it
  (`kept_now_means`) or compression drops it (`dropped_now_switch_means`; dropped lets are
  plain, `droppedPlain`): `now_let_switch_means`.
-/
import Proof.Compiler.KeptNow
import Proof.Compiler.DroppedMeans
import Proof.Compiler.NowBody
import Proof.Compiler.SinceBody

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names Efc.TVar V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

theorem now_let_switch_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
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
    {ff held ex : Bool} {d0 : EF.LetDef} (hkind : KindOf sg letMap args ff held ex (.now t) (.let_ d0))
    (hname : d0.name = EF.san x)
    (hB : ff = false → ex = false → ∃ n n', (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n') ∧ n' ≤ B)
    (sgn : Sign)
    (hsupp : sgn = .minus → EF.switchBinds args t = true ∧
      (ff = false → EF.filterWeaker false t.filter = true ∧
        (t.guards.all (·.all EF.exactGuard) = true ∨ ex = true)) ∧
      (ff = true → EF.filterWeaker false (EF.triggerFormula t) = true))
    (hexc : ex = true → sgn = .minus)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList)
    (hplace : (∃ d', ItemRef M σA (.let_ d0) (.let_ d') ∧
        ((∃ cd ∈ l.prog.defs, DefOf s0 sf (.let_ d') cd) ∨ FilterOf s0 sf (.let_ d')) ∧
        (∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) ∧
        ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
          (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i)) ∨
      (d0.isFilter = false ∧ ∀ i, RowsOut M σA i d0 ∧ RowsIn M σA i d0))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) body := by
  rcases hplace with ⟨d', href, hload, hS, hev⟩ | ⟨hnf, hrows⟩
  · exact kept_now_means S table hok hA hp hk stable hflow hm hAr hN hC hσ hF htok hres hb hdisj hφf hφ hkind
      hname hB sgn hsupp hexc href hok0 hoksf hAg hR hrels hload hS hΓ hinj hinj' hev hxo
  · rcases hkind with ⟨-, -, -, hif, -⟩ | ⟨hff, hpa, hpar, hexf, -⟩
    · rw [hnf] at hif; cases hif
    cases ex with
    | true => rw [hexf rfl] at hnf; cases hnf
    | false =>
      obtain ⟨n0, n0', hsn0, hB0⟩ := hB hff rfl
      refine dropped_now_switch_means hN hC hσ hF htok hres hb hdisj hsn0 hB0 hpa hpar hname
        (fun i => (hrows i).2) (fun i => (hrows i).1) hΓ hinj hinj' hxo sgn ?_ hφf
      intro hs
      obtain ⟨hbinds, hwf, -⟩ := hsupp hs
      obtain ⟨h1, h2⟩ := hwf hff
      exact ⟨h1, h2.resolve_right (by simp), hbinds⟩

/-- **A `.now` let of the compiler's items means its body** (`now_let_switch_means`, then
    `now_switch_body_plus`/`_minus`), where its switch `t` is its body's normalized trigger. -/
theorem now_let_body_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {x : String} {t : Efc.Enf.Trigger}
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    {args : List (Efc.TVar × Option Efc.Ty)}
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    -- the body
    {fb : Enf.TF} {Bd : UFormula S.voc} (hf : formula N fb = some Bd) (hokf : Ok (S := S) N (Enf.stripExists fb))
    {ctx : Enf.Ctx} {mm : Enf.LetMap} {vars : Option (List Efc.TVar)}
    (hn : Enf.normalizeTrigger ctx mm vars (Enf.Trigger.make (Enf.stripExists fb)) true = .possible [t])
    (hfvb : Bd.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists fb).1.map N.var)
    (dd : S.voc.𝔻)
    {ff held ex : Bool} {d0 : EF.LetDef} (hkind : KindOf sg letMap args ff held ex (.now t) (.let_ d0))
    (hname : d0.name = EF.san x)
    (hB : ff = false → ex = false → ∃ n n', (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n') ∧ n' ≤ B)
    (sgn : Sign)
    (hsupp : sgn = .minus → EF.switchBinds args t = true ∧
      (ff = false → EF.filterWeaker false t.filter = true ∧
        (t.guards.all (·.all EF.exactGuard) = true ∨ ex = true)) ∧
      (ff = true → EF.filterWeaker false (EF.triggerFormula t) = true))
    (hexc : ex = true → sgn = .minus)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList)
    (hplace : (∃ d', ItemRef M σA (.let_ d0) (.let_ d') ∧
        ((∃ cd ∈ l.prog.defs, DefOf s0 sf (.let_ d') cd) ∨ FilterOf s0 sf (.let_ d')) ∧
        (∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) ∧
        ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
          (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i)) ∨
      (d0.isFilter = false ∧ ∀ i, RowsOut M σA i d0 ∧ RowsIn M σA i d0))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) Bd := by
  have hok0' : TOk (S := S) N (Enf.Trigger.make (Enf.stripExists fb)) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htok, -⟩ := normalize_iff hN hok0' hn
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨bsw, hb, -⟩ := existsFold_sat (S := S) (N := N)
    ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)) _ hβ
  obtain ⟨φf, hφf⟩ := htok.2.2
  obtain ⟨φ, hφ⟩ : ∃ φ, formula (S := S) N (EF.triggerFormula t) = some φ := (trig_ok htok).1.2
  have hsw := now_let_switch_means S table hok hA hp hk stable hflow hm hAr hN hC hσ hF htok hres hb hdisj hφf hφ
    hkind hname hB sgn hsupp hexc hok0 hoksf hAg hR hrels hplace hΓ hinj hinj' hxo
  cases sgn with
  | plus => exact now_switch_body_plus hN hf hokf hn hb hfvb hdisjb dd hsw
  | minus => exact now_switch_body_minus hN hf hokf hn hb hdisj (hsupp rfl).1 hid dd hsw

/-- **A `once` table means its body** (`kept_once_means`, then `once_switch_body_*`), where its
    switch is replayed from the body `fb` (`rebuildTable_once`). -/
theorem once_let_body_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {x : String} {iv : Efc.Interval}
    {args : List (Efc.TVar × Option Efc.Ty)}
    {fb : Enf.TF} {Bd : UFormula S.voc} (hf : formula N fb = some Bd)
    (hfvb : Bd.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists fb).1.map N.var)
    (dd : S.voc.𝔻) {ctx : Enf.Ctx} {mm : Enf.LetMap}
    {i0 : Efc.Interval} {f : Enf.TF} (hst : (Enf.stripExists fb).form = .once i0 f) (hokf : Ok (S := S) N f)
    {t : Efc.Enf.Trigger} (hn : Enf.normalizeTrigger ctx mm none (Enf.Trigger.make f) true = .possible [t])
    (hiv : iv = i0)
    (hres : ∀ n ∈ Efc.fNames (t.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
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
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) Bd := by
  subst hiv
  have hok0' : TOk (S := S) N (Enf.Trigger.make f) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htok, -⟩ := normalize_iff hN hok0' hn
  obtain ⟨φf, hφf⟩ := htok.2.2
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨φ0, hφ0, -⟩ := strip_sat_total (S := S) (N := N) fb hf
  obtain ⟨I, -, hI, -, -⟩ := strip_once hst hφ0
  have hβ2 : formula (S := S) N ((Enf.Switch.once iv t).toFormula true) = some (UFormula.once I β) := by
    simp [Enf.Switch.toFormula, Efc.Enf.mkF, formula, form, hI, hβ]
  obtain ⟨bsw, hb, -⟩ := existsFold_sat (S := S) (N := N)
    ((Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)) _ hβ2
  have hsw := kept_once_means S table hok hA hp hk stable hflow hm hAr hN hC hσ htok hres hb hdisj
    (fun z hz => hz) hφf hkind hname sgn hsupp href hok0 hoksf hAg hR hd hdef hS hτ hτA hwin hΓ hinj hinj' hev hxo
  cases sgn with
  | plus => exact once_switch_body_plus hN hf hst hokf hn hb hfvb hdisjb dd hsw
  | minus =>
    have hbinds := (hsupp rfl).2
    simp only [EF.tableBinds] at hbinds
    exact once_switch_body_minus hN hf hst hokf hn hb hdisj hbinds hid dd hsw

/-- **A `since` table means its body** (`kept_since_means`, then `since_switch_body_*`), where
    its switch is replayed from the body `fb` (`rebuildTable_since`). -/
theorem since_let_body_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk N) (hid : IdentVar N) (hC : Compat M N) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {x : String} {iv : Efc.Interval}
    {args : List (Efc.TVar × Option Efc.Ty)}
    {fb : Enf.TF} {Bd : UFormula S.voc} (hf : formula N fb = some Bd)
    (hfvb : Bd.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists fb).1.map N.var)
    (dd : S.voc.𝔻) {ctx : Enf.Ctx} {mm : Enf.LetMap}
    {sd : Side} {i0 : Efc.Interval} {f g : Enf.TF} (hst : (Enf.stripExists fb).form = .since sd i0 f g)
    (hokf : Ok (S := S) N f) (hokg : Ok (S := S) N g) {lt rt : Efc.Enf.Trigger}
    (hnl : Enf.normalizeTrigger ctx mm none (Enf.Trigger.make f) false = .possible [lt])
    (hnr : Enf.normalizeTrigger ctx mm none (Enf.Trigger.make g) true = .possible [rt])
    (hiv : iv = i0) {held : Bool}
    (hresl : ∀ n ∈ Efc.fNames (lt.toFormula false), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (hresr : ∀ n ∈ Efc.fNames (rt.toFormula true), !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (rt.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    (hlv : ∀ α : UFormula S.voc, formula N (lt.toFormula false) = some α → ∀ y ∈ α.fv, y ∈ args.map fun a => N.var a.1)
    {φn : UFormula S.voc} (hφn : formula N (EF.simplifyNeg lt.filter) = some φn)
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
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) Bd := by
  subst hiv
  have hokl : TOk (S := S) N (Enf.Trigger.make f) := ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  have hokr : TOk (S := S) N (Enf.Trigger.make g) := ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokg⟩
  obtain ⟨hltok, -⟩ := normalize_iff_false hN hokl hnl
  obtain ⟨hrtok, -⟩ := normalize_iff hN hokr hnr
  obtain ⟨φr, hφr⟩ := hrtok.2.2
  obtain ⟨φ0, hφ0, -⟩ := strip_sat_total (S := S) (N := N) fb hf
  obtain ⟨I, -, -, hI, -, -, -⟩ := strip_since hst hφ0
  obtain ⟨βl, hβl⟩ := (toF_ok (S := S) hN hltok false).1.2
  obtain ⟨βr, hβr⟩ := (toF_ok (S := S) hN hrtok true).1.2
  have hβ2 := since_switch_formula (S := S) (N := N) hI hβl hβr
  obtain ⟨bsw, hb, -⟩ := existsFold_sat (S := S) (N := N)
    ((Efc.fv (rt.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)) _ hβ2
  have hsw := kept_since_means S table hok hA hp hk stable hflow hm hAr hN hC hσ hltok hrtok hresl hresr hb hdisj
    (fun z hz => hz) hφn hφr hkind hname sgn hsupp href hok0 hoksf hAg hR hd hdef hS hSr hτ hτA hwin hΓ hinj hinj'
    hev hxo
  cases sgn with
  | plus => exact since_switch_body_plus hN hf hst hokf hokg hnl hnr hb hfvb hdisjb dd hsw
  | minus =>
    have hbinds := (hsupp rfl).2
    simp only [EF.tableBinds] at hbinds
    exact since_switch_body_minus hN hf hst hokf hokg hnl hnr hb hdisj hbinds hlv hid dd hsw

end EnfflashVerified
