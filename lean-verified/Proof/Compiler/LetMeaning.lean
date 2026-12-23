/-
  **A `.now` let of the compiler's items means its switch**, whether the program keeps it
  (`kept_now_means`) or compression drops it (`dropped_now_switch_means`; dropped lets are
  plain, `droppedPlain`): `now_let_switch_means`.
-/
import Proof.Compiler.KeptNow
import Proof.Compiler.DroppedMeans
import Proof.Compiler.NowBody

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
    (hB : ex = false → ∃ n n', (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n') ∧ n' ≤ B)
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
        ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) ∨
      (d0.isFilter = false ∧ ∀ i, RowsOut M σA i d0 ∧ RowsIn M σA i d0))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hxo : ∀ o ∈ Γ, N.ev x ≠ o.2.1) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev x) (args.map fun a => N.var a.1) body := by
  rcases hplace with ⟨d', href, hload, hS⟩ | ⟨hnf, hrows⟩
  · exact kept_now_means S table hok hA hp hk stable hflow hm hAr hN hC hσ hF htok hres hb hdisj hφf hφ hkind
      hname hB sgn hsupp hexc href hok0 hoksf hAg hR hrels hload hS hΓ hinj hinj' hev hxo
  · rcases hkind with ⟨-, -, -, hif, -⟩ | ⟨hff, hpa, hpar, hexf, -⟩
    · rw [hnf] at hif; cases hif
    cases ex with
    | true => rw [hexf rfl] at hnf; cases hnf
    | false =>
      obtain ⟨n0, n0', hsn0, hB0⟩ := hB rfl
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
    (hB : ex = false → ∃ n n', (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n') ∧ n' ≤ B)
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
        ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause)) ∨
      (d0.isFilter = false ∧ ∀ i, RowsOut M σA i d0 ∧ RowsIn M σA i d0))
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hev : ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = N.ev x →
      (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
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
    hkind hname hB sgn hsupp hexc hok0 hoksf hAg hR hrels hplace hΓ hinj hinj' hev hxo
  cases sgn with
  | plus => exact now_switch_body_plus hN hf hokf hn hb hfvb hdisjb dd hsw
  | minus => exact now_switch_body_minus hN hf hokf hn hb hdisj (hsupp rfl).1 hid dd hsw

end EnfflashVerified
