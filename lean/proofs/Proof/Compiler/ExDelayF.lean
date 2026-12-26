/-
  `exDelay` on the program read back (`ex_delay`): where the excuse of a duty `◇_I ψ` deferred
  to `τⱼ + b` (the filter of its held let, loaded) applies at the deadline, `◇_I ψ` held at `j`
  on `SX`. Parts A (the row of the held table), E (its trigger) and D (the held let's meaning
  and the time arithmetic).
-/
import Proof.Compiler.ExDelayA
import Proof.Compiler.ExDelayD
import Proof.Compiler.ExDelayE

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Paper Efc LoadProof

variable {V : Type} [Vals V]

theorem teTs_append {S : EnfflashCore.Sem V} (M : EFNames V) :
    ∀ (a b : List EF.TE), teTs (S := S) M (a ++ b) = teTs M a ++ teTs M b
  | [], _ => rfl
  | t :: a, b => by simp only [List.cons_append, teTs, teTs_append M a b]

theorem evalList_append_some {Voc : Vocabulary} {u : Val Voc} :
    ∀ {a b : List (Paper.Term Voc)} {ds : List Voc.𝔻}, Term.evalList u (a ++ b) = some ds →
      ∃ d1 d2, ds = d1 ++ d2 ∧ Term.evalList u a = some d1 ∧ Term.evalList u b = some d2
  | [], b, ds, h => ⟨[], ds, rfl, rfl, h⟩
  | t :: a, b, ds, h => by
    simp only [List.cons_append, Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, hd, es, hes, rfl⟩ := h
    obtain ⟨d1, d2, rfl, h1, h2⟩ := evalList_append_some hes
    refine ⟨d :: d1, d2, rfl, ?_, h2⟩
    simp only [Term.evalList, hd, h1]; rfl

theorem evalList_length' {Voc : Vocabulary} {u : Val Voc} :
    ∀ {a : List (Paper.Term Voc)} {ds : List Voc.𝔻}, Term.evalList u a = some ds → ds.length = a.length
  | [], ds, h => by simp only [Term.evalList, Option.some.injEq] at h; subst h; rfl
  | t :: a, ds, h => by
    simp only [Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, -, es, hes, rfl⟩ := h
    simp [evalList_length' hes]

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds) (hm : Efc.Check.meaningOk l = true)
include hok hA hp hk hm

/-- **The excuse of a deferred `◇_I ψ` is sound**: where it applies at the deadline, `◇_I ψ`
    held at `j`. -/
theorem ex_delay {M : EFNames V} {N : Names Efc.TVar V} (hC : Compat M N) (hN : DomOk N) (hid : IdentVar N)
    {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
    {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (Trace.τI _ Cau Sup hρ hall) (Trace.DI _ Cau Sup hρ hall)
      (Trace.CI _ Cau Sup hρ hall) (Trace.NI _ Cau Sup hρ hall))
    {σA σP : Paper.Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {n t j b : ℕ} (ht : t = Trace.τI _ Cau Sup hρ hall j + b)
    (harT : ∀ p r, r ∈ Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t p →
      r.length = S.voc.ι p)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf) (hso : sf.orders = s0.orders)
    (hrel : ∀ n, ordE sf (M.rel n) = sf.orders.find n) (hcmp : ∀ op, ordE sf (M.cmp op) = none)
    (hR : Reord M s0.orders σP (Trace.OS _ Cau Sup hρ hall))
    {e : ℕ} {env : List String} {h : Enf.Held}
    (hexc : ∀ cs, l.prog.excuses[e]? = some cs → ExcusesIn s0 sf env (.not (if h.marker then
      .and (.lookup (EF.san h.name) (h.args.map EF.termToEf ++ [.var "_held"])) (.cmp (.var "_held") .ge (.var "_start"))
      else .lookup (EF.san h.name) (h.args.map EF.termToEf))) cs)
    (hord : sf.orders.find (EF.san h.name) = none)
    {xs : alloc.vec.Vec U32} {a : eval.Clause V} {r : Option (eval.Clause V)}
    (hd : engine.Def.Table (M.rel (EF.san h.name)) xs a r ∈ prog.defs.val)
    {ctx : Enf.Ctx} {m : Enf.LetMap}
    (hheld : ∀ ld ∈ ctx.held, ld.name = h.name → ∀ (lo hi : Efc.Span) (tr : Enf.Trigger),
      ld.switchPos = some (.once (.B lo hi) tr) →
      ∃ (d0 d' : EF.TableDef) (n0 n0' : ℕ) (φ : UFormula S.voc),
        (EF.exactTriggerToClause tr).run n0 = .ok (d0.add, n0') ∧ EF.filterWeaker false tr.filter = true ∧
        formula N tr.filter = some φ ∧
        ItemRef M σA (.table (if h.marker then EF.markHeld d0 else d0)) (.table d') ∧
        (∃ add₀, LoadedIn s0 sf d'.add [] add₀ ∧ liftClause add₀ = some a) ∧
        (∀ i, SameAt M σA σP i (EF.clauseNames d'.add)) ∧
        (∃ cols, ColsIs sf (d'.columns.map (·.1)) cols ∧ List.Forall₂ (fun k y => u32 k = some y) cols xs.val) ∧
        d0.columns = ld.args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)) ∧
        ∃ wn : ℕ, (winOf ws (M.rel (EF.san h.name))).2 = (wn : ℕ∞) ∧ (wn : ℤ) = hi.minSeconds - lo.minSeconds)
    (htpA : ∀ i ev, ev.e = M.rel "_tp" → (ev ∈ σA.D i ↔ ev ∈ σP.D i))
    (htpP : ∀ i r, r ∈ Mean.rowsAt σP i (M.rel "_tp") → r ∈ Mean.rowsAt (Trace.OS _ Cau Sup hρ hall) i (M.rel "_tp"))
    (htp : ∀ k, ∀ r ∈ Mean.rowsAt (Trace.OS _ Cau Sup hρ hall) k (M.rel "_tp"), r = [tpv (Trace.plI _ Cau Sup hρ hall k)])
    (hge : ∀ a' b', Trace.τI _ Cau Sup hρ hall a' = Trace.τI _ Cau Sup hρ hall b' →
      [tpv (Trace.plI _ Cau Sup hρ hall a'), tpv (Trace.plI _ Cau Sup hρ hall b')] ∈ Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t
      (M.cmp .ge) → b' ≤ a')
    {E : Paper.Val S.voc} (hstart : h.marker = true → E (M.var "_start") = some (tpv (Trace.plI _ Cau Sup hρ hall j)))
    {cb : Efc.Span} {i0 i : Efc.Interval} (hi : i = Enf.setB cb i0) {I : Paper.Interval} (hI : interval i0 = some I)
    (hdl : delayOf i = some (b : Int)) {g : Enf.TF}
    (hokh : Enf.heldOk ctx m ctx.held i g (some h) = true) (hgok : Ok (S := S) N g)
    {φg ψ : UFormula S.voc} (hg : formula N g = some φg) (hψ : ∀ σ v j, φg.sat σ v j ↔ ψ.sat σ v j)
    {SX : Paper.Str S.voc.toSignature} (hSXτ : SX.τ = (Trace.OS _ Cau Sup hρ hall).τ)
    (hSX : ∀ v k, ψ.sat σA v k → ψ.sat SX v k) (hfv : ∀ x ∈ φg.fv, (E x).isSome)
    (happ : (readback S l prog kinds ws tpv).applies e
      (Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t) E) :
    (UFormula.«until» I .top ψ).sat SX E j := by
  obtain ⟨u, hu, dsf, hdsf, hge', j', -, hle, -, hhi, v', hv', hs⟩ :=
    excuse_row S table hok hA hp hk hm hAr harT hok0 hoksf hAg hso hrel hcmp hexc hord hd happ
  rw [teTs_append] at hdsf
  obtain ⟨d1, d2, rfl, h1, h2⟩ := evalList_append_some hdsf
  rw [teTs_map hC] at h1
  have hτ : SX.τ = Trace.τI _ Cau Sup hρ hall := hSXτ
  have hmono : Monotone SX.τ := by rw [hτ]; exact Trace.τI_mono _ Cau Sup hρ hall
  have hcore := held_ev_core hN hid hi hI hdl hokh hgok hg hψ hmono hSX (j := j) (t := t)
    (by rw [hτ]; exact ht) h1 (fun ld hld hn lo hi' tr hsw => by
      obtain ⟨d0, d', n0, n0', φ, hex, hwf, hφ, href, ⟨add₀, hin, hla⟩, hS, ⟨cols, hcols, hxs⟩, hcol0,
        wn, hwn, hwnz⟩ := hheld ld hld hn lo hi' tr hsw
      obtain ⟨w, hTS, ds, hdsf', hev⟩ := held_tab_row hC hσ hex hwf hφ h.marker href hok0 hoksf hAg hR hin hla
        hS hcols hxs hcol0 htpA htpP htp hv' hs
      -- the two splits of the row agree
      have hl2 : d2.length = (if h.marker then [tpv (Trace.plI _ Cau Sup hρ hall j')] else []).length := by
        rw [evalList_length' h2]; cases h.marker <;> rfl
      obtain ⟨rfl, hd2⟩ := List.append_inj' hdsf' hl2
      refine ⟨j', by rw [hτ]; exact hle, ?_, ?_, w, hTS, hev⟩
      · rw [hwn] at hhi
        have : t - Trace.τI _ Cau Sup hρ hall j' ≤ wn := by exact_mod_cast hhi
        rw [hτ]; omega
      · intro hmk hjt
        have hge'' := hge' hmk
        obtain ⟨ds', hds', hrow'⟩ := pred_unord_none (hcmp .ge) hge''
        rw [← rowsAt_ptStr harT] at hrow'
        rw [hmk] at hd2
        simp only [if_true] at hd2
        subst hd2
        simp only [if_true, hmk, teTs, teT, Term.evalList, Term.eval, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
        obtain ⟨x, hx, _, rfl, hxe⟩ := h2
        simp only [List.cons.injEq, and_true] at hxe
        subst hxe
        have hst := hu _ _ (hstart hmk)
        simp only [teT, Term.evalList, Term.eval, hx, hst, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at hds'
        subst hds'
        exact hge _ _ (by rw [← hτ]; exact hjt) hrow')
  obtain ⟨k, hk, hIk, hψk, -⟩ := hcore
  refine ⟨k, hk, hIk, (hψ SX E k).1 ((Mean.sat_congr φg SX u E k fun x hx => ?_).1 ((hψ SX u k).2 hψk)),
    fun _ _ _ => trivial⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hfv x hx)
  rw [hd, hu x d hd]

end

end EnfflashVerified
