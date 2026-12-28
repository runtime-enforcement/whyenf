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
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} [Vals V]

theorem teTs_append {S : EnfflashCore.Sem V} (M : EFNames V) :
    ∀ (a b : List EF.TE), teTs (S := S) M (a ++ b) = teTs M a ++ teTs M b
  | [], _ => rfl
  | t :: a, b => by simp only [List.cons_append, teTs, teTs_append M a b]

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds) (hm : Efc.Check.meaningOk l = true)
include hok hA hp hk hm

/-- **The excuse of a deferred `◇_I ψ` is sound**: where it applies at the deadline, `◇_I ψ`
    held at `j`. -/
theorem ex_delay {M : EFNames V} {N : Names Efc.TVar V} (hC : Compat M N) (hN : DomOk N) (hid : IdentVar N)
    {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
    {hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)}
    {σA σP : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {n t j b : ℕ} (ht : t = Trace.τI _ Cau Sup hρ hall j + b)
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf) (hso : sf.orders = s0.orders)
    (hrel : ∀ n, ordE sf (M.rel n) = sf.orders.find n) (hcmp : ∀ op, ordE sf (M.cmp op) = none)
    (hR : Reord M s0.orders σP (Trace.OS _ Cau Sup hρ hall))
    {e : ℕ} {env used : List String} {h : Enf.Held}
    (hexc : ∀ cs, l.prog.excuses[e]? = some cs → ExcusesIn s0 sf env used (.not (if h.marker then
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
        ∃ wn : ℕ, winOf ws (M.rel (EF.san h.name)) = some (0, some wn) ∧ (wn : ℤ) = hi.minSeconds - lo.minSeconds)
    (htpA : ∀ i ev, ev.1 = M.rel "_tp" → (ev ∈ σA.D i ↔ ev ∈ σP.D i))
    (htpP : ∀ i r, r ∈ Mean.rowsAt σP i (M.rel "_tp") → r ∈ Mean.rowsAt (Trace.OS _ Cau Sup hρ hall) i (M.rel "_tp"))
    (htp : ∀ k, ∀ r ∈ Mean.rowsAt (Trace.OS _ Cau Sup hρ hall) k (M.rel "_tp"), r = [tpv (Trace.plI _ Cau Sup hρ hall k)])
    (hge : ∀ a' b', Trace.τI _ Cau Sup hρ hall a' = Trace.τI _ Cau Sup hρ hall b' →
      [tpv (Trace.plI _ Cau Sup hρ hall a'), tpv (Trace.plI _ Cau Sup hρ hall b')] ∈ Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t
      (M.cmp .ge) → b' ≤ a')
    {E : Draft.Val S.voc} (hstart : h.marker = true → E (M.var "_start") = some (tpv (Trace.plI _ Cau Sup hρ hall j)))
    (hb : ∀ cs, l.prog.excuses[e]? = some cs → ∀ c ∈ cs, ∀ ec, liftClause c = some ec → Bound S {x | E x ≠ none} ec)
    {cb : Efc.Span} {i0 i : Efc.Interval} (hi : i = Enf.setB cb i0) {I : Draft.Interval} (hI : interval i0 = some I)
    (hdl : delayOf i = some (b : Int)) {g : Enf.TF}
    (hokh : Enf.heldOk ctx m ctx.held i g (some h) = true) (hgok : Ok (S := S) N g)
    {φg ψ : UFormula S.voc} (hg : formula N g = some φg) (hψ : ∀ σ v j, φg.sat σ v j ↔ ψ.sat σ v j)
    {SX : Draft.Str S.voc} (hSXτ : SX.τ = (Trace.OS _ Cau Sup hρ hall).τ)
    (hSX : ∀ v k, ψ.sat σA v k → ψ.sat SX v k) (hfv : ∀ x ∈ φg.fv, (E x).isSome)
    (happ : (readback S l prog kinds ws tpv).applies e
      (Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t) E) :
    (Draft.Formula.«until» I .top ψ).sat SX E.tot j := by
  obtain ⟨u, hu, hge', j', -, hle, hhi, v', hv', hs⟩ :=
    excuse_row S table hok hA hp hk hm hok0 hoksf hAg hso hrel hcmp hexc hord hd hb happ
  rw [teTs_append, List.map_append, teTs_map hC] at hv'
  have hτ : SX.τ = Trace.τI _ Cau Sup hρ hall := hSXτ
  have hmono : Monotone SX.τ := by rw [hτ]; exact Trace.τI_mono _ Cau Sup hρ hall
  have hcore := held_ev_core hN hid hi hI hdl hokh hgok hg hψ hmono hSX (j := j) (t := t)
    (by rw [hτ]; exact ht) rfl (fun ld hld hn lo hi' tr hsw => by
      obtain ⟨d0, d', n0, n0', φ, hex, hwf, hφ, href, ⟨add₀, hin, hla⟩, hS, ⟨cols, hcols, hxs⟩, hcol0,
        wn, hwn, hwnz⟩ := hheld ld hld hn lo hi' tr hsw
      obtain ⟨w, hTS, ds, hdsf', hev⟩ := held_tab_row hC hσ hex hwf hφ h.marker href hok0 hoksf hAg hR hin hla
        hS hcols hxs hcol0 htpA htpP htp hv' hs
      -- the two splits of the row agree
      obtain ⟨hd1, hd2⟩ := List.append_inj' hdsf' (by cases h.marker <;> rfl)
      rw [← hd1] at hev
      refine ⟨j', by rw [hτ]; exact hle, ?_, ?_, w, hTS, hev⟩
      · have : t - Trace.τI _ Cau Sup hρ hall j' ≤ wn := (hhi _ hwn).2 _ rfl
        rw [hτ]; omega
      · intro hmk hjt
        have hrow' := pred_unord_none (hcmp .ge) (hge' hmk)
        rw [← rowsAt_ptStr] at hrow'
        rw [hmk] at hd2
        simp only [if_true, teTs, teT, List.map_cons, List.map_nil, Term.eval, List.cons.injEq, and_true] at hd2
        simp only [teT, List.map_cons, List.map_nil, Term.eval] at hrow'
        rw [hd2, hu _ _ (hstart hmk)] at hrow'
        exact hge _ _ (by rw [← hτ]; exact hjt) hrow')
  obtain ⟨k, hk, hIk, hψk, -⟩ := hcore
  refine ⟨k, hk, hIk, (hψ SX E.tot k).1 ((Mean.sat_congr φg SX u E.tot k fun x hx => ?_).1 ((hψ SX u k).2 hψk)),
    fun _ _ _ => trivial⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hfv x hx)
  simp only [Draft.Val.tot, hd, hu x d hd, Option.getD_some]

end

end EnfflashVerified
