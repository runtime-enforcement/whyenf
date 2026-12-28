/-
  The rules hold over a run: for a program that passes the check, at every time-point that
  a run of the semantics on the program read back commits, every rule of a section that takes
  effect at once has done its effects, and no suppressed event is caused.
-/
import Proof.RulesBack
import Proof.Trace
import Proof.EnfLimit

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Trace
open EnfflashVerified.EfNew (Trace runA proLoop proRange iter)

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) (cells : R → List V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

/-- **Over a run, the rules hold at every committed time-point.** -/
theorem readback_run_keeps (hr : Efc.Check.ruleOk l = true) (steps : List (Step R))
    (hsteps : StepsOk (setupOf S cells l prog kinds ws) 0 steps) {out : Output V}
    (hrun : runSpec (setupOf S cells l prog kinds ws) (readback S l prog kinds ws tpv) ⟨fun _ => ∅, ∅⟩ 0 steps =
      some out) :
    ∃ tps : List (TP S.voc), out.filterMap id = tps.map (fun t => (t.C, t.N)) ∧ Monotone (τs tps) ∧
      ∀ i t, tps[i]? = some t →
        (∀ r ∈ (readback S l prog kinds ws tpv).prog.items,
          (∃ sec ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), r ∈ sec.2) →
            Keep.Holds (readback S l prog kinds ws tpv) t.last
              (Mean.tabs (readback S l prog kinds ws tpv) (τs tps) (Ds tps) (Cs tps) (Ns tps) i)
              (τs tps i) (Ds tps i) (t.Ω', Cs tps i, Ns tps i) r) ∧
        ∀ e ∈ Ns tps i, e ∉ Cs tps i := by
  obtain ⟨tps, hc, ho⟩ := runSpec_chain _ _ steps 0 0 _ out hsteps hrun
  refine ⟨tps, ho, τs_mono _ hc, fun i t ht => ?_⟩
  have hk' := chain_keeps (readback S l prog kinds ws tpv)
    (fun last _ T τ D x => (∀ r ∈ (readback S l prog kinds ws tpv).prog.items,
      (∃ sec ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), r ∈ sec.2) →
        Keep.Holds (readback S l prog kinds ws tpv) last T τ D x r) ∧ ∀ e ∈ x.2.2, e ∉ x.2.1)
    (fun last len T Ω τ D O s' C N hO hΩ h =>
      let k := readback_keeps S table hok hA hp hk hr last len T Ω τ D O hO hΩ h
      ⟨⟨k.1, k.2.1⟩, k.2.2⟩) hc (fun _ h => h.elim) t (List.mem_of_getElem? ht)
  obtain ⟨hT, _⟩ := chain_tabs _ hc i t ht
  obtain ⟨e1, e2, e3, e4⟩ := seqs_of ht
  rw [hT, ← e1, ← e2, ← e3, ← e4] at hk'
  exact hk'

/-- **On Algorithm 1 with the program read back, the rules hold at every time-point** of a
    run on an infinite input that never fails. -/
theorem readback_enf_keeps (hr : Efc.Check.ruleOk l = true) (Cau Sup : Set U32)
    {ρ : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ))
    (j : ℕ) :
    let X := readback S l prog kinds ws tpv
    let t := (tpAt X Cau Sup hρ hall j).1
    (∀ r ∈ X.prog.items, (∃ sec ∈ (Draft.sections X.prog.items none), r ∈ sec.2) →
      Keep.Holds X t.last
        (Mean.tabs X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall) (NI X Cau Sup hρ hall) j)
        (τI X Cau Sup hρ hall j) (DI X Cau Sup hρ hall j) (t.Ω', CI X Cau Sup hρ hall j, NI X Cau Sup hρ hall j) r) ∧
      (∀ e ∈ NI X Cau Sup hρ hall j, e ∉ CI X Cau Sup hρ hall j) := by
  intro X t
  have hk' := chain_keeps X
    (fun last _ T τ D x => (∀ r ∈ X.prog.items, (∃ sec ∈ (Draft.sections X.prog.items none), r ∈ sec.2) →
        Keep.Holds X last T τ D x r) ∧ ∀ e ∈ x.2.2, e ∉ x.2.1)
    (fun last len T Ω τ D O s' C N hO hΩ h =>
      let k := readback_keeps S table hok hA hp hk hr last len T Ω τ D O hO hΩ h
      ⟨⟨k.1, k.2.1⟩, k.2.2⟩) (chain_W X Cau Sup hρ hall (j + 1)) (fun _ h => h.elim) t
    (List.mem_of_getElem? (get_W X Cau Sup hρ hall (j + 1) j (by omega)))
  rw [(tabs_at X Cau Sup hρ hall j).1] at hk'
  exact hk'

/-- **On Algorithm 1 with the program read back, the rules record their duties at every
    time-point** of a run on an infinite input that never fails: for every valuation of its
    trigger, a rule that does not take effect at once has its duty. -/
theorem readback_enf_dholds (hr : Efc.Check.ruleOk l = true) (Cau Sup : Set U32)
    {ρ : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ))
    (j : ℕ) :
    let X := readback S l prog kinds ws tpv
    let t := (tpAt X Cau Sup hρ hall j).1
    ∀ r ∈ X.prog.items, (∃ sec ∈ (Draft.sections X.prog.items none), r ∈ sec.2) →
      Keep.DHolds X t.last j
        (Mean.tabs X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall) (NI X Cau Sup hρ hall) j)
        (τI X Cau Sup hρ hall j) (DI X Cau Sup hρ hall j) (t.Ω', CI X Cau Sup hρ hall j, NI X Cau Sup hρ hall j) r := by
  intro X t
  have R := rulePasses hr
  have hk' := chain_keeps X
    (fun last len T τ D x => ∀ r ∈ X.prog.items, (∃ sec ∈ (Draft.sections X.prog.items none), r ∈ sec.2) →
        Keep.DHolds X last len T τ D x r)
    (fun last len T Ω τ D O s' C N hO hΩ h =>
      ⟨Keep.saturate_dholds X last len T Ω τ D O (Erule S l) (depPN_all S table hok hA hp hk R.ordered)
        (order_back S (sections_corr S hp) R.ordered) h,
        (readback_keeps S table hok hA hp hk hr last len T Ω τ D O hO hΩ h).2.2⟩)
    (chain_W X Cau Sup hρ hall (j + 1)) (fun _ h => h.elim) t
    (List.mem_of_getElem? (get_W X Cau Sup hρ hall (j + 1) j (by omega)))
  rw [(tabs_at X Cau Sup hρ hall j).1, (tabs_at X Cau Sup hρ hall j).2] at hk'
  exact hk'

end EnfflashVerified
