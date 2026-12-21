/-
  The rules hold over a run: for a program that passes the check, at every time-point that
  a run of the semantics on the program read back commits, every rule of a section that takes
  effect at once has done its effects, and no suppressed event is caused.
-/
import Proof.RulesBack
import Proof.Trace

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Trace

variable {R : Type} (S : Sem V) (cells : R → List V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

/-- **Over a run, the rules hold at every committed time-point.** -/
theorem readback_run_keeps (hr : Efc.Check.ruleOk l = true) (steps : List (Step R))
    (hsteps : StepsOk (setupOf S cells l prog kinds ws) 0 steps) {out : Output V}
    (hrun : runSpec (setupOf S cells l prog kinds ws) (readback S l prog kinds ws) ⟨fun _ => ∅, ∅⟩ 0 steps =
      some out) :
    ∃ tps : List (TP S.voc), out.filterMap id = tps.map (fun t => (t.C, t.N)) ∧ Monotone (τs tps) ∧
      ∀ i t, tps[i]? = some t →
        (∀ r ∈ (readback S l prog kinds ws).prog.items,
          (∃ sec ∈ (readback S l prog kinds ws).prog.sections, r ∈ sec.2) →
            Keep.Holds (readback S l prog kinds ws) t.last
              (Mean.tabs (readback S l prog kinds ws) (τs tps) (Ds tps) (Cs tps) (Ns tps) i)
              (τs tps i) (Ds tps i) (t.Ω', Cs tps i, Ns tps i) r) ∧
        ∀ e ∈ Ns tps i, e ∉ Cs tps i := by
  obtain ⟨tps, hc, ho⟩ := runSpec_chain _ _ steps 0 0 _ out hsteps hrun
  refine ⟨tps, ho, τs_mono _ hc, fun i t ht => ?_⟩
  have hk' := chain_keeps (readback S l prog kinds ws)
    (fun last T τ D x => (∀ r ∈ (readback S l prog kinds ws).prog.items,
      (∃ sec ∈ (readback S l prog kinds ws).prog.sections, r ∈ sec.2) →
        Keep.Holds (readback S l prog kinds ws) last T τ D x r) ∧ ∀ e ∈ x.2.2, e ∉ x.2.1)
    (fun last len T Ω τ D O s' C N hO hΩ h =>
      let k := readback_keeps S table hok hA hp hk hr last len T Ω τ D O hO hΩ h
      ⟨⟨k.1, k.2.1⟩, k.2.2⟩) hc (fun _ h => h.elim) t (List.mem_of_getElem? ht)
  obtain ⟨hT, _⟩ := chain_tabs _ hc i t ht
  obtain ⟨e1, e2, e3, e4⟩ := seqs_of ht
  rw [hT, ← e1, ← e2, ← e3, ← e4] at hk'
  exact hk'

end EnfflashVerified
