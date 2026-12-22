/-
  The clauses of a let that `rebuildLet` rebuilds from a recipe with one part and no filter
  conjunct are the part's replayed clauses, renamed (`renCl`) and with the let's request first
  in each conjunction of guards (`addG`); `replay_sound` and `covers_fix` cover an alternative
  of the part's body by the renamed ones (`recipe_covers`).
-/
import Proof.Compiler.Checked
import Proof.Compiler.Replay2
import Proof.Compiler.LetTrigger

namespace EnfflashVerified
open Paper Efc Logic

theorem guardLetClause_eq (e : String) (args : List Enf.TT) (t : Enftype) (cl : Enf.Clause) :
    Enf.guardLetClause e args t cl =
      { cl with trigger := (addG (Enf.mkF (.pred (if Enftype.isCausable t then s!"Cau_{e}" else s!"Sup_{e}") args))
          cl.trigger) } := rfl

theorem fixSols_flat (m : Enf.LetMap) (cs : List Enf.Clause) :
    (Enf.fixSols m [(cs, Enf.Constr.conj [], Enf.Deriv.leaf)]).flatMap (·.1) = cs.map (renCl m) := by
  simp [Enf.fixSols, renCl]

theorem rebuild_one {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p : Enf.LetPart} (hp : r.parts = [p]) (hx : r.extra = none) (h : Enf.rebuildLet sg r d = some cs) :
    ∃ cs0, Enf.replay { sg, b := p.b, allowTable := p.allowTable, held := p.held } p.m p.t p.body d = some cs0 ∧
      cs = (cs0.map (renCl p.m)).map (Enf.guardLetClause r.name (r.args.map fun (v, _) => Enf.dummyVar v) p.t) := by
  unfold Enf.rebuildLet at h
  rw [hp, hx] at h
  cases hr : Enf.replay { sg, b := p.b, allowTable := p.allowTable, held := p.held } p.m p.t p.body d with
  | none => simp [hr] at h
  | some cs0 =>
    simp only [fixSols_flat] at h
    simp [hr] at h
    refine ⟨cs0, rfl, ?_⟩
    rw [← h]; simp

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- **The clauses of a one-part let cover an alternative of the part's body**, guarded. -/
theorem recipe_covers {P : Str S.voc.toSignature → Prop} {Γ : Set (Obl S.voc)}
    {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p : Enf.LetPart} (hp : r.parts = [p]) (hx : r.extra = none) (h : Enf.rebuildLet sg r d = some cs)
    (H : Hyp P Γ N p.m) (hpl : p.body.plain = true) {φ : UFormula S.voc} (hφ : formula N p.body = some φ)
    (hinjV : Set.InjOn N.var (Vs p.body)) :
    Proper p.t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf p.t) φ 𝒞 ∧ ∃ C ∈ 𝒞, ∃ cs1 : List Enf.Clause,
      Covers P N { sg, b := p.b, allowTable := p.allowTable, held := p.held } p.m C cs1 ∧
      ∀ cl0 ∈ cs1, { cl0 with trigger := (addG (Enf.mkF (.pred
        (if Enftype.isCausable p.t then s!"Cau_{r.name}" else s!"Sup_{r.name}")
        (r.args.map fun a => Enf.dummyVar a.1))) cl0.trigger) } ∈ cs := by
  obtain ⟨cs0, hrep, rfl⟩ := rebuild_one hp hx h
  obtain ⟨hpr, 𝒞, hrw, C, hC, hcov⟩ := replay_sound H _ d p.t p.body cs0 φ hrep hpl hφ hinjV
  refine ⟨hpr, 𝒞, hrw, C, hC, cs0.map (renCl p.m), covers_fix hcov H.ren, fun cl0 hcl0 => ?_⟩
  exact List.mem_map.2 ⟨cl0, hcl0, rfl⟩

end EnfflashVerified
