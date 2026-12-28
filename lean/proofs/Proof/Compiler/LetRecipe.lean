/-
  The clauses of a let that `rebuildLet` rebuilds from a recipe with one part and no filter
  conjunct are the part's replayed clauses, renamed (`renCl`) and with the let's request first
  in each conjunction of guards (`addG`); `replay_sound` and `covers_fix` cover an alternative
  of the part's body by the renamed ones (`recipe_covers`).
-/
import Proof.Compiler.Checked
import Proof.Compiler.Replay2
import Proof.Compiler.LetTrigger
import Proof.Logic.WithObl

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

theorem guardLetClause_eq (e : String) (args : List Enf.TT) (t : Enftype) (cl : Enf.Clause) :
    Enf.guardLetClause e args t cl =
      { cl with trigger := (addG (Enf.mkF (.pred (if Enftype.isCausable t then s!"Cau_{e}" else s!"Sup_{e}") args))
          cl.trigger) } := rfl

theorem fixSols_flat (m : Enf.LetMap) (cs : List Enf.Clause) :
    (Enf.fixSols m [(cs, Enf.Constr.conj [], Enf.Deriv.leaf)]).flatMap (·.1) = cs.map (renCl m) := by
  simp [Enf.fixSols, renCl]

theorem rebuild_one {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p : Enf.LetPart} (hp : r.parts = [p]) (hx : r.extra = none) {Hd : List Enf.LetD} (h : Enf.rebuildLet sg Hd r d = some cs) :
    ∃ cs0, Enf.replay { sg, b := p.b, allowTable := p.allowTable, held := Hd } p.m p.t p.body d = some cs0 ∧
      cs = (cs0.map (renCl p.m)).map (Enf.guardLetClause r.name (r.args.map fun (v, _) => Enf.dummyVar v) p.t) := by
  unfold Enf.rebuildLet at h
  rw [hp, hx] at h
  cases hr : Enf.replay { sg, b := p.b, allowTable := p.allowTable, held := Hd } p.m p.t p.body d with
  | none => simp [hr] at h
  | some cs0 =>
    simp only [fixSols_flat] at h
    simp [hr] at h
    refine ⟨cs0, rfl, ?_⟩
    rw [← h]; simp

/-- A clause with `x` added to its filter, as `rebuildLet` adds a recipe's conjunct. -/
def addX (x : Enf.TF) (cl : Enf.Clause) : Enf.Clause :=
  { cl with trigger := { cl.trigger with filter := Efc.acSimplify (Enf.andN [cl.trigger.filter, x]) } }

theorem withFilter_flat (x : Enf.TF) (cs : List Enf.Clause) :
    (Enf.withFilter (fun flt => Enf.andN [flt, x]) [(cs, Enf.Constr.conj [], Enf.Deriv.leaf)]).flatMap (·.1) =
      cs.map (addX x) := by
  simp [Enf.withFilter, addX]

theorem rebuild_onex {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p : Enf.LetPart} {x : Enf.TF} (hp : r.parts = [p]) (hx : r.extra = some x)
    {Hd : List Enf.LetD} (h : Enf.rebuildLet sg Hd r d = some cs) :
    ∃ cs0, Enf.replay { sg, b := p.b, allowTable := p.allowTable, held := Hd } p.m p.t p.body d = some cs0 ∧
      cs = ((cs0.map (renCl p.m)).map
        (Enf.guardLetClause r.name (r.args.map fun (v, _) => Enf.dummyVar v) p.t)).map (addX x) := by
  unfold Enf.rebuildLet at h
  rw [hp, hx] at h
  cases hr : Enf.replay { sg, b := p.b, allowTable := p.allowTable, held := Hd } p.m p.t p.body d with
  | none => simp [hr] at h
  | some cs0 =>
    simp only [fixSols_flat, withFilter_flat] at h
    simp [hr] at h
    refine ⟨cs0, rfl, ?_⟩
    rw [← h]; simp

theorem rebuild_twox {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p1 p2 : Enf.LetPart} {x : Enf.TF} (hp : r.parts = [p1, p2]) (hx : r.extra = some x)
    {Hd : List Enf.LetD} (h : Enf.rebuildLet sg Hd r d = some cs) :
    ∃ d1 d2 cs1 cs2, d = .all [d1, d2] ∧
      Enf.replay { sg, b := p1.b, allowTable := p1.allowTable, held := Hd } p1.m p1.t p1.body d1 = some cs1 ∧
      Enf.replay { sg, b := p2.b, allowTable := p2.allowTable, held := Hd } p2.m p2.t p2.body d2 = some cs2 ∧
      cs = (((cs1.map (renCl p1.m)).map
        (Enf.guardLetClause r.name (r.args.map fun (v, _) => Enf.dummyVar v) p1.t)) ++
        ((cs2.map (renCl p2.m)).map
        (Enf.guardLetClause r.name (r.args.map fun (v, _) => Enf.dummyVar v) p2.t))).map (addX x) := by
  unfold Enf.rebuildLet at h
  rw [hp, hx] at h
  rcases d with _ | _ | ds | _ | _
  all_goals try (simp at h; done)
  rcases ds with _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩
  all_goals try (simp at h; done)
  cases h1 : Enf.replay { sg, b := p1.b, allowTable := p1.allowTable, held := Hd } p1.m p1.t p1.body d1 with
  | none => simp [h1] at h
  | some cs1 =>
  cases h2 : Enf.replay { sg, b := p2.b, allowTable := p2.allowTable, held := Hd } p2.m p2.t p2.body d2 with
  | none => simp [h1, h2] at h
  | some cs2 =>
    simp only [fixSols_flat, withFilter_flat] at h
    simp [h1, h2] at h
    refine ⟨d1, d2, cs1, cs2, rfl, h1, h2, ?_⟩
    rw [← h]; simp

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- **The clauses of a one-part let cover an alternative of the part's body**, guarded. -/
theorem recipe_covers {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)}
    {sg : Efc.Sig} {r : Enf.LetRecipe} {d : Enf.Deriv} {cs : List Enf.Clause}
    {p : Enf.LetPart} (hp : r.parts = [p]) (hx : r.extra = none) {Hd : List Enf.LetD} (h : Enf.rebuildLet sg Hd r d = some cs)
    (H : Hyp P Γ N p.m) (hpl : p.body.plain = true) {φ : UFormula S.voc} (hφ : formula N p.body = some φ)
    (hinjV : Set.InjOn N.var (Vs p.body)) :
    Proper p.t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf p.t) φ 𝒞 ∧ ∃ C ∈ 𝒞, ∃ cs1 : List Enf.Clause,
      Covers P N { sg, b := p.b, allowTable := p.allowTable, held := Hd } p.m C cs1 ∧
      ∀ cl0 ∈ cs1, { cl0 with trigger := (addG (Enf.mkF (.pred
        (if Enftype.isCausable p.t then s!"Cau_{r.name}" else s!"Sup_{r.name}")
        (r.args.map fun a => Enf.dummyVar a.1))) cl0.trigger) } ∈ cs := by
  obtain ⟨cs0, hrep, rfl⟩ := rebuild_one hp hx h
  obtain ⟨hpr, 𝒞, hrw, C, hC, hcov⟩ := replay_sound H _ d p.t p.body cs0 φ hrep hpl hφ hinjV
  refine ⟨hpr, 𝒞, hrw, C, hC, cs0.map (renCl p.m), covers_fix hcov H.ren, fun cl0 hcl0 => ?_⟩
  exact List.mem_map.2 ⟨cl0, hcl0, rfl⟩

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic
variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- A trigger with `x` added to its filter holds where the trigger and `x` do. -/
theorem extra_trigger (hN : DomOk N) {t0 : Enf.Trigger} {τ0 : UFormula S.voc}
    (h0 : formula N (EF.triggerFormula t0) = some τ0) (hp0 : (EF.triggerFormula t0).plain = true)
    {x : Enf.TF} (hxp : x.plain = true) {χ : UFormula S.voc} (hx : formula N x = some χ) :
    ∃ τ', formula N (EF.triggerFormula { t0 with filter := Efc.acSimplify (Enf.andN [t0.filter, x]) }) = some τ' ∧
      ∀ (σ : Draft.Str S.voc) w i, τ0.sat σ w i → χ.sat σ w i → τ'.sat σ w i := by
  have hf := andN_filter (S := S) (N := N) hN [x]
    (fun e he => by rw [List.mem_singleton.1 he]; exact ⟨hxp, χ, hx⟩)
    (Q := fun σ w i => χ.sat σ w i) (X := χ.fv)
    (fun σ w i hq e he => by rw [List.mem_singleton.1 he]; exact ⟨χ, hx, hq⟩)
    (fun e he y hy => by
      rw [List.mem_singleton.1 he] at hy
      obtain ⟨φ, hφ, hy⟩ := hy
      rw [hx] at hφ; cases hφ; exact hy)
  obtain ⟨τ', hτ', -, -, hs⟩ := refilter h0 hp0 (F' := Efc.acSimplify (Enf.andN [t0.filter, x]))
    (Q := fun σ w i => χ.sat σ w i) (X := χ.fv) (fun φf h1 h2 => hf _ φf h1 h2)
  exact ⟨τ', hτ', hs⟩

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

/-- **A let holds in `withObl σA Γ` iff its predicate does on `σA`**, as no obligation is a let. -/
theorem holds_pred {Voc : Vocabulary} {σA : Draft.Str Voc} {Γ : Set (Obl Voc)} {ob : Obl Voc}
    (hob : ob ∈ Γ) (hdis : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.1 ≠ o'.2.1) (xs : List Voc.𝕍) (i : ℕ) (w : Voc.𝕍 → Voc.𝔻) :
    Holds (withObl σA Γ) ob.1 xs i w ↔ (Draft.Formula.pred ob.1 (xs.map Term.var)).sat σA w i := by
  simp only [Holds, Draft.Formula.sat, List.map_map, Function.comp_def, Draft.Term.eval]
  exact withObl_agree fun o ho => hdis ob hob o ho

end EnfflashVerified
