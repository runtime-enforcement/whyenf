/-
  **The enforcement result is that of the front end's output** (`linkOk`, checked by
  `compileFront`): the formula it replays means what `lf`'s formula means (`link_formula`), and
  the numbering of variables by name is injective on its variables (`link_inj`).
-/
import Proof.Front.Pols
import Proof.Compiler.Subst
import Proof.Compiler.AcSimp
import Proof.Front.Pass

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Efc

mutual
theorem tVs_all : ∀ t : Efc.Term TVar, ∀ x ∈ tVs t, x ∈ Term.allVars t
  | .var z, x, hx => by simp only [tVs, Set.mem_singleton_iff] at hx; simp [Term.allVars, hx]
  | .const _, x, hx => by simp [tVs] at hx
  | .app _ ts, x, hx => by simp only [tVs] at hx; simp only [Term.allVars]; exact tsVs_all ts x hx
theorem tsVs_all : ∀ ts : List (Efc.Term TVar), ∀ x ∈ tsVs ts, x ∈ Term.allVarsL ts
  | [], x, hx => by simp [tsVs] at hx
  | t :: ts, x, hx => by
    simp only [tsVs, Set.mem_union] at hx; simp only [Term.allVarsL, List.mem_append]
    exact hx.imp (tVs_all t x) (tsVs_all ts x)
end

mutual
theorem Vs_all : ∀ f : Enf.TF, ∀ x ∈ Vs f, x ∈ F.allVars f
  | .mk f _, x, hx => by simp only [Vs] at hx; simp only [F.allVars]; exact VsF_all f x hx
theorem VsF_all : ∀ f : Form TVar Unit, ∀ x ∈ VsF f, x ∈ Form.allVars f
  | .TT, x, hx | .FF, x, hx => by simp [VsF] at hx
  | .eqConst t _, x, hx => by simp only [VsF] at hx; simp only [Form.allVars]; exact tVs_all t x hx
  | .pred _ ts, x, hx => by simp only [VsF] at hx; simp only [Form.allVars]; exact tsVs_all ts x hx
  | .pred' _ ts _, x, hx => by
    simp only [VsF] at hx; simp only [Form.allVars, List.mem_append]; exact .inl (tsVs_all ts x hx)
  | .flet .., x, hx | .flet' .., x, hx | .agg .., x, hx | .top .., x, hx => by simp [VsF] at hx
  | .neg g, x, hx | .prev _ g, x, hx | .next _ g, x, hx | .once _ g, x, hx | .eventually _ g, x, hx
  | .historically _ g, x, hx | .always _ g, x, hx | .type g _, x, hx | .label _ g, x, hx => by
    simp only [VsF] at hx; simp only [Form.allVars]; exact Vs_all g x hx
  | .exists y g, x, hx | .forall y g, x, hx => by
    simp only [VsF, Set.mem_insert_iff] at hx; simp only [Form.allVars, List.mem_cons]
    exact hx.imp id (Vs_all g x)
  | .and _ fs, x, hx | .or _ fs, x, hx => by
    simp only [VsF] at hx; simp only [Form.allVars]; exact VsL_all fs x hx
  | .imp _ a b, x, hx | .since _ _ a b, x, hx | .until _ _ a b, x, hx => by
    simp only [VsF, Set.mem_union] at hx; simp only [Form.allVars, List.mem_append]
    exact hx.imp (Vs_all a x) (Vs_all b x)
theorem VsL_all : ∀ fs : List Enf.TF, ∀ x ∈ VsL fs, x ∈ F.allVarsL fs
  | [], x, hx => by simp [VsL] at hx
  | f :: fs, x, hx => by
    simp only [VsL, Set.mem_union] at hx; simp only [F.allVarsL, List.mem_append]
    exact hx.imp (Vs_all f x) (VsL_all fs x)
end

theorem linkOk_spec {lf : LFormula TVar} {tnf : Enf.TNFormula} (h : EF.linkOk lf tnf = true) :
    ∃ c m f d, tnf.mainReplay = some (c, m, f, d) ∧ F.beq lf.formula f = true ∧ f.plain = true ∧
      oneTypeEach f = true ∧ (∀ x ∈ F.allVars f, x ∈ F.allVars lf.formula) ∧ ∀ e ∈ lf.lets, ∃ ld, AMap.find m e.name = some ld ∧
        F.beq e.body ld.body = true ∧ (e.body.plain = true ∨ e.body.aggPlain = true) ∧ ld.args = e.args ∧
        e.name ∈ tnf.letNames ∧
        (∀ h ∈ c.2.2, h.name ≠ e.name) ∧
        ∃ tl, AMap.find tnf.letMap e.name = some tl ∧ tl.name = e.name ∧ tl.args = e.args := by
  unfold EF.linkOk at h
  split at h
  · rename_i c m f d hm
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hb, hp⟩, ho⟩, hv⟩, hl⟩ := h
    refine ⟨c, m, f, d, hm, hb, hp, ho, fun x hx => by simpa using List.all_eq_true.1 hv x hx, fun e he => ?_⟩
    have := List.all_eq_true.1 hl e he
    split at this
    · rename_i ld hld
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true',
        List.any_eq_false] at this
      obtain ⟨⟨⟨⟨⟨h1, h0⟩, h2⟩, h3⟩, h4⟩, h5⟩ := this
      refine ⟨ld, hld, h1, h0, h2, h3, fun h hh he => h4 h hh he, ?_⟩
      split at h5
      · rename_i tl htl
        simp only [Bool.and_eq_true, beq_iff_eq] at h5
        exact ⟨tl, htl, h5.1, h5.2⟩
      · cases h5
    · cases this
  · cases h

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names String V}

/-- **The replayed formula means what `lf`'s does.** -/
theorem link_formula (hN : DomOk (liftN N)) {g f : Enf.TF} (hb : F.beq g f = true) (hp : g.plain = true) :
    formula (S := S) (liftN N) g = formula (liftN N) f :=
  formula_beq hN g f hb hp

/-- **Numbering by name is injective on the replayed formula's variables.** -/
theorem link_inj {Xs : Set String} (hvar : VarInj N Xs) {f : Enf.TF} (hX : ∀ x ∈ F.allVars f, x.1 ∈ Xs)
    (ho : oneTypeEach f = true) : Set.InjOn (liftN N).var (Vs f) := fun x hx y hy e =>
  oneType ho (Vs_all f x hx) (Vs_all f y hy) (hvar _ (hX x (Vs_all f x hx)) _ (hX y (Vs_all f y hy)) e)

end EnfflashVerified.Front
