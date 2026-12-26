/-
  The structure of the run and the output trace agree on the events that are neither lets nor
  fixed relations (`os_agree`), so formulas over such names hold on one iff on the other
  (`os_sat_out`, from `sat_agree`).
-/
import Proof.Bridge
import Proof.OutSat

namespace EnfflashVerified
open Paper

variable {Voc : Vocabulary}

/-- The names a formula reads or binds. -/
def UFormula.names : UFormula Voc → Set Voc.ℰ
  | .top | .eq _ _ => ∅
  | .pred e _ => {e}
  | .neg φ | .ex _ φ | .next _ φ | .prev _ φ | .agg _ _ _ _ φ => φ.names
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => φ.names ∪ ψ.names
  | .letin e _ φ ψ => {e} ∪ φ.names ∪ ψ.names

/-- **Formulas hold alike on structures that agree on their names.** -/
theorem sat_agree : ∀ (φ : UFormula Voc) (S₁ S₂ : Str Voc.toSignature) (E : Set Voc.ℰ),
    S₁.τ = S₂.τ → (∀ i (ev : Paper.Event Voc.toSignature), ev.e ∈ E → (ev ∈ S₁.D i ↔ ev ∈ S₂.D i)) →
    φ.names ⊆ E → ∀ v i, φ.sat S₁ v i ↔ φ.sat S₂ v i
  | .top, _, _, _, _, _, _, _, _ => Iff.rfl
  | .eq _ _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .pred e ts, S₁, S₂, E, _, hD, hE, v, i => by
    have he : e ∈ E := hE rfl
    simp only [UFormula.sat]
    constructor
    · rintro ⟨ds, h1, ev, hev, hee, ha⟩; exact ⟨ds, h1, ev, (hD i ev (hee ▸ he)).1 hev, hee, ha⟩
    · rintro ⟨ds, h1, ev, hev, hee, ha⟩; exact ⟨ds, h1, ev, (hD i ev (hee ▸ he)).2 hev, hee, ha⟩
  | .neg φ, S₁, S₂, E, hτ, hD, hE, v, i => by
    simp only [UFormula.sat]; rw [sat_agree φ S₁ S₂ E hτ hD hE v i]
  | .and φ ψ, S₁, S₂, E, hτ, hD, hE, v, i => by
    simp only [UFormula.sat]
    rw [sat_agree φ S₁ S₂ E hτ hD (fun x hx => hE (.inl hx)) v i,
      sat_agree ψ S₁ S₂ E hτ hD (fun x hx => hE (.inr hx)) v i]
  | .ex x φ, S₁, S₂, E, hτ, hD, hE, v, i => by
    simp only [UFormula.sat]
    exact exists_congr fun d => sat_agree φ S₁ S₂ E hτ hD hE _ i
  | .next I φ, S₁, S₂, E, hτ, hD, hE, v, i => by
    simp only [UFormula.sat, hτ]; rw [sat_agree φ S₁ S₂ E hτ hD hE v]
  | .prev I φ, S₁, S₂, E, hτ, hD, hE, v, i => by
    simp only [UFormula.sat, hτ]; rw [sat_agree φ S₁ S₂ E hτ hD hE v]
  | .since I φ ψ, S₁, S₂, E, hτ, hD, hE, v, i => by
    have h1 := fun v i => sat_agree φ S₁ S₂ E hτ hD (fun x hx => hE (.inl hx)) v i
    have h2 := fun v i => sat_agree ψ S₁ S₂ E hτ hD (fun x hx => hE (.inr hx)) v i
    simp only [UFormula.sat, hτ, h1, h2]
  | .«until» I φ ψ, S₁, S₂, E, hτ, hD, hE, v, i => by
    have h1 := fun v i => sat_agree φ S₁ S₂ E hτ hD (fun x hx => hE (.inl hx)) v i
    have h2 := fun v i => sat_agree ψ S₁ S₂ E hτ hD (fun x hx => hE (.inr hx)) v i
    simp only [UFormula.sat, hτ, h1, h2]
  | .agg ys ω ss gs φ, S₁, S₂, E, hτ, hD, hE, v, i => by
    have h1 := fun v i => sat_agree φ S₁ S₂ E hτ hD hE v i
    simp only [UFormula.sat, h1]
  | .letin e xs φ ψ, S₁, S₂, E, hτ, hD, hE, v, i => by
    have h1 := fun v i => sat_agree φ S₁ S₂ E hτ hD (fun x hx => hE (.inl (.inr hx))) v i
    simp only [UFormula.sat]
    refine sat_agree ψ (S₁.extend e xs φ.fv fun v' j => φ.sat S₁ v' j)
      (S₂.extend e xs φ.fv fun v' j => φ.sat S₂ v' j) E hτ (fun j ev hev => ?_)
      (fun x hx => hE (.inr hx)) v i
    simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq, h1, hD j ev hev]

namespace Trace
open EnfflashCore EnfflashCore.Ext

variable {X : XProgram Voc} {Cau Sup : Set Voc.ℰ} {ρ : Paper.Trace Voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ)}

/-- The events that are neither lets, fixed relations nor `_tp`. -/
def plainEvents (X : XProgram Voc) : Set Voc.ℰ :=
  {p | (∀ d ∈ X.prog.defs, d.1 ≠ p) ∧ X.fixed p = ∅ ∧ ∀ n a, (p, a) ∉ X.outTp n}

/-- **The structure of the run has the events of the output trace.** -/
theorem os_agree {σ' : Paper.Trace Voc.toSignature} (h : (enforcer X Cau Sup).out ρ = some σ') (i : ℕ)
    (ev : Paper.Event Voc.toSignature) (he : ev.e ∈ plainEvents X) :
    ev ∈ (OS X Cau Sup hρ hall).D i ↔ ev ∈ σ'.toStr.D i := by
  obtain ⟨⟨Din, -, hD, hout, -⟩, _⟩ := out_at X Cau Sup hρ hall i
  change ev.args ∈ Mean.RI X _ _ _ _ i ev.e ↔ ev ∈ σ'.D i
  unfold Mean.RI
  rw [xinterp_event X.prog _ he.1, out_D X Cau Sup hρ hall h i, hout]
  change (ev.e, ev.args) ∈ (DI X Cau Sup hρ hall i \ NI X Cau Sup hρ hall i) ∪ CI X Cau Sup hρ hall i ↔ _
  have hDI : DI X Cau Sup hρ hall i = Paper.Event.raw '' Din ∪ fixedEvents X _ := hD
  rw [hDI]
  have hraw : (ev.e, ev.args) ∈ Paper.Event.raw '' Din ↔ ev ∈ Din := by
    constructor
    · rintro ⟨ev', hev', he'⟩
      have : ev' = ev := by
        simp only [Paper.Event.raw, Prod.mk.injEq] at he'
        exact Paper.Event.ext he'.1 he'.2
      exact this ▸ hev'
    · intro h; exact ⟨ev, h, rfl⟩
  have hfix : ∀ n, (ev.e, ev.args) ∉ fixedEvents X n := by
    rintro n (hf | hf)
    · have : ev.args ∈ X.fixed ev.e := hf; rw [he.2.1] at this; exact this
    · exact he.2.2 n _ hf
  simp only [Set.mem_union, Set.mem_diff, hraw, REv.toDB, Set.mem_setOf_eq]
  constructor
  · rintro (⟨h1 | h1, h2⟩ | h3)
    · exact .inl ⟨h1, h2⟩
    · exact absurd h1 (hfix _)
    · exact .inr h3
  · rintro (⟨h1, h2⟩ | h3)
    · exact .inl ⟨.inl h1, h2⟩
    · exact .inr h3

/-- **Formulas over plain events hold on the structure of the run iff on the output trace.** -/
theorem os_sat_out {σ' : Paper.Trace Voc.toSignature} (h : (enforcer X Cau Sup).out ρ = some σ')
    (φ : UFormula Voc) (hn : φ.names ⊆ plainEvents X) (v : Val Voc) (i : ℕ) :
    φ.sat (OS X Cau Sup hρ hall) v i ↔ φ.sat σ'.toStr v i :=
  sat_agree φ _ _ (plainEvents X) (funext fun j => (out_τ X Cau Sup hρ hall h j).symm)
    (fun j ev he => os_agree h j ev he) hn v i

end Trace
end EnfflashVerified
