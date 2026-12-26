/-
  **Monotonicity of satisfaction in the events of some names, by polarity** (`sat_mono`): if each
  name of `P` occurs in a formula only with the polarity `P` gives it, the formula keeps holding
  when the events of the positive names grow and those of the negative names shrink. This is how
  the main formula, read on the run with the lets' rows, gives the formula with the lets' bodies
  (C4): the rows of a let need to include its body's models only where it occurs negatively, and
  be among them only where it occurs positively.
-/
import Proof.Logic.Lets

namespace EnfflashVerified.Logic
open Paper

variable {Voc : Vocabulary}

/-- How the events of a name may differ between two structures: not at all (`eq`), by more
    events (`pos`), fewer (`neg`), or anyhow (`absent`, for names that do not occur). -/
inductive Pol | eq | pos | neg | absent
  deriving DecidableEq

/-- Each name occurs in `φ`, in a context of polarity `p` (`true`: positive), as `P` allows:
    anyhow if `eq`, positively if `pos`, negatively if `neg`, not if `absent`; `φ` has no lets or
    aggregations. -/
def OccP (P : Voc.ℰ → Pol) : Bool → UFormula Voc → Prop
  | _, .top => True
  | _, .eq _ _ => True
  | p, .pred e _ => match P e with
    | .eq => True
    | .pos => p = true
    | .neg => p = false
    | .absent => False
  | p, .neg φ => OccP P (!p) φ
  | p, .and φ ψ => OccP P p φ ∧ OccP P p ψ
  | p, .ex _ φ => OccP P p φ
  | p, .next _ φ => OccP P p φ
  | p, .prev _ φ => OccP P p φ
  | p, .since _ φ ψ => OccP P p φ ∧ OccP P p ψ
  | p, .«until» _ φ ψ => OccP P p φ ∧ OccP P p ψ
  | _, .letin .. => False
  -- an aggregation only of the names that do not change
  | _, .agg _ _ _ _ φ => OccP P true φ ∧ OccP P false φ

/-- `σ'` has the times of `σ`, the same events of the names outside `P`, more of the positive ones
    and fewer of the negative ones. -/
def RelP (P : Voc.ℰ → Pol) (σ σ' : Str Voc.toSignature) : Prop :=
  σ.τ = σ'.τ ∧ ∀ i (ev : Paper.Event Voc.toSignature),
    (P ev.e = .eq → (ev ∈ σ.D i ↔ ev ∈ σ'.D i)) ∧
    (P ev.e = .pos → ev ∈ σ.D i → ev ∈ σ'.D i) ∧
    (P ev.e = .neg → ev ∈ σ'.D i → ev ∈ σ.D i)

/-- **Satisfaction is monotone by polarity.** -/
theorem sat_mono (P : Voc.ℰ → Pol) {σ σ' : Str Voc.toSignature} (hR : RelP P σ σ') :
    ∀ (φ : UFormula Voc) (p : Bool), OccP P p φ → ∀ v i,
      (p = true → φ.sat σ v i → φ.sat σ' v i) ∧ (p = false → φ.sat σ' v i → φ.sat σ v i)
  | .top, p, _, v, i => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | .eq t c, p, _, v, i => ⟨fun _ h => h, fun _ h => h⟩
  | .pred e ts, p, h, v, i => by
    simp only [OccP] at h
    constructor
    · rintro rfl ⟨ds, hds, ev, hev, he, ha⟩
      refine ⟨ds, hds, ev, ?_, he, ha⟩
      subst he
      cases hP : P ev.e <;> rw [hP] at h
      · exact ((hR.2 i ev).1 hP).1 hev
      · exact (hR.2 i ev).2.1 hP hev
      · cases h
      · exact h.elim
    · rintro rfl ⟨ds, hds, ev, hev, he, ha⟩
      refine ⟨ds, hds, ev, ?_, he, ha⟩
      subst he
      cases hP : P ev.e <;> rw [hP] at h
      · exact ((hR.2 i ev).1 hP).2 hev
      · cases h
      · exact (hR.2 i ev).2.2 hP hev
      · exact h.elim
  | .neg φ, p, h, v, i => by
    have ih := sat_mono P hR φ (!p) h v i
    constructor
    · rintro rfl hn hs; exact hn (ih.2 rfl hs)
    · rintro rfl hn hs; exact hn (ih.1 rfl hs)
  | .and φ ψ, p, h, v, i => by
    have i1 := sat_mono P hR φ p h.1 v i
    have i2 := sat_mono P hR ψ p h.2 v i
    exact ⟨fun hp ⟨a, b⟩ => ⟨i1.1 hp a, i2.1 hp b⟩, fun hp ⟨a, b⟩ => ⟨i1.2 hp a, i2.2 hp b⟩⟩
  | .ex x φ, p, h, v, i => by
    constructor
    · rintro hp ⟨d, hd⟩; exact ⟨d, (sat_mono P hR φ p h _ i).1 hp hd⟩
    · rintro hp ⟨d, hd⟩; exact ⟨d, (sat_mono P hR φ p h _ i).2 hp hd⟩
  | .next I φ, p, h, v, i => by
    have ih := sat_mono P hR φ p h v (i + 1)
    simp only [UFormula.sat, hR.1]
    exact ⟨fun hp ⟨a, b⟩ => ⟨ih.1 hp a, b⟩, fun hp ⟨a, b⟩ => ⟨ih.2 hp a, b⟩⟩
  | .prev I φ, p, h, v, i => by
    have ih := sat_mono P hR φ p h v (i - 1)
    simp only [UFormula.sat, hR.1]
    exact ⟨fun hp ⟨a, b, c⟩ => ⟨a, ih.1 hp b, c⟩, fun hp ⟨a, b, c⟩ => ⟨a, ih.2 hp b, c⟩⟩
  | .since I φ ψ, p, h, v, i => by
    simp only [UFormula.sat, hR.1]
    constructor
    · rintro hp ⟨j, hj, hI, hψ, hφ⟩
      exact ⟨j, hj, hI, (sat_mono P hR ψ p h.2 v j).1 hp hψ,
        fun k h1 h2 => (sat_mono P hR φ p h.1 v k).1 hp (hφ k h1 h2)⟩
    · rintro hp ⟨j, hj, hI, hψ, hφ⟩
      exact ⟨j, hj, hI, (sat_mono P hR ψ p h.2 v j).2 hp hψ,
        fun k h1 h2 => (sat_mono P hR φ p h.1 v k).2 hp (hφ k h1 h2)⟩
  | .«until» I φ ψ, p, h, v, i => by
    simp only [UFormula.sat, hR.1]
    constructor
    · rintro hp ⟨j, hj, hI, hψ, hφ⟩
      exact ⟨j, hj, hI, (sat_mono P hR ψ p h.2 v j).1 hp hψ,
        fun k h1 h2 => (sat_mono P hR φ p h.1 v k).1 hp (hφ k h1 h2)⟩
    · rintro hp ⟨j, hj, hI, hψ, hφ⟩
      exact ⟨j, hj, hI, (sat_mono P hR ψ p h.2 v j).2 hp hψ,
        fun k h1 h2 => (sat_mono P hR φ p h.1 v k).2 hp (hφ k h1 h2)⟩
  | .letin .., _, h, _, _ => h.elim
  | .agg ys ω ss gs φ, p, h, v, i => by
    have hiff : ∀ w, φ.sat σ w i ↔ φ.sat σ' w i := fun w =>
      ⟨(sat_mono P hR φ true h.1 w i).1 rfl, (sat_mono P hR φ false h.2 w i).2 rfl⟩
    have heq : (UFormula.agg ys ω ss gs φ).sat σ v i ↔ (UFormula.agg ys ω ss gs φ).sat σ' v i := by
      simp only [UFormula.sat, hiff]
    exact ⟨fun _ => heq.1, fun _ => heq.2⟩

end EnfflashVerified.Logic
