/-
  **Lets that read the future** (suppressed, not caused): the engine's rows of such a let are
  a past-only over-approximation of its body, so the logic reads the let on a structure `σF`
  where its rows are its body's models instead (`withFut`). Off these lets `σF` is the
  engine's structure `σ` (`withFut_off`); their rows are among the engine's, given the plus
  direction of the engine's rows (`withFut_sub`); and they mean their bodies on
  `withObl σF Γ` (`withFut_means`), given that the bodies read neither these lets nor their
  obligations.
-/
import Proof.Logic.WithObl
import Proof.OutAgree

namespace EnfflashVerified.Future
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashVerified.Logic

variable {Voc : Vocabulary}

/-- A let that reads the future: its event, parameters and body. -/
structure FLet (Voc : Vocabulary) where
  e : Voc.ℰ
  xs : List Voc.𝕍
  body : UFormula Voc

/-- The rows of the lets `Fs` at `i`: their bodies' models on `B`. -/
def futRows (B : Draft.Str Voc) (Fs : List (FLet Voc)) (i : ℕ) : Set (Voc.ℰ × List Voc.𝔻) :=
  {ev | ∃ f ∈ Fs, ev.1 = f.e ∧ ∃ v : Voc.𝕍 → Voc.𝔻, f.xs.map v = ev.2 ∧ f.body.sat B v i}

/-- `σ` with the rows of the lets `Fs` replaced by their bodies' models on `B`. -/
def withFut (σ B : Draft.Str Voc) (Fs : List (FLet Voc)) : Draft.Str Voc :=
  ⟨σ.τ, fun i => {ev | ev ∈ σ.D i ∧ ∀ f ∈ Fs, ev.1 ≠ f.e} ∪ futRows B Fs i⟩

variable {σ B : Draft.Str Voc} {Fs : List (FLet Voc)}

theorem withFut_τ : (withFut σ B Fs).τ = σ.τ := rfl

/-- Off the lets `Fs`, `withFut σ B Fs` is `σ`. -/
theorem withFut_off {i : ℕ} {ev : Voc.ℰ × List Voc.𝔻} (h : ∀ f ∈ Fs, ev.1 ≠ f.e) :
    ev ∈ (withFut σ B Fs).D i ↔ ev ∈ σ.D i := by
  constructor
  · rintro (⟨h', -⟩ | ⟨f, hf, he, -⟩)
    · exact h'
    · exact absurd he (h f hf)
  · exact fun h' => .inl ⟨h', h⟩

/-- The rows of the lets `Fs` are among `σ`'s, where `σ` has the models of their bodies on `B`. -/
theorem withFut_sub (hplus : ∀ f ∈ Fs, ∀ i ds, (∃ v : Voc.𝕍 → Voc.𝔻, f.xs.map v = ds ∧ f.body.sat B v i) →
      (f.e, ds) ∈ σ.D i) {i : ℕ} {ev : Voc.ℰ × List Voc.𝔻}
    (h : ev ∈ (withFut σ B Fs).D i) : ev ∈ σ.D i := by
  rcases h with ⟨h, -⟩ | ⟨f, hf, he, v, hv, hs⟩
  · exact h
  · obtain ⟨e, ds⟩ := ev
    simp only at he; subst he
    exact hplus f hf i ds ⟨v, hv, hs⟩

/-- The obligation events of the lets `Fs`. -/
def oblNames (Γ : Set (Obl Voc)) (Fs : List (FLet Voc)) : Set Voc.ℰ :=
  {e | ∃ o ∈ Γ, o.2.1 = e ∧ ∃ f ∈ Fs, o.1 = f.e}

/-- The events a let of `Fs` or its obligations name. -/
def futNames (Γ : Set (Obl Voc)) (Fs : List (FLet Voc)) : Set Voc.ℰ :=
  {e | ∃ f ∈ Fs, e = f.e} ∪ oblNames Γ Fs

/-- Off the lets `Fs` and their obligations, `withObl (withFut σ B Fs) Γ` is `withObl σ Γ`. -/
theorem withObl_fut_off {Γ : Set (Obl Voc)} {i : ℕ} {ev : Voc.ℰ × List Voc.𝔻} (h : ev.1 ∉ futNames Γ Fs) :
    ev ∈ (withObl (withFut σ B Fs) Γ).D i ↔ ev ∈ (withObl σ Γ).D i := by
  have hF : ∀ f ∈ Fs, ev.1 ≠ f.e := fun f hf he => h (.inl ⟨f, hf, he⟩)
  have hrow : ∀ (o : Obl Voc), o ∈ Γ → ev.1 = o.2.1 → ∀ ds,
      ((o.1, ds) ∈ (withFut σ B Fs).D i ↔ (o.1, ds) ∈ σ.D i) := by
    intro o ho he ds
    exact withFut_off fun f hf h1 => h (.inr ⟨o, ho, he.symm, f, hf, h1⟩)
  constructor
  · rintro (h' | ⟨o, ho, he, hv⟩)
    · exact .inl ((withFut_off hF).1 h')
    · refine .inr ⟨o, ho, he, ?_⟩
      have := hrow o ho he ev.2
      cases hs : o.2.2 <;> simp only [hs] at hv ⊢
      · exact this.1 hv
      · exact fun h2 => hv (this.2 h2)
  · rintro (h' | ⟨o, ho, he, hv⟩)
    · exact .inl ((withFut_off hF).2 h')
    · refine .inr ⟨o, ho, he, ?_⟩
      have := hrow o ho he ev.2
      cases hs : o.2.2 <;> simp only [hs] at hv ⊢
      · exact this.2 hv
      · exact fun h2 => hv (this.1 h2)

/-- A formula that names neither the lets `Fs` nor their obligations is read alike. -/
theorem sat_fut_off {Γ : Set (Obl Voc)} (φ : UFormula Voc) (hφ : ∀ e ∈ φ.names, e ∉ futNames Γ Fs)
    (v : Voc.𝕍 → Voc.𝔻) (i : ℕ) : φ.sat (withObl (withFut σ B Fs) Γ) v i ↔ φ.sat (withObl σ Γ) v i :=
  sat_agree φ (withObl (withFut σ B Fs) Γ) (withObl σ Γ) {e | e ∉ futNames Γ Fs} rfl
    (fun _ _ he => withObl_fut_off he) hφ v i

/-- **A let of `Fs` means its body** on `withObl (withFut σ (withObl σ Γ) Fs) Γ`, if its
    parameters are as many as its arguments, no obligation is its event, and the bodies name
    neither the lets `Fs` nor their obligations. -/
theorem withFut_means {Γ : Set (Obl Voc)} (hnd : ∀ f ∈ Fs, ∀ g ∈ Fs, f.e = g.e → f = g)
    (hob : ∀ f ∈ Fs, ∀ o ∈ Γ, f.e ≠ o.2.1)
    (hnames : ∀ f ∈ Fs, ∀ e ∈ f.body.names, e ∉ futNames Γ Fs) {f : FLet Voc} (hf : f ∈ Fs) :
    LetMeans (withObl (withFut σ (withObl σ Γ) Fs) Γ) f.e f.xs f.body := by
  intro i ds
  constructor
  · intro hev
    have hev' : (f.e, ds) ∈ (withFut σ (withObl σ Γ) Fs).D i := by
      rcases hev with h | ⟨o, ho, he', -⟩
      · exact h
      · exact absurd he' (hob f hf o ho)
    rcases hev' with ⟨-, hn⟩ | ⟨g, hg, heg, v, hv, hs⟩
    · exact absurd rfl (hn f hf)
    · have : g = f := hnd g hg f hf heg.symm
      subst this
      exact ⟨v, hv, (sat_fut_off _ (hnames g hg) v i).2 hs⟩
  · rintro ⟨v, hv, hs⟩
    exact .inl (.inr ⟨f, hf, rfl, v, hv, (sat_fut_off _ (hnames f hf) v i).1 hs⟩)

/-- A request on `withObl (withFut σ B Fs) Γ` is one of `σ` where it is one of `withFut σ B Fs`:
    obligations are not the lets `Fs`. -/
theorem askedIn_fut {Γ : Set (Obl Voc)} (hob : ∀ f ∈ Fs, ∀ o ∈ Γ, f.e ≠ o.2.1) {ob : Obl Voc} (hobΓ : ob ∈ Γ)
    {S' : Draft.Str Voc} (h : AskedIn S' (withFut σ B Fs) ob) : AskedIn S' σ ob := by
  intro i ds hev
  rcases h i ds hev with h1 | h2 | h3
  · exact .inl ((withFut_off (fun f hf e => hob f hf ob hobΓ e.symm)).1 h1)
  · exact .inr (.inl h2)
  · exact .inr (.inr h3)

end EnfflashVerified.Future
