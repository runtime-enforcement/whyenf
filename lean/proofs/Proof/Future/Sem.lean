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
open Paper EnfflashVerified.Logic

variable {Voc : Vocabulary}

/-- A let that reads the future: its event, parameters and body. -/
structure FLet (Voc : Vocabulary) where
  e : Voc.ℰ
  xs : List Voc.𝕍
  body : UFormula Voc

/-- The rows of the lets `Fs` at `i`: their bodies' models on `B`. -/
def futRows (B : Str Voc.toSignature) (Fs : List (FLet Voc)) (i : ℕ) : Set (Paper.Event Voc.toSignature) :=
  {ev | ∃ f ∈ Fs, ev.e = f.e ∧ ∃ v : Val Voc, f.xs.map v = ev.args.map some ∧ f.body.sat B v i}

/-- `σ` with the rows of the lets `Fs` replaced by their bodies' models on `B`. -/
def withFut (σ B : Str Voc.toSignature) (Fs : List (FLet Voc)) : Str Voc.toSignature :=
  ⟨σ.τ, fun i => {ev | ev ∈ σ.D i ∧ ∀ f ∈ Fs, ev.e ≠ f.e} ∪ futRows B Fs i⟩

variable {σ B : Str Voc.toSignature} {Fs : List (FLet Voc)}

theorem withFut_τ : (withFut σ B Fs).τ = σ.τ := rfl

/-- Off the lets `Fs`, `withFut σ B Fs` is `σ`. -/
theorem withFut_off {i : ℕ} {ev : Paper.Event Voc.toSignature} (h : ∀ f ∈ Fs, ev.e ≠ f.e) :
    ev ∈ (withFut σ B Fs).D i ↔ ev ∈ σ.D i := by
  constructor
  · rintro (⟨h', -⟩ | ⟨f, hf, he, -⟩)
    · exact h'
    · exact absurd he (h f hf)
  · exact fun h' => .inl ⟨h', h⟩

/-- The rows of the lets `Fs` are among `σ`'s, where `σ` has the models of their bodies on `B`. -/
theorem withFut_sub (hplus : ∀ f ∈ Fs, ∀ i ds, (∃ v : Val Voc, f.xs.map v = ds.map some ∧ f.body.sat B v i) →
      ∃ ev ∈ σ.D i, ev.e = f.e ∧ ev.args = ds) {i : ℕ} {ev : Paper.Event Voc.toSignature}
    (h : ev ∈ (withFut σ B Fs).D i) : ev ∈ σ.D i := by
  rcases h with ⟨h, -⟩ | ⟨f, hf, he, v, hv, hs⟩
  · exact h
  · obtain ⟨ev', hev', he', ha'⟩ := hplus f hf i ev.args ⟨v, hv, hs⟩
    have : ev' = ev := Paper.Event.ext (he'.trans he.symm) ha'
    exact this ▸ hev'

/-- The obligation events of the lets `Fs`. -/
def oblNames (Γ : Set (Obl Voc)) (Fs : List (FLet Voc)) : Set Voc.ℰ :=
  {e | ∃ o ∈ Γ, o.2.1 = e ∧ ∃ f ∈ Fs, o.1 = f.e}

/-- The events a let of `Fs` or its obligations name. -/
def futNames (Γ : Set (Obl Voc)) (Fs : List (FLet Voc)) : Set Voc.ℰ :=
  {e | ∃ f ∈ Fs, e = f.e} ∪ oblNames Γ Fs

/-- Off the lets `Fs` and their obligations, `withObl (withFut σ B Fs) Γ` is `withObl σ Γ`. -/
theorem withObl_fut_off {Γ : Set (Obl Voc)} {i : ℕ} {ev : Paper.Event Voc.toSignature} (h : ev.e ∉ futNames Γ Fs) :
    ev ∈ (withObl (withFut σ B Fs) Γ).D i ↔ ev ∈ (withObl σ Γ).D i := by
  have hF : ∀ f ∈ Fs, ev.e ≠ f.e := fun f hf he => h (.inl ⟨f, hf, he⟩)
  have hrow : ∀ (o : Obl Voc), o ∈ Γ → ev.e = o.2.1 → ∀ ds,
      ((∃ ev' ∈ (withFut σ B Fs).D i, ev'.e = o.1 ∧ ev'.args = ds) ↔
        ∃ ev' ∈ σ.D i, ev'.e = o.1 ∧ ev'.args = ds) := by
    intro o ho he ds
    have ho1 : ∀ f ∈ Fs, o.1 ≠ f.e := fun f hf h1 => h (.inr ⟨o, ho, he.symm, f, hf, h1⟩)
    constructor
    · rintro ⟨ev', hev', h1, h2⟩
      exact ⟨ev', (withFut_off (fun f hf => h1 ▸ ho1 f hf)).1 hev', h1, h2⟩
    · rintro ⟨ev', hev', h1, h2⟩
      exact ⟨ev', (withFut_off (fun f hf => h1 ▸ ho1 f hf)).2 hev', h1, h2⟩
  constructor
  · rintro (h' | ⟨o, ho, he, hv⟩)
    · exact .inl ((withFut_off hF).1 h')
    · refine .inr ⟨o, ho, he, ?_⟩
      have := hrow o ho he ev.args
      cases hs : o.2.2 <;> simp only [hs] at hv ⊢
      · exact this.1 hv
      · exact fun h2 => hv (this.2 h2)
  · rintro (h' | ⟨o, ho, he, hv⟩)
    · exact .inl ((withFut_off hF).2 h')
    · refine .inr ⟨o, ho, he, ?_⟩
      have := hrow o ho he ev.args
      cases hs : o.2.2 <;> simp only [hs] at hv ⊢
      · exact this.2 hv
      · exact fun h2 => hv (this.1 h2)

/-- A formula that names neither the lets `Fs` nor their obligations is read alike. -/
theorem sat_fut_off {Γ : Set (Obl Voc)} (φ : UFormula Voc) (hφ : ∀ e ∈ φ.names, e ∉ futNames Γ Fs)
    (v : Val Voc) (i : ℕ) : φ.sat (withObl (withFut σ B Fs) Γ) v i ↔ φ.sat (withObl σ Γ) v i :=
  sat_agree φ (withObl (withFut σ B Fs) Γ) (withObl σ Γ) {e | e ∉ futNames Γ Fs} rfl
    (fun _ _ he => withObl_fut_off he) hφ v i

/-- **A let of `Fs` means its body** on `withObl (withFut σ (withObl σ Γ) Fs) Γ`, if its
    parameters are as many as its arguments, no obligation is its event, and the bodies name
    neither the lets `Fs` nor their obligations. -/
theorem withFut_means {Γ : Set (Obl Voc)} (hnd : ∀ f ∈ Fs, ∀ g ∈ Fs, f.e = g.e → f = g)
    (hob : ∀ f ∈ Fs, ∀ o ∈ Γ, f.e ≠ o.2.1)
    (hnames : ∀ f ∈ Fs, ∀ e ∈ f.body.names, e ∉ futNames Γ Fs)
    (har : ∀ f ∈ Fs, Voc.ι f.e = f.xs.length) {f : FLet Voc} (hf : f ∈ Fs) :
    LetMeans (withObl (withFut σ (withObl σ Γ) Fs) Γ) f.e f.xs f.body := by
  intro i ds
  constructor
  · rintro ⟨ev, hev, he, ha⟩
    have hev' : ev ∈ (withFut σ (withObl σ Γ) Fs).D i := by
      rcases hev with h | ⟨o, ho, he', -⟩
      · exact h
      · exact absurd (he.symm.trans he') (hob f hf o ho)
    rcases hev' with ⟨-, hn⟩ | ⟨g, hg, heg, v, hv, hs⟩
    · exact absurd he (hn f hf)
    · have : g = f := hnd g hg f hf (heg.symm.trans he)
      subst this
      refine ⟨v, ha ▸ hv, (sat_fut_off _ (hnames g hg) v i).2 hs⟩
  · rintro ⟨v, hv, hs⟩
    have hlen : ds.length = Voc.ι f.e := by
      have := congrArg List.length hv
      simp only [List.length_map] at this
      rw [har f hf, this]
    refine ⟨⟨f.e, ds, hlen⟩, .inl (.inr ⟨f, hf, rfl, v, hv, (sat_fut_off _ (hnames f hf) v i).1 hs⟩), rfl, rfl⟩

/-- A request on `withObl (withFut σ B Fs) Γ` is one of `σ` where it is one of `withFut σ B Fs`:
    obligations are not the lets `Fs`. -/
theorem askedIn_fut {Γ : Set (Obl Voc)} (hob : ∀ f ∈ Fs, ∀ o ∈ Γ, f.e ≠ o.2.1) {ob : Obl Voc} (hobΓ : ob ∈ Γ)
    {S' : Str Voc.toSignature} (h : AskedIn S' (withFut σ B Fs) ob) : AskedIn S' σ ob := by
  intro i ds hev
  rcases h i ds hev with ⟨ev, hev', he, ha⟩ | h2 | h3
  · exact .inl ⟨ev, (withFut_off (fun f hf e => hob f hf ob hobΓ (e ▸ he))).1 hev', he, ha⟩
  · exact .inr (.inl h2)
  · exact .inr (.inr h3)

end EnfflashVerified.Future
