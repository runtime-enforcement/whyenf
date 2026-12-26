/-
  **From the main formula to the formula with its lets** (C4, logic part, `chain_sat`): if the
  main formula `f` holds on a structure `S'` whose events of each let are its rows, then
  `let x₁(xs₁) = B₁ in … in f` holds on `S'` without the lets' events, where each let `xᵢ` has
  exactly the models of `Bᵢ`, provided the rows of each let include its body's models where it
  occurs negatively and are among them where it occurs positively (`LetMeansFor` on `S'`), and
  each body uses only the lets before it (`sat_mono`, by induction over the lets).
-/
import Proof.Logic.Polarity

namespace EnfflashVerified.Logic
open Paper Classical

variable {Voc : Vocabulary}

/-- A let: its name, parameters and body. -/
abbrev LetB (Voc : Vocabulary) := Voc.ℰ × List Voc.𝕍 × UFormula Voc

/-- `let x₁(xs₁) = B₁ in … in f`. -/
def letins : List (LetB Voc) → UFormula Voc → UFormula Voc
  | [], f => f
  | (x, xs, B) :: L, f => .letin x xs B (letins L f)

/-- `σ` without the events of the names `E`. -/
def Str.strip (σ : Str Voc.toSignature) (E : Set Voc.ℰ) : Str Voc.toSignature :=
  ⟨σ.τ, fun i => {ev | ev ∈ σ.D i ∧ ev.e ∉ E}⟩

/-- `P`, with the names of the lets `L` absent. -/
noncomputable def outside (L : List (LetB Voc)) (P : Voc.ℰ → Pol) (e : Voc.ℰ) : Pol :=
  if e ∈ L.map (·.1) then .absent else P e

/-- What a let needs: its body's variables are its parameters, the body uses only earlier lets,
    as `P` allows in the context of the let's polarity, and the let's rows relate to its body's
    models on `S'` as that polarity needs. -/
def LetCond (S' : Str Voc.toSignature) (P : Voc.ℰ → Pol) (L : List (LetB Voc)) (x : Voc.ℰ)
    (xs : List Voc.𝕍) (B : UFormula Voc) : Prop :=
  B.fv ⊆ {y | y ∈ xs} ∧
  match P x with
  | .pos => OccP (outside ((x, xs, B) :: L) P) true B ∧ LetMeansFor S' .minus x xs B
  | .neg => OccP (outside ((x, xs, B) :: L) P) false B ∧ LetMeansFor S' .plus x xs B
  | .eq => OccP (outside ((x, xs, B) :: L) P) true B ∧ OccP (outside ((x, xs, B) :: L) P) false B ∧
      LetMeansFor S' .minus x xs B ∧ LetMeansFor S' .plus x xs B
  | .absent => True

def ChainOk (S' : Str Voc.toSignature) (P : Voc.ℰ → Pol) : List (LetB Voc) → Prop
  | [] => True
  | (x, xs, B) :: L => LetCond S' P L x xs B ∧ x ∉ L.map (·.1) ∧ ChainOk S' P L

theorem covers_of_map {xs : List Voc.𝕍} {v : Val Voc} {ds : List Voc.𝔻} (h : xs.map v = ds.map some)
    {X : Set Voc.𝕍} (hX : X ⊆ {y | y ∈ xs}) : v.Covers X := by
  intro y hy
  have : v y ∈ ds.map some := h ▸ List.mem_map_of_mem (hX hy)
  obtain ⟨d, -, hd⟩ := List.mem_map.1 this
  rw [← hd]; rfl

/-- **The main formula gives the formula with its lets.** -/
theorem chain_sat (S' : Str Voc.toSignature) (P : Voc.ℰ → Pol) :
    ∀ (L : List (LetB Voc)) (σ0 : Str Voc.toSignature) (f : UFormula Voc) (v : Val Voc) (i : ℕ),
      ChainOk S' P L → RelP (outside L P) S' σ0 → (∀ j, ∀ ev ∈ σ0.D j, ev.e ∉ L.map (·.1)) →
      OccP P true f → f.sat S' v i → (letins L f).sat σ0 v i
  | [], σ0, f, v, i, _, hR, _, hf, hs => by
    have hP : outside ([] : List (LetB Voc)) P = P := by funext e; simp [outside]
    rw [hP] at hR
    exact (sat_mono P hR f true hf v i).1 rfl hs
  | (x, xs, B) :: L, σ0, f, v, i, ⟨hc, hx, hok⟩, hR, hfree, hf, hs => by
    simp only [letins, UFormula.sat]
    set σ1 := σ0.extend x xs B.fv (fun v' j => B.sat σ0 v' j) with hσ1
    have hmem : ∀ j (ev : Paper.Event Voc.toSignature), ev ∈ σ1.D j ↔ ev ∈ σ0.D j ∨
        (ev.e = x ∧ ∃ v' : Val Voc, v'.Covers B.fv ∧ xs.map v' = ev.args.map some ∧ B.sat σ0 v' j) :=
      fun j ev => Iff.rfl
    have hout : ∀ e, e ≠ x → outside L P e = outside ((x, xs, B) :: L) P e := by
      intro e he; simp [outside, he]
    have houtx : outside L P x = P x := by simp [outside, hx]
    -- the let's rows and its body's models
    have hrow : ∀ j (ev : Paper.Event Voc.toSignature), ev.e = x → ev ∈ S'.D j →
        LetMeansFor S' .minus x xs B → OccP (outside ((x, xs, B) :: L) P) true B → ev ∈ σ1.D j := by
      intro j ev he hev hm hocc
      obtain ⟨w, hw, hb⟩ := hm j ev.args ⟨ev, hev, he, rfl⟩
      exact (hmem j ev).2 (.inr ⟨he, w, covers_of_map hw hc.1, hw,
        (sat_mono _ hR B true hocc w j).1 rfl hb⟩)
    have hmod : ∀ j (ev : Paper.Event Voc.toSignature), ev.e = x → ev ∈ σ1.D j →
        LetMeansFor S' .plus x xs B → OccP (outside ((x, xs, B) :: L) P) false B → ev ∈ S'.D j := by
      intro j ev he hev hm hocc
      rcases (hmem j ev).1 hev with h0 | ⟨-, w, -, hw, hb⟩
      · exact absurd (he ▸ List.mem_cons_self ..) (hfree j ev h0)
      obtain ⟨ev', hev', he', ha'⟩ := hm j ev.args ⟨w, hw, (sat_mono _ hR B false hocc w j).2 rfl hb⟩
      have : ev' = ev := Paper.Event.ext (he'.trans he.symm) ha'
      exact this ▸ hev'
    refine chain_sat S' P L σ1 f v i hok ⟨hR.1, fun j ev => ?_⟩ ?_ hf hs
    · by_cases he : ev.e = x
      · rw [he, houtx]
        obtain ⟨hfv, hP⟩ := hc
        refine ⟨fun hPx => ?_, fun hPx h => ?_, fun hPx h => ?_⟩
        · rw [hPx] at hP
          obtain ⟨o1, o2, m1, m2⟩ := hP
          exact ⟨fun h => hrow j ev he h m1 o1, fun h => hmod j ev he h m2 o2⟩
        · rw [hPx] at hP; exact hrow j ev he h hP.2 hP.1
        · rw [hPx] at hP; exact hmod j ev he h hP.2 hP.1
      · rw [hout _ he]
        have h0 := hR.2 j ev
        have hs1 : ev ∈ σ1.D j ↔ ev ∈ σ0.D j := by
          rw [hmem]; exact ⟨fun h => h.elim id (fun h => absurd h.1 he), .inl⟩
        rw [hs1]; exact h0
    · intro j ev hev hL
      rcases (hmem j ev).1 hev with h0 | ⟨he, -⟩
      · exact hfree j ev h0 (List.mem_cons_of_mem _ hL)
      · exact hx (he ▸ hL)

/-- **The start of the chain**: `S'` without the lets' events. -/
theorem chain_start (S' : Str Voc.toSignature) (P : Voc.ℰ → Pol) (L : List (LetB Voc)) :
    RelP (outside L P) S' (Str.strip S' {e | e ∈ L.map (·.1)}) ∧
      ∀ j, ∀ ev ∈ (Str.strip S' {e | e ∈ L.map (·.1)}).D j, ev.e ∉ L.map (·.1) := by
  refine ⟨⟨rfl, fun j ev => ?_⟩, fun j ev hev => hev.2⟩
  by_cases hL : ev.e ∈ L.map (·.1)
  · simp [outside, hL]
  · have h : ev ∈ (Str.strip S' {e | e ∈ L.map (·.1)}).D j ↔ ev ∈ S'.D j :=
      ⟨fun h => h.1, fun h => ⟨h, hL⟩⟩
    rw [h]
    exact ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h⟩

/-- **The start of the chain**, without the events of a set `LN` of names that includes the lets
    and whose other names do not occur. -/
theorem chain_start' (S' : Str Voc.toSignature) (P : Voc.ℰ → Pol) (L : List (LetB Voc))
    (LN : Set Voc.ℰ) (hL : ∀ x ∈ L.map (·.1), x ∈ LN) (hP : ∀ e ∈ LN, e ∉ L.map (·.1) → P e = .absent) :
    RelP (outside L P) S' (Str.strip S' LN) ∧
      ∀ j, ∀ ev ∈ (Str.strip S' LN).D j, ev.e ∉ L.map (·.1) := by
  refine ⟨⟨rfl, fun j ev => ?_⟩, fun j ev hev hx => hev.2 (hL _ hx)⟩
  by_cases hx : ev.e ∈ L.map (·.1)
  · simp [outside, hx]
  by_cases hN : ev.e ∈ LN
  · simp [outside, hx, hP _ hN hx]
  · have h : ev ∈ (Str.strip S' LN).D j ↔ ev ∈ S'.D j := ⟨fun h => h.1, fun h => ⟨h, hN⟩⟩
    rw [h]
    exact ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h⟩

end EnfflashVerified.Logic
