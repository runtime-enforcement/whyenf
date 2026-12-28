/-
  The obligations of the lets mean what they ask (`oblsem_list`), if each let means its body
  (`LetMeans`) and its own clauses, which use only the obligations of earlier lets, are
  satisfied where its obligation is asked (`LetObl`). The requests are those of a base
  structure `B` (the engine's own events); the structure `S` may add requests that are
  already met (`AskedIn`: the virtual `Cau_x(ds)` of `withObl` where `x(ds)` holds).
-/
import Proof.Logic.Main
import Proof.Meaning

namespace EnfflashVerified.Logic
open Draft (Vocabulary Term Formula Str Interval Sign)

variable {Voc : Vocabulary}

def Mode.ofSign : Sign → Mode | .plus => .C | .minus => .S

/-- The rows of the let `e` at each time-point are those of `body` for the parameters `xs`. -/
def LetMeans (S : Str Voc) (e : Voc.ℰ) (xs : List Voc.𝕍) (body : UFormula Voc) : Prop :=
  ∀ i ds, (e, ds) ∈ S.D i ↔ ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = ds ∧ body.sat S v i

/-- What `oblsem_one` needs of a let's meaning: its rows include its body's models if it is
    caused (`plus`), are among them if it is suppressed (`minus`). -/
def LetMeansFor (S : Str Voc) (sg : Sign) (e : Voc.ℰ) (xs : List Voc.𝕍) (body : UFormula Voc) : Prop :=
  match sg with
  | .plus => ∀ i ds, (∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = ds ∧ body.sat S v i) → (e, ds) ∈ S.D i
  | .minus => ∀ i ds, (e, ds) ∈ S.D i → ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = ds ∧ body.sat S v i

theorem LetMeans.for {S : Str Voc} {e : Voc.ℰ} {xs : List Voc.𝕍} {body : UFormula Voc}
    (h : LetMeans S e xs body) (sg : Sign) : LetMeansFor S sg e xs body := by
  cases sg
  · exact fun i ds => (h i ds).2
  · exact fun i ds => (h i ds).1

/-- The obligation `o` is asked for the parameters `xs` under `w` at `i`. -/
def Asked (S : Str Voc) (o : Voc.ℰ) (xs : List Voc.𝕍) (i : ℕ) (w : Voc.𝕍 → Voc.𝔻) : Prop :=
  (o, xs.map w) ∈ S.D i

/-- The let `e` holds for the parameters `xs` under `w` at `i`. -/
def Holds (S : Str Voc) (e : Voc.ℰ) (xs : List Voc.𝕍) (i : ℕ) (w : Voc.𝕍 → Voc.𝔻) : Prop :=
  (e, xs.map w) ∈ S.D i

/-- The obligation `ob` is not met yet under `w` at `i`: its let does not hold if it is to be
    caused, holds if it is to be suppressed. -/
def Pending (S : Str Voc) (ob : Obl Voc) (xs : List Voc.𝕍) (i : ℕ) (w : Voc.𝕍 → Voc.𝔻) : Prop :=
  match ob.2.2 with
  | .plus => ¬ Holds S ob.1 xs i w
  | .minus => Holds S ob.1 xs i w

/-- Every request of `ob` in `S` is one in the base structure `B`, or is already met in `S`. -/
def AskedIn (S B : Str Voc) (ob : Obl Voc) : Prop :=
  ∀ i ds, (ob.2.1, ds) ∈ S.D i →
    (ob.2.1, ds) ∈ B.D i ∨ (ob.2.2 = .plus ∧ (ob.1, ds) ∈ S.D i) ∨ (ob.2.2 = .minus ∧ (ob.1, ds) ∉ S.D i)

/-- The obligation `ob` is never asked in the base structure `B`. -/
def NeverAsked (B : Str Voc) (ob : Obl Voc) : Prop := ∀ i ds, (ob.2.1, ds) ∉ B.D i

/-- The let of the obligation `ob` is enforced by its own clauses, with the obligations `Γ₀`,
    where `ob` is asked in the base structure `B` and is not met yet; nothing is needed of an
    obligation that `B` never asks. The requests in `B` have as many arguments as the let has parameters. -/
def LetObl (S B : Str Voc) (dl : ℕ → ℕ) (Γ₀ : Set (Obl Voc)) (P : Str Voc → Prop)
    (ob : Obl Voc) : Prop :=
  AskedIn S B ob ∧ (NeverAsked B ob ∨
  ∃ (xs : List Voc.𝕍) (body : UFormula Voc) (𝒞 : CSet Voc) (C : Set (LClause Voc)),
    xs.Nodup ∧ (∀ i ds, (ob.2.1, ds) ∈ B.D i → ds.length = xs.length) ∧ body.fv ⊆ {x | x ∈ xs} ∧ Clean body {x | x ∈ xs} ∧
    LetMeansFor S ob.2.2 ob.1 xs body ∧ Rw Γ₀ P (Mode.ofSign ob.2.2) body 𝒞 ∧ C ∈ 𝒞 ∧
    ∀ i, ∀ c ∈ C, SatRel S dl (fun w => Asked B ob.2.1 xs i w ∧ Pending S ob xs i w) c i)

/-- Distinct variables take any values. -/
theorem exists_map_eq {α β : Type} [Nonempty β] : ∀ {xs : List α} {ds : List β}, xs.Nodup → xs.length = ds.length →
    ∃ v : α → β, xs.map v = ds
  | [], [], _, _ => ⟨fun _ => Classical.arbitrary β, rfl⟩
  | x :: xs, d :: ds, hn, hl => by
    classical
    obtain ⟨v, hv⟩ := exists_map_eq (List.nodup_cons.1 hn).2 (Nat.succ.inj hl)
    refine ⟨Function.update v x d, ?_⟩
    rw [List.map_cons, Function.update_self, ← hv]
    congr 1
    exact List.map_congr_left fun y hy => Function.update_of_ne (fun e : y = x => (List.nodup_cons.1 hn).1 (e ▸ hy)) _ _

theorem oblsem_one {S B : Str Voc} {dl : ℕ → ℕ} {Γ₀ : Set (Obl Voc)} (hOS : OblSem S Γ₀)
    {P : Str Voc → Prop} (hP : P S) {ob : Obl Voc} (h : LetObl S B dl Γ₀ P ob) : OblSem S {ob} := by
  intro o ho i ds hev0
  rw [Set.mem_singleton_iff] at ho; subst ho
  obtain ⟨hin, hna | ⟨xs, body, 𝒞, C, hnd, har, hfv, hcl, hmean, hrw, hC, hsat⟩⟩ := h
  · rcases hin i ds hev0 with hev | ⟨hpl, hx⟩ | ⟨hmi, hx⟩
    · exact absurd hev (hna i ds)
    · exact ⟨fun _ => hx, fun hm => (by rw [hpl] at hm; cases hm)⟩
    · exact ⟨fun hp => (by rw [hmi] at hp; cases hp), fun _ => hx⟩
  rcases hin i ds hev0 with hev | ⟨hpl, hx⟩ | ⟨hmi, hx⟩
  rotate_left
  · exact ⟨fun _ => hx, fun hm => (by rw [hpl] at hm; cases hm)⟩
  · exact ⟨fun hp => (by rw [hmi] at hp; cases hp), fun _ => hx⟩
  obtain ⟨v, hv⟩ : ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = ds := exists_map_eq hnd (har i ds hev).symm
  have hdep : DepOn (fun w => Asked B o.2.1 xs i w ∧ Pending S o xs i w) {x | x ∈ xs} := by
    intro w w' hw
    have : xs.map w = xs.map w' := List.map_congr_left fun y hy => hw y hy
    simp only [Asked, Pending, Holds, this]
  have hhold : Holds S o.1 xs i v ↔ (o.1, ds) ∈ S.D i := by rw [Holds, hv]
  have hask : Asked B o.2.1 xs i v := by rw [Asked, hv]; exact hev
  cases hsign : o.2.2 with
  | plus =>
    refine ⟨fun _ => ?_, (fun h => by cases h)⟩
    by_contra hx
    have hs := rw_sound S dl hOS hP hrw C hC {x | x ∈ xs} _ hdep hcl i v
      ⟨hask, by simp only [Pending, hsign]; exact fun h => hx (hhold.1 h)⟩ (hsat i)
    have hm : LetMeansFor S .plus o.1 xs body := hsign ▸ hmean
    exact hx (hm i ds ⟨v, hv, hs.1 (by simp [Mode.ofSign, hsign])⟩)
  | minus =>
    refine ⟨(fun h => by cases h), fun _ hx => ?_⟩
    have hs := rw_sound S dl hOS hP hrw C hC {x | x ∈ xs} _ hdep hcl i v
      ⟨hask, by simp only [Pending, hsign]; exact hhold.2 hx⟩ (hsat i)
    have hm : LetMeansFor S .minus o.1 xs body := hsign ▸ hmean
    obtain ⟨v', hv', hb⟩ := hm i ds hx
    have hag : ∀ y ∈ body.fv, v' y = v y := fun y hy =>
      List.map_inj_left.1 (hv'.trans hv.symm) y (hfv hy)
    exact (hs.2 (by simp [Mode.ofSign, hsign])) ((Mean.sat_congr body S v' v i hag).1 hb)

theorem oblsem_union {S : Str Voc} {Γ₁ Γ₂ : Set (Obl Voc)} (h1 : OblSem S Γ₁)
    (h2 : OblSem S Γ₂) : OblSem S (Γ₁ ∪ Γ₂) := fun o ho => ho.elim (h1 o) (h2 o)

/-- **The obligations of the lets mean what they ask**, each let enforced with the obligations
    of the lets before it. -/
theorem oblsem_list {S B : Str Voc} {dl : ℕ → ℕ} {P : Str Voc → Prop} (hP : P S)
    (obs : List (Obl Voc)) (h : ∀ k (hk : k < obs.length), LetObl S B dl {o | o ∈ obs.take k} P obs[k]) :
    OblSem S {o | o ∈ obs} := by
  have key : ∀ k, k ≤ obs.length → OblSem S {o | o ∈ obs.take k} := by
    intro k
    induction k with
    | zero => intro _ o ho; simp at ho
    | succ k ih =>
      intro hk
      have hpre := ih (by omega)
      have hone := oblsem_one hpre hP (h k (by omega))
      have : {o | o ∈ obs.take (k + 1)} = {o | o ∈ obs.take k} ∪ {obs[k]} := by
        ext o
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, List.take_add_one,
          List.mem_append, List.getElem?_eq_getElem (show k < obs.length by omega), Option.toList_some,
          List.mem_singleton]
        exact Iff.rfl
      rw [this]
      exact oblsem_union hpre hone
  have := key obs.length le_rfl
  rwa [List.take_length] at this

end EnfflashVerified.Logic
