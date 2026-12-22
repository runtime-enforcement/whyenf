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
open Paper

variable {Voc : Vocabulary}

def Mode.ofSign : Sign → Mode | .plus => .C | .minus => .S

/-- The rows of the let `e` at each time-point are those of `body` for the parameters `xs`. -/
def LetMeans (S : Str Voc.toSignature) (e : Voc.ℰ) (xs : List Voc.𝕍) (body : UFormula Voc) : Prop :=
  ∀ i ds, (∃ ev ∈ S.D i, ev.e = e ∧ ev.args = ds) ↔
    ∃ v : Val Voc, xs.map v = ds.map some ∧ body.sat S v i

/-- What `oblsem_one` needs of a let's meaning: its rows include its body's models if it is
    caused (`plus`), are among them if it is suppressed (`minus`). -/
def LetMeansFor (S : Str Voc.toSignature) (sg : Sign) (e : Voc.ℰ) (xs : List Voc.𝕍) (body : UFormula Voc) :
    Prop :=
  match sg with
  | .plus => ∀ i ds, (∃ v : Val Voc, xs.map v = ds.map some ∧ body.sat S v i) → ∃ ev ∈ S.D i, ev.e = e ∧ ev.args = ds
  | .minus => ∀ i ds, (∃ ev ∈ S.D i, ev.e = e ∧ ev.args = ds) → ∃ v : Val Voc, xs.map v = ds.map some ∧ body.sat S v i

theorem LetMeans.for {S : Str Voc.toSignature} {e : Voc.ℰ} {xs : List Voc.𝕍} {body : UFormula Voc}
    (h : LetMeans S e xs body) (sg : Sign) : LetMeansFor S sg e xs body := by
  cases sg
  · exact fun i ds => (h i ds).2
  · exact fun i ds => (h i ds).1

/-- The obligation `o` is asked for the parameters `xs` under `w` at `i`. -/
def Asked (S : Str Voc.toSignature) (o : Voc.ℰ) (xs : List Voc.𝕍) (i : ℕ) (w : Val Voc) : Prop :=
  ∃ ds, xs.map w = ds.map some ∧ ∃ ev ∈ S.D i, ev.e = o ∧ ev.args = ds

/-- The let `e` holds for the parameters `xs` under `w` at `i`. -/
def Holds (S : Str Voc.toSignature) (e : Voc.ℰ) (xs : List Voc.𝕍) (i : ℕ) (w : Val Voc) : Prop :=
  ∃ ds, xs.map w = ds.map some ∧ ∃ ev ∈ S.D i, ev.e = e ∧ ev.args = ds

/-- The obligation `ob` is not met yet under `w` at `i`: its let does not hold if it is to be
    caused, holds if it is to be suppressed. -/
def Pending (S : Str Voc.toSignature) (ob : Obl Voc) (xs : List Voc.𝕍) (i : ℕ) (w : Val Voc) : Prop :=
  match ob.2.2 with
  | .plus => ¬ Holds S ob.1 xs i w
  | .minus => Holds S ob.1 xs i w

/-- Every request of `ob` in `S` is one in the base structure `B`, or is already met in `S`. -/
def AskedIn (S B : Str Voc.toSignature) (ob : Obl Voc) : Prop :=
  ∀ i ds, (∃ ev ∈ S.D i, ev.e = ob.2.1 ∧ ev.args = ds) →
    (∃ ev ∈ B.D i, ev.e = ob.2.1 ∧ ev.args = ds) ∨
      (ob.2.2 = .plus ∧ ∃ ev ∈ S.D i, ev.e = ob.1 ∧ ev.args = ds) ∨
      (ob.2.2 = .minus ∧ ¬ ∃ ev ∈ S.D i, ev.e = ob.1 ∧ ev.args = ds)

/-- The obligation `ob` is never asked in the base structure `B`. -/
def NeverAsked (B : Str Voc.toSignature) (ob : Obl Voc) : Prop :=
  ∀ i ds, ¬ ∃ ev ∈ B.D i, ev.e = ob.2.1 ∧ ev.args = ds

/-- The let of the obligation `ob` is enforced by its own clauses, with the obligations `Γ₀`,
    where `ob` is asked in the base structure `B` and is not met yet; nothing is needed of an
    obligation that `B` never asks. -/
def LetObl (S B : Str Voc.toSignature) (dl : ℕ → ℕ) (Γ₀ : Set (Obl Voc)) (P : Str Voc.toSignature → Prop)
    (ob : Obl Voc) : Prop :=
  AskedIn S B ob ∧ (NeverAsked B ob ∨
  ∃ (xs : List Voc.𝕍) (body : UFormula Voc) (𝒞 : CSet Voc) (C : Set (LClause Voc)),
    xs.Nodup ∧ Voc.ι ob.2.1 = xs.length ∧ body.fv ⊆ {x | x ∈ xs} ∧ Clean body {x | x ∈ xs} ∧
    LetMeansFor S ob.2.2 ob.1 xs body ∧ Rw Γ₀ P (Mode.ofSign ob.2.2) body 𝒞 ∧ C ∈ 𝒞 ∧
    ∀ i, ∀ c ∈ C, SatRel S dl (fun w => Asked B ob.2.1 xs i w ∧ Pending S ob xs i w) c i)

theorem oblsem_one {S B : Str Voc.toSignature} {dl : ℕ → ℕ} {Γ₀ : Set (Obl Voc)} (hOS : OblSem S Γ₀)
    {P : Str Voc.toSignature → Prop} (hP : P S) {ob : Obl Voc} (h : LetObl S B dl Γ₀ P ob) : OblSem S {ob} := by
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
  obtain ⟨ev, hev, he, ha⟩ := hev
  have hlen : xs.length = ds.length := by rw [← har, ← he, ← ha]; exact ev.arity.symm
  let v : Val Voc := fun x => (xs.zip ds).lookup x
  have hv : xs.map v = ds.map some := Mean.map_lookup xs ds hnd hlen
  have hcovxs : v.Covers {x | x ∈ xs} := by
    intro y hy
    have : v y ∈ ds.map some := hv ▸ List.mem_map_of_mem hy
    obtain ⟨d, _, hd⟩ := List.mem_map.1 this
    rw [← hd]; rfl
  have hcov : v.Covers (body.fv ∪ {x | x ∈ xs}) := fun y hy => hy.elim (fun h => hcovxs y (hfv h)) (hcovxs y)
  have hdep : DepOn (fun w => Asked B o.2.1 xs i w ∧ Pending S o xs i w) {x | x ∈ xs} := by
    intro w w' hw
    have : xs.map w = xs.map w' := List.map_congr_left fun y hy => hw y hy
    simp only [Asked, Pending, Holds, this]
  have hhold : Holds S o.1 xs i v ↔ ∃ ev ∈ S.D i, ev.e = o.1 ∧ ev.args = ds := by
    constructor
    · rintro ⟨ds', hds', hx⟩
      have : ds' = ds := List.map_injective_iff.2 (Option.some_injective _) (hds'.symm.trans hv)
      exact this ▸ hx
    · exact fun hx => ⟨ds, hv, hx⟩
  cases hsign : o.2.2 with
  | plus =>
    refine ⟨fun _ => ?_, (fun h => by cases h)⟩
    by_cases hx : ∃ ev ∈ S.D i, ev.e = o.1 ∧ ev.args = ds
    · exact hx
    have hs := rw_sound S dl hOS hP hrw C hC {x | x ∈ xs} _ hdep hcl i v hcov
      ⟨⟨ds, hv, ev, hev, he, ha⟩, by simp only [Pending, hsign]; exact fun h => hx (hhold.1 h)⟩ (hsat i)
    have hm : LetMeansFor S .plus o.1 xs body := hsign ▸ hmean
    refine hm i ds ⟨v, hv, (hs.1 ?_)⟩
    simp [Mode.ofSign, hsign]
  | minus =>
    refine ⟨(fun h => by cases h), fun _ hx => ?_⟩
    have hs := rw_sound S dl hOS hP hrw C hC {x | x ∈ xs} _ hdep hcl i v hcov
      ⟨⟨ds, hv, ev, hev, he, ha⟩, by simp only [Pending, hsign]; exact hhold.2 hx⟩ (hsat i)
    have hm : LetMeansFor S .minus o.1 xs body := hsign ▸ hmean
    obtain ⟨v', hv', hb⟩ := hm i ds hx
    have hag : ∀ y ∈ body.fv, v' y = v y := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hfv hy)
      have h1 := congrArg (·[k]?) hv'
      have h2 := congrArg (·[k]?) hv
      simp only [List.getElem?_map] at h1 h2
      rw [List.getElem?_eq_getElem hk] at h1 h2
      exact Option.some.inj (h1.trans h2.symm)
    exact (hs.2 (by simp [Mode.ofSign, hsign])) ((Mean.sat_congr body S v' v i hag).1 hb)

theorem oblsem_union {S : Str Voc.toSignature} {Γ₁ Γ₂ : Set (Obl Voc)} (h1 : OblSem S Γ₁)
    (h2 : OblSem S Γ₂) : OblSem S (Γ₁ ∪ Γ₂) := fun o ho => ho.elim (h1 o) (h2 o)

/-- **The obligations of the lets mean what they ask**, each let enforced with the obligations
    of the lets before it. -/
theorem oblsem_list {S B : Str Voc.toSignature} {dl : ℕ → ℕ} {P : Str Voc.toSignature → Prop} (hP : P S)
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
