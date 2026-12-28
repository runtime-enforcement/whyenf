/-
  **Runs of Algorithm 1 under an injective map of events** (`run_sim`): if the steps of two enforcers respect the map, so do the
  runs. (Alice's file, both sides in EF's types.)
-/
import trusted.Ef.Enforcer

namespace EnfflashVerified.EfNew.RunSim
open Draft (Signature Event DB Enforcer)
open EnfflashVerified.EfNew

section New
variable {Sig : Signature}

theorem ext' {σ σ' : Trace Sig} (h : σ.seq = σ'.seq) : σ = σ' := by
  cases σ; cases σ'; cases h; rfl

theorem snoc?_some' {σ σ' : Trace Sig} {τ : ℕ} {D : DB Sig} (h : σ.snoc? τ D = some σ') :
    ∃ l, σ.seq = .fin l ∧ σ'.seq = .fin (l ++ [(τ, D)]) := by
  unfold Trace.snoc? at h
  split_ifs at h with h'
  cases h; exact h'.choose_spec

theorem snoc?_of' {σ σ' : Trace Sig} {τ : ℕ} {D : DB Sig} (l : List (ℕ × DB Sig))
    (h1 : σ.seq = .fin l) (h2 : σ'.seq = .fin (l ++ [(τ, D)])) : σ.snoc? τ D = some σ' := by
  have hex : ∃ σ' : Trace Sig, ∃ l, σ.seq = .fin l ∧ σ'.seq = .fin (l ++ [(τ, D)]) := ⟨σ', l, h1, h2⟩
  unfold Trace.snoc?
  rw [dif_pos hex]
  congr 1
  apply ext'
  obtain ⟨l', h1', h2'⟩ := hex.choose_spec
  rw [h1] at h1'
  cases h1'
  rw [h2', h2]
end New

section Map
variable {Sig1 Sig2 : Signature} (f : Event Sig1 → Event Sig2)

def mp (p : ℕ × DB Sig1) : ℕ × DB Sig2 := (p.1, f '' p.2)

def mapSeq : Seq (ℕ × DB Sig1) → Seq (ℕ × DB Sig2)
  | .fin l => .fin (l.map (mp f))
  | .inf s => .inf fun i => mp f (s i)

theorem get?_mapSeq (q : Seq (ℕ × DB Sig1)) (i : ℕ) : (mapSeq f q).get? i = (q.get? i).map (mp f) := by
  cases q <;> simp [mapSeq, Seq.get?]

theorem length_mapSeq (q : Seq (ℕ × DB Sig1)) : (mapSeq f q).length = q.length := by
  cases q <;> simp [mapSeq, Seq.length]

/-- The trace `σ` with its events mapped by `f`. -/
def mapT (σ : Trace Sig1) : Trace Sig2 where
  seq := mapSeq f σ.seq
  finite i p h := by
    rw [get?_mapSeq, Option.map_eq_some_iff] at h
    obtain ⟨p', hp', rfl⟩ := h
    exact (σ.finite i p' hp').image f
  mono i p q hp hq := by
    rw [get?_mapSeq, Option.map_eq_some_iff] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    exact σ.mono i p' q' hp' hq'
  progress h τ := by
    rw [length_mapSeq] at h
    obtain ⟨i, p, hp, hlt⟩ := σ.progress h τ
    exact ⟨i, mp f p, by rw [get?_mapSeq, hp]; rfl, hlt⟩

theorem length_mapT (σ : Trace Sig1) : (mapT f σ).length = σ.length := length_mapSeq f σ.seq

theorem len_mapT (σ : Trace Sig1) : (mapT f σ).len = σ.len := by
  simp only [Trace.len, length_mapT]

theorem τ_mapT (σ : Trace Sig1) (i : ℕ) : (mapT f σ).τ i = σ.τ i := by
  simp only [Trace.τ, mapT, get?_mapSeq, Option.map_map]
  cases σ.seq.get? i <;> rfl

theorem D_mapT (σ : Trace Sig1) (i : ℕ) : (mapT f σ).D i = f '' σ.D i := by
  simp only [Trace.D, mapT, get?_mapSeq, Option.map_map]
  cases σ.seq.get? i <;> simp [mp]

theorem proRange_mapT (ρ : Trace Sig1) (i : ℕ) :
    proRange (mapT f ρ) i = proRange ρ i := by
  simp only [proRange, τ_mapT]
  rw [show (mapT f ρ).length = ρ.length from length_mapT f ρ]

theorem empty_mapT : mapT f (Trace.empty : Trace Sig1) = Trace.empty :=
  ext' (by simp [mapT, mapSeq, Trace.empty])

variable {f}
variable (hf : Function.Injective f)
include hf

def pull (q : List (ℕ × DB Sig1)) (σ'' : Trace Sig2) (h : σ''.seq = .fin (q.map (mp f))) :
    Trace Sig1 where
  seq := .fin q
  finite i p hp := by
    have := σ''.finite i (mp f p) (by rw [h]; simp only [Seq.get?] at hp; simp [Seq.get?, hp])
    exact Set.Finite.of_finite_image this hf.injOn
  mono i p q' hp hq := σ''.mono i (mp f p) (mp f q')
    (by rw [h]; simp only [Seq.get?] at hp; simp [Seq.get?, hp])
    (by rw [h]; simp only [Seq.get?] at hq; simp [Seq.get?, hq])
  progress h := by simp [Seq.length] at h

theorem snoc?_map (σ : Trace Sig1) (τ : ℕ) (D : DB Sig1) :
    (mapT f σ).snoc? τ (f '' D) = (σ.snoc? τ D).map (mapT f) := by
  rcases hs : σ.snoc? τ D with _ | σ'
  · rcases hm : (mapT f σ).snoc? τ (f '' D) with _ | σ''
    · rfl
    · exfalso
      obtain ⟨l2, h1, h2⟩ := snoc?_some' hm
      simp only [mapT] at h1
      rcases hq : σ.seq with l | s
      · rw [hq] at h1
        simp only [mapSeq, Seq.fin.injEq] at h1
        subst h1
        have h2' : σ''.seq = .fin ((l ++ [(τ, D)]).map (mp f)) := by rw [h2]; simp [mp]
        have := snoc?_of' (σ' := pull hf _ σ'' h2') l hq rfl
        rw [hs] at this
        cases this
      · rw [hq] at h1
        simp [mapSeq] at h1
  · obtain ⟨l, h1, h2⟩ := snoc?_some' hs
    simp only [Option.map_some]
    apply snoc?_of' (l.map (mp f))
    · simp [mapT, h1, mapSeq]
    · simp [mapT, h2, mapSeq, mp]

end Map

section Runs
variable {Sig1 Sig2 : Signature} (f : Event Sig1 → Event Sig2) (hf : Function.Injective f)
  {Cau1 Sup1 : Set Sig1.ℰ} {Cau2 Sup2 : Set Sig2.ℰ} (E1 : Enforcer Sig1 Cau1 Sup1) (E2 : Enforcer Sig2 Cau2 Sup2)
  (R : E1.𝒮 → E2.𝒮 → Prop)

/-- `μ` keeps `R` and gives the events mapped by `f`. -/
def SimMu : Prop := ∀ s1 s2 n τ D, R s1 s2 →
  R (E1.μ s1 n τ D).1 (E2.μ s2 n τ (f '' D)).1 ∧
    (E2.μ s2 n τ (f '' D)).2.1.1 = f '' (E1.μ s1 n τ D).2.1.1 ∧
    (E2.μ s2 n τ (f '' D)).2.2.1 = f '' (E1.μ s1 n τ D).2.2.1

def SimNu : Prop := ∀ s1 s2 n τ, R s1 s2 →
  R (E1.ν s1 n τ).1 (E2.ν s2 n τ).1 ∧
    (E2.ν s2 n τ).2.map Subtype.val = (E1.ν s1 n τ).2.map fun C => f '' C.1

def Same (a : E1.𝒮 × Trace Sig1) (b : E2.𝒮 × Trace Sig2) : Prop :=
  R a.1 b.1 ∧ b.2 = mapT f a.2

include hf

theorem proLoop_sim (hν : SimNu f E1 E2 R) : ∀ (ts : List ℕ) (s1 : E1.𝒮) (s2 : E2.𝒮) (σ : Trace Sig1), R s1 s2 →
    Option.Rel (Same f E1 E2 R) (proLoop E1 ts (s1, σ)) (proLoop E2 ts (s2, mapT f σ))
  | [], _, _, _, h => Option.Rel.some ⟨h, rfl⟩
  | t :: ts, s1, s2, σ, h => by
      obtain ⟨hR, hC⟩ := hν s1 s2 σ.len t h
      simp only [proLoop, len_mapT]
      rcases h1 : E1.ν s1 σ.len t with ⟨a, _ | C1⟩ <;> rcases h2 : E2.ν s2 σ.len t with ⟨b, _ | C2⟩ <;>
        rw [h1, h2] at hR hC <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hC
      · exact proLoop_sim hν ts a b σ hR
      · simp only []
        rw [hC, snoc?_map hf]
        cases σ.snoc? t C1.1 with
        | none => exact Option.Rel.none
        | some σ' => exact proLoop_sim hν ts a b σ' hR

theorem iter_sim (hμ : SimMu f E1 E2 R) (hν : SimNu f E1 E2 R) (ρ : Trace Sig1) (i : ℕ) (s1 : E1.𝒮) (s2 : E2.𝒮)
    (σ : Trace Sig1) (h : R s1 s2) :
    Option.Rel (Same f E1 E2 R) (iter E1 ρ i (s1, σ)) (iter E2 (mapT f ρ) i (s2, mapT f σ)) := by
  obtain ⟨hR, hC, hS⟩ := hμ s1 s2 σ.len (ρ.τ i) (ρ.D i) h
  show Option.Rel (Same f E1 E2 R)
    ((σ.snoc? (ρ.τ i) (ρ.D i \ (E1.μ s1 σ.len (ρ.τ i) (ρ.D i)).2.2.1 ∪ (E1.μ s1 σ.len (ρ.τ i) (ρ.D i)).2.1.1)).bind fun σ' =>
      proLoop E1 (proRange ρ i) ((E1.μ s1 σ.len (ρ.τ i) (ρ.D i)).1, σ'))
    (((mapT f σ).snoc? ((mapT f ρ).τ i) ((mapT f ρ).D i \
        (E2.μ s2 (mapT f σ).len ((mapT f ρ).τ i) ((mapT f ρ).D i)).2.2.1 ∪
        (E2.μ s2 (mapT f σ).len ((mapT f ρ).τ i) ((mapT f ρ).D i)).2.1.1)).bind fun σ' =>
      proLoop E2 (proRange (mapT f ρ) i)
        ((E2.μ s2 (mapT f σ).len ((mapT f ρ).τ i) ((mapT f ρ).D i)).1, σ'))
  rw [τ_mapT, D_mapT, proRange_mapT, len_mapT, hC, hS, ← Set.image_sdiff hf, ← Set.image_union, snoc?_map hf]
  cases σ.snoc? (ρ.τ i) ((ρ.D i \ (E1.μ s1 σ.len (ρ.τ i) (ρ.D i)).2.2.1) ∪ (E1.μ s1 σ.len (ρ.τ i) (ρ.D i)).2.1.1) with
  | none => exact Option.Rel.none
  | some σ' => exact proLoop_sim f hf E1 E2 R hν _ _ _ σ' hR

/-- **Runs under a map of the events**: if the steps respect `f`, the runs of `E2` on `f ρ` are those of
    `E1` on `ρ`, mapped. -/
theorem run_sim (h0 : R E1.s₀ E2.s₀) (hμ : SimMu f E1 E2 R) (hν : SimNu f E1 E2 R) (ρ : Trace Sig1) :
    ∀ k, Option.Rel (Same f E1 E2 R) (runA E1 ρ k) (runA E2 (mapT f ρ) k)
  | 0 => Option.Rel.some ⟨h0, (empty_mapT f).symm⟩
  | k + 1 => by
      simp only [runA]
      have ih := run_sim h0 hμ hν ρ k
      generalize runA E1 ρ k = x1 at ih ⊢
      generalize runA E2 (mapT f ρ) k = x2 at ih ⊢
      cases ih with
      | none => exact Option.Rel.none
      | @some a b h =>
          obtain ⟨a1, a2⟩ := a
          obtain ⟨b1, b2⟩ := b
          obtain ⟨hR, h2⟩ := h
          simp only at hR h2
          subst h2
          exact iter_sim f hf E1 E2 R hμ hν ρ k a1 b1 a2 hR

end Runs

end EnfflashVerified.EfNew.RunSim
