/-
  **The compiler and the engine enforce the policy, for every trace** (`enforces_traces`, stated in `Spec/Algorithm.lean`):
  the theorem for any type of values (`Gen.enforces_traces`), for the values of the compiler.
-/
import Proof.Named.Bytes.Final
import Proof.Named.Old
import Spec.Algorithm

namespace Paper.Enforcer
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} {F G : Enforcer Sig Cau Sup} {g : F.𝒮 → G.𝒮}

/-- Two enforcers whose states correspond do the same. -/
theorem proLoop_map (hν : ∀ s σ t, G.ν (g s) σ t = (g (F.ν s σ t).1, (F.ν s σ t).2)) : ∀ (ts : List ℕ) (s : F.𝒮) (σ : Trace Sig),
    G.proLoop ts (g s, σ) = (F.proLoop ts (s, σ)).map fun x => (g x.1, x.2)
  | [], _, _ => rfl
  | t :: ts, s, σ => by
    simp only [proLoop, hν]
    rcases F.ν s σ t with ⟨s', _ | C⟩
    · exact proLoop_map hν ts s' σ
    · dsimp only
      cases σ.snoc? t C.1 with
      | none => rfl
      | some σ' => exact proLoop_map hν ts s' σ'

theorem run_map (h0 : G.s₀ = g F.s₀) (hμ : ∀ s σ t D, G.μ (g s) σ t D = (g (F.μ s σ t D).1, (F.μ s σ t D).2))
    (hν : ∀ s σ t, G.ν (g s) σ t = (g (F.ν s σ t).1, (F.ν s σ t).2)) (ρ : Trace Sig) :
    ∀ k, G.run ρ k = (F.run ρ k).map fun x => (g x.1, x.2)
  | 0 => by simp only [run, h0, Option.map_some]
  | k + 1 => by
    simp only [run, run_map h0 hμ hν ρ k]
    cases F.run ρ k with
    | none => rfl
    | some x =>
      obtain ⟨s, σ⟩ := x
      simp only [Option.map_some, Option.bind_some]
      have key : ∀ r : F.𝒮 × DBOf Sig Cau × DBOf Sig Sup,
          ((σ.snoc? (ρ.τ k) ((ρ.D k \ r.2.2.1) ∪ r.2.1.1)).bind fun σ' => G.proLoop (proRange ρ k) (g r.1, σ')) =
            ((σ.snoc? (ρ.τ k) ((ρ.D k \ r.2.2.1) ∪ r.2.1.1)).bind fun σ' => F.proLoop (proRange ρ k) (r.1, σ')).map fun x => (g x.1, x.2) := by
        rintro ⟨s', C, N⟩
        dsimp only
        cases σ.snoc? (ρ.τ k) ((ρ.D k \ N.1) ∪ C.1) with
        | none => rfl
        | some σ' => exact proLoop_map hν _ s' σ'
      have h := key (F.μ s σ (ρ.τ k) (ρ.D k))
      refine Eq.trans ?_ h
      exact congrArg (fun r : G.𝒮 × DBOf Sig Cau × DBOf Sig Sup =>
        (σ.snoc? (ρ.τ k) ((ρ.D k \ r.2.2.1) ∪ r.2.1.1)).bind fun σ' => G.proLoop (proRange ρ k) (r.1, σ')) (hμ s σ (ρ.τ k) (ρ.D k))

end Paper.Enforcer

namespace EnfflashVerified.Named
open Paper Aeneas Aeneas.Std enfflash_core

/-- The state, in both forms. -/
def State.gen : State → Gen.State V
  | .running p e => .running p e
  | .stopped => .stopped
  | .illegal => .illegal

section
variable (M : Meaning) (E : Finset (String × ℕ)) (H : Host) (sg : Efc.Sig) (c : Efc.Core.Compiled)

theorem create_gen : Gen.create H.gen c = create H c := rfl

theorem enforcer_gen (ord : ℕ → DB (voc M E).toSignature → List (Paper.Event (voc M E).toSignature)) (ρ : Trace (voc M E).toSignature) (k : ℕ) :
    (Gen.enforcer M.gen E H.gen sg c ord).run ρ k = ((enforcer M E H sg c ord).run ρ k).map fun x => (State.gen x.1, x.2) := by
  refine Enforcer.run_map (F := enforcer M E H sg c ord) (G := Gen.enforcer M.gen E H.gen sg c ord) (g := State.gen) ?_ ?_ ?_ ρ k
  · simp only [Gen.enforcer, enforcer, create_gen]
    cases value? (create H c) <;> rfl
  · intro s σ t D
    cases s with
    | stopped => rfl
    | illegal => rfl
    | running p e =>
      have h : Gen.react M.gen E H.gen c p e σ.len t (ord σ.len D) = react M E H c p e σ.len t (ord σ.len D) := rfl
      simp only [Gen.enforcer, enforcer, State.gen, h]
      cases value? (react M E H c p e σ.len t (ord σ.len D)) with
      | none => rfl
      | some e' =>
        dsimp only
        by_cases hl : Legal M E c (Causable M E sg) (events e'.caused.val) ∧ Legal M E c (Suppressable M E sg) (events e'.suppressed.val)
        · rw [if_pos hl]; exact if_pos hl
        · rw [if_neg hl]; exact if_neg hl
  · intro s σ t
    cases s with
    | stopped => rfl
    | illegal => rfl
    | running p e =>
      have h : Gen.act M.gen E H.gen c p e σ.len t = act M E H c p e σ.len t := rfl
      simp only [Gen.enforcer, enforcer, State.gen, h]
      cases value? (act M E H c p e σ.len t) with
      | none => rfl
      | some r =>
        obtain ⟨b, e'⟩ := r
        cases b with
        | false => rfl
        | true =>
          dsimp only
          by_cases hl : Legal M E c (Causable M E sg) (events e'.caused.val)
          · rw [if_pos hl]; exact if_pos hl
          · rw [if_neg hl]; exact if_neg hl

end

/-- **The compiler and the engine enforce the policy, for every trace.** -/
theorem enforces_traces : EnforcesTraces := by
  intro py fs sg f c hc
  obtain ⟨ht, h⟩ := Gen.enforces_traces (V := V) py fs sg f c hc
  refine ⟨ht, fun M hM hf => ?_⟩
  obtain ⟨E, hE, φ, hφ, hcl, num, hnum, h⟩ := h M.gen (meaning_gen hM) (geq_gen hM) (consts_gen hf)
  refine ⟨E, hE, φ, (formula_gen M E f).symm.trans hφ, hcl, num, hnum, fun H hB ord hord ρ hρ hsig => ?_⟩
  obtain ⟨σ', hsat, hrun⟩ := h H.gen (behaves_gen hB) (host_gen hf H) ord hord ρ hρ hsig
  refine ⟨σ', hsat, fun k => ?_⟩
  obtain ⟨s, σ, h1, h2, h3⟩ := hrun k
  rw [enforcer_gen] at h1
  obtain ⟨⟨s', σ1⟩, h4, h5⟩ := Option.map_eq_some_iff.1 h1
  simp only [Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  refine ⟨s', _, h4, ?_, fun hs => h3 ?_⟩
  · rintro rfl; exact h2 rfl
  · cases s' <;> first | exact absurd rfl hs | (intro h; cases h)

end EnfflashVerified.Named
