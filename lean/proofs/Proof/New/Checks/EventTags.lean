import Proof.New.Checks.NameOk

/-! # If no event of the signature has a `#` in its name, no event that a policy reads has one (`ev_noHash`) -/
namespace EnfflashVerified.Checks
open Efc
open EnfflashVerified.FreeNames (IsEv)

/-- After `front`: every event of the compiler's signature is a built-in one or one of `ps`; so without `#`, if those of `ps` are. -/
theorem ev_noHash {ps : Efc.Pol.PSig} {ψ : MFOTL} {s : Efc.Sig} {f : Formula} (h : Efc.Pol.front ps ψ = .ok (s, f))
    (hh : ∀ d ∈ ps.events, '#' ∉ d.event.toList) : ∀ e, IsEv s e → '#' ∉ e.toList := by
  intro e ⟨p, hp⟩
  obtain ⟨-, -, -, -, a, -⟩ := front_facts h
  have hev : Efc.Pol.sigEvents s = ps.events := by
    unfold Efc.Pol.front at h
    dsimp only at h
    obtain ⟨s0, -, h⟩ := Enf.except_bind_ok h
    generalize Efc.Pol.readable s0 = s1 at h
    split at h
    · exact absurd h (Front.throw_bind_ne _ _ _)
    rw [pure_bind] at h
    split at h
    · exact absurd h (Front.throw_bind_ne _ _ _)
    rename_i hev
    have e : s = s1 := by
      clear hev
      repeat' first
        | (split at h)
        | (rw [pure_bind] at h)
        | (exact absurd h (Front.throw_bind_ne _ _ _))
      all_goals first
        | cases h
        | (obtain ⟨g, hg, h⟩ := Enf.except_bind_ok h; cases h; rfl)
    rw [e]; exact Bridge.decls_eq (by simpa [bne] using hev)
  have hb : ∀ b ∈ Efc.Pol.builtins, '#' ∉ b.toList := by decide
  rcases a e p hp with ⟨h1, h2⟩ | h1
  · by_cases ht : e = "tick"
    · subst ht; decide
    · exact hh ⟨e, p.arity, p.enftype.isCausable, p.enftype.isSuppressable⟩
        (hev ▸ Bridge.mem_sigEvents.2 ⟨p, hp, h1, h2, ht, rfl, rfl, rfl⟩)
  · exact hb e h1

#print axioms ev_noHash
end EnfflashVerified.Checks
