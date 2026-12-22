/-
  **The fresh variables of the lets' clauses** are below a bound (`letsMax`): the largest
  counter a let's `compileVariant` reaches (`compileLets_has_le`); the snow clause of a `.now` let
  ends at its `compileLet`'s counter (`compileLet_now_snow`).
-/
import Proof.Compiler.StagesLet

namespace EnfflashVerified
open Paper Efc LoadProof

/-- The largest counter the first variants of `compileLets` reach. -/
def letsMax (sg : Efc.Sig) (letMap : Efc.AMap Enf.TLet) (mh en : List String) :
    List Enf.TLet → ℕ → ℕ
  | [], c => c
  | cl :: rest, c =>
    match EF.compileVariants sg letMap mh en cl (EF.parseLabelName cl.name).1 (EF.letVariants cl) c with
    | .ok (_, c') =>
      max (match EF.compileVariant sg letMap mh en cl (EF.parseLabelName cl.name).1 cl.name cl.switchPos c with
        | .ok (_, c1) => c1 | .error _ => 0) (letsMax sg letMap mh en rest c')
    | .error _ => c

/-- `compileLets_has`, with the counter below `letsMax`. -/
theorem compileLets_has_le {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String} :
    ∀ {lets : List Efc.Enf.TLet} {n : ℕ} {items : List EF.Item},
    EF.compileLets sg letMap mh en lets n = .ok items → ∀ cl ∈ lets,
    ∃ c it c', EF.compileVariant sg letMap mh en cl (EF.parseLabelName cl.name).1 cl.name cl.switchPos c
      = .ok (it, c') ∧ it ∈ items ∧ c' ≤ letsMax sg letMap mh en lets n
  | [], n, items, h, cl, hcl => by cases hcl
  | cl0 :: lets, n, items, h, cl, hcl => by
    simp only [EF.compileLets] at h
    obtain ⟨⟨its, c⟩, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hcl with rfl | hcl
    · have hv : ∃ vs, EF.letVariants cl = (cl.name, cl.switchPos) :: vs := by
        unfold EF.letVariants; split <;> exact ⟨_, rfl⟩
      obtain ⟨vs, hv⟩ := hv
      have h1' := h1
      rw [hv] at h1'
      simp only [EF.compileVariants] at h1'
      obtain ⟨⟨a, c1⟩, h1a, h1'⟩ := bind_ok' h1'
      obtain ⟨⟨r, c2⟩, -, h1'⟩ := bind_ok' h1'
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1'
      obtain ⟨rfl, -⟩ := h1'
      refine ⟨n, a, c1, h1a, List.mem_append_left _ (.head _), ?_⟩
      simp only [letsMax, h1, h1a]
      exact le_max_left _ _
    · obtain ⟨c0, it, c', h3, hit, hle⟩ := compileLets_has_le h2 cl hcl
      refine ⟨c0, it, c', h3, List.mem_append_right _ hit, ?_⟩
      simp only [letsMax, h1]
      exact le_trans hle (le_max_right _ _)

/-- The snow clause of a `.now` let (neither forced to be a filter nor exact) ends at the
    counter of its `compileLet`. -/
theorem compileLet_now_snow {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {nm : String}
    {label : Option String} {args : List (Efc.TVar × Option Efc.Ty)} {pf held : Bool}
    {t : Efc.Enf.Trigger} {it : EF.Item} {n n' : ℕ}
    (h : (EF.compileLet sg letMap nm label args false pf (.now t) held false).run n = .ok (it, n')) :
    ∃ d n0, it = .let_ d ∧ (EF.snowTriggerToClause sg letMap t).run n0 = .ok (d.clause, n') := by
  simp only [EF.compileLet] at h
  split at h
  · exact (cm_throw_bind h).elim
  obtain ⟨_, n0, -, h⟩ := cm_bind h
  split at h
  · exact (cm_throw_bind h).elim
  obtain ⟨_, n1, -, h⟩ := cm_bind h
  obtain ⟨y, n2, hy, h⟩ := cm_bind h
  split at h
  · split at h
    · exact (cm_throw_bind h).elim
    · obtain ⟨_, n3, h3, h⟩ := cm_bind h
      obtain ⟨-, rfl⟩ := cm_pure h3
      obtain ⟨rfl, rfl⟩ := cm_pure h
      exact ⟨_, n1, rfl, hy⟩
  · obtain ⟨_, n3, h3, h⟩ := cm_bind h
    obtain ⟨-, rfl⟩ := cm_pure h3
    obtain ⟨rfl, rfl⟩ := cm_pure h
    exact ⟨_, n1, rfl, hy⟩

end EnfflashVerified
