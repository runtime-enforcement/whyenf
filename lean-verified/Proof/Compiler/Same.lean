/-
  A clause depends only on the events of the names it mentions and of comparisons
  (`eholds_congr`), so that the structure with the rows of the inlined aliases and the
  engine's agree on the clauses of the compiled program.
-/
import Proof.Compiler.Filter
import Proof.Compiler.Clause
import Proof.Compiler.Load
namespace EnfflashVerified
open Paper Efc LoadProof

variable {V : Type} {S : EnfflashCore.Sem V} (M : EFNames V)

/-- `σ` and `σ'` have the same events at `i` among those of the names `ns` and of comparisons. -/
def SameAt (σ σ' : Str S.voc.toSignature) (i : ℕ) (ns : List String) : Prop :=
  ∀ ev, ((∃ n ∈ ns, ev.e = M.rel n) ∨ ∃ op, ev.e = M.cmp op) → (ev ∈ σ.D i ↔ ev ∈ σ'.D i)

variable {M}

theorem SameAt.mono {σ σ' : Str S.voc.toSignature} {i : ℕ} {ns ns' : List String}
    (h : SameAt M σ σ' i ns) (hs : ∀ n ∈ ns', n ∈ ns) : SameAt M σ σ' i ns' :=
  fun ev hev => h ev (hev.imp (fun ⟨n, hn, he⟩ => ⟨n, hs n hn, he⟩) id)

theorem SameAt.symm {σ σ' : Str S.voc.toSignature} {i : ℕ} {ns : List String}
    (h : SameAt M σ σ' i ns) : SameAt M σ' σ i ns := fun ev hev => (h ev hev).symm

theorem feF_scongr {σ σ' : Str S.voc.toSignature} {i : ℕ} (v : Val S.voc) :
    ∀ (f : EF.FE), SameAt M σ σ' i (EF.feNames f) → ((feF M f).sat σ v i ↔ (feF M f).sat σ' v i)
  | .bool true, _ => by simp [feF, UFormula.sat]
  | .bool false, _ => by simp [feF, UFormula.bot, UFormula.sat]
  | .lookup n ts, h => by
    simp only [feF, UFormula.sat]
    constructor
    · rintro ⟨ds, hd, ev, hev, he, ha⟩
      exact ⟨ds, hd, ev, (h ev (.inl ⟨n, by simp [EF.feNames], he⟩)).1 hev, he, ha⟩
    · rintro ⟨ds, hd, ev, hev, he, ha⟩
      exact ⟨ds, hd, ev, (h ev (.inl ⟨n, by simp [EF.feNames], he⟩)).2 hev, he, ha⟩
  | .cmp l op r, h => by
    simp only [feF, UFormula.sat]
    constructor
    · rintro ⟨ds, hd, ev, hev, he, ha⟩
      exact ⟨ds, hd, ev, (h ev (.inr ⟨op, he⟩)).1 hev, he, ha⟩
    · rintro ⟨ds, hd, ev, hev, he, ha⟩
      exact ⟨ds, hd, ev, (h ev (.inr ⟨op, he⟩)).2 hev, he, ha⟩
  | .and a b, h => by
    simp only [feF, UFormula.sat]
    rw [feF_scongr v a (h.mono fun n hn => by simp [EF.feNames, hn]),
      feF_scongr v b (h.mono fun n hn => by simp [EF.feNames, hn])]
  | .or a b, h => by
    simp only [feF, UFormula.or, UFormula.sat]
    rw [feF_scongr v a (h.mono fun n hn => by simp [EF.feNames, hn]),
      feF_scongr v b (h.mono fun n hn => by simp [EF.feNames, hn])]
  | .not a, h => by
    simp only [feF, UFormula.sat]
    rw [feF_scongr v a (h.mono fun n hn => by simp [EF.feNames, hn])]

/-- **A clause holds alike on two structures with the same events of the names it mentions.** -/
theorem eholds_congr {σ σ' : Str S.voc.toSignature} {i : ℕ} {c : EF.EClause}
    (h : SameAt M σ σ' i (EF.clauseNames c)) (v : Val S.voc) :
    EHolds M σ v i c ↔ EHolds M σ' v i c := by
  have hf := feF_scongr v c.filter (h.mono fun n hn => by simp [EF.clauseNames, hn])
  have hg : ∀ g ∈ c.patterns, ∀ p ∈ g, (GPHolds M σ v i p ↔ GPHolds M σ' v i p) := by
    intro g hg p hp
    cases p with
    | eqConst x c => rfl
    | event ep =>
      have hn : ep.name ∈ EF.clauseNames c := by
        simp only [EF.clauseNames, List.mem_append, List.mem_flatMap, List.mem_filterMap]
        exact .inl ⟨g, hg, _, hp, rfl⟩
      simp only [GPHolds]
      constructor
      · rintro ⟨ev, hev, he, ha⟩; exact ⟨ev, (h ev (.inl ⟨_, hn, he⟩)).1 hev, he, ha⟩
      · rintro ⟨ev, hev, he, ha⟩; exact ⟨ev, (h ev (.inl ⟨_, hn, he⟩)).2 hev, he, ha⟩
  simp only [EHolds]
  rw [hf]
  constructor
  · rintro ⟨hp, hf'⟩
    refine ⟨hp.imp id fun ⟨g, hg', hall⟩ => ⟨g, hg', fun p hp => (hg g hg' p hp).1 (hall p hp)⟩, hf'⟩
  · rintro ⟨hp, hf'⟩
    refine ⟨hp.imp id fun ⟨g, hg', hall⟩ => ⟨g, hg', fun p hp => (hg g hg' p hp).2 (hall p hp)⟩, hf'⟩

end EnfflashVerified
