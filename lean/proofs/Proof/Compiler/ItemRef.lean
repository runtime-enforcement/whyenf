/-
  `ItemRef` is transitive, and `reorderProgram` (`reorder_ref`) refines every item.
-/
import Proof.Compiler.CompressRef
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc
namespace EnfflashVerified

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {σ : Draft.Str S.voc}

theorem itemY_eq {d d' : EF.LetDef} (he : ∀ c, { d' with clause := c } = { d with clause := c }) :
    itemY (S := S) M (.let_ d') = itemY M (.let_ d) := by
  have : d'.params = d.params := by simpa using congrArg EF.LetDef.params (he d.clause)
  simp [itemY, this]

theorem itemY_eq_table {d d' : EF.TableDef}
    (he : ∀ c r, { d' with add := c, remove := r } = { d with add := c, remove := r }) :
    itemY (S := S) M (.table d') = itemY M (.table d) := by
  have : d'.columns = d.columns := by simpa using congrArg EF.TableDef.columns (he d.add d.remove)
  simp [itemY, this]

theorem OptRef.trans {Y : Set S.voc.𝕍} : ∀ {r r' r'' : Option EF.EClause},
    OptRef M σ Y r r' → OptRef M σ Y r' r'' → OptRef M σ Y r r''
  | none, none, none, _, _ => trivial
  | some _, some _, some _, h, h' => Ref.trans h h'
  | none, some _, _, h, _ => h.elim
  | some _, none, _, h, _ => h.elim
  | none, none, some _, _, h => h.elim
  | some _, some _, none, _, h => h.elim

theorem ItemRef.trans {it it' it'' : EF.Item} (h1 : ItemRef M σ it it') (h2 : ItemRef M σ it' it'') :
    ItemRef M σ it it'' := by
  cases it <;> cases it' <;> cases it'' <;> simp only [ItemRef] at h1 h2 ⊢ <;> try (exact h1.elim)
  all_goals (try exact h2.elim)
  · rename_i d d' d''
    exact ⟨fun c => (h2.1 c).trans (h1.1 c), h1.2.trans (itemY_eq h1.1 ▸ h2.2)⟩
  · rename_i d d' d''
    refine ⟨fun c r => (h2.1 c r).trans (h1.1 c r), h1.2.1.trans (itemY_eq_table h1.1 ▸ h2.2.1), ?_⟩
    have h4 := h2.2.2
    rw [itemY_eq_table h1.1] at h4
    exact OptRef.trans h1.2.2 h4
  · rename_i d d' d''
    exact ⟨fun c => (h2.1 c).trans (h1.1 c), h1.2.trans h2.2⟩
  · rename_i d d' d''
    exact ⟨fun c => (h2.1 c).trans (h1.1 c), h1.2.trans h2.2⟩

/-- A map of clauses that keeps every clause, at the same values. -/
def KeepsClauses (M : EFNames V) (σ : Draft.Str S.voc) (f : EF.EClause → Except String EF.EClause) :
    Prop :=
  ∀ c c', f c = .ok c' → ∀ v i, EHolds M σ v i c ↔ EHolds M σ v i c'

theorem keeps_cref {f : EF.EClause → Except String EF.EClause} (hf : KeepsClauses M σ f)
    {c c' : EF.EClause} (h : f c = .ok c') (Y : Set S.voc.𝕍) : Ref M σ Y c c' :=
  ⟨fun v i hv => ⟨v, fun _ _ => rfl, (hf c c' h v i).1 hv⟩, fun v i hv => (hf c c' h v i).2 hv⟩

theorem mapItem_ref {f : EF.EClause → Except String EF.EClause} (hf : KeepsClauses M σ f)
    {drop : String} {it it' : EF.Item} (h : EF.mapItem f drop it = .ok (some it')) :
    ItemRef M σ it it' := by
  cases it with
  | let_ d =>
    simp only [EF.mapItem] at h
    split at h
    · simp [pure, Except.pure] at h
    obtain ⟨c', hc', h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨fun _ => rfl, keeps_cref hf hc' _⟩
  | table d =>
    simp only [EF.mapItem] at h
    obtain ⟨td', h1, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    simp only [EF.mapTable] at h1
    obtain ⟨ad, hadd, h1⟩ := bind_ok' h1
    obtain ⟨rm, hrm, h1⟩ := bind_ok' h1
    simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1
    refine ⟨fun _ _ => rfl, keeps_cref hf hadd _, ?_⟩
    cases hrem : d.remove with
    | none =>
      rw [hrem] at hrm
      simp only [Option.mapM, pure, Except.pure, Except.ok.injEq] at hrm; subst hrm
      trivial
    | some r =>
      rw [hrem] at hrm
      simp only [Option.mapM] at hrm
      obtain ⟨r', hr', hrm⟩ := bind_ok' hrm
      simp only [pure, Except.pure, Except.ok.injEq] at hrm; subst hrm
      exact keeps_cref hf hr' _
  | agg d =>
    simp only [EF.mapItem] at h
    obtain ⟨c', hc', h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨fun _ => rfl, keeps_cref hf hc' _⟩
  | top d =>
    simp only [EF.mapItem] at h
    obtain ⟨c', hc', h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨fun _ => rfl, keeps_cref hf hc' _⟩

/-- **Reordering guards refines every item.** -/
theorem reorder_ref (p : EF.Program) :
    ∀ it' ∈ (EF.reorderProgram p).items, ∃ it ∈ p.items, ItemRef M σ it it' := by
  intro it' hit'
  unfold EF.reorderProgram at hit'
  split at hit'
  · rename_i q hq
    obtain ⟨it, hit, hmi⟩ := (mapClauses_out hq).1 it' hit'
    refine ⟨it, hit, mapItem_ref ?_ hmi⟩
    intro c c' hc v i
    simp only [pure, Except.pure, Except.ok.injEq] at hc; subst hc
    exact (reorder_eholds c).symm
  · exact ⟨it', hit', itemRef_refl it'⟩

end EnfflashVerified
