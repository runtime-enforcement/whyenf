/-
  The structure of the compiled program extended with the rows of the lets that compression
  drops (`extItems`), added in the order of the items by their clauses: there every dropped
  let has the rows of its clause (`RowsOut`, `RowsIn`), and the other events are unchanged
  (`extItems_spec`).
-/
import Proof.Compiler.Dropped
import Spec.Env
namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} (M : EFNames V)

/-- The rows of the let `a`, given by its clause on `σ`. -/
def letRows (σ : Draft.Str S.voc) (i : ℕ) (a : EF.LetDef) : Set (S.voc.ℰ × List S.voc.𝔻) :=
  {ev | ev.1 = M.rel a.name ∧ ∃ v', EHolds M σ v' i a.clause ∧
    List.Forall₂ (fun p d => v' (M.var p) = d) (a.params.map (·.1)) ev.2}

/-- `σ` with the rows of the let `a`. -/
def extLet (σ : Draft.Str S.voc) (a : EF.LetDef) : Draft.Str S.voc :=
  ⟨σ.τ, fun i => σ.D i ∪ letRows M σ i a⟩

/-- `σ` with the rows of the lets among `its` whose names are not in `kept`, in order. -/
def extItems (kept : List String) : Draft.Str S.voc → List EF.Item → Draft.Str S.voc
  | σ, [] => σ
  | σ, .let_ a :: its => if a.name ∈ kept then extItems kept σ its else extItems kept (extLet M σ a) its
  | σ, _ :: its => extItems kept σ its

variable {M}

theorem extItems_τ (kept : List String) : ∀ (σ : Draft.Str S.voc) (its : List EF.Item),
    (extItems M kept σ its).τ = σ.τ
  | σ, [] => rfl
  | σ, .let_ a :: its => by
    simp only [extItems]
    split
    · exact extItems_τ kept σ its
    · exact extItems_τ kept _ its
  | σ, .table _ :: its | σ, .agg _ :: its | σ, .top _ :: its => extItems_τ kept σ its

/-- What adding the rows of the dropped lets gives: the other events are unchanged, and the
    dropped lets have the rows of their clauses. -/
def ExtSpec (kept : List String) (σ σA : Draft.Str S.voc) (its : List EF.Item) : Prop :=
  (∀ i ev, (∀ a, Dropped kept its a → ev.1 ≠ M.rel a.name) → (ev ∈ σA.D i ↔ ev ∈ σ.D i)) ∧
    (∀ a, Dropped kept its a → ∀ i, RowsOut M σA i a ∧ RowsIn M σA i a) ∧ σA.τ = σ.τ

theorem extItems_spec (kept : List String) (all Nm : List String)
    (hinj : ∀ n ∈ Nm, ∀ m ∈ Nm, M.rel n = M.rel m → n = m) (hcmp : ∀ n ∈ Nm, ∀ op, M.rel n ≠ M.cmp op)
    (hall : ∀ n ∈ all, n ∈ Nm) :
    ∀ (its : List EF.Item) (seen : List String) (σ : Draft.Str S.voc),
    EF.itemsOrderedAux all seen its = true → (its.map EF.Item.defName).Nodup →
    (∀ it ∈ its, it.defName ∈ all ∧ it.defName ∉ seen) →
    (∀ it ∈ its, ∀ c ∈ it.clauses, ∀ n ∈ EF.clauseNames c, n ∈ Nm) →
    (∀ a, Dropped kept its a → ∀ i, ∀ ev ∈ σ.D i, ev.1 ≠ M.rel a.name) →
    ExtSpec (M := M) kept σ (extItems M kept σ its) its
  | [], seen, σ, _, _, _, _, _ => by
    refine ⟨fun _ _ _ => Iff.rfl, fun a ha => ?_, rfl⟩
    exact absurd ha.1 (by simp)
  | it :: its, seen, σ, hord, hnd, hnm, hcn, hbase => by
    simp only [EF.itemsOrderedAux, Bool.and_eq_true] at hord
    obtain ⟨hhead, hord⟩ := hord
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnm' : ∀ x ∈ its, x.defName ∈ all ∧ x.defName ∉ it.defName :: seen := by
      intro x hx
      refine ⟨(hnm x (.tail _ hx)).1, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hnd.1 (h ▸ List.mem_map_of_mem hx), (hnm x (.tail _ hx)).2⟩
    have hcn' : ∀ x ∈ its, ∀ c ∈ x.clauses, ∀ n ∈ EF.clauseNames c, n ∈ Nm :=
      fun x hx => hcn x (.tail _ hx)
    have hdrop : ∀ a, Dropped kept its a → Dropped kept (it :: its) a :=
      fun a ha => ⟨.tail _ ha.1, ha.2⟩
    -- the dropped lets of the rest have names other than the head's
    have hne : ∀ a, Dropped kept its a → a.name ≠ it.defName := fun a ha h =>
      hnd.1 (h ▸ List.mem_map_of_mem (f := EF.Item.defName) ha.1)
    have hNm : ∀ a, Dropped kept (it :: its) a → a.name ∈ Nm := fun a ha =>
      hall _ (hnm _ ha.1).1
    -- not a dropped let: the structure is unchanged
    have keep : extItems M kept σ (it :: its) = extItems M kept σ its →
        (∀ a, Dropped kept (it :: its) a → Dropped kept its a) →
        ExtSpec (M := M) kept σ (extItems M kept σ (it :: its)) (it :: its) := by
      intro he hd
      obtain ⟨h1, h2, h3⟩ := extItems_spec kept all Nm hinj hcmp hall its _ σ hord hnd.2 hnm' hcn'
        (fun a ha => hbase a (hdrop a ha))
      rw [he]
      exact ⟨fun i ev hev => h1 i ev fun a ha => hev a (hdrop a ha),
        fun a ha => h2 a (hd a ha), h3⟩
    cases it with
    | let_ a =>
      by_cases hk : a.name ∈ kept
      · have he : extItems M kept σ (.let_ a :: its) = extItems M kept σ its := by
          simp [extItems, hk]
        exact keep he fun b hb => ⟨(List.mem_cons.1 hb.1).resolve_left fun h => by
          cases h; exact hb.2 hk, hb.2⟩
      · have he : extItems M kept σ (.let_ a :: its) = extItems M kept (extLet M σ a) its := by
          simp [extItems, hk]
        have hda : Dropped kept (.let_ a :: its) a := ⟨.head _, hk⟩
        have hbase' : ∀ b, Dropped kept its b → ∀ i, ∀ ev ∈ (extLet M σ a).D i, ev.1 ≠ M.rel b.name := by
          intro b hb i ev hev hevb
          rcases hev with hev | ⟨hea, -⟩
          · exact hbase b (hdrop b hb) i ev hev hevb
          · exact hne b hb (hinj _ (hNm b (hdrop b hb)) _ (hNm a hda) (hevb.symm.trans hea))
        obtain ⟨h1, h2, h3⟩ := extItems_spec kept all Nm hinj hcmp hall its _ (extLet M σ a) hord hnd.2
          hnm' hcn' hbase'
        rw [he]
        -- the events outside the dropped lets of the rest are those of `extLet σ a`
        have hsame : ∀ i, SameAt M (extItems M kept (extLet M σ a) its) σ i
            (EF.clauseNames a.clause) := by
          intro i ev hev
          have hout : ∀ b, Dropped kept (.let_ a :: its) b → ev.1 ≠ M.rel b.name := by
            intro b hb hevb
            have hbN := hNm b hb
            have hbs : b.name ∉ seen := (hnm _ hb.1).2
            have hball : b.name ∈ all := (hnm _ hb.1).1
            rcases hev with ⟨n, hn, hen⟩ | ⟨op, hop⟩
            · have hnN : n ∈ Nm := hcn _ (.head _) a.clause (by simp [EF.Item.clauses]) n hn
              have := hinj n hnN b.name hbN (hen.symm.trans hevb); subst this
              have hh := List.all_eq_true.1 hhead a.clause (by simp [EF.Item.clauses])
              have := List.all_eq_true.1 hh _ hn
              simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not, decide_eq_true_eq] at this
              rcases this with h | h
              · exact h hball
              · exact hbs h
            · exact hcmp _ hbN op (hevb.symm.trans hop)
          rw [h1 i ev fun b hb => hout b (hdrop b hb)]
          constructor
          · rintro (h | ⟨hea, -⟩)
            · exact h
            · exact absurd hea (hout a hda)
          · exact .inl
        have hcl : ∀ i v', EHolds M (extItems M kept (extLet M σ a) its) v' i a.clause ↔
            EHolds M σ v' i a.clause := fun i v' => eholds_congr (hsame i) v'
        have hna : ∀ i ev, ev.1 = M.rel a.name →
            (ev ∈ (extItems M kept (extLet M σ a) its).D i ↔ ev ∈ (extLet M σ a).D i) := by
          intro i ev hea
          refine h1 i ev fun b hb hevb => hne b hb ?_
          exact (hinj _ (hNm b (hdrop b hb)) _ (hNm a hda) (hevb.symm.trans hea))
        refine ⟨fun i ev hev => ?_, fun b hb i => ?_, h3⟩
        · rw [h1 i ev fun b hb => hev b (hdrop b hb)]
          constructor
          · rintro (h | ⟨hea, -⟩)
            · exact h
            · exact absurd hea (hev a hda)
          · exact .inl
        · rcases List.mem_cons.1 hb.1 with hba | hb1
          · cases hba
            refine ⟨fun ev hev hea => ?_, fun ds ⟨v', hv', hf⟩ => ?_⟩
            · rcases (hna i ev hea).1 hev with h | ⟨-, v', hv', hf⟩
              · exact absurd hea (hbase a hda i ev h)
              · exact ⟨v', (hcl i v').2 hv', hf⟩
            · exact ⟨(M.rel a.name, ds), (hna i _ rfl).2 (.inr ⟨rfl, v', (hcl i v').1 hv', hf⟩), rfl, rfl⟩
          · exact h2 b ⟨hb1, hb.2⟩ i
    | table d =>
      refine keep (by simp [extItems]) fun b hb => ⟨(List.mem_cons.1 hb.1).resolve_left (by simp), hb.2⟩
    | agg d =>
      refine keep (by simp [extItems]) fun b hb => ⟨(List.mem_cons.1 hb.1).resolve_left (by simp), hb.2⟩
    | top d =>
      refine keep (by simp [extItems]) fun b hb => ⟨(List.mem_cons.1 hb.1).resolve_left (by simp), hb.2⟩

end EnfflashVerified
