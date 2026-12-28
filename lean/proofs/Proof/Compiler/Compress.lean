/-
  `compressAliasLets` as a chain of inlinings: each step inlines a let item of the program into
  every clause, and drops it (`Compressed`). Each item of the result comes from an item of the
  input with its clauses mapped (`mapClauses_items`).
-/
import Proof.Compiler.Inline

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

theorem mapItems_mem {f : EF.EClause → Except String EF.EClause} {drop : String} :
    ∀ {its its' : List EF.Item}, EF.mapItems f drop its = .ok its' →
      ∀ it' ∈ its', ∃ it ∈ its, EF.mapItem f drop it = .ok (some it')
  | [], its', h, it', hm => by
    simp only [EF.mapItems, pure, Except.pure, Except.ok.injEq] at h; subst h; cases hm
  | it :: its, its', h, it', hm => by
    simp only [EF.mapItems] at h
    obtain ⟨o, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases o with
    | none =>
      obtain ⟨x, hx, hx'⟩ := mapItems_mem h2 it' hm
      exact ⟨x, .tail _ hx, hx'⟩
    | some i0 =>
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨it, .head _, h1⟩
      · obtain ⟨x, hx, hx'⟩ := mapItems_mem h2 it' hm
        exact ⟨x, .tail _ hx, hx'⟩

theorem mapRules_mem {f : EF.EClause → Except String EF.EClause} :
    ∀ {rs rs' : List EF.RuleDef}, EF.mapRules f rs = .ok rs' →
      ∀ r' ∈ rs', ∃ r ∈ rs, ∃ t, f r.trigger = .ok t ∧ r' = { r with trigger := t }
  | [], rs', h, r', hm => by
    simp only [EF.mapRules, pure, Except.pure, Except.ok.injEq] at h; subst h; cases hm
  | r :: rs, rs', h, r', hm => by
    simp only [EF.mapRules] at h
    obtain ⟨t, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨r, .head _, t, h1, rfl⟩
    · obtain ⟨x, hx, hx'⟩ := mapRules_mem h2 r' hm
      exact ⟨x, .tail _ hx, hx'⟩

theorem mapClauses_out {p q : EF.Program} {f : EF.EClause → Except String EF.EClause} {drop : String}
    (h : EF.mapClauses p f drop = .ok q) :
    (∀ it' ∈ q.items, ∃ it ∈ p.items, EF.mapItem f drop it = .ok (some it')) ∧
    (∀ r' ∈ q.rules, ∃ r ∈ p.rules, ∃ t, f r.trigger = .ok t ∧ r' = { r with trigger := t }) := by
  simp only [EF.mapClauses] at h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨rules, hr, h⟩ := bind_ok' h
  obtain ⟨items, hi, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨mapItems_mem hi, mapRules_mem hr⟩

/-- `p` compresses to `q`: a chain of inlinings of let items. -/
inductive Compressed : EF.Program → EF.Program → Prop
  | refl (p : EF.Program) : Compressed p p
  | step {p p' q : EF.Program} (a : EF.LetDef) (ha : EF.Item.let_ a ∈ p.items)
      (hs : EF.aliasSafe p a = true)
      (h : EF.mapClauses p (EF.inlineInClause a) a.name = .ok p') (hq : Compressed p' q) :
      Compressed p q

theorem itemLets_mem {p : EF.Program} {a : EF.LetDef} (h : a ∈ p.itemLets) : EF.Item.let_ a ∈ p.items := by
  simp only [EF.Program.itemLets, List.mem_filterMap] at h
  obtain ⟨it, hit, he⟩ := h
  cases it <;> simp_all

theorem compressN_chain : ∀ (fuel : ℕ) {p q : EF.Program},
    EF.compressAliasLetsN fuel p = .ok q → Compressed p q
  | 0, p, q, h => by
    simp only [EF.compressAliasLetsN, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .refl _
  | fuel + 1, p, q, h => by
    simp only [EF.compressAliasLetsN] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact .refl _
    · rename_i a ha
      obtain ⟨p', h1, h2⟩ := bind_ok' h
      have hp := List.find?_some ha
      simp only [Bool.and_eq_true] at hp
      exact .step a (itemLets_mem (List.mem_of_find?_eq_some ha)) hp.2 h1 (compressN_chain fuel h2)

theorem compress_chain {p q : EF.Program} (h : EF.compressAliasLets p = .ok q) : Compressed p q :=
  compressN_chain _ h

end EnfflashVerified
