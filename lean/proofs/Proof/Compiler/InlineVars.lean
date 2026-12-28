/-
  Inlining brings no new names (`inline_vars`): the variables of the inlined clause are those
  of the clause and of the alias.
-/
import Proof.Compiler.Compress
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc
namespace EnfflashVerified

/-- A new name is an old one, or the name it renames. -/
def RenOf (m : List (String × String)) (old : List String) (y : String) : Prop :=
  ∃ x ∈ old, y = EF.renameVar m x

mutual
theorem teVars_rename {m : List (String × String)} : ∀ (t : EF.TE) (y : String),
    y ∈ EF.teVars (EF.renameTerm m t) → RenOf m (EF.teVars t) y
  | .var x, y, h => ⟨x, by simp [EF.teVars], by simpa [EF.renameTerm, EF.teVars] using h⟩
  | .lit _, y, h => by simp [EF.renameTerm, EF.teVars] at h
  | .app _ ts, y, h => by
    simp only [EF.renameTerm, EF.teVars] at h
    obtain ⟨x, hx, rfl⟩ := tesVars_rename ts y h
    exact ⟨x, by simpa [EF.teVars] using hx, rfl⟩
theorem tesVars_rename {m : List (String × String)} : ∀ (ts : List EF.TE) (y : String),
    y ∈ EF.tesVars (EF.renameTerms m ts) → RenOf m (EF.tesVars ts) y
  | [], y, h => by simp [EF.renameTerms, EF.tesVars] at h
  | t :: ts, y, h => by
    simp only [EF.renameTerms, EF.tesVars, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨x, hx, rfl⟩ := teVars_rename t y h; exact ⟨x, by simp [EF.tesVars, hx], rfl⟩
    · obtain ⟨x, hx, rfl⟩ := tesVars_rename ts y h; exact ⟨x, by simp [EF.tesVars, hx], rfl⟩
end

theorem feVars_rename {m : List (String × String)} : ∀ (f : EF.FE) (y : String),
    y ∈ EF.feVars (EF.renameFilter m f) → RenOf m (EF.feVars f) y
  | .bool _, y, h => by simp [EF.renameFilter, EF.feVars] at h
  | .lookup _ ts, y, h => by
    simp only [EF.renameFilter, EF.feVars] at h
    obtain ⟨x, hx, rfl⟩ := tesVars_rename ts y h
    exact ⟨x, by simpa [EF.feVars] using hx, rfl⟩
  | .cmp l _ r, y, h => by
    simp only [EF.renameFilter, EF.feVars, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨x, hx, rfl⟩ := teVars_rename l y h; exact ⟨x, by simp [EF.feVars, hx], rfl⟩
    · obtain ⟨x, hx, rfl⟩ := teVars_rename r y h; exact ⟨x, by simp [EF.feVars, hx], rfl⟩
  | .and a b, y, h | .or a b, y, h => by
    simp only [EF.renameFilter, EF.feVars, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨x, hx, rfl⟩ := feVars_rename a y h; exact ⟨x, by simp [EF.feVars, hx], rfl⟩
    · obtain ⟨x, hx, rfl⟩ := feVars_rename b y h; exact ⟨x, by simp [EF.feVars, hx], rfl⟩
  | .not a, y, h => by
    simp only [EF.renameFilter, EF.feVars] at h
    obtain ⟨x, hx, rfl⟩ := feVars_rename a y h
    exact ⟨x, by simpa [EF.feVars] using hx, rfl⟩

theorem gpVars_rename {m : List (String × String)} (g : EF.GP) (y : String)
    (h : y ∈ EF.gpVars (EF.renameGuard m g)) : RenOf m (EF.gpVars g) y := by
  cases g with
  | event ep =>
    simp only [EF.renameGuard, EF.gpVars, List.flatMap_map, List.mem_flatMap] at h
    obtain ⟨pa, hpa, hy⟩ := h
    cases pa with
    | var x =>
      simp only [EF.paVars, List.mem_singleton] at hy
      exact ⟨x, by simp only [EF.gpVars, List.mem_flatMap]; exact ⟨_, hpa, by simp [EF.paVars]⟩, hy⟩
    | lit _ => simp [EF.paVars] at hy
    | wild => simp [EF.paVars] at hy
  | eqConst x c =>
    simp only [EF.renameGuard, EF.gpVars, List.mem_singleton] at h
    exact ⟨x, by simp [EF.gpVars], h⟩

theorem feVars_conjStep (acc f : EF.FE) (y : String) (h : y ∈ EF.feVars (EF.conjStep acc f)) :
    y ∈ EF.feVars acc ∨ y ∈ EF.feVars f := by
  unfold EF.conjStep at h
  split at h <;> simp_all [EF.feVars]

theorem feVars_conjFilters : ∀ (fs : List EF.FE) (acc : EF.FE) (y : String),
    y ∈ EF.feVars (fs.foldl EF.conjStep acc) → y ∈ EF.feVars acc ∨ ∃ f ∈ fs, y ∈ EF.feVars f
  | [], acc, y, h => .inl h
  | f :: fs, acc, y, h => by
    rcases feVars_conjFilters fs _ y h with h | ⟨f', hf', hy⟩
    · rcases feVars_conjStep acc f y h with h | h
      · exact .inl h
      · exact .inr ⟨f, .head _, h⟩
    · exact .inr ⟨f', .tail _ hf', hy⟩

theorem ren_in {a : EF.LetDef} {ep : EF.EP} {argvars : List String}
    (hl : (a.params.map (·.1)).length = argvars.length) (hargs : ep.args = argvars.map EF.PA.var)
    {x : String} (hx : x ∈ letVars a) :
    EF.renameVar ((a.params.map (·.1)).zip argvars) x ∈ EF.gpVars (.event ep) ∨
      EF.renameVar ((a.params.map (·.1)).zip argvars) x ∈ letVars a := by
  by_cases hp : x ∈ a.params.map (·.1)
  · left
    have := renameVar_zip_mem hp hl
    simp only [EF.gpVars, hargs, List.flatMap_map, List.mem_flatMap]
    exact ⟨_, this, by simp [EF.paVars]⟩
  · right; rw [renameVar_zip_not_mem hp]; exact hx

theorem inlineGuard_vars {a : EF.LetDef} {g : EF.GP} {o : List EF.GP} {e : List EF.FE}
    (h : EF.inlineGuard a (EF.letGuards a) g = .ok (o, e)) {y : String}
    (hy : y ∈ o.flatMap EF.gpVars ++ e.flatMap EF.feVars) :
    y ∈ EF.gpVars g ∨ y ∈ letVars a := by
  by_cases hn : ∃ ep, g = .event ep ∧ ep.name = a.name
  · obtain ⟨ep, rfl, hn⟩ := hn
    obtain ⟨argvars, hargs, hl, -, rfl, rfl⟩ := inlineGuard_alias h hn
    simp only [List.mem_append, List.flatMap_map, List.mem_flatMap, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hy
    rcases hy with ⟨g', hg', hy⟩ | hy
    · obtain ⟨x, hx, rfl⟩ := gpVars_rename g' y hy
      exact ren_in hl hargs (List.mem_append_left _ (List.mem_flatMap.2 ⟨g', hg', hx⟩))
    · obtain ⟨x, hx, rfl⟩ := feVars_rename _ y hy
      exact ren_in hl hargs (List.mem_append_right _ hx)
  · obtain ⟨rfl, rfl⟩ := inlineGuard_other h fun ep hg' hn' => hn ⟨ep, hg', hn'⟩
    left; simpa using hy

theorem inlineConj_vars {a : EF.LetDef} : ∀ {d o : List EF.GP} {e : List EF.FE},
    EF.inlineConj a (EF.letGuards a) d = .ok (o, e) → ∀ y ∈ o.flatMap EF.gpVars ++ e.flatMap EF.feVars,
      y ∈ d.flatMap EF.gpVars ∨ y ∈ letVars a
  | [], o, e, h, y, hy => by
    simp only [EF.inlineConj, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp at hy
  | g :: d, o, e, h, y, hy => by
    simp only [EF.inlineConj] at h
    obtain ⟨⟨o1, e1⟩, h1, h⟩ := bind_ok' h
    obtain ⟨⟨os, es⟩, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.flatMap_append, List.mem_append] at hy
    rcases hy with (hy | hy) | (hy | hy)
    · rcases inlineGuard_vars h1 (List.mem_append_left _ hy) with h | h
      · exact .inl (by simp only [List.flatMap_cons, List.mem_append]; exact .inl h)
      · exact .inr h
    · rcases inlineConj_vars h2 y (List.mem_append_left _ hy) with h | h
      · exact .inl (by simp only [List.flatMap_cons, List.mem_append]; exact .inr h)
      · exact .inr h
    · rcases inlineGuard_vars h1 (List.mem_append_right _ hy) with h | h
      · exact .inl (by simp only [List.flatMap_cons, List.mem_append]; exact .inl h)
      · exact .inr h
    · rcases inlineConj_vars h2 y (List.mem_append_right _ hy) with h | h
      · exact .inl (by simp only [List.flatMap_cons, List.mem_append]; exact .inr h)
      · exact .inr h

theorem inlinePats_vars {a : EF.LetDef} : ∀ {ps ps' : List (List EF.GP)} {e : List EF.FE},
    EF.inlinePats a (EF.letGuards a) ps = .ok (ps', e) →
    ∀ y ∈ ps'.flatten.flatMap EF.gpVars ++ e.flatMap EF.feVars,
      y ∈ ps.flatten.flatMap EF.gpVars ∨ y ∈ letVars a
  | [], ps', e, h, y, hy => by
    simp only [EF.inlinePats, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp at hy
  | d :: ds, ps', e, h, y, hy => by
    simp only [EF.inlinePats] at h
    obtain ⟨⟨o, e1⟩, h1, h⟩ := bind_ok' h
    obtain ⟨⟨os, es⟩, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.flatten_cons, List.flatMap_append, List.mem_append] at hy
    rcases hy with (hy | hy) | (hy | hy)
    · rcases inlineConj_vars h1 y (List.mem_append_left _ hy) with h | h
      · exact .inl (by simp only [List.flatten_cons, List.flatMap_append, List.mem_append]; exact .inl h)
      · exact .inr h
    · rcases inlinePats_vars h2 y (List.mem_append_left _ hy) with h | h
      · exact .inl (by simp only [List.flatten_cons, List.flatMap_append, List.mem_append]; exact .inr h)
      · exact .inr h
    · rcases inlineConj_vars h1 y (List.mem_append_right _ hy) with h | h
      · exact .inl (by simp only [List.flatten_cons, List.flatMap_append, List.mem_append]; exact .inl h)
      · exact .inr h
    · rcases inlinePats_vars h2 y (List.mem_append_right _ hy) with h | h
      · exact .inl (by simp only [List.flatten_cons, List.flatMap_append, List.mem_append]; exact .inr h)
      · exact .inr h

/-- **Inlining brings no new names**: those of the clause and of the alias. -/
theorem inline_vars {a : EF.LetDef} {cl cl' : EF.EClause} (h : EF.inlineInClause a cl = .ok cl')
    {y : String} (hy : y ∈ hostVars cl') : y ∈ hostVars cl ∨ y ∈ letVars a := by
  simp only [EF.inlineInClause] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact .inl hy
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i r hr
  simp only [Except.ok.injEq] at h; subst h
  simp only [hostVars, List.mem_append] at hy
  rcases hy with hy | hy
  · rcases inlinePats_vars hr y (List.mem_append_left _ hy) with h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inr h
  · unfold EF.conjFilters at hy
    rcases feVars_conjFilters _ _ y hy with h | ⟨f, hf, hy⟩
    · simp [EF.feVars] at h
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact .inl (List.mem_append_right _ hy)
      · rcases inlinePats_vars hr y (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hy⟩)) with h | h
        · exact .inl (List.mem_append_left _ h)
        · exact .inr h

end EnfflashVerified
