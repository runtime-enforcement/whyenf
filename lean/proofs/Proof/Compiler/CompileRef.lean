/-
  The items of a compiled program refine those of `compileLets` (`compile_ref`).
-/
import Proof.Compiler.ItemRef
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc
namespace EnfflashVerified

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {σ : Draft.Str S.voc}

/-- The items of a compiled program come from `compileLets`, through `compressAliasLets` and
    `reorderProgram`. -/
theorem compile_items {sg : Efc.Sig} {py : Option String} {tnf : Efc.Enf.TNFormula} {prog : EF.Program}
    (h : EF.compile sg py tnf = .ok prog) :
    ∃ mh en lets items, EF.compileLets sg tnf.letMap mh en lets 0 = .ok items ∧
      EF.itemsOrdered items = true ∧ (items.map EF.Item.defName).Nodup ∧
      "" ∉ items.map EF.Item.defName ∧ EF.namesIdent items = true ∧
      (∃ pc known, EF.compileStages sg tnf = .ok (items, pc, known)) ∧
      ∃ p0 q, p0.items = items ∧ EF.compressAliasLets p0 = .ok q ∧
        prog.items = (EF.reorderProgram q).items ∧ prog.rules = (EF.reorderProgram q).rules ∧
        EF.refsKept (items.map EF.Item.defName) (EF.reorderProgram q) = true ∧
        EF.namesIdent (EF.reorderProgram q).items = true := by
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, hlets, h⟩ := bind_ok' h
  obtain ⟨items, hitems, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hord
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hnd
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hid
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨perClause, hpc, h⟩ := bind_ok' h
  obtain ⟨q, hq, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hk
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hid2
  obtain ⟨_, -, h⟩ := bind_ok' h
  -- the dependencies between the clauses
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Bool.not_eq_true] at hnd
  exact ⟨_, _, _, items, hitems, by simpa using hord, by simpa using hnd.1, by simpa using hnd.2, by simpa using hid,
    ⟨perClause, (items.filterMap EF.Item.table?).map (·.name) ++ (items.filterMap EF.Item.letDef?).map (·.name),
      by simp only [EF.compileStages, hlets, hitems, hpc, bind, Except.bind, pure, Except.pure]⟩,
    _, q, rfl, hq,
    by rw [← h], by rw [← h], by simpa using hk, by simpa using hid2⟩

/-- A compiled formula names no event or let as an obligation, and its triggers read none. -/
theorem compile_reserved {sg : Efc.Sig} {py : Option String} {tnf : Efc.Enf.TNFormula} {prog : EF.Program}
    (h : EF.compile sg py tnf = .ok prog) :
    EF.reservedOk sg tnf = true ∧ EF.triggersReservedOk tnf = true ∧ EF.heldArgsOk tnf = true ∧
      EF.oblEffectsOk tnf = true ∧ EF.startFree tnf = true ∧ EF.supEffectsOk tnf = true ∧
      EF.letTriggersReservedOk tnf = true := by
  simp only [EF.compile] at h
  obtain ⟨_, hc, -⟩ := bind_ok' h
  unfold EF.reservedCheck at hc
  split at hc
  · simp [throw, throwThe, MonadExceptOf.throw] at hc
  rename_i h1
  split at hc
  · simp [throw, throwThe, MonadExceptOf.throw] at hc
  rename_i h2
  split at hc
  · simp [throw, throwThe, MonadExceptOf.throw] at hc
  rename_i h3
  split at hc
  · simp [throw, throwThe, MonadExceptOf.throw] at hc
  rename_i h4
  split at hc
  · simp [throw, throwThe, MonadExceptOf.throw] at hc
  rename_i h5
  split at hc
  · simp [throw, throwThe, MonadExceptOf.throw] at hc
  rename_i h6
  split at hc
  · simp [throw, throwThe, MonadExceptOf.throw] at hc
  rename_i h7
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5,
    by simpa using h6, by simpa using h7⟩

/-- **The items of a compiled program refine those of `compileLets`**, if the rows of each
    let come from its clause and the names get distinct numbers. -/
theorem compile_ref {sg : Efc.Sig} {py : Option String} {tnf : Efc.Enf.TNFormula} {prog : EF.Program}
    (h : EF.compile sg py tnf = .ok prog) :
    ∃ mh en lets items, EF.compileLets sg tnf.letMap mh en lets 0 = .ok items ∧
      ∀ {N0 : List String}, (∀ it ∈ items, ∀ x ∈ itemNames it, x ∈ N0) → NamesInj M N0 →
      (∀ a0, EF.Item.let_ a0 ∈ items → ∀ i, RowsOut M σ i a0) →
      (∀ a0, EF.Item.let_ a0 ∈ items → ∀ i, RowsIn M σ i a0) →
      ∀ it' ∈ prog.items, ∃ it ∈ items, ItemRef M σ it it' := by
  obtain ⟨mh, en, lets, items, hitems, -, -, -, -, -, p0, q, hp0, hq, hprog, -, -, -⟩ := compile_items h
  refine ⟨mh, en, lets, items, hitems, fun hN hinj hrows hrowsIn it' hit' => ?_⟩
  subst hp0
  rw [hprog] at hit'
  obtain ⟨itq, hitq, h2⟩ := reorder_ref (M := M) (σ := σ) q it' hit'
  obtain ⟨it, hit, h1⟩ := compress_ref hq hN hinj hrows hrowsIn itq hitq
  exact ⟨it, hit, h1.trans h2⟩

end EnfflashVerified
