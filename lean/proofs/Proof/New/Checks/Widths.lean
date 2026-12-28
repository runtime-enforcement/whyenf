import Proof.New.Checks.ProgramNames
import Proof.Compiler.StagesLet
import Proof.Compiler.HeldItem

/-! # The compiler's items have as many columns as their let has parameters (`compileLets_width`); a deadline table that a
marked effect reads has one more, `_held` -/
namespace EnfflashVerified.Checks
open Efc LoadProof Gen.Ef.EfProof
open Efc.Enf (except_bind_ok)

/-- Every result of `m` satisfies `P`. -/
def Gives {α : Type} (P : α → Prop) (m : EF.CM α) : Prop := ∀ n a n', m.run n = .ok (a, n') → P a

section
variable {α β : Type} {P : β → Prop}

theorem gives_pure {b : β} (h : P b) : Gives P (pure b) := fun _ _ _ e => by obtain ⟨rfl, -⟩ := cm_pure e; exact h

theorem gives_throw {e : String} : Gives P (throw e : EF.CM β) := fun _ _ _ h => by
  simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind] at h

theorem gives_bind {m : EF.CM α} {f : α → EF.CM β} (h : ∀ a, Gives P (f a)) : Gives P (m >>= f) := fun _ _ _ e => by
  obtain ⟨a, _, -, e⟩ := cm_bind e; exact h a _ _ _ e
end

theorem compileLet_width {sg : Efc.Sig} {letMap : AMap Enf.TLet} {nm : String} {label : Option String}
    {args : List (TVar × Option Ty)} {ff pf held ex : Bool} (sw : Enf.Switch) :
    Gives (fun it => itemAr it = args.length) (EF.compileLet sg letMap nm label args ff pf sw held ex) := by
  cases sw <;> simp only [EF.compileLet] <;> repeat' first
    | exact gives_throw
    | exact gives_pure (by simp [itemAr])
    | refine gives_bind fun _ => ?_
    | split

theorem compileVariants_width {sg : Efc.Sig} {letMap : AMap Enf.TLet} {mh en : List String} {cl : Enf.TLet} {label : Option String} :
    ∀ {vs : List (String × Option Enf.Switch)} {n : ℕ} {its : List EF.Item} {n' : ℕ},
      EF.compileVariants sg letMap mh en cl label vs n = .ok (its, n') → ∀ it ∈ its,
        itemAr it = cl.args.length ∨ (it.defName ∈ mh ∧ itemAr it = cl.args.length + 1)
  | [], n, its, n', h, it, hit => by
    simp only [EF.compileVariants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; cases hit
  | (vname, sw) :: vs, n, its, n', h, it, hit => by
    simp only [EF.compileVariants] at h
    obtain ⟨⟨a, c⟩, h1, h⟩ := bind_ok' h
    obtain ⟨⟨rest, c2⟩, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rcases List.mem_cons.1 hit with rfl | hit
    · cases sw with
      | some sw =>
        obtain ⟨it0, n1, hrun, rfl⟩ := compileVariant_run h1
        have hw : itemAr it0 = cl.args.length := compileLet_width sw _ _ _ hrun
        have hn : it0.defName = EF.san vname := compileLet_name hrun
        cases it0 with
        | table td =>
          dsimp only
          split
          · rename_i hm
            refine .inr ⟨?_, by simp only [itemAr, EF.markHeld, List.length_append] at hw ⊢; simp [hw]⟩
            have : td.name = vname := hn
            show td.name ∈ mh
            rw [this]; simpa using hm
          · exact .inl hw
        | _ => exact .inl hw
      | none =>
        simp only [EF.compileVariant] at h1
        split at h1
        · obtain ⟨_, -, h1⟩ := bind_ok' h1
          obtain ⟨c, -, h1⟩ := bind_ok' h1
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, -⟩ := h1; exact .inl (by simp [itemAr])
        · obtain ⟨_, he, -⟩ := bind_ok' h1
          simp [throw, throwThe, MonadExceptOf.throw] at he
    · exact compileVariants_width h2 it hit

/-- **The items of the lets**: each belongs to a let, under its name or that with `_pos` or `_neg`, and has as many columns as
    the let has parameters, or one more if it is a deadline table that is marked. -/
theorem compileLets_width {sg : Efc.Sig} {letMap : AMap Enf.TLet} {mh en : List String} :
    ∀ {lets : List Enf.TLet} {n : ℕ} {items : List EF.Item}, EF.compileLets sg letMap mh en lets n = .ok items →
      ∀ it ∈ items, ∃ cl ∈ lets, (∃ v ∈ EF.letVariants cl, it.defName = v.1) ∧
        (itemAr it = cl.args.length ∨ (it.defName ∈ mh ∧ itemAr it = cl.args.length + 1))
  | [], n, items, h, it, hit => by
    simp only [EF.compileLets, pure, Except.pure, Except.ok.injEq] at h
    subst h; cases hit
  | cl :: lets, n, items, h, it, hit => by
    simp only [EF.compileLets] at h
    obtain ⟨⟨its, c⟩, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_append.1 hit with hit | hit
    · exact ⟨cl, .head _, compileVariants_names h1 it hit, compileVariants_width h1 it hit⟩
    · obtain ⟨cl', hcl', h'⟩ := compileLets_width h2 it hit
      exact ⟨cl', .tail _ hcl', h'⟩

/-! ### Compression keeps the numbers of columns -/

/-- The names of the items in `its'` are, with as many columns, those of items in `its`. -/
def SameCols (its its' : List EF.Item) : Prop := ∀ it' ∈ its', ∃ it ∈ its, it'.defName = it.defName ∧ itemAr it' = itemAr it

theorem SameCols.trans {a b c : List EF.Item} (h : SameCols a b) (h' : SameCols b c) : SameCols a c := fun it hit =>
  let ⟨x, hx, e, f⟩ := h' it hit; let ⟨y, hy, e', f'⟩ := h x hx; ⟨y, hy, e.trans e', f.trans f'⟩

/-- The tables of `ts'` are, with as many columns, those of `ts`. -/
def SameTabs (ts ts' : List EF.TableDef) : Prop := ∀ t' ∈ ts', ∃ t ∈ ts, t'.name = t.name ∧ t'.columns = t.columns

theorem mapItem_cols {f : EF.EClause → Except String EF.EClause} {drop : String} {it it' : EF.Item}
    (h : EF.mapItem f drop it = .ok (some it')) : itemAr it' = itemAr it := by
  cases it <;> simp only [EF.mapItem] at h
  case let_ d =>
    split at h
    · simp [pure, Except.pure] at h
    obtain ⟨c, -, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h; rfl
  case table d =>
    obtain ⟨td, h1, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    simp only [EF.mapTable] at h1
    obtain ⟨_, -, h1⟩ := bind_ok' h1
    obtain ⟨_, -, h1⟩ := bind_ok' h1
    simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1; rfl
  all_goals
    obtain ⟨c, -, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h; rfl

theorem mapClauses_cols {p q : EF.Program} {f : EF.EClause → Except String EF.EClause} {drop : String}
    (h : EF.mapClauses p f drop = .ok q) : SameCols p.items q.items ∧ SameTabs p.tables q.tables := by
  refine ⟨fun it' hit' => ?_, ?_⟩
  · obtain ⟨it, hit, h1, -⟩ := (mapItems_names (mapClauses_items h)).2 it' hit'
    exact ⟨it, hit, (mapItem_name h1).1, mapItem_cols h1⟩
  · simp only [EF.mapClauses] at h
    obtain ⟨_, -, h⟩ := bind_ok' h
    obtain ⟨_, -, h⟩ := bind_ok' h
    obtain ⟨_, -, h⟩ := bind_ok' h
    obtain ⟨ts, ht, h⟩ := bind_ok' h
    obtain ⟨_, -, h⟩ := bind_ok' h
    obtain ⟨_, -, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have : List.Forall₂ (fun a b : EF.TableDef => b.name = a.name ∧ b.columns = a.columns) p.tables ts := LetMapOrder.mapM_forall (fun a b hab => by
      unfold EF.mapTable at hab
      obtain ⟨_, _, hab⟩ := bind_ok' hab
      obtain ⟨_, _, hab⟩ := bind_ok' hab
      simp only [pure, Except.pure, Except.ok.injEq] at hab
      subst hab; exact ⟨rfl, rfl⟩) ht
    intro t' ht'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
    have hj' : j < p.tables.length := this.length_eq ▸ hj
    exact ⟨_, List.getElem_mem hj', (List.forall₂_iff_get.1 this).2 j hj' hj⟩

theorem compressed_cols : ∀ {p q : EF.Program}, Compressed p q → SameCols p.items q.items ∧ SameTabs p.tables q.tables
  | _, _, .refl _ => ⟨fun it h => ⟨it, h, rfl, rfl⟩, fun t h => ⟨t, h, rfl, rfl⟩⟩
  | _, _, .step _ _ _ h hq =>
    have h1 := mapClauses_cols h; have h2 := compressed_cols hq
    ⟨h1.1.trans h2.1, fun t ht =>
      let ⟨x, hx, e, f⟩ := h2.2 t ht; let ⟨y, hy, e', f'⟩ := h1.2 x hx; ⟨y, hy, e.trans e', f.trans f'⟩⟩

theorem reorder_cols (p : EF.Program) : SameCols p.items (EF.reorderProgram p).items ∧ SameTabs p.tables (EF.reorderProgram p).tables := by
  unfold EF.reorderProgram
  split
  · rename_i q hq; exact mapClauses_cols hq
  · exact ⟨fun it h => ⟨it, h, rfl, rfl⟩, fun t h => ⟨t, h, rfl, rfl⟩⟩

/-- **The items and tables of the program** have the names and numbers of columns of the items that the compiler makes first
    (`compileStages`), whose names are distinct. -/
theorem compile_cols {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula} {pg : EF.Program} (h : EF.compile sg py tnf = .ok pg) :
    ∃ items pc known, EF.compileStages sg tnf = .ok (items, pc, known) ∧ (items.map EF.Item.defName).Nodup ∧
      SameCols items pg.items ∧ ∀ t ∈ pg.tables, ∃ it ∈ items, t.name = it.defName ∧ t.columns.length = itemAr it := by
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, hlets, h⟩ := bind_ok' h
  obtain ⟨items, hitems, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hnd
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨perClause, hpc, h⟩ := bind_ok' h
  obtain ⟨q, hq, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have d1 := compressed_cols (compress_chain hq)
  have d2 := reorder_cols q
  refine ⟨items, _, _, by simp only [EF.compileStages, hlets, hitems, hpc, bind, Except.bind]; rfl, ?_, d1.1.trans d2.1, fun t ht => ?_⟩
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hnd; exact hnd.1
  · obtain ⟨x, hx, e, f⟩ := d2.2 t ht
    obtain ⟨y, hy, e', f'⟩ := d1.2 x hx
    obtain ⟨it, hit, h1⟩ := List.mem_filterMap.1 hy
    cases it <;> cases h1
    exact ⟨_, hit, e.trans e', by rw [f, f']; rfl⟩

#print axioms compile_cols
#print axioms compileLets_width
end EnfflashVerified.Checks
