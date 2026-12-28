/-
  C2, assembly: the definitions of the loaded program mean the formulas of the compiler's lets.
-/
import Proof.Compiler.Kinds
import Proof.Compiler.Ext
import Proof.Compiler.CmpOk
import Proof.Compiler.LoadProg

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

/-- **The parameters of a plain let are arguments of the compiler's let, apart from the fresh
    variables.** -/
theorem snow_params_apart {args : List (Efc.TVar × Option Efc.Ty)} {d : EF.LetDef}
    (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hp : d.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) :
    ∀ p ∈ d.params.map (·.1), ∃ x, (∃ t, (x, t) ∈ args) ∧ Apart x ∧ p = EF.san x.1 := by
  intro p hpm
  rw [hp] at hpm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
  have h1 : (!EF.isPrefix (EF.san a.1.1) "_ep") = true := List.all_eq_true.1 hpa a ha
  exact ⟨a.1, ⟨a.2, ha⟩, apart_of_check h1, rfl⟩

/-- **The extended structure is the engine's on the names its clauses mention**: those
    are kept where they come from the original items (`refsKept`), and no dropped let shares a
    number with them or with a comparison. -/
theorem sameAt_ext {S : EnfflashCore.Sem V} {M : EFNames V} {kept orig Nm : List String}
    {its : List EF.Item} {σP σA : Draft.Str S.voc} (hspec : ExtSpec (M := M) kept σP σA its)
    (hinj : ∀ n ∈ Nm, ∀ m ∈ Nm, M.rel n = M.rel m → n = m) (hcmp : ∀ n ∈ Nm, ∀ op, M.rel n ≠ M.cmp op)
    (hdrop : ∀ a, Dropped kept its a → a.name ∈ Nm ∧ a.name ∈ orig)
    {ns : List String} (hns : ∀ n ∈ ns, n ∈ Nm ∧ (n ∈ orig → n ∈ kept)) (i : ℕ) :
    SameAt M σA σP i ns := by
  intro ev hev
  refine hspec.1 i ev fun a ha he => ?_
  obtain ⟨haN, hao⟩ := hdrop a ha
  rcases hev with ⟨n, hn, hen⟩ | ⟨op, hop⟩
  · obtain ⟨hnN, hk⟩ := hns n hn
    have : n = a.name := hinj n hnN a.name haN (hen.symm.trans he)
    subst this
    exact ha.2 (hk hao)
  · exact hcmp a.name haN op (he.symm.trans hop)

/-- `sameAt_ext` for names that only have to differ from those of the dropped lets. -/
theorem sameAt_ext' {S : EnfflashCore.Sem V} {M : EFNames V} {kept : List String}
    {its : List EF.Item} {σP σA : Draft.Str S.voc} (hspec : ExtSpec (M := M) kept σP σA its)
    (hcmp : ∀ a, Dropped kept its a → ∀ op, M.rel a.name ≠ M.cmp op)
    {ns : List String} (hns : ∀ n ∈ ns, ∀ a, Dropped kept its a → M.rel n ≠ M.rel a.name) (i : ℕ) :
    SameAt M σA σP i ns := by
  intro ev hev
  refine hspec.1 i ev fun a ha he => ?_
  rcases hev with ⟨n, hn, hen⟩ | ⟨op, hop⟩
  · exact hns n hn a ha (hen.symm.trans he)
  · exact hcmp a ha op (he.symm.trans hop)

/-- What `refsKept` checks of rules: a name that a rule's trigger mentions and that is among
    `orig` is that of an item of the program. -/
theorem refsKept_rules {orig : List String} {p : EF.Program} (h : EF.refsKept orig p = true)
    {r : EF.RuleDef} (hr : r ∈ p.rules) {n : String}
    (hn : n ∈ EF.clauseNames r.trigger) (ho : n ∈ orig) : n ∈ p.items.map EF.Item.defName := by
  simp only [EF.refsKept, Bool.and_eq_true, List.all_eq_true, Function.comp_apply] at h
  have := (h.2 r hr).1 n hn
  have ho' : orig.contains n = true := List.contains_iff_mem.2 ho
  rw [ho'] at this
  simpa using this

/-- What `refsKept` checks: a name that a clause of the program mentions and that is among
    `orig` is that of an item of the program. -/
theorem refsKept_items {orig : List String} {p : EF.Program} (h : EF.refsKept orig p = true)
    {it : EF.Item} (hit : it ∈ p.items) {c : EF.EClause} (hc : c ∈ it.clauses) {n : String}
    (hn : n ∈ EF.clauseNames c) (ho : n ∈ orig) : n ∈ p.items.map EF.Item.defName := by
  simp only [EF.refsKept, Bool.and_eq_true, List.all_eq_true, Function.comp_apply] at h
  have := h.1 it hit c hc n hn
  have ho' : orig.contains n = true := List.contains_iff_mem.2 ho
  rw [ho'] at this
  simpa using this

section
variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- A clause loaded between two states of the whole load is `Loaded`. -/
theorem loaded_of_in {σP σC : Draft.Str S.voc} {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf)
    (hAg : Agree M sf) (hR : Reord M s0.orders σP σC) {c : EF.EClause} {params : List String}
    {cc : Core.Clause} (hin : LoadedIn s0 sf c params cc) {ec : enfflash_core.eval.Clause V}
    (hl : liftClause cc = some ec) : Loaded M σP σC c ec sf.fresh := by
  obtain ⟨reads, rs, s1, t1, hrun, h01, h1f⟩ := hin
  obtain ⟨-, hok1, ho1⟩ := h01 hok0
  have hok1' : Ok t1 := (LoadProof.clause_step hrun hok1).2.1
  exact ⟨params, reads, rs, s1, t1, sf, cc, hrun, hok1, (h1f hok1').1, hoksf, hAg, ho1 ▸ hR, hl, rfl⟩

/-- **A plain let of the program holds its rows where its trigger holds**, from what the
    compiler and the loader give for it. -/
theorem let_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {ex : Bool} {n n' : ℕ} {d0 : EF.LetDef} (hsn : (snowC sg letMap ex t).run n = .ok (d0.clause, n'))
    (hB : n' ≤ B) {args : List (Efc.TVar × Option Efc.Ty)}
    (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hp : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)))
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {cols : List Nat} (hcols : ColsIs sf (d'.params.map (·.1)) cols) {body : Core.Clause}
    (hin : LoadedIn s0 sf d'.clause [] body) {ec : enfflash_core.eval.Clause V}
    (hl : liftClause body = some ec) {xs : List U32} (hxs : List.Forall₂ (fun k y => u32 k = some y) cols xs)
    (hb : Mean.Binds (clauseBack S ec) xs)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : THolds N σA v i t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v i := by
  obtain ⟨hsame, hr⟩ := href
  have hpar : d'.params = d0.params := by
    have := congrArg EF.LetDef.params (hsame d0.clause); simpa using this
  have hL := loaded_of_in hok0 hoksf hAg hR hin hl
  refine let_row_ref hC hσ hF hsn hB hr.1 hL hS hb (fun y hy => ?_) hs
  obtain ⟨k, hk, hky⟩ := f2_right hxs y hy
  obtain ⟨q, hq, hqk⟩ := f2_right hcols k hk
  have hyq : y = M.var q := Option.some.inj ((hky.symm.trans (hAg.var q k hqk)))
  have hq0 : q ∈ d0.params.map (·.1) := hpar ▸ hq
  obtain ⟨x, -, hx, rfl⟩ := snow_params_apart hpa hp q hq0
  have hkv : y.val = k := (u32_some hky).1
  have := hoksf.vars _ k hqk; have := hoksf.apart
  exact ⟨⟨x, hx, hyq.trans (hC.var x)⟩, by omega, ⟨_, hq0, hyq⟩⟩

/-- The columns of a definition: each is the number of one of its names, below `fresh`. -/
theorem cols_of {sf : Load.St} (hoksf : Ok sf) (hAg : Agree M sf) {names : List String}
    {cols : List Nat} (hcols : ColsIs sf names cols) {xs : List U32}
    (hxs : List.Forall₂ (fun k y => u32 k = some y) cols xs) :
    ∀ y ∈ xs, ∃ q ∈ names, y = M.var q ∧ y.val < sf.fresh := by
  intro y hy
  obtain ⟨k, hk, hky⟩ := f2_right hxs y hy
  obtain ⟨q, hq, hqk⟩ := f2_right hcols k hk
  have hkv : y.val = k := (u32_some hky).1
  have := hoksf.vars _ k hqk; have := hoksf.apart
  exact ⟨q, hq, Option.some.inj (hky.symm.trans (hAg.var q k hqk)), by omega⟩

theorem table_cols_eq {σ : Draft.Str S.voc} {d0 d' : EF.TableDef}
    (h : ItemRef M σ (.table d0) (.table d')) : d'.columns = d0.columns := by
  have := congrArg EF.TableDef.columns (h.1 d0.add d0.remove); simpa using this

/-- The columns of a table are among the values that the refinement of its clauses keeps. -/
theorem table_hcols {sf : Load.St} (hoksf : Ok sf) (hAg : Agree M sf) {σ : Draft.Str S.voc}
    {d0 d' : EF.TableDef} (href : ItemRef M σ (.table d0) (.table d'))
    {cols : List Nat} (hcols : ColsIs sf (d'.columns.map (·.1)) cols) {xs : List U32}
    (hxs : List.Forall₂ (fun k y => u32 k = some y) cols xs) :
    ∀ y ∈ xs, y.val < sf.fresh ∧ y ∈ itemY (S := S) M (.table d0) := by
  intro y hy
  obtain ⟨q, hq, rfl, hlt⟩ := cols_of hoksf hAg hcols hxs y hy
  rw [table_cols_eq href] at hq
  exact ⟨hlt, q, hq, rfl⟩

/-- **A `once` table (not held) holds its rows in its window after its trigger.** -/
theorem once_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    (hτ : σC.τ = σP.τ) {t : Efc.Enf.Trigger} {d0 d' : EF.TableDef}
    (hta : EF.triggerToClause t = .ok d0.add) (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {cols : List Nat} (hcols : ColsIs sf (d'.columns.map (·.1)) cols) {add : Core.Clause}
    (hin : LoadedIn s0 sf d'.add [] add) {ea : enfflash_core.eval.Clause V}
    (hl : liftClause add = some ea) {xs : List U32} (hxs : List.Forall₂ (fun k y => u32 k = some y) cols xs)
    (hb : Mean.Binds (clauseBack S ea) xs) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    {I : Draft.Interval} {v : (S.voc.𝕍 → S.voc.𝔻)} {i j : ℕ} (hji : j ≤ i) (hI : σP.τ i - σP.τ j ∈ I)
    (hr : THolds N σA v j t) :
    (Draft.Formula.since I (.neg (Mean.rmF xs none)) (Mean.letF (clauseBack S ea) xs)).sat σC v i :=
  once_table_ref hC hσ hτ hta href.2.1.1 (loaded_of_in hok0 hoksf hAg hR hin hl) hS hb
    (table_hcols hoksf hAg href hcols hxs) hji hI hr

/-- **A `prev` table holds its rows one time-point after its trigger.** -/
theorem prev_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    (hτ : σC.τ = σP.τ) {t : Efc.Enf.Trigger} {d0 d' : EF.TableDef}
    (hta : EF.triggerToClause t = .ok d0.add) (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {cols : List Nat} (hcols : ColsIs sf (d'.columns.map (·.1)) cols) {add : Core.Clause}
    (hin : LoadedIn s0 sf d'.add [] add) {ea : enfflash_core.eval.Clause V}
    (hl : liftClause add = some ea) {xs : List U32} (hxs : List.Forall₂ (fun k y => u32 k = some y) cols xs)
    (hb : Mean.Binds (clauseBack S ea) xs) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    {I : Draft.Interval} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hi : i > 0) (hI : σP.τ i - σP.τ (i - 1) ∈ I)
    (hr : THolds N σA v (i - 1) t) :
    (Draft.Formula.prev I (Mean.letF (clauseBack S ea) xs)).sat σC v i :=
  prev_table_ref hC hσ hτ hta href.2.1.1 (loaded_of_in hok0 hoksf hAg hR hin hl) hS hb
    (table_hcols hoksf hAg href hcols hxs) hi hI hr

/-- Each name of a definition gives a column, its number. -/
theorem col_of_name {sf : Load.St} (hAg : Agree M sf) {names : List String}
    {cols : List Nat} (hcols : ColsIs sf names cols) {xs : List U32}
    (hxs : List.Forall₂ (fun k y => u32 k = some y) cols xs) {q : String} (hq : q ∈ names) :
    M.var q ∈ xs := by
  obtain ⟨k, hk, hqk⟩ := f2_left hcols q hq
  obtain ⟨y, hy, hky⟩ := f2_left hxs k hk
  rw [Option.some.inj ((hky.symm.trans (hAg.var q k hqk)))] at hy
  exact hy

/-- **A `since` table holds its rows from its right trigger as long as its left one holds.** -/
theorem since_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    (hτ : σC.τ = σP.τ) {l r : Efc.Enf.Trigger} {args : List (Efc.TVar × Option Efc.Ty)}
    {d0 d' : EF.TableDef} {rm0 : EF.EClause}
    (hvars : ((Efc.F.allVars l.filter).all fun x => args.any (·.1.1 == x.1)) = true)
    (hcolsd : d0.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)))
    (hwf : EF.filterWeaker false (EF.simplifyNeg l.filter) = true)
    (hex : l.guards.all (·.all EF.exactGuard) = true)
    (htl : EF.triggerToClause { l with filter := EF.simplifyNeg l.filter } = .ok rm0)
    (hrm0 : d0.remove = some rm0) (hta : EF.triggerToClause r = .ok d0.add)
    {φl φn : UFormula S.voc} (hφl : formula N l.filter = some φl)
    (hφn : formula N (EF.simplifyNeg l.filter) = some φn)
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {cols : List Nat} (hcols : ColsIs sf (d'.columns.map (·.1)) cols) {add : Core.Clause}
    (hin : LoadedIn s0 sf d'.add [] add) {rm' : EF.EClause} (hrm' : d'.remove = some rm')
    {rmc : Core.Clause} (hinr : LoadedIn s0 sf rm' [] rmc)
    {ea el : enfflash_core.eval.Clause V} (hl : liftClause add = some ea) (hll : liftClause rmc = some el)
    {xs : List U32} (hxs : List.Forall₂ (fun k y => u32 k = some y) cols xs)
    (hb : Mean.Binds (clauseBack S ea) xs) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    (hSr : ∀ i, SameAt M σA σP i (EF.clauseNames rm'))
    {I : Draft.Interval} {v : (S.voc.𝕍 → S.voc.𝔻)} {i j : ℕ} (hji : j ≤ i) (hI : σP.τ i - σP.τ j ∈ I)
    (hr : THolds N σA v j r) (hlk : ∀ k, j < k → k ≤ i → THolds N σA v k l) :
    (Draft.Formula.since I (.neg (Mean.letF (clauseBack S el) xs)) (Mean.letF (clauseBack S ea) xs)).sat
      σC v i := by
  have hrr : Ref M σA (itemY (S := S) M (.table d0)) rm0 rm' := by
    have h3 := href.2.2; rw [hrm0, hrm'] at h3; exact h3
  have hfv : ∀ y ∈ φl.fv, y ∈ xs := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := formula_all l.filter hφl y hy
    have ha := List.all_eq_true.1 hvars x hx
    obtain ⟨a, ha, hax⟩ := List.any_eq_true.1 ha
    have hax : a.1.1 = x.1 := beq_iff_eq.1 hax
    have hq : EF.san x.1 ∈ d'.columns.map (·.1) := by
      rw [table_cols_eq href, hcolsd, List.map_map, List.mem_map]
      exact ⟨a, ha, by simp [hax]⟩
    rw [← hC.var x]
    exact col_of_name hAg hcols hxs hq
  exact since_table_ref hC hσ hτ htl hta hwf hex hφl hφn hfv hrr href.2.1.1
    (loaded_of_in hok0 hoksf hAg hR hinr hll) hSr (loaded_of_in hok0 hoksf hAg hR hin hl) hS hb
    (table_hcols hoksf hAg href hcols hxs) hji hI hr hlk

/-- **An aggregation over the engine's clause is the aggregation over its trigger's formula.** -/
theorem agg_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} {d0 d' : EF.AggLet}
    (ht : EF.triggerToClause t = .ok d0.clause)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    (href : ItemRef M σA (.agg d0) (.agg d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {body : Core.Clause} (hin : LoadedIn s0 sf d'.clause [] body) {ec : enfflash_core.eval.Clause V}
    (hl : liftClause body = some ec) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    (hfv : (Mean.clauseF (clauseBack S ec)).fv = φ.fv) (hlt : ∀ y ∈ φ.fv, y.val < sf.fresh)
    (ys : List U32) (g : S.voc.Ω) (ss : List (Term S.voc.toNames)) (gs : List U32) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) :
    (Draft.Formula.agg ys g ss gs (Mean.clauseF (clauseBack S ec))).sat σC v i ↔
      (Draft.Formula.agg ys g ss gs φ).sat σA v i :=
  agg_row_ref hC hσ ht hwf hex hφf hφ href.2 (loaded_of_in hok0 hoksf hAg hR hin hl) hS hfv hlt
    ys g ss gs v i

/-- **The same for a top-k aggregation.** -/
theorem top_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} {d0 d' : EF.TopLet}
    (ht : EF.triggerToClause t = .ok d0.clause)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    (href : ItemRef M σA (.top d0) (.top d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {body : Core.Clause} (hin : LoadedIn s0 sf d'.clause [] body) {ec : enfflash_core.eval.Clause V}
    (hl : liftClause body = some ec) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    (hfv : (Mean.clauseF (clauseBack S ec)).fv = φ.fv) (hlt : ∀ y ∈ φ.fv, y.val < sf.fresh)
    (ys : List U32) (g : S.voc.Ω) (ss : List (Term S.voc.toNames)) (gs : List U32) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) :
    (Draft.Formula.agg ys g ss gs (Mean.clauseF (clauseBack S ec))).sat σC v i ↔
      (Draft.Formula.agg ys g ss gs φ).sat σA v i :=
  agg_row_ref hC hσ ht hwf hex hφf hφ href.2 (loaded_of_in hok0 hoksf hAg hR hin hl) hS hfv hlt
    ys g ss gs v i

/-- **A row of a held table comes from its trigger at that time-point.** -/
theorem held_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} {c : EF.EClause} {n n' : ℕ}
    (h : (EF.exactTriggerToClause t).run n = .ok (c, n'))
    (hwf : EF.filterWeaker false t.filter = true) {φ : UFormula S.voc}
    (hφ : formula N t.filter = some φ) (marked : Bool) {d0 d' : EF.TableDef}
    (hadd : d0.add = (if marked then EF.addGuard (EF.outTp "_held") c else c))
    (href : ItemRef M σA (.table d0) (.table d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {add : Core.Clause} (hin : LoadedIn s0 sf d'.add [] add) {ea : enfflash_core.eval.Clause V}
    (hl : liftClause add = some ea) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.add))
    {xs : List U32} {v : (S.voc.𝕍 → S.voc.𝔻)} {j : ℕ} (hs : (Mean.letF (clauseBack S ea) xs).sat σC v j) :
    ∃ w : (S.voc.𝕍 → S.voc.𝔻), (∀ x ∈ xs, w x = v x) ∧ THolds N σA w j t := by
  have hr := href.2.1
  rw [hadd] at hr
  exact held_row_ref hC hσ h hwf hφ marked hr (loaded_of_in hok0 hoksf hAg hR hin hl) hS hs

/-- **A filter let holds its rows where its trigger holds.** -/
theorem filter_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} (hw : EF.filterWeaker true (EF.triggerFormula t) = true)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {d0 d' : EF.LetDef} (hc0 : d0.clause = { patterns := [], filter := EF.filterOf (EF.triggerFormula t) })
    (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {ks : List Nat} (hcols : ColsIs sf (d'.params.map (·.1)) ks) {body : Core.Clause}
    (hin : LoadedIn s0 sf d'.clause (d'.params.map (·.1)) body) {ec : enfflash_core.eval.Clause V}
    (hl : liftClause body = some ec) {xs : List U32} (hxs : List.Forall₂ (fun k y => u32 k = some y) ks xs)
    (hb : Mean.FBinds (clauseBack S ec) xs) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : THolds N σA v i t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v i := by
  obtain ⟨hsame, hr⟩ := href
  have hpar : d'.params = d0.params := by
    have := congrArg EF.LetDef.params (hsame d0.clause); simpa using this
  rw [hc0] at hr
  refine filter_let_row_ref hC hσ hw hφ hr.1 (loaded_of_in hok0 hoksf hAg hR hin hl) hS hb
    (fun y hy => ?_) hs
  obtain ⟨q, hq, rfl, hlt⟩ := cols_of hoksf hAg hcols hxs y hy
  exact ⟨hlt, q, hpar ▸ hq, rfl⟩

/-- **A filter let made from a trigger (`filterTrigger`) holds its rows where the trigger holds.** -/
theorem ftrigger_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} {d0 d' : EF.LetDef} (hta : EF.triggerToClause t = .ok d0.clause)
    (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {ks : List Nat} (hcols : ColsIs sf (d'.params.map (·.1)) ks) {body : Core.Clause}
    (hin : LoadedIn s0 sf d'.clause (d'.params.map (·.1)) body) {ec : enfflash_core.eval.Clause V}
    (hl : liftClause body = some ec) {xs : List U32} (hxs : List.Forall₂ (fun k y => u32 k = some y) ks xs)
    (hb : Mean.FBinds (clauseBack S ec) xs) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : THolds N σA v i t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v i := by
  obtain ⟨hsame, hr⟩ := href
  have hpar : d'.params = d0.params := by
    have := congrArg EF.LetDef.params (hsame d0.clause); simpa using this
  obtain ⟨v', hv', hc⟩ := eholds_ref_loaded hr.1 (loaded_of_in hok0 hoksf hAg hR hin hl) hS
    (triggerToClause_weaker hC hσ hta v i hs)
  refine Mean.clauseF_letF_fbinds hb hc fun y hy => ?_
  obtain ⟨q, hq, rfl, hlt⟩ := cols_of hoksf hAg hcols hxs y hy
  exact hv' _ ⟨q, hpar ▸ hq, rfl⟩ hlt

/-- **The comparisons of the engine's structure are those of the extended one.** -/
theorem cmp_events_ext {oE : S.voc.ℰ → Option (List Nat)} (hcmp : ∀ op, oE (M.cmp op) = none)
    {σC σA : Draft.Str S.voc} {kept : List String} {its : List EF.Item}
    (hspec : ExtSpec (M := M) kept (unord oE σC) σA its)
    (hdrop : ∀ a, Dropped kept its a → ∀ op, M.rel a.name ≠ M.cmp op)
    (op : EF.Cmp) (i : ℕ) (ds : List V) :
    (M.cmp op, ds) ∈ σA.D i ↔ (M.cmp op, ds) ∈ σC.D i := by
  refine (hspec.1 i (M.cmp op, ds) fun a ha h => hdrop a ha op h.symm).trans ?_
  show (M.cmp op, ordFn (oE (M.cmp op)) ds) ∈ σC.D i ↔ _
  rw [hcmp]; rfl

/-- **A filter let with a snow clause** (a probe filter let, or one without patterns) **holds its
    rows where its trigger holds.** -/
theorem snow_filter_def_means (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {ex : Bool} {n n' : ℕ} {d0 : EF.LetDef} (hsn : (snowC sg letMap ex t).run n = .ok (d0.clause, n'))
    (hB : n' ≤ B) {args : List (Efc.TVar × Option Efc.Ty)}
    (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hp : d0.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)))
    {d' : EF.LetDef} (href : ItemRef M σA (.let_ d0) (.let_ d'))
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hR : Reord M s0.orders σP σC)
    {ks : List Nat} (hcols : ColsIs sf (d'.params.map (·.1)) ks) {body : Core.Clause}
    (hin : LoadedIn s0 sf d'.clause (d'.params.map (·.1)) body) {ec : enfflash_core.eval.Clause V}
    (hl : liftClause body = some ec) {xs : List U32} (hxs : List.Forall₂ (fun k y => u32 k = some y) ks xs)
    (hb : Mean.FBinds (clauseBack S ec) xs) (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : THolds N σA v i t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v i := by
  obtain ⟨hsame, hr⟩ := href
  have hpar : d'.params = d0.params := by
    have := congrArg EF.LetDef.params (hsame d0.clause); simpa using this
  refine snow_filter_row_ref (S := S) hC hσ hF hsn hB hr.1 (loaded_of_in hok0 hoksf hAg hR hin hl) hS hb
    (fun y hy => ?_) hs
  obtain ⟨q, hq, rfl, hlt⟩ := cols_of hoksf hAg hcols hxs y hy
  have hq0 : q ∈ d0.params.map (·.1) := hpar ▸ hq
  obtain ⟨x, -, hx, rfl⟩ := snow_params_apart hpa hp q hq0
  exact ⟨⟨x, hx, (hC.var x)⟩, hlt, _, hq0, rfl⟩

end

end EnfflashVerified
