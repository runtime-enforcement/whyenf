/-
  C2, assembly: the definitions of the loaded program mean the formulas of the compiler's lets.
-/
import Proof.Compiler.Kinds
import Proof.Compiler.Ext
import Proof.Compiler.CmpOk
import Proof.Compiler.LoadProg

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std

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
    {its : List EF.Item} {σP σA : Str S.voc.toSignature} (hspec : ExtSpec (M := M) kept σP σA its)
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
theorem loaded_of_in {σP σC : Str S.voc.toSignature} {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf)
    (hAg : Agree M sf) (hR : Reord M s0.orders σP σC) {c : EF.EClause} {params : List String}
    {cc : Core.Clause} (hin : LoadedIn s0 sf c params cc) {ec : enfflash_core.eval.Clause V}
    (hl : liftClause cc = some ec) : Loaded M σP σC c ec sf.fresh := by
  obtain ⟨reads, rs, s1, t1, hrun, h01, h1f⟩ := hin
  obtain ⟨-, hok1, ho1⟩ := h01 hok0
  have hok1' : Ok t1 := (LoadProof.clause_step hrun hok1).2.1
  exact ⟨params, reads, rs, s1, t1, sf, cc, hrun, hok1, (h1f hok1').1, hoksf, hAg, ho1 ▸ hR, hl, rfl⟩

/-- **A plain let of the program holds its rows where its trigger holds**, from what the
    compiler and the loader give for it. -/
theorem let_def_means (hC : Compat M N) {σA σP σC : Str S.voc.toSignature} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {n n' : ℕ} {d0 : EF.LetDef} (hsn : (EF.snowTriggerToClause sg letMap t).run n = .ok (d0.clause, n'))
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
    {v : Val S.voc} {i : ℕ} (hs : THolds N σA v i t) :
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

end

end EnfflashVerified
