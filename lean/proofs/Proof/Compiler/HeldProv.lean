/-
  **Where the held table of an excuse comes from** (`held_prov`): the held let of the replay
  (`heldFix`) is the let map's, so `compileStages` makes its table (`stages_held_item`);
  compression keeps it (`kept_table_ref`), the loader loads it (`table_loaded`) with its window
  (`winOf_table`) and no order, and the engine has it (`table_engine`). This is what `hexd_of`
  asks of the held table (`hheld`).
-/
import Proof.Compiler.HeldItem
import Proof.Compiler.KeptLet
import Proof.Compiler.WindowLoad

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace

variable {V : Type} [Vals V]

theorem mapM_except_ok {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _, x, hx => by cases hx
  | x0 :: xs, ys, h, x, hx => by
    simp only [List.mapM_cons] at h
    obtain ⟨y0, h0, h⟩ := bind_ok' h
    obtain ⟨rest, h1, -⟩ := bind_ok' h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y0, h0⟩
    · exact mapM_except_ok h1 x hx

/-- The lets named in the formula are in its let map, where `compileStages` succeeds. -/
theorem stages_find {sg : Efc.Sig} {tnf : Enf.TNFormula} {items : List EF.Item}
    {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf = .ok (items, pc, known)) {n : String} (hn : n ∈ tnf.letNames) :
    ∃ tl, AMap.find tnf.letMap n = some tl := by
  unfold EF.compileStages at hst
  obtain ⟨lets, hlets, -⟩ := bind_ok' hst
  obtain ⟨tl, htl⟩ := mapM_except_ok hlets n hn
  unfold EF.findLet at htl
  split at htl
  · rename_i tl' h; exact ⟨tl', h⟩
  · cases htl

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

/-- **The held table of an excuse**, as `hexd_of` asks it. -/
theorem held_prov {M : EFNames V} {σA σP : Draft.Str S.voc}
    {sg : Efc.Sig} {tnf : Enf.TNFormula} {items : List EF.Item} {pc : List (List EF.RuleDef)}
    {known : List String} (hst : EF.compileStages sg tnf = .ok (items, pc, known))
    (hhok : EF.heldNamesOk tnf = true)
    {b : Efc.Span} {at' : Bool} {held : List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some ((b, at', held), m, f, d))
    {lm : Efc.AMap Enf.TLet} (hlm : tnf.letMap = lm.map fun (k, tl) => (k, EF.heldFix held k tl))
    {pg : EF.Program} (hnd : (items.map EF.Item.defName).Nodup)
    (href : ∀ it' ∈ pg.items, ∃ it ∈ items, ItemRef (S := S) M σA it it')
    (hkeep : ∀ it ∈ items, (∀ d, it ≠ .let_ d) → it.defName ∈ pg.items.map EF.Item.defName)
    (hndp : (pg.items.map EF.Item.defName).Nodup)
    {s0 sf : Load.St} (hitems : ∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, DefOf s0 sf it d) ∨ FilterOf s0 sf it)
    (hSame : ∀ it' ∈ pg.items, ∀ c ∈ it'.clauses, ∀ i, SameAt M σA σP i (EF.clauseNames c))
    (hoksf : LoadProof.Ok sf) (hwl : l.windows = pg.items.flatMap (winEntries sf))
    {ws : List (U32 × U64 × Option U64)} (hw : l.windows.mapM liftWindow = some ws) (hAg : Agree M sf)
    {cl : Enf.Clause} (hcl : cl ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ cl.effects) {hh : Enf.Held}
    (hhe : EF.Effect.held e = some hh) :
    ∀ ld ∈ held, ld.name = hh.name → ∀ (c : ℤ) (tr : Enf.Trigger), 0 ≤ c →
      ld.switchPos = some (.once (.B (.second 0) (.second c)) tr) →
      sf.orders.find (EF.san hh.name) = none ∧
      ∃ (xs : alloc.vec.Vec U32) (a : eval.Clause V) (rr : Option (eval.Clause V)),
      engine.Def.Table (M.rel (EF.san hh.name)) xs a rr ∈ prog.defs.val ∧
      ∃ (d0 d' : EF.TableDef) (n0 n0' : ℕ),
        (EF.exactTriggerToClause tr).run n0 = .ok (d0.add, n0') ∧ EF.filterWeaker false tr.filter = true ∧
        ItemRef M σA (.table (if hh.marker then EF.markHeld d0 else d0)) (.table d') ∧
        (∃ add₀, LoadedIn s0 sf d'.add [] add₀ ∧ liftClause add₀ = some a) ∧
        (∀ i, SameAt M σA σP i (EF.clauseNames d'.add)) ∧
        (∃ cols, ColsIs sf (d'.columns.map (·.1)) cols ∧ List.Forall₂ (fun k y => u32 k = some y) cols xs.val) ∧
        d0.columns = ld.args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)) ∧
        ∃ wn : ℕ, winOf ws (M.rel (EF.san hh.name)) = some (0, some wn) ∧ (wn : ℤ) = c := by
  intro ld hld hn c tr hc hsw
  obtain ⟨hndh, hspec⟩ := heldNamesOk_spec hhok hmr
  obtain ⟨-, hmem, hmark⟩ := hspec cl hcl e he hh hhe
  obtain ⟨tl, htl⟩ := stages_find hst hmem
  rw [← hn] at htl
  obtain ⟨htn, htsw, hta⟩ := held_tlet hlm hndh hld htl
  rw [hn] at htl htn
  rw [hsw] at htsw
  obtain ⟨d0, hd0, hd0n, -, hd0lag, hd0w, hd0c, hfw, n0, n0', hex⟩ :=
    stages_held_item hst hcl he hhe hmem hmark htl htn htsw
  obtain ⟨d', hd', hir⟩ := kept_table_ref hnd href hkeep hd0
  have hX : (if hh.marker then EF.markHeld d0 else d0).name = d0.name ∧
      (if hh.marker then EF.markHeld d0 else d0).lagged = d0.lagged ∧
      (if hh.marker then EF.markHeld d0 else d0).window = d0.window := by
    split <;> simp [EF.markHeld]
  have hsame := hir.1 d0.add d0.remove
  have hname' : d'.name = EF.san hh.name := by
    have := congrArg EF.TableDef.name hsame; simp only at this; rw [this, hX.1, hd0n]
  have hlag' : d'.lagged = false := by
    have := congrArg EF.TableDef.lagged hsame; simp only at this; rw [this, hX.2.1, hd0lag]
  have hwin' : d'.window = EF.intervalToWindow (.B (.second 0) (.second c)) := by
    have := congrArg EF.TableDef.window hsame; simp only at this; rw [this, hX.2.2, hd0w]
  obtain ⟨p, cols, add, rm, hdl, hdef⟩ := table_loaded hitems hd' hlag'
  obtain ⟨-, hnum, hcols, hin, hordn, -⟩ := hdef
  obtain ⟨p', xs, ea, er, h1, h2, h3, -, hbd⟩ := table_engine S table hok hA hp hk hdl
  have hp' : p' = M.rel (EF.san hh.name) := by
    have := hAg.rel _ _ hnum
    rw [h1, Option.some.injEq, hname'] at this
    exact this
  have hwo := winOf_table hoksf hndp hwl hw hd' hlag' hnum h1
  rw [hname'] at hordn
  refine ⟨hordn, xs, ea, er, hp' ▸ hbd, d0, d', n0, n0', hex, hfw, hir, ⟨add, hin, h3⟩,
    hSame _ hd' _ (by simp [EF.Item.clauses]), ⟨cols, hcols, liftList_some h2⟩, by rw [hd0c, hta],
    c.toNat, ?_, by omega⟩
  rw [← hp', hwo, hwin']
  simp [EF.intervalToWindow, winNat, Enf.Interval.left, EF.Interval.right, Efc.Span.minSeconds]
end

end EnfflashVerified
