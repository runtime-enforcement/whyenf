/-
  Where the items of `compileLets` come from (`compileLets_from`): each is the item of a variant of
  a let, and `KindOf` says what each switch gives (`compileLet_kind`): the facts the C2 theorems
  take (the clause from `triggerToClause`, `snowTriggerToClause` or `exactTriggerToClause`, the
  exactness checks, the window, a held table marked or not).
-/
import Proof.Compiler.Refined2
namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

theorem cm_throw_bind {α β : Type} {e : String} {f : α → EF.CM β} {n n' : ℕ} {b : β}
    (h : ((throw e : EF.CM α) >>= f).run n = .ok (b, n')) : False := by
  obtain ⟨a, n1, h1, -⟩ := cm_bind h
  simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind] at h1

theorem cm_liftM {α : Type} {e : Except String α} {a : α} {n n' : ℕ}
    (h : (liftM e : EF.CM α).run n = .ok (a, n')) : e = .ok a ∧ n' = n := by
  simp only [liftM, monadLift, MonadLift.monadLift] at h
  exact cm_lift h

/-- What item a switch of a let gives (the facts that the C2 theorems need). -/
def KindOf (sg : Efc.Sig) (letMap : Efc.AMap Efc.Enf.TLet) (args : List (Efc.TVar × Option Efc.Ty))
    (ff held ex : Bool) : Efc.Enf.Switch → EF.Item → Prop
  | .now t, .let_ d =>
    (ff = true ∧ EF.filterWeaker true (EF.triggerFormula t) = true ∧
      d.clause = { patterns := [], filter := EF.filterOf (EF.triggerFormula t) } ∧ d.isFilter = true ∧
      d.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) ∨
    (ff = false ∧ (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true ∧
      d.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)) ∧
      ∃ n n', (snowC sg letMap ex t).run n = .ok (d.clause, n'))
  | .once iv t, .table d => d.remove = none ∧ d.lagged = false ∧ d.window = EF.intervalToWindow iv ∧
    d.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)) ∧
    (if held then EF.filterWeaker false t.filter = true ∧
        ∃ n n', (EF.exactTriggerToClause t).run n = .ok (d.add, n')
      else EF.triggerToClause t = .ok d.add)
  | .prev iv t, .table d => d.remove = none ∧ d.lagged = true ∧ d.window = EF.intervalToWindow iv ∧
    d.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)) ∧ EF.triggerToClause t = .ok d.add
  | .since iv l r, .table d => d.lagged = false ∧ d.window = EF.intervalToWindow iv ∧
    ((Efc.F.allVars l.filter).all fun x => args.any (·.1.1 == x.1)) = true ∧
    ((l.guards.flatten.flatMap Efc.F.allVars).all fun x => args.any (·.1.1 == x.1)) = true ∧
    d.columns = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)) ∧
    EF.filterWeaker false (EF.simplifyNeg l.filter) = true ∧ l.guards.all (·.all EF.exactGuard) = true ∧
    (∃ rm, EF.triggerToClause { l with filter := EF.simplifyNeg l.filter } = .ok rm ∧ d.remove = some rm) ∧
    EF.triggerToClause r = .ok d.add
  | .agg _ t, .agg d => EF.filterWeaker false t.filter = true ∧ t.guards.all (·.all EF.exactGuard) = true ∧
    EF.triggerToClause t = .ok d.clause ∧ EF.aggBodyVars t = some d.bodyVars
  | .top _ t, .top d => EF.filterWeaker false t.filter = true ∧ t.guards.all (·.all EF.exactGuard) = true ∧
    EF.triggerToClause t = .ok d.clause ∧ EF.aggBodyVars t = some d.bodyVars
  | _, _ => False

theorem compileLet_kind {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {nm : String} {label : Option String}
    {args : List (Efc.TVar × Option Efc.Ty)} {ff pf held ex : Bool} {sw : Efc.Enf.Switch}
    {it : EF.Item} {n n' : ℕ}
    (h : (EF.compileLet sg letMap nm label args ff pf sw held ex).run n = .ok (it, n')) :
    KindOf sg letMap args ff held ex sw it := by
  cases sw with
  | since iv l r =>
    simp only [EF.compileLet] at h
    split at h
    · exact (cm_throw_bind h).elim
    rename_i hc
    obtain ⟨_, n1, h0, h⟩ := cm_bind h
    split at h
    · exact (cm_throw_bind h).elim
    rename_i hv
    obtain ⟨_, n1', h0', h⟩ := cm_bind h
    split at h
    · exact (cm_throw_bind h).elim
    rename_i hg
    obtain ⟨_, n1'', h0'', h⟩ := cm_bind h
    obtain ⟨rm, n2, h1, h⟩ := cm_bind h
    obtain ⟨ad, n3, h2, h⟩ := cm_bind h
    obtain ⟨rfl, -⟩ := cm_pure h
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hv hg
    exact ⟨rfl, rfl, hv, hg, rfl, hc.1, hc.2, ⟨rm, (cm_liftM h1).1, rfl⟩, (cm_liftM h2).1⟩
  | now t =>
    simp only [EF.compileLet] at h
    split at h
    · exact (cm_throw_bind h).elim
    rename_i hc
    obtain ⟨_, n0, -, h⟩ := cm_bind h
    split at h
    · exact (cm_throw_bind h).elim
    rename_i hp
    obtain ⟨_, n1, -, h⟩ := cm_bind h
    split at h
    · rename_i hff
      obtain ⟨y, n2, hy, h⟩ := cm_bind h
      obtain ⟨rfl, -⟩ := cm_pure hy
      have hw : EF.filterWeaker true (EF.triggerFormula t) = true := by simpa [hff] using hc
      split at h
      · split at h
        · exact (cm_throw_bind h).elim
        · obtain ⟨_, _, -, h⟩ := cm_bind h; obtain ⟨rfl, -⟩ := cm_pure h; exact .inl ⟨hff, hw, rfl, by simp [hff], rfl⟩
      · obtain ⟨_, _, -, h⟩ := cm_bind h; obtain ⟨rfl, -⟩ := cm_pure h; exact .inl ⟨hff, hw, rfl, by simp [hff], rfl⟩
    · rename_i hff
      have hff' : ff = false := by simpa using hff
      have hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true := by
        simpa [hff'] using hp
      split at h <;> rename_i hex <;>
      · obtain ⟨y, n2, hy, h⟩ := cm_bind h
        split at h
        · split at h
          · exact (cm_throw_bind h).elim
          · obtain ⟨_, _, -, h⟩ := cm_bind h; obtain ⟨rfl, -⟩ := cm_pure h
            exact .inr ⟨hff', hpa, rfl, n1, n2, by simpa [snowC, hex] using hy⟩
        · obtain ⟨_, _, -, h⟩ := cm_bind h; obtain ⟨rfl, -⟩ := cm_pure h
          exact .inr ⟨hff', hpa, rfl, n1, n2, by simpa [snowC, hex] using hy⟩
  | once iv t =>
    simp only [EF.compileLet] at h
    split at h
    · exact (cm_throw_bind h).elim
    rename_i hc
    obtain ⟨_, n1, -, h⟩ := cm_bind h
    split at h
    · rename_i hheld
      obtain ⟨y, n2, hy, h⟩ := cm_bind h
      obtain ⟨rfl, -⟩ := cm_pure h
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simp only [hheld, if_true]
      exact ⟨by simpa [hheld] using hc, n1, n2, hy⟩
    · rename_i hheld
      obtain ⟨y, n2, hy, h⟩ := cm_bind h
      obtain ⟨rfl, -⟩ := cm_pure h
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simp only [hheld, Bool.false_eq_true, if_false]
      exact (cm_liftM hy).1
  | prev iv t =>
    simp only [EF.compileLet] at h
    obtain ⟨y, n2, hy, h⟩ := cm_bind h
    obtain ⟨rfl, -⟩ := cm_pure h
    exact ⟨rfl, rfl, rfl, rfl, (cm_liftM hy).1⟩
  | agg ai t =>
    simp only [EF.compileLet] at h
    split at h
    · exact (cm_throw_bind h).elim
    rename_i hc
    obtain ⟨_, n1, -, h⟩ := cm_bind h
    obtain ⟨y, n2, hy, h⟩ := cm_bind h
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    split at h
    · rename_i vs hvs
      obtain ⟨bv, n3, hbv, h⟩ := cm_bind h
      obtain ⟨rfl, -⟩ := cm_pure hbv
      obtain ⟨rfl, -⟩ := cm_pure h
      exact ⟨hc.1, hc.2, (cm_liftM hy).1, hvs⟩
    · exact (cm_throw_bind h).elim
  | top ti t =>
    simp only [EF.compileLet] at h
    split at h
    · exact (cm_throw_bind h).elim
    rename_i hc
    obtain ⟨_, n1, -, h⟩ := cm_bind h
    obtain ⟨y, n2, hy, h⟩ := cm_bind h
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    split at h
    · rename_i vs hvs
      obtain ⟨bv, n3, hbv, h⟩ := cm_bind h
      obtain ⟨rfl, -⟩ := cm_pure hbv
      obtain ⟨rfl, -⟩ := cm_pure h
      exact ⟨hc.1, hc.2, (cm_liftM hy).1, hvs⟩
    · exact (cm_throw_bind h).elim

/-- The item of an aggregation let: its name, columns, operator, term, groups and result. -/
theorem compileLet_agg {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {nm : String} {label : Option String}
    {args : List (Efc.TVar × Option Efc.Ty)} {ff pf held ex : Bool} {ai : Efc.Enf.AggInfo} {t : Efc.Enf.Trigger}
    {it : EF.Item} {n n' : ℕ}
    (h : (EF.compileLet sg letMap nm label args ff pf (.agg ai t) held ex).run n = .ok (it, n')) :
    ∃ a : EF.AggLet, it = .agg a ∧ a.name = EF.san nm ∧
      a.columns = args.map (fun (v, t) => (EF.san v.1, t.getD v.2)) ∧ a.op = EF.aggOpOf ai.op ∧
      a.term = EF.termToEf ai.term ∧ a.groups = ai.groups.map (EF.san ·.1) ∧
      a.result = (EF.san ai.result.1.1, ai.result.2) ∧
      EF.filterWeaker false t.filter = true ∧ t.guards.all (·.all EF.exactGuard) = true ∧
      EF.triggerToClause t = .ok a.clause ∧ EF.aggBodyVars t = some a.bodyVars := by
  simp only [EF.compileLet] at h
  split at h
  · exact (cm_throw_bind h).elim
  rename_i hchk
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at hchk
  obtain ⟨_, n1, -, h⟩ := cm_bind h
  obtain ⟨y, n2, hy, h⟩ := cm_bind h
  have hy' := (cm_liftM hy).1
  split at h
  · rename_i vs hvs
    obtain ⟨bv, n3, hbv, h⟩ := cm_bind h
    obtain ⟨rfl, -⟩ := cm_pure hbv
    obtain ⟨rfl, -⟩ := cm_pure h
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hchk.1, hchk.2, hy', hvs⟩
  · exact (cm_throw_bind h).elim

/-- The item of a `.now` let is a let with its (sanitized) name. -/
theorem compileLet_now_name {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {nm : String} {label : Option String}
    {args : List (Efc.TVar × Option Efc.Ty)} {ff pf held ex : Bool} {t : Efc.Enf.Trigger}
    {it : EF.Item} {n n' : ℕ}
    (h : (EF.compileLet sg letMap nm label args ff pf (.now t) held ex).run n = .ok (it, n')) :
    ∃ d, it = .let_ d ∧ d.name = EF.san nm := by
  simp only [EF.compileLet] at h
  split at h
  · exact (cm_throw_bind h).elim
  obtain ⟨_, n0, -, h⟩ := cm_bind h
  split at h
  · exact (cm_throw_bind h).elim
  obtain ⟨_, n1, -, h⟩ := cm_bind h
  split at h
  · obtain ⟨y, n2, hy, h⟩ := cm_bind h
    split at h
    · split at h
      · exact (cm_throw_bind h).elim
      · obtain ⟨_, _, -, h⟩ := cm_bind h; obtain ⟨rfl, -⟩ := cm_pure h; exact ⟨_, rfl, rfl⟩
    · obtain ⟨_, _, -, h⟩ := cm_bind h; obtain ⟨rfl, -⟩ := cm_pure h; exact ⟨_, rfl, rfl⟩
  · split at h <;>
    · obtain ⟨y, n2, hy, h⟩ := cm_bind h
      split at h
      · split at h
        · exact (cm_throw_bind h).elim
        · obtain ⟨_, _, -, h⟩ := cm_bind h; obtain ⟨rfl, -⟩ := cm_pure h; exact ⟨_, rfl, rfl⟩
      · obtain ⟨_, _, -, h⟩ := cm_bind h; obtain ⟨rfl, -⟩ := cm_pure h; exact ⟨_, rfl, rfl⟩

/-- What an item of a variant of a let is. -/
def FromVariant (sg : Efc.Sig) (letMap : Efc.AMap Efc.Enf.TLet) (mh en : List String)
    (cl : Efc.Enf.TLet) (vname : String) : Option Efc.Enf.Switch → EF.Item → Prop
  | some sw, it => ∃ it0, KindOf sg letMap cl.args cl.forceFilter (en.contains vname) cl.exactClause sw it0 ∧
      it = (match it0 with
        | .table td => if mh.contains vname then .table (EF.markHeld td) else .table td
        | it0 => it0)
  | none, .let_ d => d.isFilter = true ∧
      ∃ ft, cl.filterTrigger = some ft ∧ EF.triggerToClause ft = .ok d.clause
  | none, _ => False

theorem compileVariant_from {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String}
    {cl : Efc.Enf.TLet} {label : Option String} {vname : String} {sw : Option Efc.Enf.Switch}
    {n n' : ℕ} {it : EF.Item}
    (h : EF.compileVariant sg letMap mh en cl label vname sw n = .ok (it, n')) :
    FromVariant sg letMap mh en cl vname sw it := by
  cases sw with
  | some sw =>
    simp only [EF.compileVariant] at h
    have tail : ∀ {x : Except String Unit}, x = .ok () →
        (do x
            let d ← StateT.run (EF.compileLet sg letMap vname label cl.args cl.forceFilter cl.probeFilter sw
              (en.contains vname) cl.exactClause) n
            pure (match d.1 with
              | EF.Item.table td => if mh.contains vname = true then EF.Item.table (EF.markHeld td) else EF.Item.table td
              | it => it, d.2) : Except String (EF.Item × ℕ)) = .ok (it, n') →
        FromVariant sg letMap mh en cl vname (some sw) it := by
      intro x hx h
      subst hx
      obtain ⟨_, -, h⟩ := bind_ok' h
      obtain ⟨⟨a, b⟩, hr, h⟩ := bind_ok' h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨a, compileLet_kind hr, rfl⟩
    split at h
    · split at h
      · exact tail rfl h
      · obtain ⟨_, he, -⟩ := bind_ok' h
        simp [throw, throwThe, MonadExceptOf.throw] at he
    · exact tail rfl h
  | none =>
    simp only [EF.compileVariant] at h
    split at h
    · rename_i ft hft
      obtain ⟨_, hy, h⟩ := bind_ok' h
      simp only [pure, Except.pure, Except.ok.injEq] at hy; subst hy
      obtain ⟨c, hc, h⟩ := bind_ok' h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, ft, hft, hc⟩
    · obtain ⟨_, he, -⟩ := bind_ok' h
      simp [throw, throwThe, MonadExceptOf.throw] at he

theorem compileVariants_from {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String}
    {cl : Efc.Enf.TLet} {label : Option String} :
    ∀ {vs : List (String × Option Efc.Enf.Switch)} {n : ℕ} {its : List EF.Item} {n' : ℕ},
    EF.compileVariants sg letMap mh en cl label vs n = .ok (its, n') →
    ∀ it ∈ its, ∃ v ∈ vs, FromVariant sg letMap mh en cl v.1 v.2 it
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
    · exact ⟨(vname, sw), .head _, compileVariant_from h1⟩
    · obtain ⟨v, hv, hf⟩ := compileVariants_from h2 it hit
      exact ⟨v, .tail _ hv, hf⟩

/-- **Each item that `compileLets` gives comes from a variant of a let.** -/
theorem compileLets_from {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String} :
    ∀ {lets : List Efc.Enf.TLet} {n : ℕ} {items : List EF.Item},
    EF.compileLets sg letMap mh en lets n = .ok items →
    ∀ it ∈ items, ∃ cl ∈ lets, ∃ v ∈ EF.letVariants cl, FromVariant sg letMap mh en cl v.1 v.2 it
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
    · obtain ⟨v, hv, hf⟩ := compileVariants_from h1 it hit
      exact ⟨cl, .head _, v, hv, hf⟩
    · obtain ⟨cl', hcl', v, hv, hf⟩ := compileLets_from h2 it hit
      exact ⟨cl', .tail _ hcl', v, hv, hf⟩

/-- The first variant of a let, `(cl.name, cl.switchPos)`, gives the first item. -/
theorem compileLets_has {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String} :
    ∀ {lets : List Efc.Enf.TLet} {n : ℕ} {items : List EF.Item},
    EF.compileLets sg letMap mh en lets n = .ok items → ∀ cl ∈ lets,
    ∃ c it c', EF.compileVariant sg letMap mh en cl (EF.parseLabelName cl.name).1 cl.name cl.switchPos c
      = .ok (it, c') ∧ it ∈ items
  | [], n, items, h, cl, hcl => by cases hcl
  | cl0 :: lets, n, items, h, cl, hcl => by
    simp only [EF.compileLets] at h
    obtain ⟨⟨its, c⟩, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hcl with rfl | hcl
    · have hv : ∃ vs, EF.letVariants cl = (cl.name, cl.switchPos) :: vs := by
        unfold EF.letVariants; split <;> exact ⟨_, rfl⟩
      obtain ⟨vs, hv⟩ := hv
      rw [hv] at h1
      simp only [EF.compileVariants] at h1
      obtain ⟨⟨a, c1⟩, h1a, h1⟩ := bind_ok' h1
      obtain ⟨⟨r, c2⟩, -, h1⟩ := bind_ok' h1
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, -⟩ := h1
      exact ⟨n, a, c1, h1a, List.mem_append_left _ (.head _)⟩
    · obtain ⟨c, it, c', h3, hit⟩ := compileLets_has h2 cl hcl
      exact ⟨c, it, c', h3, List.mem_append_right _ hit⟩

/-- **A `.now` let that is not forced to be a filter has its let item**, with `KindOf`'s facts
    and its name. -/
theorem compileLets_now {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String}
    {lets : List Efc.Enf.TLet} {n : ℕ} {items : List EF.Item}
    (h : EF.compileLets sg letMap mh en lets n = .ok items) {cl : Efc.Enf.TLet} (hcl : cl ∈ lets)
    {t : Efc.Enf.Trigger} (hs : cl.switchPos = some (.now t)) (hff : cl.forceFilter = false) :
    ∃ d0, EF.Item.let_ d0 ∈ items ∧ d0.name = EF.san cl.name ∧
      (cl.args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true ∧
      d0.params = cl.args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)) ∧
      ∃ n n', (snowC sg letMap cl.exactClause t).run n = .ok (d0.clause, n') := by
  obtain ⟨c, it, c', hv, hit⟩ := compileLets_has h cl hcl
  rw [hs] at hv
  simp only [EF.compileVariant] at hv
  split at hv
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
  obtain ⟨_, -, hv⟩ := bind_ok' hv
  obtain ⟨⟨it0, c1⟩, h0, hv⟩ := bind_ok' hv
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, -⟩ := hv
  have hk := compileLet_kind h0
  obtain ⟨d, rfl, hname⟩ := compileLet_now_name h0
  simp only [KindOf, hff, Bool.false_eq_true, false_and, false_or, true_and] at hk
  obtain ⟨hpa, hpar, hsn⟩ := hk
  exact ⟨d, hit, hname, hpa, hpar, hsn⟩

end EnfflashVerified
