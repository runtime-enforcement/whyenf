/-
  The rules of a compiled program (`compress_rules`, `reorder_rules`): compression and
  reordering keep each rule but its trigger, which refines the trigger of the rule before, on
  the variables of its arguments and its validation filter.
-/
import Proof.Compiler.CompileRef
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc
namespace EnfflashVerified

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {σ : Draft.Str S.voc}

/-- The names of the variables a rule reads outside its trigger. -/
def ruleOut (r : EF.RuleDef) : List String := EF.tesVars r.params ++ (r.validate.map EF.feVars).getD []

/-- `r'` is `r` with a trigger that refines its trigger on the variables of `ruleOut r`. -/
def RuleRef (M : EFNames V) (σ : Draft.Str S.voc) (r r' : EF.RuleDef) : Prop :=
  r' = { r with trigger := r'.trigger } ∧
    Ref M σ {y | ∃ x ∈ ruleOut r, y = M.var x} r.trigger r'.trigger

theorem f2_comp {α : Type} {R : α → α → Prop} (ht : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l1 l2 l3 : List α}, List.Forall₂ R l1 l2 → List.Forall₂ R l2 l3 → List.Forall₂ R l1 l3
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons (ht _ _ _ h1 h2) (f2_comp ht t1 t2)

theorem ruleRef_refl (r : EF.RuleDef) : RuleRef M σ r r := ⟨rfl, Ref.refl _ _⟩

theorem RuleRef.trans {r r' r'' : EF.RuleDef} (h1 : RuleRef M σ r r') (h2 : RuleRef M σ r' r'') :
    RuleRef M σ r r'' := by
  obtain ⟨e1, c1⟩ := h1
  obtain ⟨e2, c2⟩ := h2
  have hout : ruleOut r' = ruleOut r := by rw [e1]; rfl
  refine ⟨?_, c1.trans (by rw [← hout]; exact c2)⟩
  rw [e2, e1]

theorem mapRules_f2 {f : EF.EClause → Except String EF.EClause} :
    ∀ {rs rs' : List EF.RuleDef}, EF.mapRules f rs = .ok rs' →
      List.Forall₂ (fun r r' => ∃ t, f r.trigger = .ok t ∧ r' = { r with trigger := t }) rs rs'
  | [], rs', h => by
    simp only [EF.mapRules, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | r :: rs, rs', h => by
    simp only [EF.mapRules] at h
    obtain ⟨t, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .cons ⟨t, h1, rfl⟩ (mapRules_f2 h2)

theorem mapClauses_rules {p q : EF.Program} {f : EF.EClause → Except String EF.EClause} {drop : String}
    (h : EF.mapClauses p f drop = .ok q) :
    List.Forall₂ (fun r r' => ∃ t, f r.trigger = .ok t ∧ r' = { r with trigger := t }) p.rules q.rules := by
  simp only [EF.mapClauses] at h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨rules, hr, h⟩ := bind_ok' h
  obtain ⟨items, hi, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact mapRules_f2 hr

/-- The invariant of compression on rules: each refines a rule of `p0`, with names in `N0`. -/
def InvR (M : EFNames V) (σ : Draft.Str S.voc) (N0 : List String) (p0 pk : EF.Program) : Prop :=
  List.Forall₂ (fun r r' => RuleRef M σ r r' ∧
    (∀ x ∈ ruleOut r', x ∈ N0) ∧ ∀ x ∈ hostVars r'.trigger, x ∈ N0) p0.rules pk.rules

theorem namesAt_rule {p : EF.Program} {n : String} {r : EF.RuleDef} (hr : r ∈ p.rules)
    (hm : EF.mentionsIn n r.trigger = true) : ∀ q ∈ ruleOut r, q ∈ p.namesAt n := by
  intro q hq
  unfold EF.Program.namesAt
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hr, ?_⟩)
  simp only [hm, Bool.not_true, Bool.false_eq_true, if_false]
  simp only [ruleOut, List.mem_append] at hq
  rcases hq with hq | hq
  · exact List.mem_append_left _ (List.mem_append_left _ hq)
  · exact List.mem_append_right _ hq

theorem invR_step {N0 : List String} (hinj : NamesInj M N0) {p0 pk pk' : EF.Program} {a : EF.LetDef}
    (hinv : Inv M σ N0 p0 pk) (hinvR : InvR M σ N0 p0 pk) (ha : EF.Item.let_ a ∈ pk.items)
    (hs : EF.aliasSafe pk a = true)
    (hm : EF.mapClauses pk (EF.inlineInClause a) a.name = .ok pk')
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → a0.name = a.name → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → a0.name = a.name → ∀ i, RowsIn M σ i a0) :
    InvR M σ N0 p0 pk' := by
  obtain ⟨-, hfresh⟩ := aliasSafe_out hs
  obtain ⟨⟨ia, hia, hrefa⟩, hnames_a⟩ := hinv _ ha
  have hrows : ∀ i, RowsOut M σ i a := by
    cases ia with
    | let_ a0 => exact fun i => rowsOut_ref hrefa (hrows0 a0 hia
        (by simpa using (congrArg EF.LetDef.name (hrefa.1 a.clause)).symm) i)
    | _ => exact absurd hrefa (by simp [ItemRef])
  have hrowsIn : ∀ i, RowsIn M σ i a := by
    cases ia with
    | let_ a0 => exact fun i => rowsIn_ref hrefa (hrowsIn0 a0 hia
        (by simpa using (congrArg EF.LetDef.name (hrefa.1 a.clause)).symm) i)
    | _ => exact absurd hrefa (by simp [ItemRef])
  have haN : ∀ x ∈ letVars a, x ∈ N0 := fun x hx =>
    hnames_a x (List.mem_append_right _ (letVars_host a x hx))
  have hinner : ∀ x ∈ EF.innerVars a, x ∈ N0 := fun x hx => haN x (innerVars_mem.1 hx).1
  have hf2 := mapClauses_rules hm
  unfold InvR at hinvR ⊢
  have hmemk : ∀ rk ∈ pk.rules, ∀ t, EF.inlineInClause a rk.trigger = .ok t →
      (∀ x ∈ ruleOut rk, x ∈ N0) → (∀ x ∈ hostVars rk.trigger, x ∈ N0) →
      Ref M σ {y | ∃ x ∈ ruleOut rk, y = M.var x} rk.trigger t ∧ ∀ x ∈ hostVars t, x ∈ N0 := by
    intro rk hrk t ht hout hhost
    have hY : EF.mentionsIn a.name rk.trigger = true →
        ∀ y ∈ {y | ∃ x ∈ ruleOut rk, y = M.var x}, ∀ x ∈ EF.innerVars a, M.var x ≠ y := by
      rintro hm' y ⟨q, hq, rfl⟩ x hx hxq
      have := hinj x (hinner x hx) q (hout q hq) hxq; subst this
      exact hfresh x hx (namesAt_rule hrk hm' x hq)
    exact clause_step ht hinj hhost haN hrows hrowsIn hY
  -- compose the two relations along the lists
  have key : ∀ (l0 lk lk' : List EF.RuleDef), (∀ r ∈ lk, r ∈ pk.rules) →
      List.Forall₂ (fun r r' => RuleRef M σ r r' ∧ (∀ x ∈ ruleOut r', x ∈ N0) ∧
        ∀ x ∈ hostVars r'.trigger, x ∈ N0) l0 lk →
      List.Forall₂ (fun r r' => ∃ t, EF.inlineInClause a r.trigger = .ok t ∧ r' = { r with trigger := t }) lk lk' →
      List.Forall₂ (fun r r' => RuleRef M σ r r' ∧ (∀ x ∈ ruleOut r', x ∈ N0) ∧
        ∀ x ∈ hostVars r'.trigger, x ∈ N0) l0 lk' := by
    intro l0 lk lk' hsub h1 h2
    induction h1 generalizing lk' with
    | nil => cases h2; exact .nil
    | @cons r0 rk l0 lk hr hrest ih =>
      cases h2 with
      | cons hr' hrest' =>
        rename_i r' lk'
        obtain ⟨href, hout, hhost⟩ := hr
        obtain ⟨t, ht, rfl⟩ := hr'
        obtain ⟨hcr, hcn⟩ := hmemk rk (hsub rk (.head _)) t ht hout hhost
        refine .cons ⟨href.trans ⟨rfl, ?_⟩, hout, hcn⟩ (ih _ (fun r hr => hsub r (.tail _ hr)) hrest')
        have : ruleOut rk = ruleOut r0 := by rw [href.1]; rfl
        simpa [this] using hcr
  exact key _ _ _ (fun _ h => h) hinvR hf2

theorem invR_chain {N0 : List String} (hinj : NamesInj M N0) {p0 : EF.Program}
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → ∀ i, RowsIn M σ i a0) :
    ∀ {pk q : EF.Program}, Compressed pk q → Inv M σ N0 p0 pk → InvR M σ N0 p0 pk → InvR M σ N0 p0 q
  | _, _, .refl _, _, h => h
  | _, _, .step a ha hs hm hq, h, hR =>
    invR_chain hinj hrows0 hrowsIn0 hq
      (inv_step hinj h ha hs hm (fun a0 h0 _ => hrows0 a0 h0) (fun a0 h0 _ => hrowsIn0 a0 h0))
      (invR_step hinj h hR ha hs hm (fun a0 h0 _ => hrows0 a0 h0) (fun a0 h0 _ => hrowsIn0 a0 h0))

/-- **Compression refines rules**: each rule of the compressed program is a rule of the program
    with a trigger that refines its own. -/
theorem compress_rules {p q : EF.Program} (h : EF.compressAliasLets p = .ok q) {N0 : List String}
    (hN : ∀ it ∈ p.items, ∀ x ∈ itemNames it, x ∈ N0)
    (hNr : ∀ r ∈ p.rules, (∀ x ∈ ruleOut r, x ∈ N0) ∧ ∀ x ∈ hostVars r.trigger, x ∈ N0)
    (hinj : NamesInj M N0)
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p.items → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p.items → ∀ i, RowsIn M σ i a0) :
    List.Forall₂ (RuleRef M σ) p.rules q.rules := by
  have h0 : InvR M σ N0 p p := by
    unfold InvR
    have : ∀ l : List EF.RuleDef, (∀ r ∈ l, r ∈ p.rules) → List.Forall₂ (fun r r' => RuleRef M σ r r' ∧
        (∀ x ∈ ruleOut r', x ∈ N0) ∧ ∀ x ∈ hostVars r'.trigger, x ∈ N0) l l := by
      intro l hl
      induction l with
      | nil => exact .nil
      | cons r l ih => exact .cons ⟨ruleRef_refl r, hNr r (hl r (.head _))⟩ (ih fun x hx => hl x (.tail _ hx))
    exact this _ fun _ h => h
  exact (invR_chain hinj hrows0 hrowsIn0 (compress_chain h)
    (fun it hit => ⟨⟨it, hit, itemRef_refl it⟩, hN it hit⟩) h0).imp fun {_ _} h => h.1

/-- **Reordering guards keeps rules**, at the same values. -/
theorem reorder_rules (p : EF.Program) :
    List.Forall₂ (RuleRef M σ) p.rules (EF.reorderProgram p).rules := by
  unfold EF.reorderProgram
  split
  · rename_i q hq
    refine (mapClauses_rules hq).imp ?_
    rintro r _ ⟨t, ht, rfl⟩
    simp only [pure, Except.pure, Except.ok.injEq] at ht; subst ht
    refine ⟨rfl, keeps_cref (f := fun cl => (pure { cl with patterns := cl.patterns.map EF.reorderConj } :
      Except String EF.EClause)) ?_ rfl _⟩
    intro c c' hc v i
    simp only [pure, Except.pure, Except.ok.injEq] at hc; subst hc
    exact (reorder_eholds c).symm
  · have : ∀ l : List EF.RuleDef, List.Forall₂ (RuleRef M σ) l l := by
      intro l; induction l with
      | nil => exact .nil
      | cons r l ih => exact .cons (ruleRef_refl r) ih
    exact this _

/-- **The rules of a compiled program** come from the rules `clauseRules` makes for the clauses,
    with obligations guarded, through compression and reordering. -/
theorem compile_rules {sg : Efc.Sig} {py : Option String} {tnf : Efc.Enf.TNFormula} {prog : EF.Program}
    (h : EF.compile sg py tnf = .ok prog) :
    ∃ mh en lets items, EF.compileLets sg tnf.letMap mh en lets 0 = .ok items ∧
      ∃ perClause, tnf.clauses.mapM EF.clauseRules = .ok perClause ∧ ∃ known,
      ∀ {N0 : List String}, (∀ it ∈ items, ∀ x ∈ itemNames it, x ∈ N0) →
      (∀ r ∈ perClause.flatten.map (EF.guardObligation known),
        (∀ x ∈ ruleOut r, x ∈ N0) ∧ ∀ x ∈ hostVars r.trigger, x ∈ N0) → NamesInj M N0 →
      (∀ a0, EF.Item.let_ a0 ∈ items → ∀ i, RowsOut M σ i a0) →
      (∀ a0, EF.Item.let_ a0 ∈ items → ∀ i, RowsIn M σ i a0) →
      List.Forall₂ (RuleRef M σ) (perClause.flatten.map (EF.guardObligation known))
        prog.rules := by
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, -, h⟩ := bind_ok' h
  obtain ⟨items, hitems, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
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
  -- the dependencies between the clauses
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  refine ⟨_, _, _, items, hitems, perClause, hpc,
    (items.filterMap EF.Item.table?).map (·.name) ++ (items.filterMap EF.Item.letDef?).map (·.name),
    fun hN hNr hinj hrows hrowsIn => ?_⟩
  rw [← h]
  have e0 := compress_rules (M := M) (σ := σ) hq hN hNr hinj hrows hrowsIn
  have e1 := reorder_rules (M := M) (σ := σ) q
  exact f2_comp (R := RuleRef M σ) (fun _ _ _ => RuleRef.trans) e0 e1
