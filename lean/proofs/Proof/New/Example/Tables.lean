import Proof.New.Example.Ops
/-! Tables for the functions of `Ops`, and lists for the compiler's hash maps. -/
namespace EnfflashVerified.New.Example
open Efc Efc.EF

/-! `f`, with the result `y` for the arguments `x…` written out. -/
section
variable {α β γ δ ε ζ : Type}
def tab1 [DecidableEq α] (x : α) (y : β) (f : α → β) : α → β := fun a => if a = x then y else f a
def tab2 [DecidableEq α] [DecidableEq β] (x : α) (x' : β) (y : γ) (f : α → β → γ) :
    α → β → γ := fun a b => if a = x then tab1 x' y (f a) b else f a b
def tab3 [DecidableEq α] [DecidableEq β] [DecidableEq γ] (x : α) (x' : β) (x'' : γ) (y : δ) (f : α → β → γ → δ) :
    α → β → γ → δ :=
  fun a b c => if a = x then tab2 x' x'' y (f a) b c else f a b c
def tab4 [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (x : α) (x' : β) (x'' : γ) (x3 : δ) (y : ε)
    (f : α → β → γ → δ → ε) : α → β → γ → δ → ε :=
  fun a b c d => if a = x then tab3 x' x'' x3 y (f a) b c d else f a b c d
def tab5 [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε] (x : α) (x' : β) (x'' : γ)
    (x3 : δ) (x4 : ε) (y : ζ) (f : α → β → γ → δ → ε → ζ) : α → β → γ → δ → ε → ζ :=
  fun a b c d e => if a = x then tab4 x' x'' x3 x4 y (f a) b c d e else f a b c d e

theorem tab1_eq [DecidableEq α] {x : α} {y : β} {f : α → β} (h : f x = y) : tab1 x y f = f := by
  funext a; unfold tab1; split <;> simp_all
theorem tab2_eq [DecidableEq α] [DecidableEq β] {x : α} {x' : β} {y : γ} {f : α → β → γ}
    (h : f x x' = y) : tab2 x x' y f = f := by
  funext a b; unfold tab2; split
  · subst a; rw [tab1_eq h]
  · rfl
theorem tab3_eq [DecidableEq α] [DecidableEq β] [DecidableEq γ] {x : α} {x' : β} {x'' : γ} {y : δ}
    {f : α → β → γ → δ} (h : f x x' x'' = y) : tab3 x x' x'' y f = f := by
  funext a b c; unfold tab3; split
  · subst a; rw [tab2_eq h]
  · rfl
theorem tab4_eq [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] {x : α} {x' : β} {x'' : γ} {x3 : δ}
    {y : ε} {f : α → β → γ → δ → ε} (h : f x x' x'' x3 = y) :
    tab4 x x' x'' x3 y f = f := by
  funext a b c d; unfold tab4; split
  · subst a; rw [tab3_eq h]
  · rfl
theorem tab5_eq [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε] {x : α} {x' : β}
    {x'' : γ} {x3 : δ} {x4 : ε} {y : ζ} {f : α → β → γ → δ → ε → ζ}
    (h : f x x' x'' x3 x4 = y) : tab5 x x' x'' x3 x4 y f = f := by
  funext a b c d e; unfold tab5; split
  · subst a; rw [tab4_eq h]
  · rfl
end

/-! The kernel does not unfold `WellFounded.fix`; with a proof of termination that shows its constructors, it does. -/
def showAcc {α : Type} {r : α → α → Prop} : Nat → (∀ x, Acc r x) → ∀ x, Acc r x
  | 0, h, x => h x
  | n + 1, h, x => .intro x fun y _ => showAcc n h y
noncomputable def fixS {α : Type} {C : α → Type} {r : α → α → Prop} (h : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x)
    (x : α) : C x := WellFounded.fixF F x (showAcc 100000 h.apply x)
theorem fixS_eq : @WellFounded.fix.{1, 1} = @fixS := rfl

/-! `while` without a bound is no definition for the kernel; here it has a bound, and is the same if the bound is enough. -/
def loopN {α β : Type} (f : α → Id (α ⊕ β)) : Nat → α → Option β
  | 0, _ => none
  | n + 1, a => match f a with | .inl a => loopN f n a | .inr b => some b
theorem loopN_eq {α β : Type} [Nonempty β] (f : α → Id (α ⊕ β)) : ∀ n a b, loopN f n a = some b → whileM f a = b
  | 0, _, _, h => by simp [loopN] at h
  | n + 1, a, b, h => by
    rw [whileM_eq_of_monadTail]
    unfold loopN at h; unfold whileM.body
    cases hf : f a with
    | inl a' => rw [hf] at h; exact loopN_eq f n a' b h
    | inr b' => rw [hf] at h; exact Option.some.inj h
@[reducible] def loopS : ForIn Id Lean.Loop Unit where
  forIn {β} l init f :=
    match loopN (β := β) (fun b => match f () b with | .done b => .inr b | .yield b => .inl b) 100000 init with
    | some b => b
    | none => loop.forIn l init f
theorem loopS_eq : loop = loopS := by
  unfold loopS
  show ForIn.mk _ = _
  congr 1
  funext β l init f
  split
  · next h =>
    have : Nonempty β := ⟨init⟩
    rw [← loopN_eq _ _ _ _ h]
    show whileM _ _ = whileM _ _
    congr 1
  · rfl

/-! `compressAliasLets` counts names with hash maps; the kernel cannot run them, so here with lists. -/

theorem getD_foldl (l : List String) (m : Std.HashMap String Nat) (x : String) :
    (l.foldl (fun m n => m.insert n (m.getD n 0 + 1)) m).getD x 0 = m.getD x 0 + l.count x := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert, List.count_cons]
    by_cases h : a = x <;> simp [h]; omega
theorem refCounts_eq (p : Program) (x : String) : (refCounts p).getD x 0 = countRefs p x := by
  rw [refCounts, getD_foldl]; simp [countRefs]
theorem contains_foldl (l : List String) (s : Std.HashSet String) (x : String) :
    (l.foldl (·.insert ·) s).contains x = (s.contains x || l.contains x) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    by_cases h : a = x
    · simp [h]
    · simp [Ne.symm h, beq_eq_false_iff_ne.2 h]

def compressL : Nat → Program → Except String Program
  | 0, p => pure p
  | fuel + 1, p => do
  let filterRefs : List String := (p.clauses.flatMap fun cl => feNames cl.filter) ++
      p.rules.flatMap fun r => r.validate.toList.flatMap feNames
  let noFilterRefs (a : LetDef) : Bool := !filterRefs.contains a.name
  let clauseOk (a : LetDef) (cl : EClause) : Bool :=
    let isA : GP → Bool := fun | .event ep => ep.name == a.name | _ => false
    !(cl.patterns.any (·.any isA)) ||
    (cl.patterns.length ≤ 1 && cl.patterns.all (·.all fun
      | .event ep => if ep.name == a.name then ep.args.length == a.params.length && ep.args.all (fun | .var _ => true | _ => false) else true
      | _ => true) && inlineSafe a cl)
  let guardSitesSafe (a : LetDef) : Bool :=
    p.itemLets.all (fun ld => ld.name == a.name || clauseOk a ld.clause) &&
    -- an aggregation counts the valuations of all the variables of its clause: inlining
    -- must not add any
    p.aggLets.all (fun d => clauseOk a d.clause && (innerVars a).isEmpty || !mentionsIn a.name d.clause) &&
    p.topLets.all (fun d => clauseOk a d.clause && (innerVars a).isEmpty || !mentionsIn a.name d.clause) &&
    p.tables.all (fun td => clauseOk a td.add && td.remove.all (clauseOk a)) &&
    p.rules.all (clauseOk a ·.trigger)
  let selfRecursive (a : LetDef) : Bool := (clauseNames a.clause).contains a.name
  let paramsGuardBound (a : LetDef) : Bool :=
    let b := guardBoundVars a.clause
    a.params.all fun (q, _) => b.contains q
  let fresh (a : LetDef) : Bool :=
    let names := p.namesAt a.name
    (innerVars a).all (!names.contains ·)
  let cand := p.itemLets.find? fun a =>
    let u := countRefs p a.name
    u ≥ 1 && u ≤ 4 && a.clause.patterns.length ≤ 1 && !selfRecursive a && paramsGuardBound a &&
    noFilterRefs a && guardSitesSafe a && fresh a && aliasSafe p a
  match cand with
  | none => return p
  | some a => compressL fuel (← mapClauses p (inlineInClause a) a.name)

theorem compressL_eq : ∀ k p, compressAliasLetsN k p = compressL k p
  | 0, _ => rfl
  | k + 1, p => by
    unfold compressAliasLetsN compressL
    simp only [refCounts_eq, contains_foldl, compressL_eq k, Std.HashSet.contains_empty, Bool.false_or]
    rfl
end EnfflashVerified.New.Example
