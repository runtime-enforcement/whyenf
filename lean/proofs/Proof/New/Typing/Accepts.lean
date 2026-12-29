-- draft: not approved by the author of the spec yet; moves to trusted/Spec when it is
/-
  # Which policies the tool accepts

  `Accepts`: a form of the policy is well formed, typable, free of conflicts, terminating and small. `AcceptedIff`, at the end: these are exactly the
  policies that the tool accepts. It is a goal, NOT PROVED.

  The text follows Appendix A and §4.5 of the paper, in this order: formulas in let-normal form, guards (Figures 4 and 6), typing (Figure 7), the conditions on
  LETs, the obligations (Algorithm 3), the conflict test, the termination test. What differs from the paper is marked NEW or CHANGED.
  Only §8 names functions of the compiler: which forms of a policy the tool tries.

  Policies with hints to the compiler (`AND:L`, `+`, `-`) are left out for now.

  The statement is about the tool as it should be. Changes of the compiler that it still needs:
  * the termination test must look for a choice of guards that works. Today it takes the first atom, and refuses
    `ALWAYS (FORALL x, n. ((n <- CNT(y; x; (v(1,1,y) AND v(x,y,1)))) IMPLIES v(1,1,n)))`; with the two atoms swapped it accepts;
  * the form with merged implications must be tried whenever the other one fails (no example yet);
  * a label inside a chain of `NEXT` must not matter. Today `ALWAYS (FORALL x. (h(x) IMPLIES (NEXT ({"l"} {NEXT b(x)}))))` is refused, and accepted without the label;
  * an unused parameter of a LET must be dropped. Today `LET e(x,y) = h(x) IN ALWAYS (FORALL x. (h(x) IMPLIES b(x)))` is refused;
  * the limit on the size (`Small`) must be the one written here. Today the limits are on the finished program.
  * an aggregation over a formula without free variables. Today `ALWAYS (FORALL x. (h(x) IMPLIES ((EXISTS n. ((n <- CNT(1; ; FALSE)) AND n > 0)) IMPLIES b(x))))` is refused,
    and the same with `p()` in place of `FALSE`;
  Not needed, but it would bring the tool closer to the paper:
  * rule Ex_S asks for a guard for every variable of the effects, the paper's only for the variable of the quantifier. So the form
    `FORALL y. (h(y) IMPLIES (FORALL x. (w(x) IMPLIES NEXT v(x,y,1))))` has no type here, since `h(y)` stands outside `FORALL x`; the tool also tries the form with both
    quantifiers in front. With the paper's rule in the compiler (`quantClauses`), the first form would do.
-/
import trusted.Spec.Tool

set_option autoImplicit false

namespace EnfflashVerified.Accept
noncomputable section
open Classical

/-! ## 1. Formulas -/

/-- `LET e(x̄) = φ` -/
structure Let where
  e : String
  xs : List String
  φ : MFOTL

/-- **A formula in let-normal form** (§4.1): `LET e₁(x̄₁) = φ₁ IN … LET eₘ(x̄ₘ) = φₘ IN ALWAYS χ`. Each LET can use those before it. -/
structure Form where
  lets : List Let
  χ : MFOTL

/-- The events and LETs that `φ` names, with their arguments. -/
def atoms : MFOTL → List (String × List Term)
  | .top | .eq _ _ => []
  | .pred e ts => [(e, ts)]
  | .neg φ | .ex _ φ | .next _ φ | .prev _ φ | .note _ φ | .agg _ _ _ _ φ => atoms φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ | .letin _ _ φ ψ => atoms φ ++ atoms ψ

def names (φ : MFOTL) : List String := (atoms φ).map (·.1)

/-- `φ` does not look into the future: it has no `NEXT` and no `UNTIL` (`EVENTUALLY`). -/
def Present : MFOTL → Prop
  | .top | .pred _ _ | .eq _ _ => True
  | .next _ _ | .«until» _ _ _ => False
  | .neg φ | .ex _ φ | .prev _ φ | .note _ φ | .agg _ _ _ _ φ => Present φ
  | .and φ ψ | .since _ φ ψ | .letin _ _ φ ψ => Present φ ∧ Present ψ

mutual
/-- NEW: `φ` can be a condition: the tool leaves out what looks into the future, and the rest follows from `φ`. So `NEXT` and `EVENTUALLY` can only stand where they
    make `φ` false, as in `h(x) AND NOT NEXT b(x)`. -/
def Testable : MFOTL → Prop
  | .top | .pred _ _ | .eq _ _ => True
  | .next _ _ | .«until» _ .top _ => False
  | .«until» _ _ _ => True
  | .neg φ => TestableNot φ
  | .ex _ φ | .prev _ φ | .note _ φ | .agg _ _ _ _ φ => Testable φ
  | .and φ ψ | .since _ φ ψ | .letin _ _ φ ψ => Testable φ ∧ Testable ψ
/-- … and so can `¬φ`. -/
def TestableNot : MFOTL → Prop
  | .top | .pred _ _ | .eq _ _ | .next _ _ => True
  | .«until» _ .top ψ => TestableNot ψ
  | .«until» _ _ _ => False
  | .neg φ => Testable φ
  | .ex _ φ | .prev _ φ | .note _ φ | .agg _ _ _ _ φ => TestableNot φ
  | .and φ ψ | .since _ φ ψ | .letin _ _ φ ψ => TestableNot φ ∧ TestableNot ψ
end

/-- `φ₁ ∧ (φ₂ ∧ …)` -/
def bigAnd : List MFOTL → MFOTL
  | [] => .top
  | [φ] => φ
  | φ :: φs => .and φ (bigAnd φs)

/-- `StripExists(∃y₁ … yₖ. χ) = χ`, and `y₁ … yₖ`. -/
def stripExists : MFOTL → MFOTL
  | .ex _ φ => stripExists φ
  | φ => φ
def stripVars : MFOTL → List String
  | .ex x φ => x :: stripVars φ
  | _ => []

mutual
/-- The variables and the functions of a term. -/
def varsOf : Term → List String
  | .var x => [x]
  | .const _ => []
  | .app _ ts => varsOfs ts
def varsOfs : List Term → List String
  | [] => []
  | t :: ts => varsOf t ++ varsOfs ts
end
mutual
def funsOf : Term → List String
  | .var _ | .const _ => []
  | .app f ts => f :: funsOfs ts
def funsOfs : List Term → List String
  | [] => []
  | t :: ts => funsOf t ++ funsOfs ts
end

mutual
/-- `t[c/x]` -/
def substT (c : Const) (x : String) : Term → Term
  | .var y => if y = x then .const c else .var y
  | .const d => .const d
  | .app f ts => .app f (substTs c x ts)
def substTs (c : Const) (x : String) : List Term → List Term
  | [] => []
  | t :: ts => substT c x t :: substTs c x ts
end

/-- `φ[c/x]`; undefined if `x` is a result or a grouping variable of an aggregation. -/
def subst (c : Const) (x : String) : MFOTL → Option MFOTL
  | .top => some .top
  | .pred e ts => some (.pred e (substTs c x ts))
  | .eq t d => some (.eq (substT c x t) d)
  | .neg φ => (subst c x φ).map .neg
  | .and φ ψ => do some (.and (← subst c x φ) (← subst c x ψ))
  | .ex y φ => if y = x then some (.ex y φ) else (subst c x φ).map (.ex y)
  | .next I φ => (subst c x φ).map (.next I)
  | .prev I φ => (subst c x φ).map (.prev I)
  | .since I φ ψ => do some (.since I (← subst c x φ) (← subst c x ψ))
  | .«until» I φ ψ => do some (.«until» I (← subst c x φ) (← subst c x ψ))
  | .letin e xs φ ψ => (subst c x ψ).map (.letin e xs φ)
  | .agg ys op ts gs φ => if x ∈ ys ∨ x ∈ gs then none else some (.agg ys op ts gs φ)
  | .note h φ => (subst c x φ).map (.note h)

/-! ## 2. Guards (Figures 4 and 6) -/

/-- A guard: atoms `e(t̄)` and equations `x = c`, all of which must hold. -/
inductive GAtom where
  | pred (e : String) (ts : List Term)
  | eq (x : String) (c : Const)
abbrev Guard := List GAtom

/-- `κ` has an atom with the argument `x`. -/
def Binds (κ : Guard) (x : String) : Prop := ∃ γ ∈ κ, (∃ e ts, γ = .pred e ts ∧ .var x ∈ ts) ∨ ∃ c, γ = .eq x c

def GAtom.toFormula : GAtom → MFOTL
  | .pred e ts => .pred e ts
  | .eq x c => .eq (.var x) c
/-- `⋁_{κ ∈ π} ⋀κ` -/
def guardFormula (π : List Guard) : MFOTL := .neg (bigAnd (π.map fun κ => .neg (bigAnd (κ.map GAtom.toFormula))))

inductive Polarity | pos | neg
def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

/-- **Figure 4**, `m ⊢ φ ⇝ᵖ_X (π, ψ)`: `φ` means `⋁π ∧ ψ`, and every guard of `π` gives a value to each variable of `X`. `m`: the names whose rows the tool has. -/
inductive Extract (m : Set String) : Polarity → Set String → MFOTL → List Guard → MFOTL → Prop
  | None (p φ) : Extract m p ∅ φ [[]] φ
  | Vac (X) : Extract m .neg X .top [] .top
  | Pred (X e ts) : e ∈ m → (∀ x ∈ X, .var x ∈ ts) → Extract m .pos X (.pred e ts) [[.pred e ts]] .top
  | Eq (X x c) : X ⊆ {x} → Extract m .pos X (.eq (.var x) c) [[.eq x c]] .top
  | And_pos {X X₁ X₂ φ ψ φ' ψ' π₁ π₂} : Extract m .pos X₁ φ π₁ φ' → Extract m .pos X₂ ψ π₂ ψ' → X ⊆ X₁ ∪ X₂ →
      Extract m .pos X (.and φ ψ) (π₁.flatMap fun κ => π₂.map (κ ++ ·)) (.and φ' ψ')
  | And_neg {X φ ψ φ' ψ' π₁ π₂} : Extract m .neg X φ π₁ φ' → Extract m .neg X ψ π₂ ψ' →
      Extract m .neg X (.and φ ψ) (π₁ ++ π₂) (.and (.neg (.and (guardFormula π₁) (.neg φ'))) (.neg (.and (guardFormula π₂) (.neg ψ'))))
  | Neg {p X φ φ' π} : Extract m p.flip X φ π φ' → Extract m p X (.neg φ) π (.neg φ')

/-- **Figure 6**, `GRD(x)ᵖ`: `φ` gives a value to `x`. -/
inductive Grd (m : Set String) (x : String) : Polarity → MFOTL → Prop
  | Pred {e ts} : e ∈ m → .var x ∈ ts → Grd m x .pos (.pred e ts)
  | Eq {c} : Grd m x .pos (.eq (.var x) c)
  | Vac : Grd m x .neg .top
  | Neg {p φ} : Grd m x p.flip φ → Grd m x p (.neg φ)
  | And_pos_L {φ ψ} : Grd m x .pos φ → Grd m x .pos (.and φ ψ)
  | And_pos_R {φ ψ} : Grd m x .pos ψ → Grd m x .pos (.and φ ψ)
  | And_neg {φ ψ} : Grd m x .neg φ → Grd m x .neg ψ → Grd m x .neg (.and φ ψ)

/-! ## 3. Typing (Figure 7) -/

/-- What a LET can be used for: 𝔾 as a guard, ℂ to be caused, 𝕊 to be suppressed. -/
inductive Cap | G | C | S
/-- `Γ`: the capabilities of the LETs. -/
abbrev Ctx := String → Set Cap

/-- `ℂ` and `𝕊`: the events that the signature lets the tool cause and suppress. `m_Γ`: the names whose rows the tool has. -/
def Cau (sg : Sig) : Set String := {e | ∃ d ∈ sg.events, d.causable ∧ d.event = e}
def Sup (sg : Sig) : Set String := {e | ∃ d ∈ sg.events, d.suppressable ∧ d.event = e}
def rows (sg : Sig) (Γ : Ctx) : Set String := {e | (∃ d ∈ sg.events, d.event = e) ∨ e = "tp" ∨ e = "ts" ∨ .G ∈ Γ e}

/-- `C`: make true; `S`: make false. -/
inductive Mode | C | S
/-- The obligations of the LET `e`. -/
def oblig (e : String) : Mode → String
  | .C => "Cau_" ++ e
  | .S => "Sup_" ++ e

/-- When a clause takes effect: at once; within an interval with 0 (`EVENTUALLY`); only later (`NEXT`, or an interval without 0). -/
inductive Time | now | within | later

/-- **A clause** `(π, ψ) ⇒ ε`: guards `π`, condition `ψ`, and the effect: cause (`sup = false`) or suppress `e(ts)`. -/
structure Clause where
  π : List Guard
  ψ : MFOTL
  sup : Bool
  time : Time
  e : String
  ts : List Term

/-- `Δ^ψ`: with the further condition `ψ`. -/
def also (Δ : List Clause) (ψ : MFOTL) : List Clause := Δ.map fun c => { c with ψ := .and c.ψ ψ }

/-- A guard for `x` is taken out of the condition. -/
def Pull (m : Set String) (x : String) (c c' : Clause) : Prop :=
  ∃ π ψ, Extract m .pos {x} c.ψ π ψ ∧ c' = { c with π := c.π.flatMap fun κ => π.map (κ ++ ·), ψ := ψ }

/-- `Δ↓ₓ`: guards are taken out of the condition, until `x` and the other variables of the effect have one.
    CHANGED: also for the other variables of the effects; the paper asks for these at their own quantifiers.
    CHANGED: one choice of guards for each clause. The paper keeps a clause for every choice. -/
def Pulled (m : Set String) (x : String) (c c' : Clause) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ y, Pull m y a b) c c' ∧ ∀ y ∈ x :: varsOfs c.ts, ∀ κ ∈ c'.π, Binds κ y

/-- The clause causes an event at once, without a condition. -/
def Uncond (c : Clause) : Prop := c.sup = false ∧ c.time = .now ∧ c.π = [[]] ∧ c.ψ = .top

/-- NEW, for `NEXT`: or it suppresses an event, on no condition but that the event is there. -/
def UncondNext (c : Clause) : Prop := Uncond c ∨ (c.sup = true ∧ c.time = .now ∧ c.π = [[]] ∧ c.ψ = .pred c.e c.ts)

/-- The clauses take effect at `t`. That a suppressed event is there says nothing about now. -/
def putOff (t : Time) (Δ : List Clause) : List Clause := Δ.map fun c => { c with ψ := .top, time := t }

/-- `○…○φ` -/
def nextN (n : ℕ) (φ : MFOTL) : MFOTL := (.next ⟨0, none⟩)^[n] φ
/-- `○_{I₁} … ○_{Iₙ} φ` -/
def nexts (Is : List Interval) (φ : MFOTL) : MFOTL := Is.foldr .next φ

/-- **Figure 7**, `Γ ⊢ φ : α ▷ Δ`: the clauses `Δ` make `φ` true (`α = C`) or false (`α = S`).
    `val x`: the value that rule Ex_C takes for `x`. CHANGED: 0, 0.0 or "", as the type of `x` says; the paper takes 0. -/
inductive Typ (sg : Sig) (val : String → Const) (Γ : Ctx) : Mode → MFOTL → List Clause → Prop
  | Top_C : Typ sg val Γ .C .top []
  | Ev_C {e ts} : e ∈ Cau sg → Typ sg val Γ .C (.pred e ts) [⟨[[]], .top, false, .now, e, ts⟩]
  /-- CHANGED, also `Let_S`: that `e(ts)` is there is a condition, not yet a guard; Ex_S can make it one. So `NEXT` can tell `NOT e(x)` from `FORALL x. NOT e(x)`. -/
  | Ev_S {e ts} : e ∈ Sup sg → Typ sg val Γ .S (.pred e ts) [⟨[[]], .pred e ts, true, .now, e, ts⟩]
  | Let_C {e ts} : .C ∈ Γ e → Typ sg val Γ .C (.pred e ts) [⟨[[]], .top, false, .now, oblig e .C, ts⟩]
  | Let_S {e ts} : .S ∈ Γ e → Typ sg val Γ .S (.pred e ts) [⟨[[]], .pred e ts, false, .now, oblig e .S, ts⟩]
  | Neg_C {φ Δ} : Typ sg val Γ .S φ Δ → Typ sg val Γ .C (.neg φ) Δ
  | Neg_S {φ Δ} : Typ sg val Γ .C φ Δ → Typ sg val Γ .S (.neg φ) Δ
  | And_C {φ ψ Δ₁ Δ₂} : Typ sg val Γ .C φ Δ₁ → Typ sg val Γ .C ψ Δ₂ → Typ sg val Γ .C (.and φ ψ) (Δ₁ ++ Δ₂)
  /-- One part is made false, if the others hold. CHANGED: `Testable`; the paper asks for others that do not look into the future. -/
  | And_S {l r : List MFOTL} {φ Δ} : l ++ r ≠ [] → Typ sg val Γ .S φ Δ → (∀ ψ ∈ l ++ r, Testable ψ) →
      Typ sg val Γ .S (bigAnd (l ++ φ :: r)) (also Δ (bigAnd (l ++ r)))
  /-- CHANGED: the value is put into the formula; the paper types the formula with `x` and puts the value into the clauses. -/
  | Ex_C {x φ φ' Δ} : subst (val x) x φ = some φ' → Typ sg val Γ .C φ' Δ → Typ sg val Γ .C (.ex x φ) Δ
  | Ex_S {x φ Δ Δ'} : Typ sg val Γ .S φ Δ → List.Forall₂ (Pulled (rows sg Γ) x) Δ Δ' → Typ sg val Γ .S (.ex x φ) Δ'
  /-- `EVENTUALLY_I φ`. CHANGED: also for `[0,0]` and `[a,∞)`; and `Δ` can be empty if 0 is in the interval. -/
  | Fut_ev {I : Interval} {φ Δ} : Typ sg val Γ .C φ Δ → (∀ c ∈ Δ, Uncond c) → (∀ b ∈ I.hi, I.lo ≤ b) → (Δ ≠ [] ∨ 0 ∈ I) →
      Typ sg val Γ .C (.«until» I .top φ) (putOff (if 0 ∈ I then .within else .later) Δ)
  /-- CHANGED: `UncondNext`. -/
  | Fut_next {I : Interval} {φ Δ} : Typ sg val Γ .C φ Δ → (∀ c ∈ Δ, UncondNext c) → Δ ≠ [] → 0 ∈ I → I.hi ≠ some 0 →
      Typ sg val Γ .C (.next I φ) (putOff .later Δ)
  /-- CHANGED: `UncondNext`, and `Δ` is not empty. -/
  | Fut_nextN {n φ Δ} : Typ sg val Γ .C φ Δ → (∀ c ∈ Δ, UncondNext c) → Δ ≠ [] → 1 ≤ n → Typ sg val Γ .C (nextN n φ) (putOff .later Δ)
  /-- NEW: `NEXT` made false: `φ` is, at the next time-point. In a chain no interval has an end. -/
  | Next_S {I : Interval} {Is φ Δ} : Typ sg val Γ .S φ Δ → (∀ c ∈ Δ, UncondNext c) → Δ ≠ [] → 0 ∈ I → I.hi ≠ some 0 → (Is = [] ∨ ∀ J ∈ I :: Is, J.hi = none) →
      Typ sg val Γ .S (.next I (nexts Is φ)) (putOff .later Δ)
  /-- NEW: `φ UNTIL ψ` holds if `ψ` holds now. The paper has no `UNTIL` but `EVENTUALLY`. -/
  | Until_C {I : Interval} {φ ψ Δ} : φ ≠ .top → 0 ∈ I → Typ sg val Γ .C ψ Δ → Typ sg val Γ .C (.«until» I φ ψ) Δ
  /-- NEW: it does not hold if neither `φ` nor `ψ` holds now … -/
  | Until_S {I : Interval} {φ ψ Δ₁ Δ₂} : 0 ∈ I → Typ sg val Γ .S φ Δ₁ → Typ sg val Γ .S ψ Δ₂ → Typ sg val Γ .S (.«until» I φ ψ) (Δ₁ ++ Δ₂)
  /-- NEW: … or, if 0 is not in the interval, if `φ` does not hold now. -/
  | Until_S_later {I : Interval} {φ ψ Δ} : 0 ∉ I → Typ sg val Γ .S φ Δ → Typ sg val Γ .S (.«until» I φ ψ) Δ

/-! ## 4. The conditions on LETs (Appendix A) -/

/-- `ONCE`, `SINCE`, `PREVIOUS` and aggregations: the tool keeps a table for such a LET. -/
def Temporal : MFOTL → Prop
  | .since _ _ _ | .prev _ _ | .agg _ _ _ _ _ => True
  | _ => False

/-- `φ̂`, the formula that gives the rows of the body, and the variables that need a guard in it. -/
def hat : MFOTL → MFOTL
  | .since _ _ ψ | .prev _ ψ | .agg _ _ _ _ ψ => ψ
  | ψ => ψ
def needed (d : Let) : Set String := match stripExists d.φ with
  | .since _ _ _ | .prev _ _ => {x | x ∈ d.xs}
  | .agg _ _ _ _ φ => MFOTL.fv φ
  | _ => {x | x ∈ d.xs ++ stripVars d.φ}

/-- The guards `π` give the rows of the LET `d`. -/
def LetGuards (sg : Sig) (Γ : Ctx) (d : Let) (π : List Guard) : Prop := ∃ ψ, Extract (rows sg Γ) .pos (needed d) (hat (stripExists d.φ)) π ψ

/-- `cau(φ)` and `sup(φ)`: what to make true (`C`) or false (`S`) now, so that the LET has the row or not.
    CHANGED: a LET without a table can be suppressed if it looks into the future; what holds for it then is in `Typable.present`. -/
def target (φ : MFOTL) : Mode → Option MFOTL
  | .C => match stripExists φ with
    | .since I _ ψ => if 0 ∈ I then some ψ else none
    | .prev _ _ | .agg _ _ _ _ _ => none
    | χ => if Present χ then some φ else none
  | .S => match stripExists φ with
    | .since I φl φr => if 0 ∈ I then some (.neg (.and (.neg φl) (.neg φr))) else some φl
    | .prev _ _ | .agg _ _ _ _ _ => none
    | _ => some φ

/-- The clauses that do it, each with the obligation as a further guard. -/
def LetClauses (sg : Sig) (val : String → Const) (Γ : Ctx) (d : Let) (α : Mode) (Δ : List Clause) : Prop :=
  ∃ φ Δ₀, target d.φ α = some φ ∧ Typ sg val Γ α φ Δ₀ ∧ Δ = Δ₀.map fun c => { c with π := c.π.map (· ++ [.pred (oblig d.e α) (d.xs.map .var)]) }

/-- `caps` are the capabilities of `d`. -/
structure LetOk (sg : Sig) (val : String → Const) (Γ : Ctx) (d : Let) (caps : Set Cap) : Prop where
  G : .G ∈ caps ↔ (∃ π, LetGuards sg Γ d π) ∧ ∀ I φl φr, stripExists d.φ = .since I φl φr → ∀ x ∈ d.xs, Grd (rows sg Γ) x .neg φl
  C : .C ∈ caps ↔ .G ∈ caps ∧ ∃ Δ, LetClauses sg val Γ d .C Δ
  S : .S ∈ caps ↔ .G ∈ caps ∧ ∃ Δ, LetClauses sg val Γ d .S Δ
  temporal : Temporal (stripExists d.φ) → .G ∈ caps
  /-- NEW: the variables that `EXISTS` binds in the body need a guard, also if the parameters have none, as in `LET e(x) = (EXISTS y. y < x)`. -/
  bound : ¬ Temporal (stripExists d.φ) → ∀ y ∈ stripVars d.φ, y ∉ d.xs → Grd (rows sg Γ) y .pos (stripExists d.φ)

/-- `Γ_{<i}`: the capabilities of the LETs `ls`. -/
def Ctx.only (Γ : Ctx) (ls : List Let) : Ctx := fun e => if e ∈ ls.map (·.e) then Γ e else ∅

def LetsOk (sg : Sig) (val : String → Const) (Γ : Ctx) (lets : List Let) : Prop :=
  (∀ e, e ∉ lets.map (·.e) → Γ e = ∅) ∧ ∀ ls d rs, lets = ls ++ d :: rs → LetOk sg val (Γ.only ls) d (Γ d.e)

/-- **The clauses that are used** (Algorithm 3, `Realizations`): those of the formula, and for each obligation that one of them raises those of the LET; `f e α` is the
    choice for the obligation `α` of the LET `e`. -/
inductive Used (Δ : List Clause) (f : String → Mode → List Clause) (lets : List Let) : Clause → Prop
  | formula {c} : c ∈ Δ → Used Δ f lets c
  | oblig {c c' d α} : Used Δ f lets c → d ∈ lets → c.e = oblig d.e α → c' ∈ f d.e α → Used Δ f lets c'

/-- The clauses `cs` read the LET `d`, directly or through other LETs. -/
inductive Read (lets : List Let) (cs : List Clause) : Let → Prop
  | guard {c κ d ts} : c ∈ cs → d ∈ lets → κ ∈ c.π → .pred d.e ts ∈ κ → Read lets cs d
  | cond {c d} : c ∈ cs → d ∈ lets → d.e ∈ names c.ψ → Read lets cs d
  | step {d d'} : Read lets cs d → d' ∈ lets → d'.e ∈ names d.φ → Read lets cs d'
  /-- NEW: a LET that is caused or suppressed is read as well: the tool looks whether the row is already there. -/
  | raised {c d α} : c ∈ cs → d ∈ lets → c.e = oblig d.e α → Read lets cs d

mutual
/-- `φ` asks for an event or LET `e`: that it is there (`Asks`), or that it is not (`AsksNot`). -/
def Asks (e : String) : MFOTL → Prop
  | .top | .eq _ _ => False
  | .pred e' _ => e' = e
  | .neg φ => AsksNot e φ
  | .ex _ φ | .next _ φ | .prev _ φ | .note _ φ => Asks e φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => Asks e φ ∨ Asks e ψ
  | .letin _ _ φ ψ | .agg _ _ _ _ φ => Asks e φ
def AsksNot (e : String) : MFOTL → Prop
  | .top | .eq _ _ | .pred _ _ => False
  | .neg φ => Asks e φ
  | .ex _ φ | .next _ φ | .prev _ φ | .note _ φ => AsksNot e φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => AsksNot e φ ∨ AsksNot e ψ
  | .letin _ _ φ ψ | .agg _ _ _ _ φ => AsksNot e φ
end

/-- NEW: the LET `d` may look into the future. It has no table, no other LET names it, and it is suppressed and never caused; the clauses ask only that it has a row, never that it
    has none. The tool then acts as soon as the row is possible, as for `h(x) AND NOT NEXT b(x)`, which `ALWAYS (FORALL x. (h(x) IMPLIES NEXT b(x)))` suppresses. -/
def MayHold (lets : List Let) (cs : List Clause) (d : Let) : Prop :=
  ¬ Temporal (stripExists d.φ) ∧ (∀ d' ∈ lets, d.e ∉ names d'.φ) ∧ (∃ c ∈ cs, c.e = oblig d.e .S) ∧ (∀ c ∈ cs, c.e ≠ oblig d.e .C) ∧ ∀ c ∈ cs, ¬ AsksNot d.e c.ψ

/-- **How the tool enforces the form `L`**: the choices that the paper's algorithm makes. -/
structure Plan where
  /-- the capabilities of the LETs -/
  Γ : Ctx
  /-- the clauses of `χ`, and those of the obligations -/
  Δ : List Clause
  f : String → Mode → List Clause
  /-- the guards that give the rows of the LETs -/
  g : String → List Guard
  /-- all clauses that are used -/
  cs : List Clause

/-- **The form `L` is typable** (`EF-MFOTL`, Definition A.1), with the choices `p`. -/
structure Typable (sg : Sig) (val : String → Const) (L : Form) (p : Plan) : Prop where
  lets : LetsOk sg val p.Γ L.lets
  formula : Typ sg val p.Γ .C L.χ p.Δ
  obligations : ∀ ls d rs α, L.lets = ls ++ d :: rs → (∃ c ∈ p.cs, c.e = oblig d.e α) → LetClauses sg val (p.Γ.only ls) d α (p.f d.e α)
  guards : ∀ ls d rs, L.lets = ls ++ d :: rs → if .G ∈ p.Γ d.e then LetGuards sg (p.Γ.only ls) d (p.g d.e) else p.g d.e = []
  used : ∀ c, c ∈ p.cs ↔ Used p.Δ p.f L.lets c
  /-- NEW: no LET that the clauses read looks into the future, but for those of `MayHold`. -/
  present : ∀ d, Read L.lets p.cs d → Present d.φ ∨ MayHold L.lets p.cs d

/-! ## 5. The conflict test (§4.5) -/

/-- A change of `e` may change `e'` at the same time-point: through a LET, or through a clause.
    CHANGED: a clause that acts only later does not count. -/
inductive Changes (lets : List Let) (cs : List Clause) : String → String → Prop
  | body {d e} : d ∈ lets → e ∈ names d.φ → Changes lets cs e d.e
  | guard {c κ e ts} : c ∈ cs → c.time ≠ .later → κ ∈ c.π → .pred e ts ∈ κ → Changes lets cs e c.e
  | cond {c e} : c ∈ cs → c.time ≠ .later → e ∈ names c.ψ → Changes lets cs e c.e

/-- `Needs φ b e ts`: `φ` needs that `e(ts)` is there (`b = true`), or that it is not (`false`), and this is plain to see. -/
inductive Needs : MFOTL → Bool → String → List Term → Prop
  | here {e ts} : Needs (.pred e ts) true e ts
  | not {e ts} : Needs (.neg (.pred e ts)) false e ts
  | notNot {φ b e ts} : Needs φ b e ts → Needs (.neg (.neg φ)) b e ts
  | left {φ ψ b e ts} : Needs φ b e ts → Needs (.and φ ψ) b e ts
  | right {φ ψ b e ts} : Needs ψ b e ts → Needs (.and φ ψ) b e ts

/-- What the clause needs if it fires by its guard `κ`. -/
def Clause.Needs (c : Clause) (κ : Guard) (b : Bool) (e : String) (ts : List Term) : Prop := (b = true ∧ .pred e ts ∈ κ) ∨ Accept.Needs c.ψ b e ts

/-- `s` in the one clause and `s'` in the other have the same value if the arguments `ts` and `ts'` of the two effects have. -/
def SameIf (ts ts' : List Term) (s s' : Term) : Prop :=
  (∃ a, s = .const a ∧ s' = .const a) ∨ ((s, s') ∈ ts.zip ts' ∧ ∀ t ∈ [s, s'], (∃ x, t = .var x) ∨ ∃ a, t = .const a)

/-- The two clauses never cause and suppress the same event. (a) An argument is a different constant in both (CHANGED: no float, as the proofs about the tool cannot decide whether
    two floats are equal); or (b) both act at once, and one needs
    an atom that the other excludes, and that the event of the effects cannot change. -/
def Apart (lets : List Let) (cs : List Clause) (c c' : Clause) : Prop :=
  (∃ a b, (.const a, .const b) ∈ c.ts.zip c'.ts ∧ a ≠ b ∧ ∀ x, a ≠ .Float x) ∨
  (c.time = .now ∧ c'.time = .now ∧ ∀ κ ∈ c.π, ∀ κ' ∈ c'.π, ∃ b e ts ts', c.Needs κ b e ts ∧ c'.Needs κ' (!b) e ts' ∧
    List.Forall₂ (SameIf c.ts c'.ts) ts ts' ∧ ¬ Relation.ReflTransGen (Changes lets cs) c.e e)

/-- **The conflict test**: a clause that causes and one that suppresses events of the same name are apart. -/
structure NoConflict (L : Form) (p : Plan) : Prop where
  events : ∀ c ∈ p.cs, ∀ c' ∈ p.cs, c.sup = false → c'.sup = true → c.e = c'.e → Apart L.lets p.cs c c'
  /-- NEW: no LET is both caused and suppressed: the tool gives each LET one type. This probably follows from `events`: to make the same body true and false
      takes a cause and a suppression of one event. -/
  lets : ∀ d ∈ L.lets, ¬ ((∃ c ∈ p.cs, c.e = oblig d.e .C) ∧ ∃ c ∈ p.cs, c.e = oblig d.e .S)

/-! ## 6. The termination test (§4.5) -/

/-- **Values flow** from the argument `i` of `e` to the argument `j` of `e'`; `new`: they can become new values on the way. `stable`: the functions that
    make finitely many values, declared `sfun` in the signature.
    CHANGED: values come from guards only. The paper counts the atoms of the condition too, but these only test values. -/
inductive Flow (stable : String → Prop) (lets : List Let) (p : Plan) : String × ℕ → String × ℕ → Bool → Prop
  | clause {c κ e ts i j x t} : c ∈ p.cs → κ ∈ c.π → .pred e ts ∈ κ → ts[i]? = some (.var x) → c.ts[j]? = some t → x ∈ varsOf t →
      Flow stable lets p (e, i) (c.e, j) (decide (∃ f ∈ funsOf t, ¬ stable f))
  /-- The parameter `x` of a LET that is no result of an aggregation. -/
  | param {d κ e ts i j x} : d ∈ lets → κ ∈ p.g d.e → .pred e ts ∈ κ → ts[i]? = some (.var x) → d.xs[j]? = some x →
      (∀ ys op us gs φ, stripExists d.φ = .agg ys op us gs φ → x ∉ ys) → Flow stable lets p (e, i) (d.e, j) false
  /-- The result `y` of an aggregation is a new value. -/
  | result {d κ e ts i j x y ys op us gs φ} : d ∈ lets → κ ∈ p.g d.e → .pred e ts ∈ κ → ts[i]? = some (.var x) →
      stripExists d.φ = .agg ys op us gs φ → d.xs[j]? = some y → y ∈ ys → Flow stable lets p (e, i) (d.e, j) true

/-- **The termination test**: no flow that can make new values lies on a cycle. -/
def Terminates (stable : String → Prop) (L : Form) (p : Plan) : Prop :=
  ∀ a b, Flow stable L.lets p a b true → ¬ Relation.ReflTransGen (fun a b => ∃ n, Flow stable L.lets p a b n) b a

/-! ## 7. Well-formed and small -/

/-- **The form is well formed** (`WF`): it has no free variable; the LETs have different names, and each uses only those before it; the parameters of a LET
    are different, and are exactly the free variables of its body; an aggregation groups by free variables of its formula. -/
structure WellFormed (L : Form) : Prop where
  closed : L.χ.fv = ∅
  apart : (L.lets.map (·.e)).Nodup
  order : ∀ ls d rs, L.lets = ls ++ d :: rs → ∀ e ∈ names d.φ, e ∉ (d :: rs).map (·.e)
  params : ∀ d ∈ L.lets, d.xs.Nodup ∧ ∀ x, x ∈ d.xs ↔ x ∈ d.φ.fv
  groups : ∀ d ∈ L.lets, ∀ ys op ts gs φ, stripExists d.φ = .agg ys op ts gs φ → ∀ x ∈ gs ++ varsOfs ts, x ∈ MFOTL.fv φ

mutual
/-- The number of symbols. -/
def sizeT : Term → ℕ
  | .var _ | .const _ => 1
  | .app _ ts => 1 + sizeTs ts
def sizeTs : List Term → ℕ
  | [] => 0
  | t :: ts => sizeT t + sizeTs ts
end
def size : MFOTL → ℕ
  | .top => 1
  | .pred _ ts => 1 + sizeTs ts
  | .eq t _ => 2 + sizeT t
  | .neg φ | .note _ φ => 1 + size φ
  | .ex _ φ | .next _ φ | .prev _ φ => 2 + size φ
  | .and φ ψ => 1 + size φ + size ψ
  | .since _ φ ψ | .«until» _ φ ψ => 2 + size φ + size ψ
  | .letin _ xs φ ψ => 1 + xs.length + size φ + size ψ
  | .agg ys _ ts gs φ => 1 + ys.length + sizeTs ts + gs.length + size φ
def Clause.size (c : Clause) : ℕ :=
  1 + (c.π.map fun κ => 1 + (κ.map fun γ => Accept.size γ.toFormula).sum).sum + Accept.size c.ψ + sizeTs c.ts

/-- The intervals of `φ` fit the engine. CHANGED: the paper has no such limits.
    * `ONCE`, `SINCE`, `PREVIOUS`: 64 bits, as the engine keeps the window of the table so.
    * `EVENTUALLY`: the deadline is below `2⁶³` seconds, as it is added to a time. It is the end of the interval, or its begin if it has no end.
    * `NEXT` and the other `UNTIL`: no limit, as no clause has their interval. -/
def Fits : MFOTL → Prop
  | .top | .pred _ _ | .eq _ _ => True
  | .since I φ ψ => I.lo < 2 ^ 64 ∧ (∀ b ∈ I.hi, b < 2 ^ 64) ∧ Fits φ ∧ Fits ψ
  | .prev I φ => I.lo < 2 ^ 64 ∧ (∀ b ∈ I.hi, b < 2 ^ 64) ∧ Fits φ
  | .«until» I .top ψ => I.hi.getD I.lo < 2 ^ 63 ∧ Fits ψ
  | .neg φ | .ex _ φ | .note _ φ | .next _ φ | .agg _ _ _ _ φ => Fits φ
  | .and φ ψ | .letin _ _ φ ψ | .«until» _ φ ψ => Fits φ ∧ Fits ψ

/-- The number of symbols that a form and its clauses may have. OPEN: the value must be such that the finished program always fits the engine. -/
def limit : ℕ := 2 ^ 24

/-- **The form is small**: its intervals fit, and the form with its clauses has fewer than `limit` symbols. -/
structure Small (L : Form) (p : Plan) : Prop where
  intervals : ∀ φ ∈ L.χ :: L.lets.map (·.φ), Fits φ
  symbols : size L.χ + (L.lets.map fun d => 1 + d.xs.length + size d.φ).sum + (p.cs.map Clause.size).sum < limit

/-! ## 8. The forms of a policy that the tool tries: the only part that names functions of the compiler -/

/-- `φ` without the parser's notes, which have no meaning. -/
def bare : MFOTL → MFOTL
  | .note _ φ => bare φ
  | .neg φ => .neg (bare φ)
  | .ex x φ => .ex x (bare φ)
  | .next I φ => .next I (bare φ)
  | .prev I φ => .prev I (bare φ)
  | .and φ ψ => .and (bare φ) (bare ψ)
  | .since I φ ψ => .since I (bare φ) (bare ψ)
  | .«until» I φ ψ => .«until» I (bare φ) (bare ψ)
  | .letin e xs φ ψ => .letin e xs (bare φ) (bare ψ)
  | .agg ys op ts gs φ => .agg ys op ts gs (bare φ)
  | φ => φ

/-- `φ` is the compiler's formula `f`. -/
def IsFormula (f : Efc.G Efc.TVar) (φ : MFOTL) : Prop := ∃ ψ, Efc.Pol.desugar (Efc.F.mapV Prod.fst f) = .ok ψ ∧ φ = bare ψ

/-- **`L` is a form that the tool tries for `φ`**: the compiler's let-normal form of `φ` itself or, if `φ` fits the signature, of one of its rewritten versions
    (`candidates`), with nested implications merged or not (`merge`). There is none if the names or the types do not fit the signature. `val x`: the value 0, 0.0 or ""
    of the type of `x`. `stable`: the functions declared `sfun`. -/
def Tried (fixSince : Bool) (sg : Sig) (φ : MFOTL) (L : Form) (val : String → Const) (stable : String → Prop) : Prop :=
  ∃ (ψ : MFOTL) (merge : Bool) (s : Efc.Sig) (f : Efc.Formula) (f0 : Efc.TyFormula) (lf : Efc.LFormula Efc.TVar),
    (ψ = φ ∨ Efc.Pol.fits sg φ = true ∧ ψ ∈ Efc.Pol.candidates (sg.events.map fun d => (d.event, d.causable, d.suppressable)) (Efc.Pol.types sg.text)
      (Efc.EF.startAt (sg.events.map (·.event) ++ Efc.Pol.names φ)) φ) ∧
    Efc.Pol.front sg ψ = .ok (s, f) ∧ Efc.typedCopy s (Efc.firstPass merge f) = .ok f0 ∧ Efc.lformulaChecked fixSince false f0 (s.usedNames f0) = .ok lf ∧
    IsFormula lf.formula L.χ ∧
    List.Forall₂ (fun d d' => d'.e = d.name ∧ d'.xs = d.args.map (·.1.1) ∧ IsFormula d.body d'.φ) lf.lets L.lets ∧
    (∀ x ∈ Efc.F.allVars lf.formula ++ lf.lets.flatMap fun d => Efc.F.allVars d.body, Efc.Pol.term ((Efc.Enf.dummyForVar x).mapV Prod.fst) = .ok (.const (val x.1))) ∧
    ∀ g, stable g ↔ Efc.Enf.stableFunc s g = true

/-! ## 9. Accepted -/

/-- **The criterion**: a form that the tool tries is well formed, typable, free of conflicts, terminating and small. -/
def Accepts (fixSince : Bool) (sg : Sig) (φ : MFOTL) : Prop :=
  ∃ L val stable, Tried fixSince sg φ L val stable ∧ ∃ p : Plan,
    WellFormed L ∧ Typable sg val L p ∧ NoConflict L p ∧ Terminates stable L p ∧ Small L p

/-- The policy gives the compiler no hints: no side of `AND`, `OR`, …, no `+` or `-`. The parser writes them in its notes. -/
def NoHints : MFOTL → Prop
  | .top | .pred _ _ | .eq _ _ => True
  | .neg φ | .next _ φ | .prev _ φ | .ex _ φ | .agg _ _ _ _ φ => NoHints φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ | .letin _ _ φ ψ => NoHints φ ∧ NoHints ψ
  | .note h φ => NoHints φ ∧ ∀ ws, Efc.Pol.unwords h = .ok ws → match ws with
    | "type" :: _ => False
    | "let" :: s :: c :: tys => s = "Obs" ∧ c = "NonCau" ∧ ∀ t ∈ tys, t = "-"
    | w :: a :: _ => w ∈ ["and", "or", "imp", "since", "until"] → a = "N"
    | _ => True

/-- **The compiler accepts `φ`.** It first asks an unverified search, which uses z3, and then tries all solutions itself; here the search finds nothing.
    That the search makes no difference is a theorem of its own. -/
def Accepted (py : Option String) (fixSince : Bool) (sg : Sig) (φ : MFOTL) : Prop :=
  ∃ r, Efc.Pol.compileFullWith (m := Id) (fun _ _ => .error "") py fixSince sg φ = .ok r

/-- **The tool accepts exactly the policies with `Accepts`.** `zero`: the float 0.0 keeps its bits; Lean cannot prove this, the compiler tests it. -/
def AcceptedIff : Prop :=
  ∀ py fixSince sg φ, NoHints φ → ((Float.ofBits 0).toBits == 0) = true → (Accepted py fixSince sg φ ↔ Accepts fixSince sg φ)

end
end EnfflashVerified.Accept
