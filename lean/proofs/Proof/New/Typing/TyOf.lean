/-
  **From the spec's type to the compiler's** (`tyD_of`): a formula of a normal form (`Ok`) with a type by the spec's rules (`Typ`) has a type `TyD`.
  `Ok` is what is still to be shown of the front end's result. Beyond `Sh` it asks:
  * a part that can be a condition is one that the compiler reads (`CondOk`);
  * below EVENTUALLY, ALWAYS, NEXT no part is `⊤` or `⊥` where it would be the action to take (`Nc`). The whole can be (`IsC`): `EVENTUALLY ⊤` is fine if 0 is in the
    interval, and has no type if not; `NEXT ⊤` has none;
  * no label inside a chain of NEXT, and none on the `⊤` of `⊤ UNTIL g`.
-/
import Proof.New.Typing.FromSpec
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf
open EnfflashVerified (MFOTL)
open EnfflashVerified.Accept
namespace GuardKeep

def md : Bool → Mode
  | true => .C
  | false => .S

/-- `⊤` or `⊥` -/
def IsC (f : TF) : Prop := f.form = .TT ∨ f.form = .FF

mutual
/-- To make `f` true (`b = true`) or false, each part that is used needs an action. `z`: but `f` itself, or a part that is used in any case, can be `⊤` (`⊥`). -/
def Nc (z b : Bool) : TF → Prop | .mk f _ => NcF z b f
def NcF (z b : Bool) : Form TVar Unit → Prop
  | .TT => z = true ∨ b = false
  | .FF => z = true ∨ b = true
  | .neg f => Nc z (!b) f
  | .label _ f => Nc z b f
  | .and _ fs => NcL (z && b) b fs
  | .or _ fs => NcL (z && !b) b fs
  | .imp _ f g => Nc (z && !b) (!b) f ∧ Nc (z && !b) b g
  | .exists _ f => Nc (z && b) b f
  | .eventually i f => b = true → Nc false true f ∨ i.hasZero = false ∧ IsC f
  | .always i f => b = false → Nc false false f ∨ i.hasZero = false ∧ IsC f
  | .until _ i f g => (b = true → (f.form = .TT → Nc false true g ∨ i.hasZero = false ∧ IsC g) ∧ (f.form ≠ .TT → Nc z true g)) ∧
      (b = false → Nc z false f ∧ (i.hasZero = true → Nc z false g))
  | _ => True
def NcL (z b : Bool) : List TF → Prop
  | [] => True
  | f :: fs => Nc z b f ∧ NcL z b fs
end
theorem nc_mk {z b f i} : Nc z b (.mk f i) ↔ NcF z b f := by simp only [Nc]
theorem nc_untilS {z s I g h i} (hn : Nc z false (.mk (.until s I g h) i)) : Nc z false g ∧ (I.hasZero = true → Nc z false h) := (nc_mk.1 hn).2 rfl
theorem ncL_iff {z b} : ∀ {fs : List TF}, NcL z b fs ↔ ∀ f ∈ fs, Nc z b f
  | [] => by simp [NcL]
  | f :: fs => by simp [NcL, ncL_iff (fs := fs)]

/-- `subst` makes no `⊤`. -/
theorem tt_subst {v : VMap TVar TT} : ∀ {f g : TF}, Efc.subst v f = .ok g → g.form = .TT → f.form = .TT
  | .mk f u, g, h, hg => by
    unfold Efc.subst at h
    cases f with
    | TT => rfl
    | FF | eqConst | pred => cases h; cases hg
    | neg | prev | once | historically | eventually | always | next | type | label | and | or =>
      obtain ⟨_, e, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, _, rfl⟩ := Enf.except_map_ok e
      cases h; cases hg
    | pred' | «exists» | «forall» | flet | flet' =>
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, e, h⟩ := EnfflashVerified.except_bind_ok h
      cases e; cases h; cases hg
    | imp | since | «until» =>
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, e, h⟩ := EnfflashVerified.except_bind_ok h
      cases e; cases h; cases hg
    | agg | top =>
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, _, h⟩ := EnfflashVerified.except_bind_ok h
      obtain ⟨_, e, h⟩ := EnfflashVerified.except_bind_ok h
      cases e; cases h; cases hg


theorem tt_subst' {v : VMap TVar TT} : ∀ {f g : TF}, Efc.subst v f = .ok g → f.form = .TT → g.form = .TT
  | .mk f u, g, h, hg => by simp only [F.form] at hg; subst hg; unfold Efc.subst at h; cases h; rfl

theorem isC_subst {v : VMap TVar TT} : ∀ {f g : TF}, Efc.subst v f = .ok g → IsC f → IsC g
  | .mk f u, g, h, hg => by
    simp only [IsC, F.form] at hg
    rcases hg with rfl | rfl <;> (unfold Efc.subst at h; cases h)
    · exact .inl rfl
    · exact .inr rfl

mutual
/-- `subst` keeps `Nc`. -/
theorem nc_subst (v) : ∀ (f : TF) {g z b}, Efc.subst v f = .ok g → Nc z b f → Nc z b g
  | .mk f u, g, z, b, e, h => by
    rw [nc_mk] at h
    have e0 := e
    unfold Efc.subst at e
    cases f with
    | TT | FF | pred | eqConst => cases e; exact nc_mk.2 h
    | neg f | label _ f =>
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; obtain ⟨_, e1, rfl⟩ := Enf.except_map_ok e'; cases e
      exact nc_mk.2 (nc_subst v f e1 h)
    | eventually _ f | always _ f =>
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; obtain ⟨_, e1, rfl⟩ := Enf.except_map_ok e'; cases e
      exact nc_mk.2 fun hb => (h hb).imp (nc_subst v f e1) fun h => ⟨h.1, isC_subst e1 h.2⟩
    | «exists» x f =>
      obtain ⟨_, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e
      exact nc_mk.2 (nc_subst _ f e1 h)
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; obtain ⟨_, e1, rfl⟩ := Enf.except_map_ok e'; cases e
      exact nc_mk.2 (ncL_subst v fs e1 h)
    | imp _ f k =>
      obtain ⟨_, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e2, e⟩ := Enf.except_bind_ok e
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e
      exact nc_mk.2 ⟨nc_subst v f e1 h.1, nc_subst v k e2 h.2⟩
    | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e2, e⟩ := Enf.except_bind_ok e
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e
      exact nc_mk.2 ⟨fun hb => ⟨fun ht => ((h.1 hb).1 (tt_subst e1 ht)).imp (nc_subst v k e2) fun h => ⟨h.1, isC_subst e2 h.2⟩, fun ht => nc_subst v k e2 ((h.1 hb).2 fun h => ht (tt_subst' e1 h))⟩,
        fun hb => ⟨nc_subst v f e1 (h.2 hb).1, fun hz => nc_subst v k e2 ((h.2 hb).2 hz)⟩⟩
    | prev | once | historically | next | type =>
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; obtain ⟨_, e1, rfl⟩ := Enf.except_map_ok e'; cases e; exact nc_mk.2 trivial
    | pred' | «forall» | flet | flet' =>
      obtain ⟨_, _, e⟩ := Enf.except_bind_ok e; obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e; exact nc_mk.2 trivial
    | since =>
      obtain ⟨_, _, e⟩ := Enf.except_bind_ok e; obtain ⟨_, _, e⟩ := Enf.except_bind_ok e
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e; exact nc_mk.2 trivial
    | agg | top =>
      obtain ⟨_, _, e⟩ := Enf.except_bind_ok e; obtain ⟨_, _, e⟩ := Enf.except_bind_ok e; obtain ⟨_, _, e⟩ := Enf.except_bind_ok e
      obtain ⟨_, e', e⟩ := Enf.except_bind_ok e; cases e'; cases e; exact nc_mk.2 trivial
theorem ncL_subst (v) : ∀ (fs : List TF) {gs z b}, substList v fs = .ok gs → NcL z b fs → NcL z b gs
  | [], gs, z, b, e, h => by rw [substList] at e; cases e; exact h
  | f :: fs, gs, z, b, e, h => by
    rw [substList] at e
    obtain ⟨g1, e1, e⟩ := Enf.except_bind_ok e; obtain ⟨g2, e2, e⟩ := Enf.except_bind_ok e; cases e
    exact ⟨nc_subst v f e1 h.1, ncL_subst v fs e2 h.2⟩
end

section
variable (val : String → EnfflashVerified.Const) (A : String → Prop) (X : TVar → Prop)

/-- `φ` (`p = true`), or its negation, can be a condition. -/
def test : Bool → MFOTL → Prop
  | true => Testable
  | false => TestableNot
/-- If `f` can be a condition, it is one that the compiler reads: `N p f`. -/
def CondOk (p : Bool) (f : TF) : Prop := (∃ φ, Tr f φ ∧ test p φ) → N p f ∧ ∀ y ∈ F.allVars f, X y

/-- **The normal form**, as far as a type goes through it; `b`: made true or false. -/
inductive Ok : Bool → TF → Prop
  | TT {b i} : Ok b (.mk .TT i)
  | FF {b i} : Ok b (.mk .FF i)
  | eqConst {b t d i} : Ok b (.mk (.eqConst t d) i)
  | prev {b I f i} : Ok b (.mk (.prev I f) i)
  | once {b I f i} : Ok b (.mk (.once I f) i)
  | historically {b I f i} : Ok b (.mk (.historically I f) i)
  | since {b I f g i} : Ok b (.mk (.since .N I f g) i)
  | pred {b e ts i} : (∀ y ∈ Term.allVarsL ts, X y) → Ok b (.mk (.pred e ts) i)
  | neg {b f i} : Ok (!b) f → Ok b (.mk (.neg f) i)
  | label {b l f i} : Ok b f → Ok b (.mk (.label l f) i)
  | and_C {fs i} : fs ≠ [] → (∀ f ∈ fs, Ok true f) → Ok true (.mk (.and .N fs) i)
  | and_S {fs i} : 2 ≤ fs.length → (∀ f ∈ fs, Ok false f) → (∀ f ∈ fs, CondOk X true f) → Ok false (.mk (.and .N fs) i)
  | or_C {fs i} : 2 ≤ fs.length → (∀ f ∈ fs, Ok true f) → (∀ f ∈ fs, CondOk X false f) → Ok true (.mk (.or .N fs) i)
  | or_S {fs i} : fs ≠ [] → (∀ f ∈ fs, Ok false f) → Ok false (.mk (.or .N fs) i)
  | imp_C {f g i} : Ok false f → Ok true g → CondOk X true f → CondOk X false g → Ok true (.mk (.imp .N f g) i)
  | imp_S {f g i} : Ok true f → Ok false g → Ok false (.mk (.imp .N f g) i)
  | ex_C {x g g' i} : Shape.Sh A g → (∀ y ∈ F.allVars g, y.1 = x.1 → y = x) → Efc.subst [(x, dummyForVar x)] g = .ok g' → TmTr (dummyForVar x) (.const (val x.1)) →
      Ok true g' → Ok true (.mk (.exists x g) i)
  | ex_S {x g i} : Ok false g → Ok false (.mk (.exists x g) i)
  | eventually_C {I g i} : Ok true g → Nc I.hasZero true g ∨ I.hasZero = false ∧ IsC g → Ok true (.mk (.eventually I g) i)
  | eventually_S {I g i} : Ok false (.mk (.eventually I g) i)
  | always_C {I g i} : Ok true (.mk (.always I g) i)
  | always_S {I g i} : Ok false g → Nc I.hasZero false g ∨ I.hasZero = false ∧ IsC g → Ok false (.mk (.always I g) i)
  | next_C {I g i} : Ok true (lastNext g) → Nc false true (lastNext g) ∨ IsC (lastNext g) → (∀ φ, Tr (lastNext g) φ → ∀ J ψ, φ ≠ Lang.Formula.next J ψ) → Ok true (.mk (.next I g) i)
  | next_S {I g i} : Ok false (lastNext g) → Nc false false (lastNext g) ∨ IsC (lastNext g) → (∀ φ, Tr (lastNext g) φ → ∀ J ψ, φ ≠ Lang.Formula.next J ψ) → Ok false (.mk (.next I g) i)
  | until_C {I g h i} : Ok true h → (g.form = .TT → Nc I.hasZero true h ∨ I.hasZero = false ∧ IsC h) → (Tr g .top → g.form = .TT) → Ok true (.mk (.until .N I g h) i)
  | until_S {I g h i} : Ok false g → Ok false h → Ok false (.mk (.until .N I g h) i)
end

variable {sg : EnfflashVerified.Sig} {val : String → EnfflashVerified.Const} {Γ : EnfflashVerified.Accept.Ctx} {A : String → Prop} {X : TVar → Prop} {K : Caps}

/-! ## Rows of clauses -/

/-- The clause number `i`, from 1 on. Number 0 is for the compiler's clauses without an effect. -/
def nth (Δ : List SC) : ℕ → Option SC
  | 0 => none
  | k + 1 => Δ[k]?
theorem nth_mem {Δ : List SC} : ∀ {i c}, nth Δ i = some c → c ∈ Δ
  | _ + 1, _, h => List.mem_of_getElem? h
theorem mem_nth {Δ : List SC} {c} (h : c ∈ Δ) : ∃ i, nth Δ i = some c := by obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h; exact ⟨k + 1, hk⟩

/-- What the `i`-th clause guards, and the variables of its effect. -/
def Ds (X : TVar → Prop) (m : Set String) (Δ : List SC) (i : ℕ) (x : TVar) : Prop := ∃ c, nth Δ i = some c ∧ GC m c x.1 ∧ X x
def Ws (X : TVar → Prop) (Δ : List SC) (i : ℕ) (x : TVar) : Prop := ∃ c, nth Δ i = some c ∧ x.1 ∈ varsOfs c.ts ∧ X x

/-- The effect of the compiler's clause `d` is that of `c`. -/
def EffR (sg : EnfflashVerified.Sig) (Γ : EnfflashVerified.Accept.Ctx) (d : DC) (c : SC) : Prop :=
  TmsTr d.eff.ts c.ts ∧ (d.eff.later = true ↔ c.time ≠ .now) ∧
    ((c.sup = d.eff.sup ∧ c.e = d.eff.e ∧ d.eff.e ∈ if d.eff.sup then Sup sg else Cau sg) ∨
      (c.sup = false ∧ c.e = oblig d.eff.e (md !d.eff.sup) ∧ (if d.eff.sup then Cap.S else Cap.C) ∈ Γ d.eff.e))
def EffsR (sg : EnfflashVerified.Sig) (Γ : EnfflashVerified.Accept.Ctx) (Δd : List DC) (Δ : List SC) : Prop := ∀ d ∈ Δd, ∃ c ∈ Δ, EffR sg Γ d c
theorem EffR.same {d : DC} {c c' : SC} (h : EffR sg Γ d c) (e : SameE c c') : EffR sg Γ d c' := by
  obtain ⟨a, b, f⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := e
  exact ⟨e4 ▸ a, e2 ▸ b, by rw [e1, e3]; exact f⟩

/-- The clauses of `Δ₁` are in `Δ`, up to fewer guards. -/
theorem TyD.under {m b} {u : Kind} {f D Δ₁ Δ Δd} (h : TyD K b u f D (Ws X Δ₁) Δd)
    (hs : ∀ (i : ℕ) (c₁ : SC), nth Δ₁ i = some c₁ → ∃ c ∈ Δ, SameE c₁ c ∧ ∀ x : TVar, GC m c x.1 → X x → D i x) :
    TyD K b u f (Ds X m Δ) (Ws X Δ) Δd := by
  refine .weaken h fun i => ?_
  cases e : nth Δ₁ i with
  | none =>
    refine ⟨0, ?_, ?_⟩
    · rintro x ⟨_, h, _⟩; cases h
    · rintro x ⟨c, h, _⟩; rw [e] at h; cases h
  | some c₁ =>
    obtain ⟨c, hc, hsame, hg⟩ := hs i c₁ e
    obtain ⟨j, hj⟩ := mem_nth hc
    refine ⟨j, ?_, ?_⟩
    · rintro x ⟨c', h1, h2, h3⟩; rw [hj] at h1; cases h1; exact hg x h2 h3
    · rintro x ⟨c', h1, h2, h3⟩; rw [e] at h1; cases h1
      exact ⟨c, hj, by rw [hsame.2.2.2]; exact h2, h3⟩

theorem trL_get : ∀ {fs : List TF} {φs : List MFOTL}, TrL fs φs → ∀ {k : ℕ} {φ}, φs[k]? = some φ → ∃ f, fs[k]? = some f ∧ Tr f φ
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons (f := f) h1 h2, 0, _, h => ⟨f, rfl, by simp at h; exact h ▸ h1⟩
  | _, _, .cons h1 h2, k + 1, _, h => by simpa using trL_get h2 (by simpa using h)
theorem trL_get' : ∀ {fs : List TF} {φs : List MFOTL}, TrL fs φs → ∀ {k : ℕ} {f}, fs[k]? = some f → ∃ φ, φs[k]? = some φ ∧ Tr f φ
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons (φ := φ) h1 h2, 0, _, h => ⟨φ, rfl, by simp at h; exact h ▸ h1⟩
  | _, _, .cons h1 h2, k + 1, _, h => by simpa using trL_get' h2 (by simpa using h)
theorem trL_len : ∀ {fs : List TF} {φs : List MFOTL}, TrL fs φs → φs.length = fs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [trL_len h]
theorem trL_ne {fs : List TF} {φs : List MFOTL} (h : TrL fs φs) (hn : fs ≠ []) : φs ≠ [] := by cases h <;> simp_all

mutual
theorem tm_vars : ∀ (t : TT) {t'}, TmTr t t' → ∀ x ∈ Term.fvList [t], x.1 ∈ varsOf t' ∧ x ∈ Term.allVars t
  | .var y, t', h, x, hx => by
    rw [TmTr, Efc.Term.mapV, Pol.term] at h; cases h
    simp [Term.fvList] at hx; subst hx
    exact ⟨by simp [varsOf], by simp [Term.allVars]⟩
  | .const k, t', h, x, hx => by simp [Term.fvList] at hx
  | .app f ts, t', h, x, hx => by
    rw [TmTr, Efc.Term.mapV, Pol.term] at h
    obtain ⟨a, h1, h⟩ := okb h; cases h
    simp only [varsOf, Term.allVars]
    exact tms_vars ts h1 x (by simpa [Term.fvList, EnfflashVerified.Front.mem_setUnion] using hx)
theorem tms_vars : ∀ (ts : List TT) {ts'}, TmsTr ts ts' → ∀ x ∈ Term.fvList ts, x.1 ∈ varsOfs ts' ∧ x ∈ Term.allVarsL ts
  | [], ts', h, x, hx => by simp [Term.fvList] at hx
  | t :: ts, ts', h, x, hx => by
    rw [TmsTr, Efc.Term.mapVList, Pol.terms] at h
    obtain ⟨a, h1, h⟩ := okb h; obtain ⟨b, h2, h⟩ := okb h; cases h
    simp only [varsOfs, Term.allVarsL, List.mem_append]
    have : x ∈ Term.fvList [t] ∨ x ∈ Term.fvList ts := by
      cases t <;> simpa [Term.fvList, EnfflashVerified.Front.mem_setUnion] using hx
    rcases this with hx | hx
    · have := tm_vars t h1 x hx; exact ⟨.inl this.1, .inl this.2⟩
    · have := tms_vars ts h2 x hx; exact ⟨.inr this.1, .inr this.2⟩
end

/-! ## Intervals -/

theorem sec_zero {a : Span} (ha : a.isZero = true) {x : ℕ} (hx : Pol.seconds a = some x) : x = 0 := by
  cases a <;> simp_all [Span.isZero, Pol.seconds]
  all_goals (obtain ⟨_, rfl⟩ := hx; simp_all)
theorem zero_sec {a : Span} (hx : Pol.seconds a = some 0) : a.isZero = true := by
  cases a <;> simp only [Pol.seconds] at hx <;> (try split at hx) <;> simp_all [Span.isZero] <;> omega
theorem ival_zero {I : Efc.Interval} {J} (h : Pol.ival I = .ok J) (h0 : 0 ∈ J) : I.hasZero = true := by
  have hl : J.lo = 0 := Nat.le_zero.1 h0.1
  cases I with
  | B a b =>
    simp only [Pol.ival] at h
    split at h
    · rename_i a' b' e1 e2
      split at h
      · cases h; simp only at hl; subst hl; exact zero_sec e1
      · cases h
    · cases h
  | U a =>
    simp only [Pol.ival] at h
    split at h
    · rename_i a' e1; cases h; simp only at hl; subst hl; exact zero_sec e1
    · cases h
theorem ival_pos {I : Efc.Interval} {J} (h : Pol.ival I = .ok J) (h0 : J.hi ≠ some 0) : Efc.Enf.Interval.isZero I = false := by
  cases I with
  | B a b =>
    simp only [Pol.ival] at h
    split at h
    · rename_i a' b' e1 e2
      split at h
      · cases h
        simp only [ne_eq, Option.some.injEq] at h0
        have : b.isZero = false := by
          by_contra hb
          rw [Bool.not_eq_false] at hb
          exact h0 (sec_zero hb e2)
        simp [Efc.Enf.Interval.isZero, this]
      · cases h
    · cases h
  | U a => rfl
theorem ival_zero' {I : Efc.Interval} {J} (h : Pol.ival I = .ok J) (h0 : I.hasZero = true) : 0 ∈ J := by
  refine ⟨?_, fun _ _ => Nat.zero_le _⟩
  cases I with
  | B a b =>
    simp only [Pol.ival] at h
    split at h
    · rename_i a' b' e1 e2
      split at h
      · cases h; exact Nat.le_of_eq (sec_zero h0 e1)
      · cases h
    · cases h
  | U a =>
    simp only [Pol.ival] at h
    split at h
    · rename_i a' e1; cases h; exact Nat.le_of_eq (sec_zero h0 e1)
    · cases h
theorem ival_full {I : Efc.Interval} (h : Pol.ival I = .ok ⟨0, none⟩) : (!Enf.Interval.isBounded I && I.hasZero) = true := by
  rw [ival_zero h ⟨le_rfl, fun _ h => by cases h⟩, Bool.and_true]
  cases I with
  | B a b =>
    simp only [Pol.ival] at h
    split at h
    · split at h <;> cases h
    · cases h
  | U a => rfl

/-! ## The theorem -/

/-- The clauses of all parts of a conjunction made true. -/
theorem bigAnd_C : ∀ {φs : List MFOTL} {Δ}, φs ≠ [] → Typ sg val Γ .C (bigAnd φs) Δ → ∀ φ ∈ φs, ∃ Δ₀, Typ sg val Γ .C φ Δ₀ ∧ ∀ c ∈ Δ₀, c ∈ Δ
  | [], _, h, _ => absurd rfl h
  | [φ], Δ, _, h => fun ψ hm => by rw [List.mem_singleton.1 hm]; exact ⟨Δ, h, fun _ h => h⟩
  | φ :: φ' :: φs, Δ, _, h => fun ψ hm => by
    obtain ⟨Δ₁, Δ₂, h1, h2, rfl⟩ : ∃ Δ₁ Δ₂, Typ sg val Γ .C φ Δ₁ ∧ Typ sg val Γ .C (bigAnd (φ' :: φs)) Δ₂ ∧ Δ = Δ₁ ++ Δ₂ := by
      generalize e : bigAnd (φ :: φ' :: φs) = χ at h
      simp only [bigAnd] at e
      cases h with
      | And_C h1 h2 => cases e; exact ⟨_, _, h1, h2, rfl⟩
      | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e; cases e
      | _ => cases e
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨Δ₁, h1, fun c hc => List.mem_append_left _ hc⟩
    · obtain ⟨Δ₀, a, b⟩ := bigAnd_C (by simp) h2 ψ hm
      exact ⟨Δ₀, a, fun c hc => List.mem_append_right _ (b c hc)⟩

/-- … and of a disjunction made false. -/
theorem disj_S : ∀ {φs : List MFOTL} {Δ}, φs ≠ [] → Typ sg val Γ .S (Pol.disj φs) Δ → ∀ φ ∈ φs, ∃ Δ₀, Typ sg val Γ .S φ Δ₀ ∧ ∀ c ∈ Δ₀, c ∈ Δ
  | [], _, h, _ => absurd rfl h
  | [φ], Δ, _, h => fun ψ hm => by rw [List.mem_singleton.1 hm]; exact ⟨Δ, h, fun _ h => h⟩
  | φ :: φ' :: φs, Δ, _, h => fun ψ hm => by
    have h := neg_S h
    have := bigAnd_C (φs := [Lang.Formula.neg φ, Lang.Formula.neg (Pol.disj (φ' :: φs))]) (by simp) h
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨Δ₀, a, b⟩ := this _ (List.mem_cons_self ..)
      exact ⟨Δ₀, neg_C a, b⟩
    · obtain ⟨Δ₁, a, b⟩ := this _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      obtain ⟨Δ₀, a', b'⟩ := disj_S (by simp) (neg_C a) ψ hm
      exact ⟨Δ₀, a', fun c hc => b c (b' c hc)⟩

/-- What the clauses must be for a type of the kind `u`. -/
def HoldS (u : Kind) (Δ : List SC) : Prop := match u with
  | .any => True
  | .free | .act => ∀ c ∈ Δ, Uncond c
  | .nxt => ∀ c ∈ Δ, UncondNext c
def zz : Kind → Bool
  | .free => true
  | _ => false
theorem HoldS.sub {u Δ₀ Δ} (h : HoldS u Δ) (hs : ∀ c ∈ Δ₀, c ∈ Δ) : HoldS u Δ₀ := by
  cases u with
  | any => trivial
  | _ => exact fun c hc => h c (hs c hc)
theorem HoldS.next {u Δ} (hu : u ≠ .any) (h : HoldS u Δ) : ∀ c ∈ Δ, UncondNext c := by
  cases u with
  | any => exact absurd rfl hu
  | nxt => exact h
  | _ => exact fun c hc => .inl (h c hc)
theorem unc_now {c : SC} (h : UncondNext c) : c.time = .now := h.elim (·.2.1) (·.2.1)
theorem unc_pi {c : SC} (h : UncondNext c) : c.π = [[]] := h.elim (·.2.2.1) (·.2.2.1)
theorem unc_and {c : SC} (h : UncondNext c) : ∀ a b, c.ψ ≠ Lang.Formula.and a b := fun a b e => by
  rcases h with h | h
  · have := h.2.2.2; rw [e] at this; cases this
  · have := h.2.2.2; rw [e] at this; cases this

/-- What the theorem gives. -/
def Has' (K : Caps) (sg : EnfflashVerified.Sig) (Γ : EnfflashVerified.Accept.Ctx) (X : TVar → Prop) (b : Bool) (f : TF) (Δ : List SC) : Prop :=
  (Nc false b f → Δ ≠ []) ∧
  ∀ u : Kind, HoldS u Δ → (u = .any ∨ Nc (zz u) b f) → ∃ Δd, TyD K b u f (Ds X (rows sg Γ) Δ) (Ws X Δ) Δd ∧ EffsR sg Γ Δd Δ

theorem Has'.sub {b f Δ₀ Δ} (h : Has' K sg Γ X b f Δ₀) (hs : ∀ c ∈ Δ₀, c ∈ Δ) (u : Kind) (hu : HoldS u Δ) (hn : u = .any ∨ Nc (zz u) b f) :
    ∃ Δd, TyD K b u f (Ds X (rows sg Γ) Δ) (Ws X Δ) Δd ∧ EffsR sg Γ Δd Δ := by
  obtain ⟨Δd, h1, h2⟩ := h.2 u (hu.sub hs) hn
  exact ⟨Δd, h1.under (m := rows sg Γ) fun i c hc => ⟨c, hs c (nth_mem hc), ⟨rfl, rfl, rfl, rfl⟩, fun x hx hX => ⟨c, hc, hx, hX⟩⟩,
    fun d hd => let ⟨c, hc, h⟩ := h2 d hd; ⟨c, hs c hc, h⟩⟩

/-- One type for all parts, as a function. -/
theorem parts {b : Bool} {u : Kind} {fs : List TF} {Δ : List SC}
    (h : ∀ f ∈ fs, ∃ Δd, TyD K b u f (Ds X (rows sg Γ) Δ) (Ws X Δ) Δd ∧ EffsR sg Γ Δd Δ) :
    ∃ Δs : TF → List DC, (∀ f ∈ fs, TyD K b u f (Ds X (rows sg Γ) Δ) (Ws X Δ) (Δs f)) ∧ EffsR sg Γ (fs.flatMap Δs) Δ := by
  classical
  refine ⟨fun f => if h' : f ∈ fs then (h f h').choose else [], fun f hf => ?_, fun d hd => ?_⟩
  · simp only [dif_pos hf]; exact (h f hf).choose_spec.1
  · obtain ⟨f, hf, hd⟩ := List.mem_flatMap.1 hd
    simp only [dif_pos hf] at hd
    exact (h f hf).choose_spec.2 d hd

/-- One part under the others. `E x`: the others guard `x`. `hw`: the clauses have a condition. -/
theorem Has'.other {b b' f f' Δ₀ Δ} {E : String → Prop} {E' : TVar → Prop} {g : DC → DC} (h : Has' K sg Γ X b f Δ₀) (hu : Under (rows sg Γ) E Δ Δ₀)
    (hw : ∀ c ∈ Δ, ∃ a a', c.ψ = Lang.Formula.and a a') (hE : ∀ x : TVar, E x.1 → X x → E' x) (hn : ∀ z, Nc z b' f' → Nc false b f)
    (mk : ∀ {D W Δd}, TyD K b .any f D W Δd → TyD K b' .any f' (fun i x => D i x ∨ E' x) W (Δd.map g)) (hg : ∀ d, (g d).eff = d.eff) :
    Has' K sg Γ X b' f' Δ := by
  have ne : ∀ z, Nc z b' f' → Δ ≠ [] := fun z hz => by
    obtain ⟨c₀, h0⟩ := List.exists_mem_of_ne_nil _ (h.1 (hn z hz))
    obtain ⟨c, a, -⟩ := hu.2 c₀ h0
    exact List.ne_nil_of_mem a
  refine ⟨ne false, fun u hh hz => ?_⟩
  by_cases hu' : u = .any
  · subst hu'
    obtain ⟨Δd, h1, h2⟩ := h.2 .any trivial (.inl rfl)
    refine ⟨_, (mk h1).under (m := rows sg Γ) fun i c₀ hc => ?_, fun d hd => ?_⟩
    · obtain ⟨c, a, b, d⟩ := hu.2 c₀ (nth_mem hc)
      exact ⟨c, a, b, fun x hx hX => (d x.1 hx).elim (fun h => .inl ⟨c₀, hc, h, hX⟩) fun h => .inr (hE x h hX)⟩
    · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
      obtain ⟨c₀, hc₀, h⟩ := h2 d₀ hd₀
      obtain ⟨c, a, b, -⟩ := hu.2 c₀ hc₀
      have := h.same b
      exact ⟨c, a, by unfold EffR at this ⊢; rw [hg]; exact this⟩
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (ne _ (hz.resolve_left hu'))
    obtain ⟨a, a', e⟩ := hw c hc
    exact absurd e (unc_and (hh.next hu' c hc) a a')

/-- One of at least two parts made false: the others are a condition. -/
theorem bigAnd_cond {φs : List MFOTL} {Δ} (h2 : 2 ≤ φs.length) (h : Typ sg val Γ .S (bigAnd φs) Δ) : ∀ c ∈ Δ, ∃ a a', c.ψ = Lang.Formula.and a a' := by
  match φs, h2 with
  | φ :: φ' :: φs, _ =>
    generalize e : bigAnd (φ :: φ' :: φs) = χ at h
    simp only [bigAnd] at e
    cases h with
    | And_S => intro c hc; obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc; exact ⟨_, _, rfl⟩
    | _ => cases e

/-! ### What a type of `⊤`, of an atom, … can be -/

theorem top_inv {α Δ} (h : Typ sg val Γ α .top Δ) : α = .C ∧ Δ = [] := by
  generalize e : (.top : MFOTL) = φ at h
  cases h with
  | Top_C => exact ⟨rfl, rfl⟩
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e; cases e
  | _ => cases e
theorem eq_inv {α t c Δ} (h : Typ sg val Γ α (.eq t c) Δ) : False := by
  generalize e : (.eq t c : MFOTL) = φ at h
  cases h with
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e; cases e
  | _ => cases e
theorem prev_inv {α I a Δ} (h : Typ sg val Γ α (.prev I a) Δ) : False := by
  generalize e : (.prev I a : MFOTL) = φ at h
  cases h with
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e; cases e
  | _ => cases e
theorem since_inv {α I a b Δ} (h : Typ sg val Γ α (.since I a b) Δ) : False := by
  generalize e : (.since I a b : MFOTL) = φ at h
  cases h with
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e; cases e
  | _ => cases e
theorem pred_inv {α e ts Δ} (h : Typ sg val Γ α (.pred e ts) Δ) :
    (α = .C ∧ ((e ∈ Cau sg ∧ Δ = [⟨[[]], .top, false, .now, e, ts⟩]) ∨ (.C ∈ Γ e ∧ Δ = [⟨[[]], .top, false, .now, oblig e .C, ts⟩]))) ∨
    (α = .S ∧ ((e ∈ Sup sg ∧ Δ = [⟨[[]], .pred e ts, true, .now, e, ts⟩]) ∨ (.S ∈ Γ e ∧ Δ = [⟨[[]], .pred e ts, false, .now, oblig e .S, ts⟩]))) := by
  generalize e' : (.pred e ts : MFOTL) = φ at h
  cases h with
  | Ev_C h => cases e'; exact .inl ⟨rfl, .inl ⟨h, rfl⟩⟩
  | Let_C h => cases e'; exact .inl ⟨rfl, .inr ⟨h, rfl⟩⟩
  | Ev_S h => cases e'; exact .inr ⟨rfl, .inl ⟨h, rfl⟩⟩
  | Let_S h => cases e'; exact .inr ⟨rfl, .inr ⟨h, rfl⟩⟩
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e'; cases e'
  | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e'; cases e'
  | _ => cases e'
theorem ex_inv {α x a Δ} (h : Typ sg val Γ α (.ex x a) Δ) :
    (α = .C ∧ ∃ φ', EnfflashVerified.Accept.subst (val x) x a = some φ' ∧ Typ sg val Γ .C φ' Δ) ∨
      (α = .S ∧ ∃ Δ₀, Typ sg val Γ .S a Δ₀ ∧ List.Forall₂ (Pulled (rows sg Γ) x) Δ₀ Δ) := by
  generalize e : (.ex x a : MFOTL) = φ at h
  cases h with
  | Ex_C h h' => cases e; exact .inl ⟨rfl, _, h, h'⟩
  | Ex_S h h' => cases e; exact .inr ⟨rfl, _, h, h'⟩
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e; cases e
  | _ => cases e
theorem ev_inv {α J a Δ} (h : Typ sg val Γ α (.«until» J .top a) Δ) : α = .C ∧ ∃ Δ₀ t, t ≠ Time.now ∧ Typ sg val Γ .C a Δ₀ ∧ (∀ c ∈ Δ₀, Uncond c) ∧ (Δ₀ ≠ [] ∨ 0 ∈ J) ∧ Δ = putOff t Δ₀ := by
  generalize e : (.«until» J .top a : MFOTL) = φ at h
  cases h with
  | Fut_ev h hu _ h0 => cases e; exact ⟨rfl, _, _, by split <;> simp, h, hu, h0, rfl⟩
  | Until_C hn => cases e; exact absurd rfl hn
  | Until_S _ h => cases e; cases (top_inv h).1
  | Until_S_later _ h => cases e; cases (top_inv h).1
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e; cases e
  | _ => cases e
theorem until_S {J a b Δ} (h : Typ sg val Γ .S (.«until» J a b) Δ) :
    (0 ∈ J ∧ ∃ Δ₁ Δ₂, Typ sg val Γ .S a Δ₁ ∧ Typ sg val Γ .S b Δ₂ ∧ Δ = Δ₁ ++ Δ₂) ∨ 0 ∉ J ∧ Typ sg val Γ .S a Δ := by
  generalize e : (.«until» J a b : MFOTL) = φ at h
  cases h with
  | Until_S h0 h1 h2 => cases e; exact .inl ⟨h0, _, _, h1, h2, rfl⟩
  | Until_S_later h0 h => cases e; exact .inr ⟨h0, h⟩
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | _ => cases e
theorem until_C {J a b Δ} (h : Typ sg val Γ .C (.«until» J a b) Δ) (ha : a ≠ .top) : 0 ∈ J ∧ Typ sg val Γ .C b Δ := by
  generalize e : (.«until» J a b : MFOTL) = φ at h
  cases h with
  | Fut_ev => cases e; exact absurd rfl ha
  | Until_C _ h0 h => cases e; exact ⟨h0, h⟩
  | Fut_nextN _ _ _ hn => obtain ⟨_, _, h⟩ := nextN_next hn; rw [h] at e; cases e
  | _ => cases e

/-! ### NEXT -/

/-- What a NEXT needs is done later. -/
theorem next_later {α J a Δ} (h : Typ sg val Γ α (.next J a) Δ) : Δ ≠ [] ∧ ∀ c ∈ Δ, c.time = .later := by
  have put : ∀ {Δ₀ : List SC}, Δ₀ ≠ [] → putOff .later Δ₀ ≠ [] ∧ ∀ c ∈ putOff .later Δ₀, c.time = .later := fun h =>
    ⟨fun e => h (List.map_eq_nil_iff.1 e), fun c hc => by obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc; rfl⟩
  generalize e : (.next J a : MFOTL) = φ at h
  cases h with
  | Fut_next _ _ h0 => exact put h0
  | Fut_nextN _ _ h0 => exact put h0
  | Next_S _ _ h0 => exact put h0
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | _ => cases e
theorem not_next {α} {φ : MFOTL} {Δ} (h : Typ sg val Γ α φ Δ) (hu : ∀ c ∈ Δ, UncondNext c) : ∀ J ψ, φ ≠ Lang.Formula.next J ψ := by
  rintro J ψ rfl
  obtain ⟨hne, ht⟩ := next_later h
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
  have := unc_now (hu c hc); rw [ht c hc] at this; cases this

theorem dest_ne {g : TF} (h : ∀ I g', g.form ≠ .next I g') : destructNexts g = ([], []) := by
  obtain ⟨f, i⟩ := g
  cases f with
  | next I g' => exact absurd rfl (h I g')
  | _ => simp only [destructNexts]
theorem last_ne {g : TF} (h : ∀ I g', g.form ≠ .next I g') : lastNext g = g := by unfold lastNext; rw [dest_ne h]; rfl
theorem dest_next {I : Efc.Interval} {g : TF} {i} : destructNexts (.mk (.next I g) i) = (I :: (destructNexts g).1, g :: (destructNexts g).2) := by rw [destructNexts]
theorem last_next {I : Efc.Interval} {g : TF} {i} : lastNext (.mk (.next I g) i) = lastNext g := by
  unfold lastNext; rw [dest_next]; simp [List.getLast?_cons]

/-- The compiler goes through a chain of NEXT as the spec does. -/
theorem chain : ∀ (k : ℕ) {g : TF} {φ : MFOTL}, Tr g (nextN k φ) → (∀ J ψ, φ ≠ Lang.Formula.next J ψ) → (∀ φ, Tr (lastNext g) φ → ∀ J ψ, φ ≠ Lang.Formula.next J ψ) →
    Tr (lastNext g) φ ∧ ∀ I ∈ (destructNexts g).1, Pol.ival I = .ok ⟨0, none⟩
  | 0, g, φ, h, hn, _ => by
    have h' : Tr g φ := h
    have : ∀ I g', g.form ≠ .next I g' := by
      obtain ⟨f, i⟩ := g
      rintro I g' e; simp only [F.form] at e; subst e
      cases h'; exact hn _ _ rfl
    rw [last_ne this, dest_ne this]; exact ⟨h', fun _ h => nomatch h⟩
  | k + 1, g, φ, h, hn, hl => by
    have h' : Tr g (.next ⟨0, none⟩ (nextN k φ)) := by unfold nextN at h; rw [Function.iterate_succ_apply'] at h; exact h
    by_cases hg : ∃ I g', g.form = .next I g'
    · obtain ⟨I, g', e⟩ := hg
      obtain ⟨f, i⟩ := g
      simp only [F.form] at e; subst e
      rw [last_next] at hl ⊢
      cases h' with
      | next hi h' =>
        obtain ⟨a, b⟩ := chain k h' hn hl
        refine ⟨a, fun J hJ => ?_⟩
        rw [dest_next] at hJ
        rcases List.mem_cons.1 hJ with rfl | hJ
        · exact hi
        · exact b J hJ
    · push_neg at hg
      rw [last_ne hg] at hl
      exact absurd rfl (hl _ h' _ _)

/-- The same for any intervals. -/
theorem chainI : ∀ (Is : List Lang.Interval) {g : TF} {φ : MFOTL}, Tr g (nexts Is φ) → (∀ J ψ, φ ≠ Lang.Formula.next J ψ) → (∀ φ, Tr (lastNext g) φ → ∀ J ψ, φ ≠ Lang.Formula.next J ψ) →
    Tr (lastNext g) φ ∧ List.Forall₂ (fun I J => Pol.ival I = .ok J) (destructNexts g).1 Is
  | [], g, φ, h, hn, _ => by
    have h' : Tr g φ := h
    have : ∀ I g', g.form ≠ .next I g' := by
      obtain ⟨f, i⟩ := g
      rintro I g' e; simp only [F.form] at e; subst e
      cases h'; exact hn _ _ rfl
    rw [last_ne this, dest_ne this]; exact ⟨h', .nil⟩
  | J :: Is, g, φ, h, hn, hl => by
    have h' : Tr g (.next J (nexts Is φ)) := h
    by_cases hg : ∃ I g', g.form = .next I g'
    · obtain ⟨I, g', e⟩ := hg
      obtain ⟨f, i⟩ := g
      simp only [F.form] at e; subst e
      rw [last_next] at hl ⊢
      cases h' with
      | next hi h' =>
        obtain ⟨a, b⟩ := chainI Is h' hn hl
        rw [dest_next]; exact ⟨a, .cons hi b⟩
    · push_neg at hg
      rw [last_ne hg] at hl
      exact absurd rfl (hl _ h' _ _)

theorem ival_open {I : Efc.Interval} {J} (h : Pol.ival I = .ok J) (h0 : J.hi = none) : Enf.Interval.isBounded I = false := by
  cases I with
  | U a => rfl
  | B a b =>
    simp only [Pol.ival] at h
    split at h
    · split at h
      · cases h; cases h0
      · cases h
    · cases h

/-- What a type of a NEXT made false is. -/
theorem nextS_inv {I J} {g : TF} {a : MFOTL} {Δ} (hI : Pol.ival I = .ok J) (ht : Tr g a) (h : Typ sg val Γ .S (.next J a) Δ)
    (hl : ∀ φ, Tr (lastNext g) φ → ∀ J ψ, φ ≠ Lang.Formula.next J ψ) :
    ∃ φ Δ₀, Tr (lastNext g) φ ∧ Typ sg val Γ .S φ Δ₀ ∧ (∀ c ∈ Δ₀, UncondNext c) ∧ Δ₀ ≠ [] ∧ Δ = putOff .later Δ₀ ∧ 0 ∈ J ∧ J.hi ≠ some 0 ∧ AuxAll.chainS I g = true := by
  generalize e : (.next J a : MFOTL) = φ at h
  cases h with
  | @Next_S I' Is φ₀ Δ₀ h hu h0 h1 h2 h3 =>
    cases e
    obtain ⟨t, d⟩ := chainI Is ht (not_next h hu) hl
    refine ⟨_, _, t, h, hu, h0, rfl, h1, h2, ?_⟩
    unfold AuxAll.chainS
    rcases h3 with rfl | h3
    · dsimp only; rw [List.forall₂_nil_right_iff.1 d]; rfl
    · refine Bool.or_eq_true_iff.2 (.inr ?_)
      rw [Bool.not_eq_true', List.any_eq_false]
      intro x hx
      rw [Bool.not_eq_true]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ival_open hI (h3 _ (.head _))
      · have : ∀ {l : List Efc.Interval} {Js : List Lang.Interval}, List.Forall₂ (fun I J => Pol.ival I = .ok J) l Js → (∀ J ∈ Js, J.hi = none) → ∀ x ∈ l, Enf.Interval.isBounded x = false := by
          intro l Js hd
          induction hd with
          | nil => exact fun _ _ h => nomatch h
          | cons h _ ih =>
            intro hj x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ival_open h (hj _ (.head _))
            · exact ih (fun J hJ => hj J (.tail _ hJ)) x hx
        exact this d (fun J hJ => h3 J (.tail _ hJ)) x hx
  | And_S hne => obtain ⟨_, _, h⟩ := bigAnd_two hne; rw [h] at e; cases e
  | _ => cases e

/-- What a type of a NEXT is. -/
theorem nextT_inv {I J} {g : TF} {a : MFOTL} {Δ} (hI : Pol.ival I = .ok J) (ht : Tr g a) (h : Typ sg val Γ .C (.next J a) Δ)
    (hl : ∀ φ, Tr (lastNext g) φ → ∀ J ψ, φ ≠ Lang.Formula.next J ψ) :
    ∃ φ Δ₀, Tr (lastNext g) φ ∧ Typ sg val Γ .C φ Δ₀ ∧ (∀ c ∈ Δ₀, UncondNext c) ∧ Δ₀ ≠ [] ∧ Δ = putOff .later Δ₀ ∧ 0 ∈ J ∧ J.hi ≠ some 0 ∧ AuxAll.chainC I g = true := by
  generalize e : (.next J a : MFOTL) = φ at h
  cases h with
  | @Fut_next _ _ Δ₀ h hu h0 h1 h2 =>
    cases e
    obtain ⟨t, d⟩ := chain 0 (g := g) (φ := a) ht (not_next h hu) hl
    have : ∀ I g', g.form ≠ .next I g' := by
      obtain ⟨f, i⟩ := g
      rintro I g' e; simp only [F.form] at e; subst e
      cases ht; exact not_next h hu _ _ rfl
    exact ⟨_, _, t, h, hu, h0, rfl, h1, h2, by unfold AuxAll.chainC; rw [dest_ne this]; rfl⟩
  | @Fut_nextN n φ₀ Δ₀ h hu h0 hn =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold nextN at e
    rw [Function.iterate_succ_apply'] at e
    injection e with e1 e2
    subst e1 e2
    obtain ⟨t, d⟩ := chain k ht (not_next h hu) hl
    refine ⟨_, _, t, h, hu, h0, rfl, ⟨le_rfl, fun _ h => by cases h⟩, by simp, ?_⟩
    unfold AuxAll.chainC
    refine Bool.or_eq_true_iff.2 (.inr (List.all_eq_true.2 fun I' hI' => ?_))
    rcases List.mem_cons.1 hI' with rfl | hI'
    · exact ival_full hI
    · exact ival_full (d I' hI')
  | _ => cases e

theorem grd_sub {m m' : Set String} (hm : ∀ e, e ∈ m → e ∈ m') {x p φ} (h : Grd m x p φ) : Grd m' x p φ := by
  induction h with
  | Pred h h' => exact .Pred (hm _ h) h'
  | Eq => exact .Eq
  | Vac => exact .Vac
  | Neg _ ih => exact .Neg ih
  | And_pos_L _ ih => exact .And_pos_L ih
  | And_pos_R _ ih => exact .And_pos_R ih
  | And_neg _ _ ih ih' => exact .And_neg ih ih'

theorem cau_kind {f D W Δd} (h : TyD K true .act f D W Δd) : ∀ u, TyD K true u f D W Δd
  | .any => .cond h .any
  | .free => .cond h .free
  | .act => h
  | .nxt => .cond h .nxt

theorem th_pred {b : Bool} {e ts φ Δ i} (hC : ∀ e, e ∈ Cau sg ∨ .C ∈ Γ e → K.C e) (hS : ∀ e, e ∈ Sup sg ∨ .S ∈ Γ e → K.S e) (hE : ∀ e, e ∈ Sup sg → K.E e)
    (huq : ∀ x y, X x → X y → x.1 = y.1 → x = y) (hX : ∀ y ∈ Term.allVarsL ts, X y) (ht : Tr (.mk (.pred e ts) i) φ) (h : Typ sg val Γ (md b) φ Δ) :
    Has' K sg Γ X b (.mk (.pred e ts) i) Δ := by
  cases ht with
  | @pred _ _ ts' _ ht =>
    have hv : ∀ x ∈ Term.fvList ts, x.1 ∈ varsOfs ts' ∧ X x := fun x hx => have := tms_vars ts ht x hx; ⟨this.1, hX x this.2⟩
    have one : ∀ (c : SC) (Δd : List DC) (u : Kind) (D : ℕ → TVar → Prop), c.ts = ts' → (∀ x : TVar, GC (rows sg Γ) c x.1 → X x → D 0 x) →
        TyD K b u (.mk (.pred e ts) i) D (fun _ x => x ∈ Term.fvList ts) Δd → (∀ i x, D i x ↔ D 0 x) →
        TyD K b u (.mk (.pred e ts) i) (Ds X (rows sg Γ) [c]) (Ws X [c]) Δd := fun c Δd u D hc hD ty h0 =>
      .weaken ty fun i => ⟨1, by rintro x ⟨c', h1, h2, h3⟩; cases h1; exact (h0 i x).2 (hD x h2 h3), by
        intro x hx; exact ⟨c, rfl, by rw [hc]; exact (hv x hx).1, (hv x hx).2⟩⟩
    have g0 : ∀ {c : SC} {x : String}, c.π = [[]] → GC (rows sg Γ) c x → Grd (rows sg Γ) x .pos c.ψ := fun hc h =>
      h.elim (fun h => (binds_nil (h [] (by rw [hc]; exact .head _))).elim) id
    cases b with
    | true =>
      rcases pred_inv h with ⟨-, ⟨he, rfl⟩ | ⟨he, rfl⟩⟩ | ⟨h, -⟩
      · refine ⟨fun _ => by simp, fun u _ _ => ⟨_, one _ _ u _ rfl (fun x hx _ => ?_) (cau_kind (.cau (hC e (.inl he))) u) (fun _ _ => Iff.rfl), fun d hd => ⟨_, .head _, ?_⟩⟩⟩
        · exact nomatch g0 rfl hx
        · rw [List.mem_singleton.1 hd]; exact ⟨ht, by simp, .inl ⟨rfl, rfl, he⟩⟩
      · refine ⟨fun _ => by simp, fun u _ _ => ⟨_, one _ _ u _ rfl (fun x hx _ => ?_) (cau_kind (.cau (hC e (.inr he))) u) (fun _ _ => Iff.rfl), fun d hd => ⟨_, .head _, ?_⟩⟩⟩
        · exact nomatch g0 rfl hx
        · rw [List.mem_singleton.1 hd]; exact ⟨ht, by simp, .inr ⟨rfl, rfl, he⟩⟩
      · cases h
    | false =>
      have hb : ∀ {c : SC} (x : TVar), c.π = [[]] → c.ψ = .pred e ts' → GC (rows sg Γ) c x.1 → X x → (ts.any (· == dummyVar x)) = true := by
        intro c x h1 h2 hx hX'
        have := g0 h1 hx
        rw [h2] at this
        cases this with | Pred _ h3 => exact tms_var ht h3 fun y hy e => huq y x (hX y hy) hX' e
      have nf : ∀ {c : SC}, c.ψ = .pred e ts' → ¬ Uncond c := fun hc h => by
        have := h.2.2.2; rw [hc] at this; cases this
      rcases pred_inv h with ⟨h, -⟩ | ⟨-, ⟨he, rfl⟩ | ⟨he, rfl⟩⟩
      · cases h
      · refine ⟨fun _ => by simp, fun u hu _ => ?_⟩
        have eff : ∀ d ∈ [(⟨mkF (.pred e ts), ⟨true, false, e, ts⟩⟩ : DC)], ∃ c ∈ [(⟨[[]], .pred e ts', true, .now, e, ts'⟩ : SC)], EffR sg Γ d c := fun d hd =>
          ⟨_, .head _, by rw [List.mem_singleton.1 hd]; exact ⟨ht, by simp, .inl ⟨rfl, rfl, he⟩⟩⟩
        cases u with
        | any => exact ⟨_, one _ _ .any _ rfl (fun x hx hX => hb x rfl rfl hx hX) (.sup (hS e (.inl he))) (fun _ _ => Iff.rfl), eff⟩
        | nxt => exact ⟨_, one _ _ .nxt _ rfl (fun x hx hX => hb x rfl rfl hx hX) (.supE (hS e (.inl he)) (hE e he)) (fun _ _ => Iff.rfl), eff⟩
        | free | act => exact absurd (hu _ (.head _)) (nf rfl)
      · refine ⟨fun _ => by simp, fun u hu _ => ?_⟩
        cases u with
        | any =>
          refine ⟨_, one _ _ .any _ rfl (fun x hx hX => hb x rfl rfl hx hX) (.sup (hS e (.inr he))) (fun _ _ => Iff.rfl), fun d hd => ⟨_, .head _, ?_⟩⟩
          rw [List.mem_singleton.1 hd]; exact ⟨ht, by simp, .inr ⟨rfl, rfl, he⟩⟩
        | nxt => exact (hu _ (.head _)).elim (fun h => absurd h (nf rfl)) fun h => by cases h.1
        | free | act => exact absurd (hu _ (.head _)) (nf rfl)

/-- Clauses put off. -/
theorem put_off {b : Bool} {f' : TF} {Δ₀ : List SC} {t : Time} (hn : t ≠ .now) (hf : ∀ c ∈ Δ₀, UncondNext c) (hne : ∀ z, Nc z b f' → Δ₀ ≠ [])
    (h : ∃ Δd, TyD K b .any f' (fun _ _ => False) (Ws X Δ₀) (Δd.map DC.put) ∧ EffsR sg Γ Δd Δ₀) : Has' K sg Γ X b f' (putOff t Δ₀) := by
  have ne : ∀ z, Nc z b f' → putOff t Δ₀ ≠ [] := fun z hz e => hne z hz (List.map_eq_nil_iff.1 e)
  refine ⟨ne false, fun u hu hz => ?_⟩
  by_cases hu' : u = .any
  swap
  · exfalso
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (ne _ (hz.resolve_left hu'))
    have := unc_now (hu.next hu' c hc)
    obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc
    exact hn this
  subst hu'
  obtain ⟨Δd, ty, e⟩ := h
  have none : ∀ (j : ℕ) (x : TVar), Ds X (rows sg Γ) (putOff t Δ₀) j x → False := fun j x ⟨c, hc, hg, _⟩ => by
    obtain ⟨c₀, h0, rfl⟩ := List.mem_map.1 (nth_mem hc)
    rcases hg with hg | hg
    · exact binds_nil (hg [] (by show [] ∈ c₀.π; rw [unc_pi (hf _ h0)]; exact .head _))
    · cases hg
  refine ⟨_, .weaken ty fun i => ⟨i, fun x hx => none i x hx, ?_⟩, fun d hd => ?_⟩
  · rintro x ⟨c, h1, h2, h3⟩
    refine ⟨{ c with ψ := .top, time := t }, ?_, h2, h3⟩
    cases i with
    | zero => cases h1
    | succ k => show (putOff t Δ₀)[k]? = _; unfold putOff; rw [List.getElem?_map, show Δ₀[k]? = some c from h1]; rfl
  · obtain ⟨d₀, h0, rfl⟩ := List.mem_map.1 hd
    obtain ⟨c, hc, h1, h2, h3⟩ := e d₀ h0
    exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, h1, ⟨fun _ => hn, fun _ => rfl⟩, h3⟩

/-- A type of `⊤` or `⊥` has no clause. -/
theorem const_nil {b : Bool} {g : TF} {φ Δ} (hc : IsC g) (ht : Tr g φ) (h : Typ sg val Γ (md b) φ Δ) : Δ = [] := by
  obtain ⟨f, i⟩ := g
  simp only [IsC, F.form] at hc
  rcases hc with rfl | rfl <;> cases ht
  · exact (top_inv h).2
  · rcases neg_inv h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact (top_inv h).2
theorem no_zero {I : Efc.Interval} {J} {Δ₀ : List SC} (hI : Pol.ival I = .ok J) (h : Δ₀ ≠ [] ∨ 0 ∈ J) (hz : I.hasZero = false) : Δ₀ ≠ [] :=
  h.resolve_right fun h => by rw [ival_zero hI h] at hz; cases hz

/-- EVENTUALLY, ALWAYS and `⊤ UNTIL`. -/
theorem ev_case {b b' : Bool} {g f' : TF} {Δ₀ : List SC} {t : Time} {I : Efc.Interval} (hn : t ≠ .now) (hf : ∀ c ∈ Δ₀, Uncond c) (h : Has' K sg Γ X b g Δ₀)
    (hz : Nc I.hasZero b g ∨ I.hasZero = false ∧ IsC g) (hnc : ∀ z, Nc z b' f' → Nc false b g ∨ I.hasZero = false ∧ IsC g) (hne : I.hasZero = false → Δ₀ ≠ []) (hcn : IsC g → Δ₀ = [])
    (mk : ∀ {u D W Δd}, TyD K b u g D W Δd → (u = .act ∨ u = .free ∧ I.hasZero = true) → TyD K b' .any f' (fun _ _ => False) W (Δd.map DC.put)) :
    Has' K sg Γ X b' f' (putOff t Δ₀) := by
  replace hz := hz.resolve_right fun h => hne h.1 (hcn h.2)
  refine put_off hn (fun c hc => .inl (hf c hc)) (fun z h' => h.1 ((hnc z h').resolve_right fun h => hne h.1 (hcn h.2))) ?_
  cases e : I.hasZero with
  | true =>
    obtain ⟨Δd, ty, e'⟩ := h.2 .free hf (.inr (by rw [e] at hz; exact hz))
    exact ⟨Δd, mk ty (.inr ⟨rfl, e⟩), e'⟩
  | false =>
    obtain ⟨Δd, ty, e'⟩ := h.2 .act hf (.inr (by rw [e] at hz; exact hz))
    exact ⟨Δd, mk ty (.inl rfl), e'⟩

/-- No clause at all. -/
theorem no_clause {b f} (hn : ¬ Nc false b f) (ty : TyD K b .free f (fun _ _ => False) (fun _ _ => False) []) : Has' K sg Γ X b f [] := by
  refine ⟨fun h => absurd h hn, fun u _ hz => ?_⟩
  have key : ∀ i : ℕ, ∃ j : ℕ, (∀ x, Ds X (rows sg Γ) [] j x → (fun (_ : ℕ) (_ : TVar) => False) i x) ∧
      ∀ x, (fun (_ : ℕ) (_ : TVar) => False) i x → Ws X [] j x := fun i => ⟨0, fun x ⟨_, h, _⟩ => (nomatch h), fun _ h => h.elim⟩
  have w : TyD K b .free f (Ds X (rows sg Γ) []) (Ws X []) [] := .weaken ty key
  refine ⟨[], ?_, fun d hd => nomatch hd⟩
  cases u with
  | any => exact .cond w .any
  | free => exact w
  | act | nxt => exact absurd (hz.resolve_left (by simp)) hn

/-- **From the spec's type to the compiler's.** `K`: what the names can be used for. `X`: the variables of the formula, one type for each name. -/
theorem tyD_of (hG : ∀ e, e ∈ rows sg Γ → K.G e) (hC : ∀ e, e ∈ Cau sg ∨ .C ∈ Γ e → K.C e) (hS : ∀ e, e ∈ Sup sg ∨ .S ∈ Γ e → K.S e) (hE : ∀ e, e ∈ Sup sg → K.E e)
    (huq : ∀ x y, X x → X y → x.1 = y.1 → x = y) {b : Bool} {f : TF} (hok : Ok val A X b f) :
    ∀ {φ Δ}, Tr f φ → Typ sg val Γ (md b) φ Δ → Has' K sg Γ X b f Δ := by
  have hV : ∀ {p : Bool} {f : TF} {φ} {x : TVar}, CondOk X p f → Tr f φ → test p φ → Grd (rows sg Γ) x.1 (pol p) φ → X x → V K.G x p f :=
    fun {p f φ x} hc ht hp hg hx => v_of_grd (G := K.G) p ht (fun y hy e => huq y x ((hc ⟨φ, ht, hp⟩).2 y hy) hx e) (grd_sub hG hg)
  induction hok with
  | @TT b i =>
    intro φ Δ ht h
    cases ht
    obtain ⟨hb, rfl⟩ := top_inv h
    cases b with
    | false => cases hb
    | true => exact no_clause (by simp [Nc, NcF]) .tt
  | @FF b i =>
    intro φ Δ ht h
    cases ht
    rcases neg_inv h with ⟨-, h⟩ | ⟨hb, h⟩
    · cases (top_inv h).1
    obtain ⟨-, rfl⟩ := top_inv h
    cases b with
    | true => cases hb
    | false => exact no_clause (by simp [Nc, NcF]) .ff
  | eqConst => intro φ Δ ht h; cases ht; exact (eq_inv h).elim
  | prev => intro φ Δ ht h; cases ht; exact (prev_inv h).elim
  | once => intro φ Δ ht h; cases ht; exact (since_inv h).elim
  | since => intro φ Δ ht h; cases ht; exact (since_inv h).elim
  | historically =>
    intro φ Δ ht h
    cases ht
    rcases neg_inv h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact (since_inv h).elim
  | pred hX => exact fun ht h => th_pred hC hS hE huq hX ht h
  | @neg b f i _ ih =>
    intro φ Δ ht h
    cases ht with
    | @neg _ a _ ht =>
      have : Typ sg val Γ (md !b) a Δ := by cases b with
        | true => exact neg_C h
        | false => exact neg_S h
      have ih := ih ht this
      exact ⟨fun hn => ih.1 (nc_mk.1 hn), fun u hu hz => by obtain ⟨Δd, h1, h2⟩ := ih.2 u hu (hz.imp id nc_mk.1); exact ⟨Δd, .neg h1, h2⟩⟩
  | label _ ih =>
    intro φ Δ ht h
    cases ht with
    | label ht =>
      have ih := ih ht h
      exact ⟨fun hn => ih.1 (nc_mk.1 hn), fun u hu hz => by obtain ⟨Δd, h1, h2⟩ := ih.2 u hu (hz.imp id nc_mk.1); exact ⟨Δd, .label h1, h2⟩⟩
  | @and_C fs i hne _ ih =>
    intro φ Δ ht h
    cases ht with
    | and ht =>
      have get : ∀ f ∈ fs, ∃ Δ₀, Has' K sg Γ X true f Δ₀ ∧ ∀ c ∈ Δ₀, c ∈ Δ := by
        intro f hf
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hf
        obtain ⟨φ, hφ, hr⟩ := trL_get' ht hk
        obtain ⟨Δ₀, h1, h2⟩ := bigAnd_C (trL_ne ht hne) h φ (List.mem_of_getElem? hφ)
        exact ⟨Δ₀, ih f hf hr h1, h2⟩
      refine ⟨fun hn => ?_, fun u hu hz => ?_⟩
      · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨Δ₀, h1, h2⟩ := get f hf
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (h1.1 (ncL_iff.1 (nc_mk.1 hn) f hf))
        exact List.ne_nil_of_mem (h2 c hc)
      · obtain ⟨Δs, h1, h2⟩ := parts fun f hf => let ⟨Δ₀, h1, h2⟩ := get f hf
          h1.sub h2 u hu (hz.imp id fun h => by have := ncL_iff.1 (nc_mk.1 h) f hf; rwa [Bool.and_true] at this)
        exact ⟨_, .andAll Δs hne h1, h2⟩
  | @or_S fs i hne _ ih =>
    intro φ Δ ht h
    cases ht with
    | or ht =>
      have get : ∀ f ∈ fs, ∃ Δ₀, Has' K sg Γ X false f Δ₀ ∧ ∀ c ∈ Δ₀, c ∈ Δ := by
        intro f hf
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hf
        obtain ⟨φ, hφ, hr⟩ := trL_get' ht hk
        obtain ⟨Δ₀, h1, h2⟩ := disj_S (trL_ne ht hne) h φ (List.mem_of_getElem? hφ)
        exact ⟨Δ₀, ih f hf hr h1, h2⟩
      refine ⟨fun hn => ?_, fun u hu hz => ?_⟩
      · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨Δ₀, h1, h2⟩ := get f hf
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (h1.1 (ncL_iff.1 (nc_mk.1 hn) f hf))
        exact List.ne_nil_of_mem (h2 c hc)
      · obtain ⟨Δs, h1, h2⟩ := parts fun f hf => let ⟨Δ₀, h1, h2⟩ := get f hf
          h1.sub h2 u hu (hz.imp id fun h => by have := ncL_iff.1 (nc_mk.1 h) f hf; rwa [Bool.not_false, Bool.and_true] at this)
        exact ⟨_, .orAll Δs hne h1, h2⟩
  | @and_S fs i hne _ hc ih =>
    intro φ Δ ht h
    cases ht with
    | @and _ _ φs _ ht =>
      have hl := trL_len ht
      obtain ⟨k, φ, Δ₀, hk, h1, hp, hu⟩ := bigAnd_S (m := rows sg Γ) (by rintro rfl; rw [List.length_nil] at hl; omega) h
      obtain ⟨f, hf, hr⟩ := trL_get ht hk
      refine (ih f (List.mem_of_getElem? hf) hr h1).other hu (bigAnd_cond (by omega) h) (E' := fun x => ∃ (j : Nat) (g : TF), j ≠ k ∧ fs[j]? = some g ∧ V K.G x true g) ?_
        (fun z hz => by have := ncL_iff.1 (nc_mk.1 hz) f (List.mem_of_getElem? hf); rwa [Bool.and_false] at this)
        (fun ty => .andOne hf ty fun j g hj hg => ?_) fun d => rfl
      · rintro x ⟨ψ, ⟨j, hj, hψ⟩, hg⟩ hX
        obtain ⟨g, hg', hr'⟩ := trL_get ht hψ
        exact ⟨j, g, hj, hg', hV (p := true) (hc g (List.mem_of_getElem? hg')) hr' (hp ψ ⟨j, hj, hψ⟩) hg hX⟩
      · obtain ⟨ψ, hψ, hr'⟩ := trL_get' ht hg
        exact (hc g (List.mem_of_getElem? hg) ⟨ψ, hr', hp ψ ⟨j, hj, hψ⟩⟩).1
  | @or_C fs i hne _ hc ih =>
    intro φ Δ ht h
    cases ht with
    | @or _ _ φs _ ht =>
      have hl := trL_len ht
      have hw : ∀ c ∈ Δ, ∃ a a', c.ψ = Lang.Formula.and a a' := by
        match φs, hl, h with
        | φ :: φ' :: φs, _, h => exact bigAnd_cond (φs := [Lang.Formula.neg φ, Lang.Formula.neg (Pol.disj (φ' :: φs))]) (by simp) (neg_C h)
        | [], hl, _ => rw [List.length_nil] at hl; omega
        | [_], hl, _ => rw [List.length_singleton] at hl; omega
      obtain ⟨k, φ, Δ₀, hk, h1, hp, hu⟩ := disj_C (m := rows sg Γ) (by rintro rfl; rw [List.length_nil] at hl; omega) h
      obtain ⟨f, hf, hr⟩ := trL_get ht hk
      refine (ih f (List.mem_of_getElem? hf) hr h1).other hu hw (E' := fun x => ∃ (j : Nat) (g : TF), j ≠ k ∧ fs[j]? = some g ∧ V K.G x false g) ?_
        (fun z hz => by have := ncL_iff.1 (nc_mk.1 hz) f (List.mem_of_getElem? hf); rwa [Bool.not_true, Bool.and_false] at this)
        (fun ty => .orOne hf ty fun j g hj hg => ?_) fun d => rfl
      · rintro x ⟨ψ, ⟨j, hj, hψ⟩, hg⟩ hX
        obtain ⟨g, hg', hr'⟩ := trL_get ht hψ
        exact ⟨j, g, hj, hg', hV (p := false) (hc g (List.mem_of_getElem? hg')) hr' (hp ψ ⟨j, hj, hψ⟩) hg hX⟩
      · obtain ⟨ψ, hψ, hr'⟩ := trL_get' ht hg
        exact (hc g (List.mem_of_getElem? hg) ⟨ψ, hr', hp ψ ⟨j, hj, hψ⟩⟩).1
  | imp_C _ _ c1 c2 ih1 ih2 =>
    intro φ Δ ht h
    cases ht with
    | @imp _ _ _ a b _ ht1 ht2 =>
      have h := neg_C h
      have hw := bigAnd_cond (φs := [a, Lang.Formula.neg b]) (by simp) h
      rcases and_S (m := rows sg Γ) h with ⟨Δ₀, h1, hp, hu⟩ | ⟨Δ₀, h1, hp, hu⟩
      · exact (ih1 ht1 h1).other hu hw (E' := fun x => V K.G x false _) (fun x hg hX => hV (p := false) c2 ht2 hp (grd_neg_pos hg) hX)
          (fun z hz => by have := (nc_mk.1 hz).1; rwa [Bool.not_true, Bool.and_false] at this) (fun ty => .impL ty (c2 ⟨b, ht2, hp⟩).1) fun d => rfl
      · exact (ih2 ht2 (neg_S h1)).other hu hw (E' := fun x => V K.G x true _) (fun x hg hX => hV (p := true) c1 ht1 hp hg hX)
          (fun z hz => by have := (nc_mk.1 hz).2; rwa [Bool.not_true, Bool.and_false] at this) (fun ty => .impR ty (c1 ⟨a, ht1, hp⟩).1) fun d => rfl
  | imp_S _ _ ih1 ih2 =>
    intro φ Δ ht h
    cases ht with
    | @imp _ _ _ a b _ ht1 ht2 =>
      have h := bigAnd_C (φs := [a, Lang.Formula.neg b]) (by simp) (neg_S h)
      obtain ⟨Δ₁, h1, s1⟩ := h a (by simp)
      obtain ⟨Δ₂, h2, s2⟩ := h (Lang.Formula.neg b) (by simp)
      have i1 := ih1 ht1 h1; have i2 := ih2 ht2 (neg_C h2)
      refine ⟨fun hn => ?_, fun u hu hz => ?_⟩
      · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (i1.1 (nc_mk.1 hn).1)
        exact List.ne_nil_of_mem (s1 c hc)
      · have hz' := hz.imp id fun h => (nc_mk.1 h)
        simp only [NcF, Bool.not_false, Bool.and_true] at hz'
        obtain ⟨Δd, t1, e1⟩ := i1.sub s1 u hu (hz'.imp id (·.1))
        obtain ⟨Δd', t2, e2⟩ := i2.sub s2 u hu (hz'.imp id (·.2))
        exact ⟨_, .impAll t1 t2, fun d hd => (List.mem_append.1 hd).elim (e1 d) (e2 d)⟩
  | @ex_C x g g' i sh hx hs hv _ ih =>
    intro φ Δ ht h
    cases ht with
    | «exists» ht =>
      rcases ex_inv h with ⟨-, φ', hs', h⟩ | ⟨h, -⟩
      swap; · cases h
      obtain ⟨ψ, h1, h2⟩ := tr_subst (c := val x.1) hv g true sh ht hx (by simpa only [envOf, if_true] using hs)
      simp only [putIf, if_true] at h1
      rw [hs'] at h1; cases h1
      have ih := ih h2 h
      refine ⟨fun hn => ih.1 (nc_subst _ _ hs (nc_mk.1 hn)), fun u hu hz => ?_⟩
      obtain ⟨Δd, t, e⟩ := ih.2 u hu (hz.imp id fun h => by have := nc_mk.1 h; simp only [NcF, Bool.and_true] at this; exact nc_subst _ _ hs this)
      exact ⟨Δd, .exC hs t, e⟩
  | @ex_S x g i _ ih =>
    intro φ Δ ht h
    cases ht with
    | «exists» ht =>
      rcases ex_inv h with ⟨h, -⟩ | ⟨-, Δ₀, h, hp⟩
      · cases h
      have get : ∀ {Δ₀ Δ : List SC}, List.Forall₂ (Pulled (rows sg Γ) x.1) Δ₀ Δ → ∀ c₀ ∈ Δ₀, ∃ c ∈ Δ, Pulled (rows sg Γ) x.1 c₀ c := by
        intro Δ₀ Δ hp
        induction hp with
        | nil => exact fun _ h => nomatch h
        | cons h _ ih =>
          intro c₀ hi
          rcases List.mem_cons.1 hi with rfl | hi
          · exact ⟨_, .head _, h⟩
          · obtain ⟨c, a, b⟩ := ih _ hi; exact ⟨c, .tail _ a, b⟩
      have get := get hp
      have ih := ih ht h
      have ne : ∀ z, Nc z false (.mk (.exists x g) i) → ∃ c₀ ∈ Δ₀, ∃ c ∈ Δ, Pulled (rows sg Γ) x.1 c₀ c := fun z hz => by
        have := nc_mk.1 hz
        simp only [NcF, Bool.and_false] at this
        obtain ⟨c₀, h0⟩ := List.exists_mem_of_ne_nil _ (ih.1 this)
        exact ⟨c₀, h0, get c₀ h0⟩
      refine ⟨fun hn => let ⟨_, _, c, hc, _⟩ := ne _ hn; List.ne_nil_of_mem hc, fun u hu hz => ?_⟩
      by_cases hu' : u = .any
      · subst hu'
        obtain ⟨Δd, t, e⟩ := ih.2 .any trivial (.inl rfl)
        refine ⟨Δd, (TyD.exS t fun i y hy => ?_).under (m := rows sg Γ) fun i c₀ hc => ?_, fun d hd => ?_⟩
        · obtain ⟨c₀, h1, h2, h3⟩ := hy
          obtain ⟨c, -, hp⟩ := get _ (nth_mem h1)
          exact ⟨c₀, h1, (pulled_back hp).2 _ (.inl (hp.2 _ (List.mem_cons_of_mem _ h2))), h3⟩
        · obtain ⟨c, h1, hp⟩ := get _ (nth_mem hc)
          exact ⟨c, h1, (pulled_back hp).1, fun y hy hX => ⟨c₀, hc, (pulled_back hp).2 _ hy, hX⟩⟩
        · obtain ⟨c₀, h1, h2⟩ := e d hd
          obtain ⟨c, h3, hp⟩ := get _ h1
          exact ⟨c, h3, h2.same (pulled_back hp).1⟩
      · obtain ⟨c₀, -, c, hc, hp⟩ := ne _ (hz.resolve_left hu')
        exact (binds_nil (hp.2 x.1 (.head _) [] (by rw [unc_pi (hu.next hu' c hc)]; exact .head _))).elim
  | @eventually_C I g i _ hn ih =>
    intro φ Δ ht h
    cases ht with
    | eventually hI ht =>
      obtain ⟨-, Δ₀, t, htn, h', hf, h0, rfl⟩ := ev_inv h
      exact ev_case (I := I) htn hf (ih ht h') hn (fun z h => nc_mk.1 h rfl) (no_zero hI h0) (fun hc => const_nil (b := true) hc ht h') fun ty hk => .ev ty hk
  | eventually_S =>
    intro φ Δ ht h
    cases ht with
    | eventually hI ht => cases (ev_inv h).1
  | always_C =>
    intro φ Δ ht h
    cases ht with
    | always hI ht => cases (ev_inv (neg_C h)).1
  | @always_S I g i _ hn ih =>
    intro φ Δ ht h
    cases ht with
    | always hI ht =>
      obtain ⟨-, Δ₀, t, htn, h', hf, h0, rfl⟩ := ev_inv (neg_S h)
      exact ev_case (I := I) htn hf (ih ht (neg_C h')) hn (fun z h => nc_mk.1 h rfl) (no_zero hI h0) (fun hc => const_nil (b := false) hc ht (neg_C h')) fun ty hk => .alw ty hk
  | @next_C I g i _ hn hl ih =>
    intro φ Δ ht h
    cases ht with
    | next hI ht =>
      obtain ⟨φ, Δ₀, ht', h', hu, hne, rfl, z1, z2, hch⟩ := nextT_inv hI ht h hl
      obtain ⟨Δd, ty, e⟩ := (ih ht' h').2 .nxt hu (.inr (hn.resolve_right fun hc => hne (const_nil (b := true) hc ht' h')))
      exact put_off (by simp) hu (fun _ _ => hne) ⟨Δd, .next (by rw [ival_pos hI z2, ival_zero hI z1]; rfl) hch ty, e⟩
  | @next_S I g i _ hn hl ih =>
    intro φ Δ ht h
    cases ht with
    | next hI ht =>
      obtain ⟨φ, Δ₀, ht', h', hu, hne, rfl, z1, z2, hch⟩ := nextS_inv hI ht h hl
      obtain ⟨Δd, ty, e⟩ := (ih ht' h').2 .nxt hu (.inr (hn.resolve_right fun hc => hne (const_nil (b := false) hc ht' h')))
      exact put_off (by simp) hu (fun _ _ => hne) ⟨Δd, .nextS (by rw [ival_pos hI z2, ival_zero hI z1]; rfl) hch ty, e⟩
  | @until_C I g h i _ hn hg ih =>
    intro φ Δ ht hty
    cases ht with
    | @«until» _ _ J _ _ a b _ hI ht1 ht2 =>
      by_cases ha : a = .top
      · subst ha
        have hg := hg ht1
        obtain ⟨-, Δ₀, t, htn, hty', hf, h0, rfl⟩ := ev_inv hty
        exact ev_case (I := I) htn hf (ih ht2 hty') (hn hg) (fun z h => ((nc_mk.1 h).1 rfl).1 hg) (no_zero hI h0) (fun hc => const_nil (b := true) hc ht2 hty') fun ty hk => .untilEv hg (.ev ty hk)
      · obtain ⟨h0, hty⟩ := until_C hty ha
        have hg' : g.form ≠ .TT := by
          obtain ⟨f, j⟩ := g
          intro e; simp only [F.form] at e; subst e
          cases ht1; exact ha rfl
        have ih := ih ht2 hty
        refine ⟨fun hn => ih.1 (((nc_mk.1 hn).1 rfl).2 hg'), fun u hu hz => ?_⟩
        obtain ⟨Δd, ty, e⟩ := ih.2 u hu (hz.imp id fun h => ((nc_mk.1 h).1 rfl).2 hg')
        exact ⟨Δd, .untilNow hg' (ival_zero hI h0) ty, e⟩
  | @until_S I g h i _ _ ih1 ih2 =>
    intro φ Δ ht hty
    cases ht with
    | «until» hI ht1 ht2 =>
      rcases until_S hty with ⟨h0, Δ₁, Δ₂, h1, h2, rfl⟩ | ⟨h0, h1⟩
      · have i1 := ih1 ht1 h1; have i2 := ih2 ht2 h2
        have hz0 := ival_zero hI h0
        refine ⟨fun hn e => i1.1 (nc_untilS hn).1 (List.append_eq_nil_iff.1 e).1, fun u hu hz => ?_⟩
        have hz' := hz.imp id nc_untilS
        obtain ⟨Δs, t, e⟩ := parts (K := K) (sg := sg) (Γ := Γ) (X := X) (b := false) (u := u) (fs := [g, h]) (Δ := Δ₁ ++ Δ₂) fun f hf => by
          rcases List.mem_cons.1 hf with rfl | hf
          · exact i1.sub (fun c hc => List.mem_append_left _ hc) u hu (hz'.imp id (·.1))
          · obtain rfl := List.mem_singleton.1 hf
            exact i2.sub (fun c hc => List.mem_append_right _ hc) u hu (hz'.imp id fun h => h.2 hz0)
        exact ⟨_, .untilBoth hz0 (.orAll Δs (by simp) t), e⟩
      · have hz0 : I.hasZero = false := by
          by_contra hc
          exact h0 (ival_zero' hI (by simpa using hc))
        have i1 := ih1 ht1 h1
        refine ⟨fun hn => i1.1 (nc_untilS hn).1, fun u hu hz => ?_⟩
        obtain ⟨Δd, ty, e⟩ := i1.2 u hu (hz.imp id fun h => (nc_untilS h).1)
        exact ⟨Δd, .untilLeft hz0 ty, e⟩
end GuardKeep
