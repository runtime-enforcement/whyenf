/-
  **From a typable form to the premises of the compiler's typing** (`side_of`): if the form `L` is typable with the choices `p` (Accepts.lean), and no LET is both
  caused and suppressed, then `TypeSide` (FrontSide.lean) holds, and the formula has a type `TyD`. The capabilities `capsOf` are those that `p` uses.
  `Norm` and `SigOf` are what is still to be shown of the front end's result.
-/
import Proof.New.Typing.LetOf
import Proof.New.Typing.FrontSide
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf
open EnfflashVerified (MFOTL)
open EnfflashVerified.Accept
namespace GuardKeep

/-! ## Only the capabilities that are used -/

def capOf : Mode → Cap
  | .C => .C
  | .S => .S
/-- The obligation `α` of the LET `e` is raised by a clause of `cs`. -/
def Raised (cs : List SC) (e : String) (α : Mode) : Prop := ∃ c ∈ cs, c.e = oblig e α
/-- `Γ` without the capabilities that `cs` does not use. -/
def usedOf (Γ : EnfflashVerified.Accept.Ctx) (cs : List SC) : EnfflashVerified.Accept.Ctx := fun e =>
  {κ | κ ∈ Γ e ∧ (κ = .C → Raised cs e .C) ∧ (κ = .S → Raised cs e .S)}

variable {sg : EnfflashVerified.Sig} {val : String → EnfflashVerified.Const} {Γ Γ' : EnfflashVerified.Accept.Ctx}

theorem pulled_all {m : Set String} {x : String} {Δ₀ Δ : List SC} (h : List.Forall₂ (Pulled m x) Δ₀ Δ) : ∀ c₀ ∈ Δ₀, ∃ c ∈ Δ, c.e = c₀.e := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons h _ ih =>
    intro c₀ hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨_, .head _, (pulled_back h).1.2.2.1⟩
    · obtain ⟨c, a, b⟩ := ih _ hi; exact ⟨c, .tail _ a, b⟩

/-- A type needs only the capabilities whose obligations its clauses raise. -/
theorem typ_used (hg : ∀ e, Cap.G ∈ Γ e ↔ Cap.G ∈ Γ' e) {α φ Δ} (h : Typ sg val Γ α φ Δ) :
    (∀ c ∈ Δ, ∀ e β, c.e = oblig e β → capOf β ∈ Γ e → capOf β ∈ Γ' e) → Typ sg val Γ' α φ Δ := by
  have hr : rows sg Γ = rows sg Γ' := by ext e; simp only [rows, Set.mem_setOf_eq, hg]
  have put : ∀ {Δ₀ : List SC} {t}, (∀ c ∈ putOff t Δ₀, ∀ e β, c.e = oblig e β → capOf β ∈ Γ e → capOf β ∈ Γ' e) →
      ∀ c ∈ Δ₀, ∀ e β, c.e = oblig e β → capOf β ∈ Γ e → capOf β ∈ Γ' e := fun {Δ₀ t} h c hc e β he => h { c with ψ := .top, time := t } (List.mem_map.2 ⟨c, hc, rfl⟩) e β he
  induction h with
  | Top_C => exact fun _ => .Top_C
  | Ev_C h => exact fun _ => .Ev_C h
  | Ev_S h => exact fun _ => .Ev_S h
  | Let_C h => exact fun hu => .Let_C (hu _ (.head _) _ .C rfl h)
  | Let_S h => exact fun hu => .Let_S (hu _ (.head _) _ .S rfl h)
  | Neg_C _ ih => exact fun hu => .Neg_C (ih hu)
  | Neg_S _ ih => exact fun hu => .Neg_S (ih hu)
  | And_C _ _ ih ih' => exact fun hu => .And_C (ih fun c hc => hu c (List.mem_append_left _ hc)) (ih' fun c hc => hu c (List.mem_append_right _ hc))
  | And_S hne _ hp ih => exact fun hu => .And_S hne (ih fun c hc e β he => hu { c with ψ := .and c.ψ _ } (List.mem_map.2 ⟨c, hc, rfl⟩) e β he) hp
  | Ex_C hs _ ih => exact fun hu => .Ex_C hs (ih hu)
  | Ex_S _ hp ih =>
    exact fun hu => .Ex_S (ih fun c₀ hc e β he => by obtain ⟨c, h1, h2⟩ := pulled_all hp c₀ hc; exact hu c h1 e β (h2.trans he)) (hr ▸ hp)
  | Fut_ev _ hu' hi h0 ih => exact fun hu => .Fut_ev (ih (put hu)) hu' hi h0
  | Fut_next _ hu' h0 h1 h2 ih => exact fun hu => .Fut_next (ih (put hu)) hu' h0 h1 h2
  | Next_S _ hu' h0 h1 h2 h3 ih => exact fun hu => .Next_S (ih (put hu)) hu' h0 h1 h2 h3
  | Fut_nextN _ hu' h0 h1 ih => exact fun hu => .Fut_nextN (ih (put hu)) hu' h0 h1
  | Until_C ha h0 _ ih => exact fun hu => .Until_C ha h0 (ih hu)
  | Until_S h0 _ _ ih ih' => exact fun hu => .Until_S h0 (ih fun c hc => hu c (List.mem_append_left _ hc)) (ih' fun c hc => hu c (List.mem_append_right _ hc))
  | Until_S_later h0 _ ih => exact fun hu => .Until_S_later h0 (ih hu)

theorem used_only {cs : List SC} {ls : List EnfflashVerified.Accept.Let} {α φ Δ} (h : Typ sg val (Γ.only ls) α φ Δ) (hc : ∀ c ∈ Δ, ∃ c' ∈ cs, c'.e = c.e) :
    Typ sg val ((usedOf Γ cs).only ls) α φ Δ := by
  refine typ_used (fun e => ?_) h fun c hm e β he hk => ?_
  · unfold EnfflashVerified.Accept.Ctx.only; split
    · simp [usedOf]
    · exact Iff.rfl
  · unfold EnfflashVerified.Accept.Ctx.only at hk ⊢; split at hk
    · rw [if_pos ‹_›]
      obtain ⟨c', h1, h2⟩ := hc c hm
      cases β
      · exact ⟨hk, fun _ => ⟨c', h1, h2.trans he⟩, fun h => by cases h⟩
      · exact ⟨hk, (fun h => nomatch h), fun _ => ⟨c', h1, h2.trans he⟩⟩
    · exact hk.elim

/-- The capabilities of the names, for the compiler. -/
def capsOf (sg : EnfflashVerified.Sig) (Γ : EnfflashVerified.Accept.Ctx) : Caps :=
  ⟨fun e => e ∈ rows sg Γ, fun e => e ∈ Cau sg ∨ .C ∈ Γ e, fun e => e ∈ Sup sg ∨ .S ∈ Γ e, fun e => e ∈ Sup sg⟩

/-! ## The front end's result -/

/-- The LET `d` of the form is the compiler's `le`. -/
def IsLet (le : LetDef TVar) (d : EnfflashVerified.Accept.Let) : Prop := d.e = le.name ∧ d.xs = le.args.map (·.1.1) ∧ Tr le.body d.φ

/-- What the compiler's signature says of the events of the policy's. -/
structure SigOf (sg : EnfflashVerified.Sig) (ctx : Enf.Ctx) (lf : LFormula TVar) : Prop where
  cau : ∀ e ∈ Cau sg, ∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isCausable = true
  sup : ∀ e ∈ Sup sg, ∃ p, ctx.sg.find? e = some (.pred p) ∧ p.enftype.isSuppressable = true
  apart : ∀ e, ((∃ d ∈ sg.events, d.event = e) ∨ e = "tp" ∨ e = "ts") → e ∉ nms lf.lets

/-- Each name has one type. -/
def OneTy (X : TVar → Prop) : Prop := ∀ x y, X x → X y → x.1 = y.1 → x = y

/-- **The normal form of the front end's result.** -/
structure Norm (val : String → EnfflashVerified.Const) (lf : LFormula TVar) : Prop where
  shape : Shape.Sh (Allow (Rd lf) lf.lets) lf.formula
  main : ∃ A X, OneTy X ∧ Ok val A X true lf.formula
  lets : ∀ pre le post, lf.lets = pre ++ le :: post → ShB (Allow (Rd lf) pre) le.body ∧
    ∃ A X, OneTy X ∧ (∀ y ∈ F.allVars le.body, X y) ∧ (∀ a ∈ le.args, X a.1) ∧ NormB val A X le.body

theorem let_find {R : LetDef TVar → EnfflashVerified.Accept.Let → Prop} : ∀ {lets Ls}, List.Forall₂ R lets Ls → ∀ {d}, d ∈ Ls → ∃ le ∈ lets, R le d
  | _, _, .cons h h', d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, .head _, h⟩
    · obtain ⟨le, a, b⟩ := let_find h' hd; exact ⟨le, .tail _ a, b⟩
theorem split_lets {R : LetDef TVar → EnfflashVerified.Accept.Let → Prop} : ∀ {pre : List (LetDef TVar)} {le post} {Ls}, List.Forall₂ R (pre ++ le :: post) Ls →
    ∃ ls d rs, Ls = ls ++ d :: rs ∧ R le d ∧ List.Forall₂ R pre ls
  | [], _, _, _, .cons h _ => ⟨[], _, _, rfl, h, .nil⟩
  | _ :: pre, _, _, _, .cons h h' => by obtain ⟨ls, d, rs, rfl, h1, h2⟩ := split_lets h'; exact ⟨_ :: ls, d, rs, rfl, h1, .cons h h2⟩

/-- A list without repeated names has one place for each name. -/
theorem place_uniq {pre pre' post post' : List (LetDef TVar)} {le le' : LetDef TVar} (hn : (nms (pre ++ le :: post)).Nodup) (h : pre ++ le :: post = pre' ++ le' :: post')
    (e : le.name = le'.name) : pre = pre' ∧ le = le' ∧ post = post' := by
  induction pre generalizing pre' with
  | nil =>
    cases pre' with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.1, h.2⟩
    | cons a pre' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [nms, List.nil_append, List.map_cons, List.nodup_cons] at hn
      exact absurd (by rw [e]; simp) hn.1
  | cons a pre ih =>
    cases pre' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [nms, List.cons_append, List.map_cons, List.nodup_cons] at hn
      exact absurd (by rw [← e]; simp) hn.1
    | cons a' pre' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [nms, List.cons_append, List.map_cons, List.nodup_cons] at hn
      obtain ⟨h1, h2, h3⟩ := ih hn.2 h
      exact ⟨by rw [h1], h2, h3⟩

theorem effs_of {Δd : List DC} {Δ Δ' : List SC} (h : EffsR sg Γ Δd Δ) (hs : ∀ c ∈ Δ, ∃ c' ∈ Δ', SameE c c') : EffsR sg Γ Δd Δ' := fun d hd =>
  let ⟨c, h1, h2⟩ := h d hd; let ⟨c', h3, h4⟩ := hs c h1; ⟨c', h3, h2.same h4⟩
theorem effs_mono {Δd : List DC} {Δ : List SC} (h : EffsR sg Γ Δd Δ) (hc : ∀ e κ, κ ∈ Γ e → κ ∈ Γ' e) : EffsR sg Γ' Δd Δ := fun d hd => by
  obtain ⟨c, h1, h2, h3, h4⟩ := h d hd
  exact ⟨c, h1, h2, h3, h4.imp id fun h => ⟨h.1, h.2.1, hc _ _ h.2.2⟩⟩

/-- **A typable form gives the premises of the compiler's typing.** -/
theorem side_of {ctx : Enf.Ctx} {lf : LFormula TVar} {L : EnfflashVerified.Accept.Form} {p : Plan} (hs : SigOf sg ctx lf) (hn : Norm val lf) (hd : (nms lf.lets).Nodup)
    (hl : List.Forall₂ IsLet lf.lets L.lets) (hf : Tr lf.formula L.χ) (wf : WellFormed L) (ty : Typable sg val L p)
    (one : ∀ d ∈ L.lets, ¬ (Raised p.cs d.e .C ∧ Raised p.cs d.e .S)) :
    ∃ dC dS, TypeSide ctx lf (capsOf sg (usedOf p.Γ p.cs)) dC dS ∧
      (∃ D W Δ, TyD (capsOf sg (usedOf p.Γ p.cs)) true .any lf.formula D W Δ ∧ EffsR sg (usedOf p.Γ p.cs) Δ p.Δ) ∧
      ∀ le ∈ lf.lets, (.C ∈ usedOf p.Γ p.cs le.name → EffsR sg (usedOf p.Γ p.cs) (dC le.name) (p.f le.name .C)) ∧
        (.S ∈ usedOf p.Γ p.cs le.name → EffsR sg (usedOf p.Γ p.cs) (dS le.name) (p.f le.name .S)) := by
  classical
  have hname : ∀ e κ, κ ∈ p.Γ e → e ∈ nms lf.lets := fun e κ h => by
    by_contra hc
    have : e ∉ L.lets.map (·.e) := by
      rintro h
      obtain ⟨d, h1, rfl⟩ := List.mem_map.1 h
      obtain ⟨le, h2, h3⟩ := let_find hl h1
      exact hc (List.mem_map.2 ⟨le, h2, h3.1.symm⟩)
    rw [ty.lets.1 e this] at h; exact h
  -- one LET
  have key : ∀ pre le post, lf.lets = pre ++ le :: post → ∃ ΔC ΔS,
      LetOkD (capsOf sg (usedOf p.Γ p.cs)) ((capsOf sg (usedOf p.Γ p.cs)).G le.name) ((capsOf sg (usedOf p.Γ p.cs)).C le.name) ((capsOf sg (usedOf p.Γ p.cs)).S le.name)
        (le.args.map (·.1)) le.body ΔC ΔS ∧ (.C ∈ usedOf p.Γ p.cs le.name → EffsR sg (usedOf p.Γ p.cs) ΔC (p.f le.name .C)) ∧
        (.S ∈ usedOf p.Γ p.cs le.name → EffsR sg (usedOf p.Γ p.cs) ΔS (p.f le.name .S)) := by
    intro pre le post e
    obtain ⟨-, A, X, h1, h2, h3, h4⟩ := hn.lets pre le post e
    obtain ⟨ls, d, rs, e', ⟨n1, n2, n3⟩, -⟩ := split_lets (e ▸ hl)
    have hdm : d ∈ L.lets := by rw [e']; simp
    have lok := ty.lets.2 ls d rs e'
    have hin : le.name ∈ nms lf.lets := by rw [e]; simp [nms]
    have sub : ∀ e κ, κ ∈ (usedOf p.Γ p.cs).only ls e → κ ∈ usedOf p.Γ p.cs e := fun e κ h => by
      unfold EnfflashVerified.Accept.Ctx.only at h; split at h
      · exact h
      · exact h.elim
    have hr : rows sg ((usedOf p.Γ p.cs).only ls) = rows sg (p.Γ.only ls) := by
      ext e; simp only [rows, Set.mem_setOf_eq]
      have : Cap.G ∈ (usedOf p.Γ p.cs).only ls e ↔ Cap.G ∈ p.Γ.only ls e := by
        unfold EnfflashVerified.Accept.Ctx.only; split
        · simp [usedOf]
        · exact Iff.rfl
      rw [this]
    have hr' : ∀ e, e ∈ rows sg ((usedOf p.Γ p.cs).only ls) → e ∈ rows sg (usedOf p.Γ p.cs) := fun e h => by
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (sub _ _ h)))
    have cl : ∀ {α : Mode}, Raised p.cs le.name α → ∃ φ Δ₀, target d.φ α = some φ ∧ Typ sg val ((usedOf p.Γ p.cs).only ls) α φ Δ₀ ∧
        ∀ c ∈ Δ₀, ∃ c' ∈ p.f le.name α, SameE c c' := fun {α} ⟨c0, hc0, he0⟩ => by
      obtain ⟨φ, Δ₀, a, b, c⟩ := ty.obligations ls d rs α e' ⟨c0, hc0, by rw [n1]; exact he0⟩
      rw [n1] at c
      have hm : ∀ c1 ∈ Δ₀, { c1 with π := c1.π.map (· ++ [.pred (oblig le.name α) (d.xs.map .var)]) } ∈ p.f le.name α := fun c1 h1 => by
        rw [c]; exact List.mem_map.2 ⟨c1, h1, rfl⟩
      refine ⟨φ, Δ₀, a, used_only b fun c1 h1 => ?_, fun c1 h1 => ⟨_, hm c1 h1, rfl, rfl, rfl, rfl⟩⟩
      exact ⟨{ c1 with π := c1.π.map (· ++ [.pred (oblig le.name α) (d.xs.map .var)]) }, (ty.used _).2 (.oblig (d := d) (α := α) ((ty.used _).1 hc0) hdm (by rw [n1]; exact he0) (by rw [n1]; exact hm c1 h1)), rfl⟩
    have noC : le.name ∉ Cau sg := fun ⟨x, a, _, b⟩ => hs.apart _ (.inl ⟨x, a, b⟩) hin
    have noS : le.name ∉ Sup sg := fun ⟨x, a, _, b⟩ => hs.apart _ (.inl ⟨x, a, b⟩) hin
    have hcC : (capsOf sg (usedOf p.Γ p.cs)).C le.name → .C ∈ usedOf p.Γ p.cs le.name := fun h => h.resolve_left noC
    have hcS : (capsOf sg (usedOf p.Γ p.cs)).S le.name → .S ∈ usedOf p.Γ p.cs le.name := fun h => h.resolve_left noS
    have hcG : (capsOf sg (usedOf p.Γ p.cs)).G le.name → .G ∈ p.Γ le.name := fun h => by
      rcases h with h | h | h | h
      · exact absurd hin (hs.apart _ (.inl h))
      · exact absurd hin (hs.apart _ (.inr (.inl h)))
      · exact absurd hin (hs.apart _ (.inr (.inr h)))
      · exact h.1
    obtain ⟨Δc, hΔc⟩ : ∃ Δc, .C ∈ usedOf p.Γ p.cs le.name → (∃ φ, target d.φ .C = some φ ∧ Typ sg val ((usedOf p.Γ p.cs).only ls) .C φ Δc) ∧
        ∀ c ∈ Δc, ∃ c' ∈ p.f le.name .C, SameE c c' := by
      by_cases h : .C ∈ usedOf p.Γ p.cs le.name
      · obtain ⟨φ, Δ₀, a, b, c⟩ := cl (h.2.1 rfl); exact ⟨Δ₀, fun _ => ⟨⟨φ, a, b⟩, c⟩⟩
      · exact ⟨[], fun h' => absurd h' h⟩
    obtain ⟨Δs, hΔs⟩ : ∃ Δs, .S ∈ usedOf p.Γ p.cs le.name → (∃ φ, target d.φ .S = some φ ∧ Typ sg val ((usedOf p.Γ p.cs).only ls) .S φ Δs) ∧
        ∀ c ∈ Δs, ∃ c' ∈ p.f le.name .S, SameE c c' := by
      by_cases h : .S ∈ usedOf p.Γ p.cs le.name
      · obtain ⟨φ, Δ₀, a, b, c⟩ := cl (h.2.2 rfl); exact ⟨Δ₀, fun _ => ⟨⟨φ, a, b⟩, c⟩⟩
      · exact ⟨[], fun h' => absurd h' h⟩
    obtain ⟨ΔC, ΔS, ok, e1, e2⟩ := letD_of (sg := sg) (val := val) (Γ := (usedOf p.Γ p.cs).only ls) (K := capsOf sg (usedOf p.Γ p.cs)) (A := A) (X := X) (args := le.args.map (·.1))
      (cG := (capsOf sg (usedOf p.Γ p.cs)).G le.name) (cC := (capsOf sg (usedOf p.Γ p.cs)).C le.name) (cS := (capsOf sg (usedOf p.Γ p.cs)).S le.name)
      (Δc := Δc) (Δs := Δs) hr' (fun e h => h.imp id (sub _ _)) (fun e h => h.imp id (sub _ _)) (fun e h => h) h1 n3 (by rw [n2, List.map_map]; rfl)
      (wf.params d hdm).2 h2 (fun a ha => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact h3 x hx) h4
      (fun h => by
        have hG : .G ∈ p.Γ d.e := by
          rcases h with h | h | h | h
          · rw [n1]; exact hcG h
          · exact (lok.C.1 (by rw [n1]; exact (hcC h).1)).1
          · exact (lok.S.1 (by rw [n1]; exact (hcS h).1)).1
          · exact lok.temporal h
        have := lok.G.1 hG
        unfold LetGuards at this ⊢; rw [hr]; exact this)
      (fun h => by have := lok.bound h; rw [hr]; exact this) (fun h => (hΔc (hcC h)).1) (fun h => (hΔs (hcS h)).1)
    exact ⟨ΔC, ΔS, ok, fun h => effs_mono (effs_of (e1 (.inr h)) (hΔc h).2) sub, fun h => effs_mono (effs_of (e2 (.inr h)) (hΔs h).2) sub⟩
  -- the choice for each name
  have key' : ∀ n : String, ∃ Δ : List DC × List DC, ∀ pre le post, lf.lets = pre ++ le :: post → le.name = n →
      LetOkD (capsOf sg (usedOf p.Γ p.cs)) ((capsOf sg (usedOf p.Γ p.cs)).G le.name) ((capsOf sg (usedOf p.Γ p.cs)).C le.name) ((capsOf sg (usedOf p.Γ p.cs)).S le.name)
        (le.args.map (·.1)) le.body Δ.1 Δ.2 ∧ (.C ∈ usedOf p.Γ p.cs le.name → EffsR sg (usedOf p.Γ p.cs) Δ.1 (p.f le.name .C)) ∧
        (.S ∈ usedOf p.Γ p.cs le.name → EffsR sg (usedOf p.Γ p.cs) Δ.2 (p.f le.name .S)) := by
    intro n
    by_cases h : ∃ pre le post, lf.lets = pre ++ le :: post ∧ le.name = n
    · obtain ⟨pre, le, post, e, rfl⟩ := h
      obtain ⟨ΔC, ΔS, h⟩ := key pre le post e
      refine ⟨(ΔC, ΔS), fun pre' le' post' e' hn' => ?_⟩
      obtain ⟨-, rfl, -⟩ := place_uniq (e ▸ hd) (e.symm.trans e') hn'.symm
      exact h
    · exact ⟨([], []), fun pre le post e hn' => absurd ⟨pre, le, post, e, hn'⟩ h⟩
  choose dd hdd using key'
  refine ⟨fun n => (dd n).1, fun n => (dd n).2, ⟨fun e h => ?_, fun e h => ?_, fun e h => ?_, fun r hr h => ?_, fun pre le post e => ⟨(hdd _ pre le post e rfl).1, (hn.lets pre le post e).1⟩⟩, ?_,
    fun le hle => ?_⟩
  · exact h.imp (hs.cau e) fun h => hname e _ h.1
  · exact h.imp (hs.sup e) fun h => hname e _ h.1
  · obtain ⟨x, a, -, b⟩ := h; exact hs.apart e (.inl ⟨x, a, b⟩)
  · have hin : r.name ∈ nms lf.lets := List.mem_map_of_mem (f := (·.name)) hr
    have h1 := h.1.resolve_left fun ⟨x, a, _, b⟩ => hs.apart _ (.inl ⟨x, a, b⟩) hin
    have h2 := h.2.resolve_left fun ⟨x, a, _, b⟩ => hs.apart _ (.inl ⟨x, a, b⟩) hin
    obtain ⟨pre, post, e⟩ := List.append_of_mem hr
    obtain ⟨ls, d, rs, e', ⟨n1, -, -⟩, -⟩ := split_lets (e ▸ hl)
    exact one d (by rw [e']; simp) (by rw [n1]; exact ⟨h1.2.1 rfl, h2.2.2 rfl⟩)
  · obtain ⟨A, X, h1, h2⟩ := hn.main
    have t : Typ sg val (usedOf p.Γ p.cs) .C L.χ p.Δ := typ_used (fun e => by simp [usedOf]) ty.formula fun c hc e β he hk => by
      have := (ty.used c).2 (.formula hc)
      cases β
      · exact ⟨hk, fun _ => ⟨c, this, he⟩, fun h => by cases h⟩
      · exact ⟨hk, (fun h => nomatch h), fun _ => ⟨c, this, he⟩⟩
    obtain ⟨Δd, h3, h4⟩ := (tyD_of (K := capsOf sg (usedOf p.Γ p.cs)) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) h1 h2 hf (Δ := p.Δ) t).2 .any trivial (.inl rfl)
    exact ⟨_, _, Δd, h3, h4⟩
  · obtain ⟨pre, post, e⟩ := List.append_of_mem hle
    exact (hdd _ pre le post e rfl).2
end GuardKeep
