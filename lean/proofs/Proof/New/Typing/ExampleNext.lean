import Proof.New.Typing.Accepts
/-
  `ALWAYS (FORALL x. (h(x) IMPLIES (NEXT b(x))))` with `b` causable, in the form that the front end gives it: `LET Exists0() = ∃x. ¬¬(h(x) ∧ ¬○b(x)) IN ALWAYS ¬Exists0()`.
  The form is well formed, typable, free of conflicts, terminating and small.
-/
open EnfflashVerified EnfflashVerified.Accept
namespace EnfflashVerified.Accept.ExampleNext

def hx : MFOTL := .pred "h" [.var "x"]
def nb : MFOTL := .next ⟨0, none⟩ (.pred "b" [.var "x"])
def body : MFOTL := .ex "x" (.neg (.neg (.and hx (.neg nb))))
def E : Let := ⟨"Exists0", [], body⟩
def L : Form := ⟨[E], .neg (.pred "Exists0" [])⟩
def sg : Sig := ⟨[⟨"h", 1, false, false⟩, ⟨"b", 1, true, false⟩], ""⟩

/-- `Exists0() ⇒ Sup_Exists0()` -/
def c₁ : Clause := ⟨[[]], .pred "Exists0" [], false, .now, "Sup_Exists0", []⟩
/-- `h(x), Sup_Exists0() ⇒ ○b(x)` -/
def c₂ : Clause := ⟨[[.pred "h" [.var "x"], .pred "Sup_Exists0" []]], .and .top .top, false, .later, "b", [.var "x"]⟩
def Γ : Ctx := fun e => if e = "Exists0" then {.G, .S} else ∅
def p : Plan := ⟨Γ, [c₁], fun _ α => match α with | .C => [] | .S => [c₂], fun e => if e = "Exists0" then [[.pred "h" [.var "x"]]] else [], [c₁, c₂]⟩

theorem one {ls : List Let} {d rs} (h : L.lets = ls ++ d :: rs) : ls = [] ∧ d = E ∧ rs = [] := by
  cases ls with
  | nil => simp only [L, List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩
  | cons a ls => simp [L] at h

theorem h_rows (Γ : Ctx) : "h" ∈ rows sg Γ := .inl ⟨_, .head _, rfl⟩
theorem b_cau : "b" ∈ Cau sg := ⟨_, .tail _ (.head _), rfl, rfl⟩

theorem guards (Γ : Ctx) : LetGuards sg Γ E [[.pred "h" [.var "x"]]] := by
  refine ⟨.neg (.neg (.and .top (.neg nb))), ?_⟩
  have hn : needed E = {"x"} := by ext y; simp [needed, E, body, stripExists, stripVars]
  rw [hn]
  refine .Neg (.Neg ?_)
  exact .And_pos (X₁ := {"x"}) (X₂ := ∅) (π₁ := [[.pred "h" [.var "x"]]]) (π₂ := [[]]) (.Pred _ _ _ (h_rows Γ) (by simp)) (.None _ _) (by simp)

theorem sup_clauses (val) (Γ : Ctx) : LetClauses sg val Γ E .S [c₂] := by
  refine ⟨body, [⟨[[.pred "h" [.var "x"]]], .and .top .top, false, .later, "b", [.var "x"]⟩], rfl, ?_, rfl⟩
  have t : Typ sg val Γ .C nb [⟨[[]], .top, false, .later, "b", [.var "x"]⟩] :=
    .Fut_next (I := ⟨0, none⟩) (.Ev_C b_cau) (fun c hc => by rw [List.mem_singleton.1 hc]; exact .inl ⟨rfl, rfl, rfl, rfl⟩) (by simp) ⟨le_rfl, by simp⟩ (by simp)
  refine .Ex_S (.Neg_S (.Neg_C (.And_S (l := [hx]) (r := []) (by simp) (.Neg_S t) (by simp [hx, Testable])))) ?_
  refine .cons ⟨.single ⟨"x", [[.pred "h" [.var "x"]]], .and .top .top, ?_, rfl⟩, by simp [varsOfs, varsOf, Binds]⟩ .nil
  exact .And_pos (π₁ := [[]]) (.None _ _) (.Pred {"x"} "h" [.var "x"] (h_rows Γ) (by simp)) (by simp)

theorem no_cau {val} {Γ : Ctx} {Δ} : ¬ LetClauses sg val Γ E .C Δ := by
  rintro ⟨φ, _, h, -⟩
  simp [target, E, body, stripExists, Present, nb] at h

theorem letOk (val) : LetOk sg val (Γ.only []) E (Γ E.e) := by
  have hg : Γ E.e = {.G, .S} := by simp [Γ, E]
  rw [hg]
  refine ⟨⟨fun _ => ⟨⟨_, guards _⟩, fun I φl φr h => by simp [E, body, stripExists] at h⟩, fun _ => .inl rfl⟩, ⟨fun h => by simp at h, fun ⟨_, _, h⟩ => (no_cau h).elim⟩,
    ⟨fun _ => ⟨.inl rfl, _, sup_clauses _ _⟩, fun _ => .inr rfl⟩, fun h => .inl rfl, fun _ y hy _ => ?_⟩
  obtain rfl : y = "x" := by simpa [E, body, stripVars] using hy
  exact .Neg (.Neg (.And_pos_L (.Pred (h_rows _) (by simp))))

theorem typable (val : String → Const) : Typable sg val L p where
  lets := by
    refine ⟨fun e he => ?_, fun ls d rs h => ?_⟩
    · have : e ≠ "Exists0" := by simpa [L, E] using he
      simp [p, Γ, this]
    · obtain ⟨rfl, rfl, rfl⟩ := one h; exact letOk val
  formula := .Neg_C (.Let_S (by simp [p, Γ]))
  obligations := fun ls d rs α h ⟨c, hc, he⟩ => by
    obtain ⟨rfl, rfl, rfl⟩ := one h
    cases α with
    | S => exact sup_clauses _ _
    | C =>
      exfalso
      simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> revert he <;> decide
  guards := fun ls d rs h => by
    obtain ⟨rfl, rfl, rfl⟩ := one h
    have h1 : .G ∈ p.Γ E.e := by simp [p, Γ, E]
    rw [if_pos h1]; exact guards _
  used := fun c => by
    have u₁ : Used p.Δ p.f L.lets c₁ := .formula (.head _)
    constructor
    · intro hc
      simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact u₁
      · exact .oblig (d := E) (α := .S) u₁ (.head _) rfl (.head _)
    · intro h
      cases h with
      | formula h => rw [List.mem_singleton.1 h]; exact .head _
      | @oblig _ _ d α _ _ _ h =>
        cases α with
        | C => cases h
        | S => rw [List.mem_singleton.1 h]; exact .tail _ (.head _)
  present := fun d hd => by
    have hm : d ∈ L.lets := by cases hd <;> assumption
    obtain rfl := List.mem_singleton.1 hm
    refine .inr ⟨by simp [Temporal, E, body, stripExists], fun d' hd' => ?_, ⟨c₁, .head _, rfl⟩, fun c hc => ?_, fun c hc => ?_⟩
    · obtain rfl := List.mem_singleton.1 hd'
      simp [names, atoms, E, body, hx, nb]
    · simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [c₁, c₂, AsksNot]

theorem noConflict : NoConflict L p where
  events := fun c hc c' hc' _ h => by
    simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl <;> cases h
  lets := fun d hd ⟨⟨c, hc, he⟩, _⟩ => by
    obtain rfl := List.mem_singleton.1 hd
    simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> revert he <;> decide

theorem terminates (stable) : Terminates stable L p := by
  intro a b h
  exfalso
  generalize hn : true = n at h
  cases h with
  | clause hc hκ hm hi hj hx =>
    simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp [c₁] at hj
    · rename_i j x t
      simp only [c₂] at hj
      cases j with
      | zero => simp at hj; subst hj; simp [funsOf] at hn
      | succ j => simp at hj
  | param => cases hn
  | result hd _ _ _ hs =>
    obtain rfl := List.mem_singleton.1 hd
    simp [E, body, stripExists] at hs

theorem small : Small L p where
  intervals := by
    intro φ hφ
    simp only [L, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl <;> simp [Fits, E, body, hx, nb]
  symbols := by
    simp [L, p, size, sizeTs, sizeT, E, body, hx, nb, Clause.size, c₁, c₂, GAtom.toFormula, limit]

theorem var_vars {V : Lang.Vocabulary} {y z : V.𝕍} (h : z ∈ Lang.Term.vars V (.var y)) : z = y := by rw [Lang.Term.vars] at h; exact h

theorem wellFormed : WellFormed L where
  closed := Set.eq_empty_iff_forall_notMem.2 fun x ⟨_, h, _⟩ => nomatch h
  apart := by simp [L]
  order := fun ls d rs h e he => by
    obtain ⟨rfl, rfl, rfl⟩ := one h
    have : e = "h" ∨ e = "b" := by simpa [names, atoms, E, body, hx, nb] using he
    rcases this with rfl | rfl <;> simp [E]
  params := fun d hd => by
    obtain rfl := List.mem_singleton.1 hd
    refine ⟨by simp [E], fun x => ⟨fun h => by simp [E] at h, fun h => ?_⟩⟩
    exfalso
    obtain ⟨h, hx'⟩ : x ∈ MFOTL.fv (.neg (.neg (.and hx (.neg nb)))) ∧ x ∉ ({"x"} : Set String) := h
    have : x ∈ MFOTL.fv hx ∨ x ∈ MFOTL.fv (.pred "b" [.var "x"]) := h
    apply hx'
    rcases this with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ <;> (obtain rfl := List.mem_singleton.1 ht; exact var_vars h)
  groups := fun d hd ys op ts gs φ h => by
    obtain rfl := List.mem_singleton.1 hd
    simp [E, body, stripExists] at h
end EnfflashVerified.Accept.ExampleNext
