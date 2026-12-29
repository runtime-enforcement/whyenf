/-
  **One solution passes the extraction** (C11, D1, D2 and D4 together). `solution_ok`: with the names (`NameSide`), the typing (`TypeSide`, `TyD`) and levels for its
  flows, `types` gives one result, and `solution` accepts one of its solutions. `FlowSim`: what the typing of the policy must say of the statement's flows for the
  levels; the termination test of the paper (`flowTest`) then gives them.
-/
import Proof.New.Typing.FrontSide
import Proof.New.Typing.EdgesFit
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf EnfflashVerified EnfflashVerified.LoadProof EnfflashVerified.LetMapOrder
namespace GuardKeep

private theorem okb {α β : Type} (a : α) (f : α → Except String β) : ((Except.ok a : Except String α) >>= f) = f a := rfl

/-- **`solution` accepts** the solution of the rules. -/
theorem solution_ok {ctx : Ctx} {lf : LFormula TVar} {K : Caps} {dC dS : String → List DC} (hal : ctx.allowTable = true)
    (hz : ((Float.ofBits 0).toBits == 0) = true) (N : NameSide ctx lf) (T : TypeSide ctx lf K dC dS) {u : Bool} {D W : Nat → TVar → Prop} {Δ : List DC}
    (ty : TyD K true u lf.formula D W Δ) (sh : Shape.Sh (Allow (Rd lf) lf.lets) lf.formula) {L : String × Nat → Nat} (hL : Levels ctx.sg lf.lets K dC dS Δ L) :
    ∃ nf sols cs c d r, types ctx lf = .ok (.possible [nf]) ∧ nf.sols = .possible sols ∧ (cs, c, d) ∈ sols ∧ solution ctx.sg nf cs c d = .ok (some r) := by
  have E := env_of hal hz N T
  obtain ⟨nf, m, I, h1, hD, hA, sols, cs, c, d, s, out, h2, h3, h4, h5, h6, h7, h8, h9, H, -, -, -, h10⟩ := types_ok E ty sh
  have hn := tyD_names ty (sh_names _ sh)
  have hp := fun keep => predMap_total N.order N.keep h1 List.mem_cons_self h6 keep
  have hv : ∀ (keep : String × LetD → Bool) (cl : List Clause), (∀ x ∈ cl, x ∈ cs ∨ ∃ p ∈ out, x ∈ p.2.clauses) →
      dataflowViolation ctx.sg (nf.letMap.filter keep) cl = false := fun keep cl hc =>
    flows_ok E N.ends hD hn h8 h9 (fun q hq => h10 q (List.mem_filter.1 hq).1) hc hL
  have key : ∃ r, solution ctx.sg nf cs c d = .ok (some r) := by
    unfold solution
    dsimp only
    rw [h4]
    dsimp only
    rw [h6]
    simp only [okb]
    obtain ⟨x, hx⟩ := hp _
    rw [hx]
    simp only [okb]
    rw [if_neg]
    · exact ⟨_, rfl⟩
    · rw [Bool.not_eq_true]
      refine hv _ _ fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl hx
      · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 (List.mem_reverse.1 hx)
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        exact .inr ⟨p, List.mem_mergeSort.1 hp, hx⟩
  obtain ⟨r, hr⟩ := key
  exact ⟨nf, sols, cs, c, d, r, h1, h2, h3, hr⟩

/-! ## The levels, from the termination test of the paper -/

section
variable {P : Type}
/-- What the flows `fs` say of `p` and `q`: a level of `q` is at least that of `p`, and greater if `new`. (A path from `p` to `q`, with a flow that makes new values if `new`.) -/
def Below (fs : List (P × P × Bool)) (p q : P) (new : Bool) : Prop :=
  ∀ L : P → Nat, (∀ f ∈ fs, L f.1 + (if f.2.2 then 1 else 0) ≤ L f.2.1) → L p + (if new then 1 else 0) ≤ L q
theorem Below.refl (fs : List (P × P × Bool)) (p : P) : Below fs p p false := fun _ _ => le_rfl
theorem Below.one {fs : List (P × P × Bool)} {p q : P} {b : Bool} (h : (p, q, b) ∈ fs) : Below fs p q b := fun _ hL => hL _ h
theorem Below.trans {fs : List (P × P × Bool)} {p q r : P} {a b : Bool} (h : Below fs p q a) (h' : Below fs q r b) : Below fs p r (a || b) := fun L hL => by
  have := h L hL; have := h' L hL
  cases a <;> cases b <;> simp at * <;> omega
theorem Below.weak {fs : List (P × P × Bool)} {p q : P} {b : Bool} (h : Below fs p q b) : Below fs p q false := fun L hL => by
  have := h L hL; simp; omega

/-- A flow from the atoms `C` to the arguments `ts` of `n` is one of `fs` (or a path), after `π`. -/
def FlowIn (fs : List (P × P × Bool)) (π : String × Nat → P) (sg : Efc.Sig) (C : String → List TT → Prop) (ts : List TT) (n : String) : Prop :=
  ∀ a args, C a args → ∀ (i : Nat) x ty, args[i]? = some (.var (x, ty)) → ∀ (j : Nat) t ty', ts[j]? = some t → (x, ty') ∈ Efc.Term.fvList [t] →
    Below fs (π (a, i)) (π (n, j)) (!termStable sg t)

/-- **The flows of the typing are flows of the paper**, `fs`; `π` says which argument of the paper's policy an argument of the tool's is. -/
structure FlowSim (fs : List (P × P × Bool)) (π : String × Nat → P) (sg : Efc.Sig) (lets : List (LetDef TVar)) (K : Caps) (dC dS : String → List DC) (Δ : List DC) : Prop where
  main : ∀ d ∈ Δ, FlowIn fs π sg (fun a args => (a, args) ∈ ats d.cond) d.eff.ts (tgt lets d.eff)
  part : ∀ r ∈ lets, ∀ k : Bool, (if k then K.C r.name else K.S r.name) → ∀ d ∈ (if k then dC else dS) r.name,
    FlowIn fs π sg (fun a args => (a, args) ∈ ats d.cond ∨ args = r.args.map (fun (v, _) => dummyVar v) ∧ a = req k r.name) d.eff.ts (tgt lets d.eff)
  rows : ∀ r ∈ lets, ∀ a args, (a, args) ∈ ats r.body → ∀ (k : Nat) z ty, args[k]? = some (.var (z, ty)) → ∀ (i : Nat) y, (r.args.map (·.1.1))[i]? = some y →
    (y ∈ resOf r.body → Below fs (π (a, k)) (π (r.name, i)) true) ∧ (z = y → Below fs (π (a, k)) (π (r.name, i)) false)

theorem levels_of {fs : List (P × P × Bool)} {π : String × Nat → P} {sg : Efc.Sig} {lets : List (LetDef TVar)} {K : Caps} {dC dS : String → List DC} {Δ : List DC}
    (h : FlowSim fs π sg lets K dC dS Δ) {L : P → Nat} (hL : ∀ f ∈ fs, L f.1 + (if f.2.2 then 1 else 0) ≤ L f.2.1) :
    Levels sg lets K dC dS Δ fun p => L (π p) := by
  have key : ∀ {C ts n}, FlowIn fs π sg C ts n → Flow1 (fun p => L (π p)) sg C ts n := fun h a args ha i x ty hi j t ty' hj hx => by
    have := h a args ha i x ty hi j t ty' hj hx L hL
    cases hs : termStable sg t <;> simpa [hs] using this
  refine ⟨fun d hd => key (h.main d hd), fun r hr k hk d hd => key (h.part r hr k hk d hd), fun r hr a args ha k z ty hz i y hy => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · simpa using (h.rows r hr a args ha k z ty hz i y hy).1 hs L hL
  · simpa using (h.rows r hr a args ha k z ty hz i y hy).2 hs L hL
end

end GuardKeep
