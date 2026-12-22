/-
  **`pullLets` keeps the meaning** (`pull_sem`): for a formula without `pred'`, `flet'` and
  aggregations, whose user's lets all stay lets, with distinct let names that are not free event
  names, and lifted lets of the arity of their columns, the pulled formula on the structure
  extended by the lets holds where the formula holds.
-/
import Proof.Front.PullSem

namespace EnfflashVerified.Front
open Paper Logic Efc

set_option linter.unusedSectionVars false

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] [LawfulBEq ν] {N : Names ν V}

/-- What `pull_sem` needs of the formula and the lets. -/
structure Pre (S : EnfflashCore.Sem V) (N : Names ν V) (Vs : Set ν) (f : G ν) (lets : List (LetDef ν)) : Prop where
  prime : F.hasPrime f = false
  agg : F.hasAgg f = false
  count : ucount lets = F.fletCount f
  nodup : (lets.map (·.name)).Nodup
  apart : ∀ d ∈ lets, d.name ∉ F.freeEv f
  arity : ∀ d ∈ lets, d.enftype = none → S.voc.ι (N.ev d.name) = d.args.length
  vars : ∀ x ∈ F.allVars f, x ∈ Vs

section
variable (hid : ∀ x y : ν, VarLike.ident x = VarLike.ident y → N.var x = N.var y)
  (hdi : ∀ x y : ν, N.var x = N.var y → VarLike.ident x = VarLike.ident y)

include hid hdi in
/-- The free variables of the translation are those of the compiler. -/
theorem fv_corr {g : G ν} (hp : F.hasPrime g = false) {ψ : UFormula S.voc} (hψ : formula N g = some ψ) :
    ψ.fv = {y | ∃ x ∈ fv g, N.var x = y} := by
  ext y; constructor
  · intro hy; obtain ⟨x, hx, rfl⟩ := formula_efv hid g hψ y hy; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact formula_efv_rev hdi g hp hψ x hx

variable (Vs : Set ν) (hinj : ∀ x ∈ Vs, ∀ y ∈ Vs, N.var x = N.var y → x = y)

include hid hinj in
/-- A quantified variable that the compiler does not see free is not free in the translation. -/
theorem void_fv {x : ν} {f : G ν} (hx : (fv f).contains x = false) (hxV : x ∈ Vs) (hV : ∀ y ∈ F.allVars f, y ∈ Vs)
    {φ : UFormula S.voc} (hφ : formula N f = some φ) : N.var x ∉ φ.fv := by
  intro h
  obtain ⟨y, hy, he⟩ := formula_efv hid f hφ _ h
  have := hinj y (hV y (fv_allVars f y hy)) x hxV he
  subst this
  simp [List.contains_iff_mem, hy] at hx

include hid hinj in
/-- **A void quantifier**, which `pullLets` drops. -/
theorem good_void {x : ν} {f g : G ν} {lets : List (LetDef ν)} (b : Bool) (info : Unit)
    (mk : ν → G ν → Form ν Unit) (hmk : ∀ x y i (φ : UFormula S.voc), formula N (F.mk (mk x y) i) = some φ ↔
      ∃ ψ, formula N y = some ψ ∧ φ = quant b (N.var x) ψ)
    (hev : F.freeEv (F.mk (mk x f) info) = F.freeEv f)
    (hx : (fv f).contains x = false) (hxV : x ∈ Vs) (hV : ∀ y ∈ F.allVars f, y ∈ Vs)
    (h : PullGood S N f g lets) : PullGood S N (.mk (mk x f) info) g lets := by
  haveI : Nonempty S.voc.𝔻 := ⟨N.dom (.int 0)⟩
  intro φ hφ
  obtain ⟨φf, hf, rfl⟩ := (hmk x f info φ).1 hφ
  have hq := quant_void b (N.var x) φf (void_fv hid Vs hinj hx hxV hV hf)
  obtain ⟨L, ψ, hL, hψ, hfv, hn, hw, hr⟩ := h φf hf
  rw [hev]
  exact ⟨L, ψ, hL, hψ, hfv.trans hq.1.symm, hn, hw,
    fun σ hno => rel_equiv (fun v i => (hq.2 σ v i).symm) hq.1.symm (hr σ hno)⟩

end

/-! ### Variables of the formulas `pullLets` recurs on -/

theorem allExists_vars : ∀ (h : G ν), (allExists h).2 ≠ [] →
    ∀ x ∈ F.allVars (allExists h).2.getLast!, x ∈ F.allVars h
  | .mk (.exists y g) i, _, x, hx => by
    simp only [allExists] at hx
    simp only [F.allVars, Form.allVars, List.mem_cons]
    by_cases hn : (allExists g).2 = []
    · simp only [hn, getLast!_one] at hx; exact .inr hx
    · rw [getLast!_cons' _ hn] at hx; exact .inr (allExists_vars g hn x hx)
  | .mk (.TT) _, h, _, _ | .mk .FF _, h, _, _ | .mk (.eqConst ..) _, h, _, _ | .mk (.pred ..) _, h, _, _
  | .mk (.pred' ..) _, h, _, _ | .mk (.flet ..) _, h, _, _ | .mk (.flet' ..) _, h, _, _
  | .mk (.agg ..) _, h, _, _ | .mk (.top ..) _, h, _, _ | .mk (.neg ..) _, h, _, _ | .mk (.and ..) _, h, _, _
  | .mk (.or ..) _, h, _, _ | .mk (.imp ..) _, h, _, _ | .mk (.forall ..) _, h, _, _ | .mk (.prev ..) _, h, _, _
  | .mk (.next ..) _, h, _, _ | .mk (.once ..) _, h, _, _ | .mk (.eventually ..) _, h, _, _
  | .mk (.historically ..) _, h, _, _ | .mk (.always ..) _, h, _, _ | .mk (.since ..) _, h, _, _
  | .mk (.until ..) _, h, _, _ | .mk (.type ..) _, h, _, _ | .mk (.label ..) _, h, _, _ => by
    simp [allExists] at h

theorem allForall_vars : ∀ (h : G ν), (∀ x ∈ (allForall h).1, x ∈ F.allVars h) ∧
    ∀ x ∈ F.allVars (allForall h).2, x ∈ F.allVars h
  | .mk (.forall y g) i => by
    obtain ⟨h1, h2⟩ := allForall_vars g
    simp only [allForall, F.allVars, Form.allVars, List.mem_cons]
    exact ⟨fun x hx => by
      rcases hx with rfl | hx
      · exact .inl rfl
      · exact .inr (h1 x hx), fun x hx => .inr (h2 x hx)⟩
  | .mk (.TT) _ | .mk .FF _ | .mk (.eqConst ..) _ | .mk (.pred ..) _ | .mk (.pred' ..) _
  | .mk (.flet ..) _ | .mk (.flet' ..) _ | .mk (.agg ..) _ | .mk (.top ..) _ | .mk (.neg ..) _
  | .mk (.and ..) _ | .mk (.or ..) _ | .mk (.imp ..) _ | .mk (.exists ..) _ | .mk (.prev ..) _
  | .mk (.next ..) _ | .mk (.once ..) _ | .mk (.eventually ..) _ | .mk (.historically ..) _
  | .mk (.always ..) _ | .mk (.since ..) _ | .mk (.until ..) _ | .mk (.type ..) _
  | .mk (.label ..) _ => by simp [allForall]

theorem foldr_ex_vars (b : G ν) : ∀ (ys : List ν) (x : ν),
    x ∈ F.allVars (ys.foldr (fun y g => dummy (.exists y g)) b) → x ∈ ys ∨ x ∈ F.allVars b
  | [], x, h => .inr h
  | y :: ys, x, h => by
    simp only [List.foldr_cons, dummy, F.allVars, Form.allVars, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl List.mem_cons_self
    · rcases foldr_ex_vars b ys x h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

theorem forallForm_vars (x : ν) (f : G ν) (i : Unit) :
    ∀ y ∈ F.allVars (forallForm x f), y ∈ F.allVars (F.mk (.forall x f) i) := by
  intro y hy
  simp only [forallForm, dummy, F.allVars, Form.allVars] at hy
  obtain ⟨h1, h2⟩ := allForall_vars (dummy (.forall x f))
  rcases foldr_ex_vars _ _ y hy with h | h
  · exact h1 y h
  · simp only [F.allVars, Form.allVars] at h; exact h2 y h

end EnfflashVerified.Front
