/-
  **`pullLets` keeps the meaning** (`pull_sem`): for a formula without `pred'`, `flet'` and
  aggregations (lifted to lets like `once`), whose user's lets all stay lets, with distinct let names that are not free event
  names, and lifted lets of the arity of their columns, the pulled formula on the structure
  extended by the lets holds where the formula holds.
-/
import Proof.Front.Inline

namespace EnfflashVerified.Front
open Paper Logic Efc

set_option linter.unusedSectionVars false

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] [LawfulBEq ν] {N : Names ν V}

/-- What `pull_sem` needs of the formula and the lets. -/
structure Pre (S : EnfflashCore.Sem V) (N : Names ν V) (Vs : Set ν) (E : Set String) (Ar : List (String × Nat))
    (f : G ν) (lets : List (LetDef ν)) : Prop where
  prime : F.hasPrime f = false
  nodup : (lets.map (·.name)).Nodup
  apart : ∀ d ∈ lets, d.name ∉ F.freeEv f
  arity : ∀ d ∈ lets, d.enftype = none → S.voc.ι (N.ev d.name) = d.args.length
  vars : ∀ x ∈ F.allVars f, x ∈ Vs
  evE : ∀ s ∈ F.freeEv f, s ∈ E
  letE : ∀ d ∈ lets, d.name ∈ E
  /-- The lets of the formula are among `Ar` (those of the whole formula, with their arities). -/
  lsub : (F.letArs f).Sublist Ar

section
variable (hid : ∀ x y : ν, VarLike.ident x = VarLike.ident y → N.var x = N.var y)

variable (Vs : Set ν) (hinj : ∀ x ∈ Vs, ∀ y ∈ Vs, N.var x = N.var y → x = y)

include hid hinj in
/-- The free variables of the translation are those of the compiler, for a formula whose
    variables are numbered injectively. -/
theorem fv_corr {g : G ν} (hp : F.hasPrime g = false) (hV : ∀ x ∈ F.allVars g, x ∈ Vs) {ψ : UFormula S.voc}
    (hψ : formula N g = some ψ) : ψ.fv = {y | ∃ x ∈ fv g, N.var x = y} := by
  ext y; constructor
  · intro hy; obtain ⟨x, hx, rfl⟩ := formula_efv hid g hψ y hy; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact formula_efv_rev (X := Vs) (fun a ha b hb e => by rw [hinj a ha b hb e]) g hV hp hψ x hx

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
    (hev : F.freeEv (F.mk (mk x f) info) = F.freeEv f) (hla : F.letArs (F.mk (mk x f) info) = F.letArs f)
    (hx : (fv f).contains x = false) (hxV : x ∈ Vs) (hV : ∀ y ∈ F.allVars f, y ∈ Vs)
    (h : PullGood S N f g lets) : PullGood S N (.mk (mk x f) info) g lets := by
  haveI : Nonempty S.voc.𝔻 := ⟨N.dom (.int 0)⟩
  intro φ hφ
  obtain ⟨φf, hf, rfl⟩ := (hmk x f info φ).1 hφ
  have hq := quant_void b (N.var x) φf (void_fv hid Vs hinj hx hxV hV hf)
  obtain ⟨L, ψ, hL, hψ, hfv, hn, hw, hr⟩ := h φf hf
  rw [hev]; simp only [lnm, hla]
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

/-! ### The induction -/

omit [LawfulBEq ν] in
theorem allVarsL_map_var : ∀ xs : List ν, Term.allVarsL (xs.map Term.var) = xs
  | [] => rfl
  | x :: xs => by simp [Term.allVarsL, Term.allVars, allVarsL_map_var xs]

omit [LawfulBEq ν] in
theorem liftPred_vars {p : String} {i : Nat} {xs : List ν} {x : ν} (h : x ∈ F.allVars (liftPred p i xs)) :
    x ∈ xs := by
  simpa [liftPred, dummy, F.allVars, Form.allVars, allVarsL_map_var] using h

theorem Pre.sub {Vs : Set ν} {E : Set String} {Ar : List (String × Nat)} {f f' : G ν} {lets lets' : List (LetDef ν)} (h : Pre S N Vs E Ar f lets)
    (hla : (F.letArs f').Sublist (F.letArs f)) (hs : lets'.Sublist lets) (hp : F.hasPrime f' = false)
    (hev : ∀ s ∈ F.freeEv f', s ∈ F.freeEv f)
    (hv : ∀ x ∈ F.allVars f', x ∈ F.allVars f) : Pre S N Vs E Ar f' lets' :=
  ⟨hp, h.nodup.sublist (hs.map _), fun d hd he => h.apart d (hs.subset hd) (hev _ he),
    fun d hd => h.arity d (hs.subset hd), fun x hx => h.vars x (hv x hx), fun s hs' => h.evE s (hev s hs'),
    fun d hd => h.letE d (hs.subset hd), hla.trans h.lsub⟩

/-- The statement of `pull_sem` at a fuel. -/
def SemAt (S : EnfflashCore.Sem V) (N : Names ν V) (Vs : Set ν) (E : Set String) (Ar : List (String × Nat))
    (k : Nat) : Prop :=
  ∀ (f : G ν) (n : Nat) (lets : List (LetDef ν)) (g : G ν) (n' : Nat), PullOk k [] f n lets g n' →
    Pre S N Vs E Ar f lets → F.hasPrime g = false ∧ (∀ x ∈ F.allVars g, x ∈ Vs) ∧ PullGood S N f g lets

theorem unary_case {Vs : Set ν} {E : Set String} {Ar : List (String × Nat)} {k : Nat} (IH : SemAt S N Vs E Ar k) {mk : G ν → Form ν Unit}
    (op : UFormula S.voc → UFormula S.voc)
    (hfv : ∀ ψ, (op ψ).fv = ψ.fv) (hnm : ∀ ψ, (op ψ).names = ψ.names)
    (hrel : ∀ σ₁ σ₂ φ ψ, σ₁.τ = σ₂.τ → Rel σ₁ σ₂ φ ψ → Rel σ₁ σ₂ (op φ) (op ψ))
    (hf : ∀ x i (φ : UFormula S.voc), formula N (F.mk (mk x) i) = some φ ↔ ∃ ψ, formula N x = some ψ ∧ φ = op ψ)
    (hev : ∀ x i, F.freeEv (F.mk (mk x) i) = F.freeEv x) (hpr : ∀ x i, F.hasPrime (F.mk (mk x) i) = F.hasPrime x)
    (hag : ∀ x i, F.hasAgg (F.mk (mk x) i) = F.hasAgg x) (hla : ∀ x i, F.letArs (F.mk (mk x) i) = F.letArs x)
    (hav : ∀ x i, F.allVars (F.mk (mk x) i) = F.allVars x)
    {f g' : G ν} {n n' : Nat} {lets : List (LetDef ν)} {info : Unit} (h' : PullOk k [] f n lets g' n')
    (hpre : Pre S N Vs E Ar (F.mk (mk f) info) lets) :
    F.hasPrime (dummy (mk g')) = false ∧ (∀ x ∈ F.allVars (dummy (mk g')), x ∈ Vs) ∧
      PullGood S N (F.mk (mk f) info) (dummy (mk g')) lets := by
  have hpre' : Pre S N Vs E Ar f lets := hpre.sub (by rw [hla f info]) (List.Sublist.refl _) (by rw [← hpr f info]; exact hpre.prime)
    (fun s hs => by rw [hev]; exact hs) (fun x hx => by rw [hav]; exact hx)
  obtain ⟨hp, hv, hg⟩ := IH f n lets g' n' h' hpre'
  exact ⟨by rw [dummy, hpr]; exact hp, fun x hx => hv x (by rw [dummy, hav] at hx; exact hx),
    good_unary op hfv hnm hrel hf hev hla info hg⟩

/-- A connective whose interval the translation cannot take: the formula has no translation. -/
theorem none_case {Vs : Set ν} {E : Set String} {Ar : List (String × Nat)} {k : Nat} (IH : SemAt S N Vs E Ar k) {mk : G ν → Form ν Unit} {f g' : G ν} {info : Unit}
    (hf : ∀ (φ : UFormula S.voc), formula N (F.mk (mk f) info) ≠ some φ)
    (hev : ∀ x i, F.freeEv (F.mk (mk x) i) = F.freeEv x) (hpr : ∀ x i, F.hasPrime (F.mk (mk x) i) = F.hasPrime x)
    (hag : ∀ x i, F.hasAgg (F.mk (mk x) i) = F.hasAgg x) (hla : ∀ x i, F.letArs (F.mk (mk x) i) = F.letArs x)
    (hav : ∀ x i, F.allVars (F.mk (mk x) i) = F.allVars x)
    {n n' : Nat} {lets : List (LetDef ν)} (h' : PullOk k [] f n lets g' n')
    (hpre : Pre S N Vs E Ar (F.mk (mk f) info) lets) :
    F.hasPrime (dummy (mk g')) = false ∧ (∀ x ∈ F.allVars (dummy (mk g')), x ∈ Vs) ∧
      PullGood S N (F.mk (mk f) info) (dummy (mk g')) lets := by
  have hpre' : Pre S N Vs E Ar f lets := hpre.sub (by rw [hla f info]) (List.Sublist.refl _) (by rw [← hpr f info]; exact hpre.prime)
    (fun s hs => by rw [hev]; exact hs) (fun x hx => by rw [hav]; exact hx)
  obtain ⟨hp, hv, -⟩ := IH f n lets g' n' h' hpre'
  exact ⟨by rw [dummy, hpr]; exact hp, fun x hx => hv x (by rw [dummy, hav] at hx; exact hx),
    fun φ hφ => absurd hφ (hf φ)⟩

theorem binary_case {Vs : Set ν} {E : Set String} {Ar : List (String × Nat)} {k : Nat} (IH : SemAt S N Vs E Ar k) (hinj : EvInj N E)
    {mk : G ν → G ν → Form ν Unit} (op : UFormula S.voc → UFormula S.voc → UFormula S.voc)
    (hfv : ∀ ψ ψ', (op ψ ψ').fv = ψ.fv ∪ ψ'.fv) (hnm : ∀ ψ ψ', (op ψ ψ').names = ψ.names ∪ ψ'.names)
    (hrel : ∀ σ₁ σ₂ φ ψ φ' ψ', σ₁.τ = σ₂.τ → Rel σ₁ σ₂ φ ψ → Rel σ₁ σ₂ φ' ψ' → Rel σ₁ σ₂ (op φ φ') (op ψ ψ'))
    (hf : ∀ x y i (φ : UFormula S.voc), formula N (F.mk (mk x y) i) = some φ ↔
      ∃ ψ ψ', formula N x = some ψ ∧ formula N y = some ψ' ∧ φ = op ψ ψ')
    (hev : ∀ x y i, F.freeEv (F.mk (mk x y) i) = F.freeEv x ++ F.freeEv y)
    (hpr : ∀ x y i, F.hasPrime (F.mk (mk x y) i) = (F.hasPrime x || F.hasPrime y))
    (hag : ∀ x y i, F.hasAgg (F.mk (mk x y) i) = (F.hasAgg x || F.hasAgg y))
    (hla : ∀ x y i, F.letArs (F.mk (mk x y) i) = F.letArs x ++ F.letArs y)
    (hav : ∀ x y i, F.allVars (F.mk (mk x y) i) = F.allVars x ++ F.allVars y)
    {f f2 g1 g2 : G ν} {n n1 n' : Nat} {l1 l2 : List (LetDef ν)} {info : Unit}
    (h1 : PullOk k [] f n l1 g1 n1) (h2 : PullOk k [] f2 n1 l2 g2 n')
    (hpre : Pre S N Vs E Ar (F.mk (mk f f2) info) (l1 ++ l2)) :
    F.hasPrime (dummy (mk g1 g2)) = false ∧ (∀ x ∈ F.allVars (dummy (mk g1 g2)), x ∈ Vs) ∧
      PullGood S N (F.mk (mk f f2) info) (dummy (mk g1 g2)) (l1 ++ l2) := by
  have hp := hpre.prime
  rw [hpr, Bool.or_eq_false_iff] at hp
  have p1 : Pre S N Vs E Ar f l1 := hpre.sub (by rw [hla]; exact List.sublist_append_left _ _)
    (List.sublist_append_left _ _) hp.1
    (fun s hs => by rw [hev]; exact List.mem_append_left _ hs) (fun x hx => by rw [hav]; exact List.mem_append_left _ hx)
  have p2 : Pre S N Vs E Ar f2 l2 := hpre.sub (by rw [hla]; exact List.sublist_append_right _ _)
    (List.sublist_append_right _ _) hp.2
    (fun s hs => by rw [hev]; exact List.mem_append_right _ hs) (fun x hx => by rw [hav]; exact List.mem_append_right _ hx)
  obtain ⟨q1, v1, r1⟩ := IH f n l1 g1 n1 h1 p1
  obtain ⟨q2, v2, r2⟩ := IH f2 n1 l2 g2 n' h2 p2
  exact ⟨by rw [dummy, hpr, q1, q2]; rfl,
    fun x hx => by rw [dummy, hav, List.mem_append] at hx; exact hx.elim (v1 x) (v2 x),
    good_binary op hfv hnm hrel hf hev hla hinj info r1 r2 hpre.nodup hpre.apart hpre.letE hpre.evE⟩

theorem lift_case (hid : ∀ x y : ν, VarLike.ident x = VarLike.ident y → N.var x = N.var y)
    {Vs : Set ν} {E : Set String} {Ar : List (String × Nat)} {k : Nat} (IH : SemAt S N Vs E Ar k)
    (hinjV : ∀ x ∈ Vs, ∀ y ∈ Vs, N.var x = N.var y → x = y) (hinj : EvInj N E)
    {mk : G ν → Form ν Unit} (op : UFormula S.voc → UFormula S.voc)
    (hfv : ∀ ψ, (op ψ).fv = ψ.fv) (hnm : ∀ ψ, (op ψ).names = ψ.names)
    (hrel : ∀ σ₁ σ₂ φ ψ, σ₁.τ = σ₂.τ → Rel σ₁ σ₂ φ ψ → Rel σ₁ σ₂ (op φ) (op ψ))
    (hf : ∀ x i (φ : UFormula S.voc), formula N (F.mk (mk x) i) = some φ ↔ ∃ ψ, formula N x = some ψ ∧ φ = op ψ)
    (hev : ∀ x i, F.freeEv (F.mk (mk x) i) = F.freeEv x) (hpr : ∀ x i, F.hasPrime (F.mk (mk x) i) = F.hasPrime x)
    (hag : ∀ x i, F.hasAgg (F.mk (mk x) i) = F.hasAgg x) (hla : ∀ x i, F.letArs (F.mk (mk x) i) = F.letArs x)
    (hav : ∀ x i, F.allVars (F.mk (mk x) i) = F.allVars x)
    {f f' : G ν} {n n1 : Nat} {la : List (LetDef ν)} {p : String} {o : G ν} {info : Unit}
    (h' : PullOk k [] f n la f' n1)
    (hpre : Pre S N Vs E Ar (F.mk (mk f) info) (la ++ [liftDef p n1 (fv f') (mk f') o])) :
    F.hasPrime (liftPred p n1 (fv f')) = false ∧ (∀ x ∈ F.allVars (liftPred p n1 (fv f')), x ∈ Vs) ∧
      PullGood S N (F.mk (mk f) info) (liftPred p n1 (fv f')) (la ++ [liftDef p n1 (fv f') (mk f') o]) := by
  have p1 : Pre S N Vs E Ar f la := hpre.sub (by rw [hla f info]) (List.sublist_append_left _ _) (by rw [← hpr f info]; exact hpre.prime)
    (fun s hs => by rw [hev]; exact hs) (fun x hx => by rw [hav]; exact hx)
  obtain ⟨q, v, r⟩ := IH f n la f' n1 h' p1
  refine ⟨rfl, fun x hx => v x (fv_allVars f' x (liftPred_vars hx)),
    good_lift op hfv hnm hrel hf hev hla hinj info r hpre.letE (fun ψ hψ => fv_corr hid Vs hinjV q v hψ) hpre.nodup ?_⟩
  have := hpre.arity _ (List.mem_append_right _ List.mem_cons_self) rfl
  simpa [liftDef] using this

theorem lift_vars {Vs : Set ν} {E : Set String} {Ar : List (String × Nat)} {k : Nat} (IH : SemAt S N Vs E Ar k) {mk : G ν → Form ν Unit}
    (hev : ∀ x i, F.freeEv (F.mk (mk x) i) = F.freeEv x) (hpr : ∀ x i, F.hasPrime (F.mk (mk x) i) = F.hasPrime x)
    (hag : ∀ x i, F.hasAgg (F.mk (mk x) i) = F.hasAgg x) (hla : ∀ x i, F.letArs (F.mk (mk x) i) = F.letArs x)
    (hav : ∀ x i, F.allVars (F.mk (mk x) i) = F.allVars x)
    {f f' : G ν} {n n1 : Nat} {la : List (LetDef ν)} {p : String} {o : G ν} {info : Unit}
    (h' : PullOk k [] f n la f' n1)
    (hpre : Pre S N Vs E Ar (F.mk (mk f) info) (la ++ [liftDef p n1 (fv f') (mk f') o])) :
    ∀ x ∈ F.allVars (liftPred p n1 (fv f')), x ∈ Vs := by
  have p1 : Pre S N Vs E Ar f la := hpre.sub (by rw [hla f info]) (List.sublist_append_left _ _) (by rw [← hpr f info]; exact hpre.prime)
    (fun s hs => by rw [hev]; exact hs) (fun x hx => by rw [hav]; exact hx)
  obtain ⟨-, v, -⟩ := IH f n la f' n1 h' p1
  exact fun x hx => v x (fv_allVars f' x (liftPred_vars hx))

theorem agg_case (hid : ∀ x y : ν, VarLike.ident x = VarLike.ident y → N.var x = N.var y)
    {Vs : Set ν} {E : Set String} {Ar : List (String × Nat)} {k : Nat} (IH : SemAt S N Vs E Ar k)
    (hinjV : ∀ x ∈ Vs, ∀ y ∈ Vs, N.var x = N.var y → x = y) (hinj : EvInj N E)
    {mk : G ν → Form ν Unit} (op : UFormula S.voc → UFormula S.voc)
    (hfv : ∀ ψ ψ', (op ψ).fv = (op ψ').fv) (hnm : ∀ ψ, (op ψ).names = ψ.names)
    (hrel : ∀ σ₁ σ₂ φ ψ, ψ.fv = φ.fv → Rel σ₁ σ₂ φ ψ → Rel σ₁ σ₂ (op φ) (op ψ))
    (hf : ∀ x i (φ : UFormula S.voc), formula N (F.mk (mk x) i) = some φ ↔ ∃ ψ, formula N x = some ψ ∧ φ = op ψ)
    (hev : ∀ x i, F.freeEv (F.mk (mk x) i) = F.freeEv x) (hpr : ∀ x i, F.hasPrime (F.mk (mk x) i) = F.hasPrime x)
    (hla : ∀ x i, F.letArs (F.mk (mk x) i) = F.letArs x)
    (hav : ∀ x i, ∀ z ∈ F.allVars x, z ∈ F.allVars (F.mk (mk x) i))
    {f f' : G ν} {n n1 : Nat} {la : List (LetDef ν)} {p : String} {o : G ν} {info : Unit}
    (h' : PullOk k [] f n la f' n1)
    (hpre : Pre S N Vs E Ar (F.mk (mk f) info) (la ++ [liftDef p n1 (fv (F.mk (mk f) info)) (mk f') o])) :
    F.hasPrime (liftPred p n1 (fv (F.mk (mk f) info))) = false ∧
      (∀ x ∈ F.allVars (liftPred p n1 (fv (F.mk (mk f) info))), x ∈ Vs) ∧
      PullGood S N (F.mk (mk f) info) (liftPred p n1 (fv (F.mk (mk f) info)))
        (la ++ [liftDef p n1 (fv (F.mk (mk f) info)) (mk f') o]) := by
  have p1 : Pre S N Vs E Ar f la := hpre.sub (by rw [hla f info]) (List.sublist_append_left _ _) (by rw [← hpr f info]; exact hpre.prime)
    (fun s hs => by rw [hev]; exact hs) (fun x hx => hav f info x hx)
  obtain ⟨-, -, r⟩ := IH f n la f' n1 h' p1
  refine ⟨rfl, fun x hx => hpre.vars x (fv_allVars _ x (liftPred_vars hx)),
    good_agg op hfv hnm hrel hf hev hla hinj info r hpre.letE
      (fun φ hφ => fv_corr hid Vs hinjV hpre.prime hpre.vars hφ) hpre.nodup ?_⟩
  have := hpre.arity _ (List.mem_append_right _ List.mem_cons_self) rfl
  simpa [liftDef] using this

theorem pullList_sem {Vs : Set ν} {E : Set String} {Ar : List (String × Nat)} {k : Nat} (IH : SemAt S N Vs E Ar k) (hinj : EvInj N E) :
    ∀ {fs : List (G ν)} {n : Nat} {lets : List (LetDef ν)} {fs' : List (G ν)} {n' : Nat},
    PullList k [] fs n lets fs' n' → F.hasPrimeL fs = false → (F.letArsL fs).Sublist Ar →
    (lets.map (·.name)).Nodup → (∀ d ∈ lets, d.name ∉ F.freeEvL fs) →
    (∀ d ∈ lets, d.enftype = none → S.voc.ι (N.ev d.name) = d.args.length) → (∀ x ∈ F.allVarsL fs, x ∈ Vs) →
    (∀ d ∈ lets, d.name ∈ E) → (∀ s ∈ F.freeEvL fs, s ∈ E) →
    F.hasPrimeL fs' = false ∧ (∀ x ∈ F.allVarsL fs', x ∈ Vs) ∧ ListGood S N fs fs' lets
  | _, _, _, _, _, .nil _, _, _, _, _, _, _, _, _ => ⟨rfl, fun x hx => by simp [F.allVarsL] at hx, listGood_nil⟩
  | _, _, _, _, _, @PullList.cons _ _ _ _ a rest n n1 n2 la las a' rest' hl ha, hp, hsl, hnd, hap, har, hv, hLE, hFE => by
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    have hnd1 : (la.map (·.name)).Nodup := by rw [List.map_append] at hnd; exact (List.nodup_append.1 hnd).1
    have hnd2 : (las.map (·.name)).Nodup := by rw [List.map_append] at hnd; exact (List.nodup_append.1 hnd).2.1
    have pa : Pre S N Vs E Ar a la :=
      ⟨hp.1, hnd1,
        fun d hd he => hap d (List.mem_append_left _ hd) (by simp only [F.freeEvL]; exact List.mem_append_left _ he),
        fun d hd => har d (List.mem_append_left _ hd),
        fun x hx => hv x (by simp only [F.allVarsL]; exact List.mem_append_left _ hx),
        fun s hs => hFE s (by simp only [F.freeEvL]; exact List.mem_append_left _ hs),
        fun d hd => hLE d (List.mem_append_left _ hd), (List.sublist_append_left _ _).trans hsl⟩
    obtain ⟨q1, v1, r1⟩ := IH a n1 la a' n2 ha pa
    obtain ⟨q2, v2, r2⟩ := pullList_sem IH hinj hl hp.2 ((List.sublist_append_right _ _).trans hsl) hnd2
      (fun d hd he => hap d (List.mem_append_right _ hd) (by simp only [F.freeEvL]; exact List.mem_append_right _ he))
      (fun d hd => har d (List.mem_append_right _ hd))
      (fun x hx => hv x (by simp only [F.allVarsL]; exact List.mem_append_right _ hx))
      (fun d hd => hLE d (List.mem_append_right _ hd))
      (fun s hs => hFE s (by simp only [F.freeEvL]; exact List.mem_append_right _ hs))
    exact ⟨by simp only [F.hasPrimeL, q1, q2]; rfl,
      fun x hx => by simp only [F.allVarsL, List.mem_append] at hx; exact hx.elim (v1 x) (v2 x),
      listGood_cons hinj r1 r2 hnd hap hLE hFE⟩

/-- `until` with an interval the translation cannot take. -/
theorem until_none {Vs : Set ν} {E : Set String} {Ar : List (String × Nat)} {k : Nat} (IH : SemAt S N Vs E Ar k) {s : Side} {itv : Efc.Interval}
    (hI : interval itv = none) {f f2 g1 g2 : G ν} {n n1 n' : Nat} {l1 l2 : List (LetDef ν)} {info : Unit}
    (h1 : PullOk k [] f n l1 g1 n1) (h2 : PullOk k [] f2 n1 l2 g2 n')
    (hpre : Pre S N Vs E Ar (F.mk (.until s itv f f2) info) (l1 ++ l2)) :
    F.hasPrime (dummy (.until s itv g1 g2)) = false ∧ (∀ x ∈ F.allVars (dummy (.until s itv g1 g2)), x ∈ Vs) ∧
      PullGood S N (F.mk (.until s itv f f2) info) (dummy (.until s itv g1 g2)) (l1 ++ l2) := by
  have hp := hpre.prime
  simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
  have p1 : Pre S N Vs E Ar f l1 := hpre.sub (List.sublist_append_left _ _) (List.sublist_append_left _ _) hp.1
    (fun s hs => List.mem_append_left _ hs) (fun x hx => List.mem_append_left _ hx)
  have p2 : Pre S N Vs E Ar f2 l2 := hpre.sub (List.sublist_append_right _ _) (List.sublist_append_right _ _) hp.2
    (fun s hs => List.mem_append_right _ hs) (fun x hx => List.mem_append_right _ hx)
  obtain ⟨q1, v1, -⟩ := IH f n l1 g1 n1 h1 p1
  obtain ⟨q2, v2, -⟩ := IH f2 n1 l2 g2 n' h2 p2
  refine ⟨by simp [dummy, F.hasPrime, Form.hasPrime] at q1 q2 ⊢; exact ⟨q1, q2⟩,
    fun x hx => by
      simp only [dummy, F.allVars, Form.allVars, List.mem_append] at hx; exact hx.elim (v1 x) (v2 x),
    fun φ hφ => ?_⟩
  simp [formula, form, hI] at hφ

theorem hf_of {mk : G ν → Form ν Unit} {op : UFormula S.voc → UFormula S.voc}
    (heq : ∀ x i, formula N (F.mk (mk x) i) = (formula N x).bind fun ψ => some (op ψ)) :
    ∀ x i (φ : UFormula S.voc), formula N (F.mk (mk x) i) = some φ ↔ ∃ ψ, formula N x = some ψ ∧ φ = op ψ := by
  intro x i φ; rw [heq]
  cases formula (S := S) N x <;> simp [eq_comm]

section
variable (hid : ∀ x y : ν, VarLike.ident x = VarLike.ident y → N.var x = N.var y)
  (Vs : Set ν) (hinjV : ∀ x ∈ Vs, ∀ y ∈ Vs, N.var x = N.var y → x = y) {E : Set String} (hinj : EvInj N E)
  {Ar : List (String × Nat)} (hAr : ∀ p ∈ Ar, p.1 ∈ E ∧ S.voc.ι (N.ev p.1) = p.2) (hArd : (Ar.map (·.1)).Nodup)

include hid hinjV hinj hAr hArd in
/-- **`pullLets` keeps the meaning.** -/
theorem pull_sem : ∀ k, SemAt S N Vs E Ar k
  | 0 => by
    intro f n lets g n' h _
    simp [PullOk, pullLetsF, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  | k + 1 => by
    have IH := pull_sem k
    intro f n lets g n' h hpre
    obtain ⟨form0, info⟩ := f
    cases form0 with
    | TT =>
      obtain ⟨rfl, rfl, -⟩ := pull_atom (.inl rfl) h
      exact ⟨hpre.prime, hpre.vars, good_refl _ fun φ hφ => by
        simp only [formula, form, Option.some.injEq] at hφ; subst hφ; simp [UFormula.names]⟩
    | FF =>
      obtain ⟨rfl, rfl, -⟩ := pull_atom (.inr (.inl rfl)) h
      exact ⟨hpre.prime, hpre.vars, good_refl _ fun φ hφ => by
        simp only [formula, form, Option.some.injEq] at hφ; subst hφ; simp [UFormula.bot, UFormula.names]⟩
    | eqConst t c =>
      obtain ⟨rfl, rfl, -⟩ := pull_atom (.inr (.inr ⟨t, c, rfl⟩)) h
      exact ⟨hpre.prime, hpre.vars, good_refl _ fun φ hφ => by
        simp only [formula, form, Option.some.injEq] at hφ; subst hφ; simp [UFormula.names]⟩
    | pred r ts =>
      obtain ⟨rfl, rfl, -⟩ := pull_pred rfl h
      exact ⟨hpre.prime, hpre.vars, good_refl _ fun φ hφ => by
        simp only [formula, form, Option.some.injEq] at hφ; subst hφ
        intro e he; simp only [UFormula.names, Set.mem_singleton_iff] at he; subst he
        exact ⟨r, by simp [F.freeEv, Form.freeEv], rfl⟩⟩
    | pred' _ _ _ => exact absurd hpre.prime (by simp [F.hasPrime, Form.hasPrime])
    | flet' _ _ _ _ _ => exact absurd hpre.prime (by simp [F.hasPrime, Form.hasPrime])
    | agg y op t gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .agg y op t gs x) (.inl ⟨⟨y, op, t, gs, fun _ => rfl⟩, rfl⟩) h
      exact agg_case hid IH hinjV hinj (fun ψ => UFormula.agg [N.var y] (N.agg op) [term N t] (gs.map N.var) ψ)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ hfv h => rel_agg h hfv)
        (hf_of fun x i => by simp only [formula, form, Option.bind_eq_bind])
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun x i z hz => by simp [F.allVars, Form.allVars, hz]) h1 hpre
    | top ys op ts gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .top ys op ts gs x) (.inr ⟨⟨ys, op, ts, gs, fun _ => rfl⟩, rfl⟩) h
      exact agg_case hid IH hinjV hinj (fun ψ => UFormula.agg (ys.map N.var) (N.op op) (terms N ts) (gs.map N.var) ψ)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ hfv h => rel_agg h hfv)
        (hf_of fun x i => by simp only [formula, form, Option.bind_eq_bind])
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun x i z hz => by simp [F.allVars, Form.allVars, hz]) h1 hpre
    | type f ty =>
      have h' := pull_type h
      have p : Pre S N Vs E Ar f lets := hpre.sub (List.Sublist.refl _) (List.Sublist.refl _) hpre.prime
        (fun s hs => hs) (fun x hx => hx)
      obtain ⟨q, v, r⟩ := IH f n lets g n' h' p
      exact ⟨q, v, good_same (mk := fun x => .type x ty) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) info r⟩
    | label s f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .label s x) (.inr (.inr (.inr (.inl ⟨s, fun _ => rfl⟩)))) h
      exact unary_case IH id (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ h => h)
        (fun x i φ => by simp [formula, form]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) h' hpre
    | neg f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .neg x) (.inr (.inr (.inr (.inr fun _ => rfl)))) h
      exact unary_case IH UFormula.neg (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ h => rel_neg h)
        (hf_of fun x i => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) h' hpre
    | next itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .next itv x) (.inl ⟨itv, fun _ => rfl⟩) h
      cases hI : interval itv with
      | none =>
        exact none_case IH (mk := fun x => .next itv x) (fun φ hφ => by simp [formula, form, hI] at hφ) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) h' hpre
      | some I =>
        exact unary_case IH (UFormula.next I) (fun _ => rfl) (fun _ => rfl)
          (fun _ _ _ _ hτ h => rel_next hτ h) (hf_of fun x i => by simp only [formula, form, Option.bind_eq_bind, Option.bind_some, hI]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) h' hpre
    | eventually itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .eventually itv x) (.inr (.inl ⟨itv, fun _ => rfl⟩)) h
      cases hI : interval itv with
      | none =>
        exact none_case IH (mk := fun x => .eventually itv x) (fun φ hφ => by simp [formula, form, hI] at hφ) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) h' hpre
      | some I =>
        exact unary_case IH (UFormula.eventually I) (fun _ => by simp [UFormula.eventually, UFormula.fv])
          (fun _ => by simp [UFormula.eventually, UFormula.names])
          (fun _ _ _ _ hτ h => rel_until hτ rel_top h) (hf_of fun x i => by simp only [formula, form, Option.bind_eq_bind, Option.bind_some, hI]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) h' hpre
    | always itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .always itv x) (.inr (.inr (.inl ⟨itv, fun _ => rfl⟩))) h
      cases hI : interval itv with
      | none =>
        exact none_case IH (mk := fun x => .always itv x) (fun φ hφ => by simp [formula, form, hI] at hφ) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) h' hpre
      | some I =>
        exact unary_case IH (UFormula.alwaysI I)
          (fun _ => by simp [UFormula.alwaysI, UFormula.eventually, UFormula.fv])
          (fun _ => by simp [UFormula.alwaysI, UFormula.eventually, UFormula.names])
          (fun _ _ _ _ hτ h => rel_neg (rel_until hτ rel_top (rel_neg h))) (hf_of fun x i => by simp only [formula, form, Option.bind_eq_bind, Option.bind_some, hI]) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) h' hpre
    | imp s f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ := pull_binary (mk := fun x y => .imp s x y) (.inr ⟨s, fun _ _ => rfl⟩) h
      exact binary_case IH hinj UFormula.imp (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ _ _ _ _ h h' => rel_neg (rel_and h (rel_neg h')))
        (fun x y i φ => by
          simp only [formula, form, Option.bind_eq_bind]
          cases formula (S := S) N x <;> cases formula (S := S) N y <;> simp [eq_comm])
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h1 h2 hpre
    | «until» s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ :=
        pull_binary (mk := fun x y => .until s itv x y) (.inl ⟨s, itv, fun _ _ => rfl⟩) h
      cases hI : interval itv with
      | none =>
        exact until_none IH hI h1 h2 hpre
      | some I =>
        exact binary_case IH hinj (UFormula.until I) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ _ _ _ _ hτ h h' => rel_until hτ h h')
          (fun x y i φ => by
            simp only [formula, form, Option.bind_eq_bind, hI, Option.bind_some]
            cases formula (S := S) N x <;> cases formula (S := S) N y <;> simp [eq_comm])
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h1 h2 hpre
    | prev itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .prev itv x) (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩) h
      cases hI : interval itv with
      | none =>
        exact ⟨rfl, lift_vars IH (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          h1 hpre, fun φ hφ => by simp [formula, form, hI] at hφ⟩
      | some I =>
        exact lift_case hid IH hinjV hinj (UFormula.prev I) (fun _ => rfl) (fun _ => rfl)
          (fun _ _ _ _ hτ h => rel_prev hτ h) (hf_of fun x i => by simp only [formula, form, Option.bind_eq_bind, Option.bind_some, hI]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) h1 hpre
    | once itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .once itv x) (.inr (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      cases hI : interval itv with
      | none =>
        exact ⟨rfl, lift_vars IH (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          h1 hpre, fun φ hφ => by simp [formula, form, hI] at hφ⟩
      | some I =>
        exact lift_case hid IH hinjV hinj (UFormula.once I) (fun _ => by simp [UFormula.once, UFormula.fv])
          (fun _ => by simp [UFormula.once, UFormula.names])
          (fun _ _ _ _ hτ h => rel_since hτ rel_top h) (hf_of fun x i => by simp only [formula, form, Option.bind_eq_bind, Option.bind_some, hI]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) h1 hpre
    | historically itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_lift (mk := fun x => .historically itv x) (.inr (.inr ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      cases hI : interval itv with
      | none =>
        exact ⟨rfl, lift_vars IH (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          h1 hpre, fun φ hφ => by simp [formula, form, hI] at hφ⟩
      | some I =>
        exact lift_case hid IH hinjV hinj (UFormula.historically I)
          (fun _ => by simp [UFormula.historically, UFormula.once, UFormula.fv])
          (fun _ => by simp [UFormula.historically, UFormula.once, UFormula.names])
          (fun _ _ _ _ hτ h => rel_neg (rel_since hτ rel_top (rel_neg h))) (hf_of fun x i => by simp only [formula, form, Option.bind_eq_bind, Option.bind_some, hI]) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) h1 hpre
    | since s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, n2, h1, h2, hs, rfl, rfl, rfl⟩ := pull_since h
      have hp := hpre.prime
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      have p1 : Pre S N Vs E Ar f l1 := hpre.sub (List.sublist_append_left _ _) ((List.sublist_append_left l1 l2).trans (List.sublist_append_left _ _))
        hp.1 (fun s hs => List.mem_append_left _ hs) (fun x hx => List.mem_append_left _ hx)
      have p2 : Pre S N Vs E Ar f2 l2 := hpre.sub (List.sublist_append_right _ _) ((List.sublist_append_right l1 l2).trans (List.sublist_append_left _ _))
        hp.2 (fun s hs => List.mem_append_right _ hs) (fun x hx => List.mem_append_right _ hx)
      obtain ⟨q1, v1, r1⟩ := IH f n l1 g1 n1 h1 p1
      obtain ⟨q2, v2, r2⟩ := IH f2 n1 l2 g2 n2 h2 p2
      refine ⟨rfl, fun x hx => v1 x (fv_allVars g1 x (List.mem_filter.1 (liftPred_vars hx)).1),
        good_since hinj info r1 r2 (fun ψ hψ => fv_corr hid Vs hinjV q1 v1 hψ)
        (fun ψ hψ => fv_corr hid Vs hinjV q2 v2 hψ)
        hs hpre.nodup (fun d hd => hpre.apart d (List.mem_append_left _ hd)) hpre.letE hpre.evE ?_⟩
      have := hpre.arity _ (List.mem_append_right _ List.mem_cons_self) rfl
      simpa [liftDef] using this
    | flet e ty vars a b =>
      have hp := hpre.prime
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      have hlE : ∀ s ∈ lnm (F.mk (.flet e ty vars a b) info), s ∈ E := fun s hs => by
        obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hs; exact (hAr p (hpre.lsub.subset hp')).1
      have hlnd : (lnm (F.mk (.flet e ty vars a b) info)).Nodup := (hpre.lsub.map Prod.fst).nodup hArd
      rw [lnm_flet] at hlE hlnd
      have hlbE : ∀ s ∈ lnm b, s ∈ E := fun s hs => hlE s (List.mem_cons_of_mem _ (List.mem_append_right _ hs))
      have hnb : e ∉ lnm b := fun h => (List.nodup_cons.1 hlnd).1 (List.mem_append_right _ h)
      obtain ⟨la, a', n1, h1, ⟨-, lb, h2, rfl⟩ | ⟨-, hat, hset, he1, he2, hq, hl, b1, lb, hb1, h2, rfl⟩⟩ := pull_flet h
      · have hnd := hpre.nodup
        simp only [List.map_append, List.map_cons] at hnd
        have hnd' := List.nodup_append.1 hnd
        have pa : Pre S N Vs E Ar a la := hpre.sub ((List.sublist_append_left _ _).cons _) (List.sublist_append_left _ _) hp.1
          (fun s hs => List.mem_append_left _ hs) (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))
        have pb : Pre S N Vs E Ar b lb :=
          ⟨hp.2, (List.nodup_cons.1 hnd'.2.1).2,
            fun d hd he => by
              by_cases hde : d.name = e
              · exact (List.nodup_cons.1 hnd'.2.1).1 (by rw [← hde]; exact List.mem_map_of_mem hd)
              · exact hpre.apart d (List.mem_append_right _ (List.mem_cons_of_mem _ hd))
                  (List.mem_append_right _ (List.mem_filter.2 ⟨he, by simpa using hde⟩)),
            fun d hd => hpre.arity d (List.mem_append_right _ (List.mem_cons_of_mem _ hd)),
            fun x hx => hpre.vars x (List.mem_append_right _ hx),
            fun s hs => by
              by_cases hse : s = e
              · subst hse; exact hpre.letE (userDef s ty vars a') (List.mem_append_right _ List.mem_cons_self)
              · exact hpre.evE s (List.mem_append_right _ (List.mem_filter.2 ⟨hs, by simpa using hse⟩)),
            fun d hd => hpre.letE d (List.mem_append_right _ (List.mem_cons_of_mem _ hd)),
            ((List.sublist_append_right _ _).cons _).trans hpre.lsub⟩
        obtain ⟨-, -, ra⟩ := IH a n la a' n1 h1 pa
        obtain ⟨qb, vb, rb⟩ := IH b n1 lb g n' h2 pb
        exact ⟨qb, vb, good_flet hinj info ra rb hpre.nodup hpre.apart hpre.letE hpre.evE hlbE hnb⟩
      · have pa : Pre S N Vs E Ar a la := hpre.sub ((List.sublist_append_left _ _).cons _) (List.sublist_append_left _ _) hp.1
          (fun s hs => List.mem_append_left _ hs) (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))
        obtain ⟨-, va, ra⟩ := IH a n la a' n1 h1 pa
        have hA : ∃ r0 us i0, a' = F.mk (.pred r0 us) i0 ∧ us.all Term.isAtom = true := by
          obtain ⟨fa, i0⟩ := a'
          cases fa <;> simp only [F.isAtomPred, Bool.false_eq_true] at hat
          exact ⟨_, _, _, rfl, hat⟩
        obtain ⟨r0, us, i0, rfl, hus⟩ := hA
        have hfa : F.freeEv (F.mk (.pred r0 us) i0 : G ν) = [r0] := rfl
        have hset' := hset
        simp only [setEq, Bool.and_eq_true] at hset'
        have hfv0 : fv (F.mk (.pred r0 us) i0 : G ν) = setOfList (Term.fvList us) := rfl
        have hux : ∀ x ∈ Term.fvList us, x ∈ vars.map (·.1) := fun x hx =>
          isSub_mem hset'.1 x (by rw [hfv0, mem_setOfList]; exact hx)
        have hxV : ∀ x ∈ vars.map (·.1), x ∈ Vs := fun x hx => va x (fv_allVars _ x (isSub_mem hset'.2 x hx))
        have hr0 : r0 ∈ F.freeEv a ∨ ∃ d ∈ la, d.name = r0 := by
          have := List.all_eq_true.1 hq r0 (by rw [hfa]; exact List.mem_singleton_self _)
          simpa using this
        have hl' : ∀ r ∈ F.letNames b, r ≠ r0 ∧ ∀ d ∈ la, d.name ≠ r := by
          intro r hr
          have := List.any_eq_false.1 hl r hr
          simp only [hfa, Bool.or_eq_true, List.contains_iff_mem, List.mem_singleton, List.any_eq_true, beq_iff_eq,
            not_or, not_exists, not_and] at this
          exact ⟨this.1, fun d hd hdr => this.2 d hd hdr⟩
        have he2' : e ∉ F.letNames b := by simpa using he2
        have hnd := hpre.nodup
        rw [List.map_append] at hnd
        have hnd' := List.nodup_append.1 hnd
        have hr0E : r0 ∈ E := by
          rcases hr0 with h0 | ⟨d, hd, rfl⟩
          · exact hpre.evE r0 (List.mem_append_left _ h0)
          · exact hpre.letE d (List.mem_append_left _ hd)
        obtain ⟨y1, y2, y3, y4⟩ := syn_formula hus hux i0 b hb1 hp.2
        have pb : Pre S N Vs E Ar b1 lb :=
          ⟨y2, hnd'.2.1,
            fun d hd hs => by
              rcases y3 _ hs with ⟨h1', h2'⟩ | h0
              · exact hpre.apart d (List.mem_append_right _ hd)
                  (List.mem_append_right _ (List.mem_filter.2 ⟨h1', by simpa using h2'⟩))
              · subst h0
                rcases hr0 with h0 | ⟨d', hd', hdd⟩
                · exact hpre.apart d (List.mem_append_right _ hd) (List.mem_append_left _ h0)
                · exact hnd'.2.2 _ (List.mem_map_of_mem hd') _ (List.mem_map_of_mem hd) hdd,
            fun d hd => hpre.arity d (List.mem_append_right _ hd),
            fun x hx => hpre.vars x (List.mem_append_right _ (y4 x hx)),
            fun s hs => by
              rcases y3 s hs with ⟨h1', h2'⟩ | rfl
              · exact hpre.evE s (List.mem_append_right _ (List.mem_filter.2 ⟨h1', by simpa using h2'⟩))
              · exact hr0E,
            fun d hd => hpre.letE d (List.mem_append_right _ hd),
            by rw [y1]; exact ((List.sublist_append_right _ _).cons _).trans hpre.lsub⟩
        obtain ⟨qb, vb, rb⟩ := IH b1 n1 lb g n' h2 pb
        have hι : S.voc.ι (N.ev e) = vars.length := (hAr _ (hpre.lsub.subset List.mem_cons_self)).2
        exact ⟨qb, vb, good_inline hinj info ra rb hb1 hus hset
          (fun x hx y hy => hinjV x (hxV x hx) y (hxV y hy)) hι hp.2 he2' hr0 hl' hpre.nodup hpre.apart
          hpre.letE hpre.evE (by rw [lnm_flet]; exact hlE)⟩
    | «exists» x f =>
      rcases pull_exists h with ⟨hx, h1⟩ | ⟨hx, lb, b', n1, h1, rfl, rfl, rfl⟩
      · have p : Pre S N Vs E Ar f lets := hpre.sub (List.Sublist.refl _) (List.Sublist.refl _) hpre.prime
          (fun s hs => hs) (fun y hy => List.mem_cons_of_mem _ hy)
        obtain ⟨q, v, r⟩ := IH f n lets g n' h1 p
        exact ⟨q, v, good_void hid Vs hinjV false info (fun x y => .exists x y)
          (fun x y i φ => by
            simp only [formula, form, Option.bind_eq_bind, quant]
            cases formula (S := S) N y <;> simp [eq_comm])
          rfl rfl hx (hpre.vars x List.mem_cons_self) (fun y hy => hpre.vars y (List.mem_cons_of_mem _ hy)) r⟩
      · have hne : (allExists (F.mk (.exists x f) info)).2 ≠ [] := by simp [allExists]
        have p : Pre S N Vs E Ar (allExists (F.mk (.exists x f) info)).2.getLast! lb := hpre.sub
          (by rw [allExists_inv F.letArs (fun _ _ _ => rfl) _ hne]) (List.sublist_append_left _ _)
          (by rw [allExists_inv F.hasPrime (fun _ _ _ => rfl) _ hne]; exact hpre.prime)
          (fun s hs => by rw [allExists_inv F.freeEv (fun _ _ _ => rfl) _ hne] at hs; exact hs)
          (allExists_vars _ hne)
        obtain ⟨-, -, r⟩ := IH _ n lb b' n1 h1 p
        refine ⟨rfl, fun y hy => hpre.vars y (fv_allVars _ y (liftPred_vars hy)),
          good_exists hinj info r (fun φ hφ => fv_corr hid Vs hinjV hpre.prime hpre.vars hφ) hpre.nodup hpre.letE ?_⟩
        have := hpre.arity _ (List.mem_append_right _ List.mem_cons_self) rfl
        simpa [existsDef] using this
    | «forall» x f =>
      rcases pull_forall h with ⟨hx, h1⟩ | ⟨hx, h1⟩
      · have p : Pre S N Vs E Ar f lets := hpre.sub (List.Sublist.refl _) (List.Sublist.refl _) hpre.prime
          (fun s hs => hs) (fun y hy => List.mem_cons_of_mem _ hy)
        obtain ⟨q, v, r⟩ := IH f n lets g n' h1 p
        exact ⟨q, v, good_void hid Vs hinjV true info (fun x y => .forall x y)
          (fun x y i φ => by
            simp only [formula, form, Option.bind_eq_bind, quant, UFormula.all]
            cases formula (S := S) N y <;> simp [eq_comm])
          rfl rfl hx (hpre.vars x List.mem_cons_self) (fun y hy => hpre.vars y (List.mem_cons_of_mem _ hy)) r⟩
      · have h1' : PullOk k [] (forallForm x f) n lets g n' := h1
        have p : Pre S N Vs E Ar (forallForm x f) lets := hpre.sub
          (by rw [forallForm_inv F.letArs (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info])
          (List.Sublist.refl _)
          (by rw [forallForm_inv F.hasPrime (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info]
              exact hpre.prime)
          (fun s hs => by
            rw [forallForm_inv F.freeEv (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info] at hs
            exact hs)
          (forallForm_vars x f info)
        obtain ⟨q, v, r⟩ := IH _ n lets g n' h1' p
        exact ⟨q, v, good_forall info r⟩
    | and s fs =>
      obtain ⟨fs', hl, rfl⟩ := pull_list (mk := Form.and) (.inl fun _ _ => rfl) h
      obtain ⟨q, v, r⟩ := pullList_sem IH hinj hl hpre.prime hpre.lsub hpre.nodup hpre.apart hpre.arity
        hpre.vars hpre.letE hpre.evE
      exact ⟨q, fun x hx => v x (by simpa [dummy, F.allVars, Form.allVars] using hx), good_and info r⟩
    | or s fs =>
      obtain ⟨fs', hl, rfl⟩ := pull_list (mk := Form.or) (.inr fun _ _ => rfl) h
      obtain ⟨q, v, r⟩ := pullList_sem IH hinj hl hpre.prime hpre.lsub hpre.nodup hpre.apart hpre.arity
        hpre.vars hpre.letE hpre.evE
      exact ⟨q, fun x hx => v x (by simpa [dummy, F.allVars, Form.allVars] using hx), good_or info r⟩

end

end EnfflashVerified.Front
