/-
  Local soundness of the enforcement rules for MFOTL with until: the paper's Figure 5
  (`../paper/Paper/Proof/RwSound.lean`), with the rules of the compiler (`Efc/Enforce.lean`).
  A clause is a trigger and one effect: an event caused (`+`) or suppressed (`−`) now, at the
  time `τᵢ + b` (`ev`), or `n` time-points later (`nexts`). A deferred effect has an excuse `ξ`,
  the formula that it serves: the effect is not needed if `ξ` holds already. The time-point at
  a time `t` is `dl t`, and `next` with one step brings the next time-point at most one time
  unit later. If every clause of an alternative is satisfied (`SatRel`), the formula holds
  (mode `C`) or fails (mode `S`).
-/
import Proof.Logic.Subst

namespace EnfflashVerified.Logic
open Paper

variable {Voc : Vocabulary}

inductive Mode | C | S
  deriving DecidableEq

def Mode.flip : Mode → Mode | .C => .S | .S => .C

/-- The event `e(ts)` is (`+`) or is not (`−`) at the time-point `j`. -/
def Signed (α : Sign) (e : Voc.ℰ) (ts : List (Term Voc)) (S : Str Voc.toSignature) (w : Val Voc)
    (j : ℕ) : Prop :=
  match α with
  | .plus => (UFormula.pred e ts).sat S w j
  | .minus => ¬ (UFormula.pred e ts).sat S w j

inductive LEff (Voc : Vocabulary) where
  | now (α : Sign) (e : Voc.ℰ) (ts : List (Term Voc))
  | ev (α : Sign) (b : ℕ) (e : Voc.ℰ) (ts : List (Term Voc)) (ξ : UFormula Voc)
  | nexts (α : Sign) (n : ℕ) (e : Voc.ℰ) (ts : List (Term Voc)) (ξ : UFormula Voc)

def LEff.args : LEff Voc → List (Term Voc)
  | .now _ _ ts | .ev _ _ _ ts _ | .nexts _ _ _ ts _ => ts

/-- The effect holds for `w` at `i`. -/
def LEff.Holds (S : Str Voc.toSignature) (dl : ℕ → ℕ) (w : Val Voc) (i : ℕ) : LEff Voc → Prop
  | .now α e ts => Signed α e ts S w i
  | .ev α b e ts ξ => ξ.sat S w i ∨
      (i ≤ dl (S.τ i + b) ∧ S.τ (dl (S.τ i + b)) = S.τ i + b ∧ Signed α e ts S w (dl (S.τ i + b)))
  | .nexts α n e ts ξ => (n = 1 → S.τ (i + 1) ≤ S.τ i + 1) ∧ (ξ.sat S w i ∨ Signed α e ts S w (i + n))

structure LClause (Voc : Vocabulary) where
  trig : UFormula Voc
  eff : LEff Voc

def LClause.vars (c : LClause Voc) : Set Voc.𝕍 := c.trig.fv ∪ Term.varsList c.eff.args

/-- `Θ` depends only on the variables `G`. -/
def DepOn (Θ : Val Voc → Prop) (G : Set Voc.𝕍) : Prop :=
  ∀ w w' : Val Voc, (∀ y ∈ G, w y = w' y) → (Θ w ↔ Θ w')

/-- The clause `c` is satisfied at `i` under the side condition `Θ`. -/
def SatRel (S : Str Voc.toSignature) (dl : ℕ → ℕ) (Θ : Val Voc → Prop) (c : LClause Voc) (i : ℕ) :
    Prop :=
  ∀ w : Val Voc, w.Covers c.vars → Θ w → c.trig.sat S w i → c.eff.Holds S dl w i

/-- No variable is bound twice, or bound where it is free in an enclosing formula, or in `G`. -/
def Clean : UFormula Voc → Set Voc.𝕍 → Prop
  | .neg φ, G => Clean φ (G ∪ φ.fv)
  | .and φ ψ, G => Clean φ (G ∪ φ.fv ∪ ψ.fv) ∧ Clean ψ (G ∪ φ.fv ∪ ψ.fv)
  | .ex x φ, G => x ∉ G ∧ Clean φ (G ∪ {x} ∪ φ.fv)
  | .next _ φ, G => Clean φ (G ∪ φ.fv)
  | .prev _ φ, G => Clean φ (G ∪ φ.fv)
  | .since _ φ ψ, G => Clean φ (G ∪ φ.fv ∪ ψ.fv) ∧ Clean ψ (G ∪ φ.fv ∪ ψ.fv)
  | .«until» _ φ ψ, G => Clean φ (G ∪ φ.fv ∪ ψ.fv) ∧ Clean ψ (G ∪ φ.fv ∪ ψ.fv)
  | _, _ => True

theorem Clean.mono : ∀ (φ : UFormula Voc) {G G' : Set Voc.𝕍}, Clean φ G → G' ⊆ G → Clean φ G'
  | .top, _, _, _, _ => trivial
  | .pred _ _, _, _, _, _ => trivial
  | .eq _ _, _, _, _, _ => trivial
  | .letin _ _ _ _, _, _, _, _ => trivial
  | .agg _ _ _ _ _, _, _, _, _ => trivial
  | .neg φ, _, _, h, hs => Clean.mono φ h (Set.union_subset_union_left _ hs)
  | .next _ φ, _, _, h, hs => Clean.mono φ h (Set.union_subset_union_left _ hs)
  | .prev _ φ, _, _, h, hs => Clean.mono φ h (Set.union_subset_union_left _ hs)
  | .ex _ φ, _, _, ⟨hx, h⟩, hs =>
    ⟨fun h' => hx (hs h'), Clean.mono φ h
      (Set.union_subset_union_left _ (Set.union_subset_union_left _ hs))⟩
  | .and φ ψ, _, _, ⟨h1, h2⟩, hs =>
    ⟨Clean.mono φ h1 (Set.union_subset_union_left _ (Set.union_subset_union_left _ hs)),
      Clean.mono ψ h2 (Set.union_subset_union_left _ (Set.union_subset_union_left _ hs))⟩
  | .since _ φ ψ, _, _, ⟨h1, h2⟩, hs =>
    ⟨Clean.mono φ h1 (Set.union_subset_union_left _ (Set.union_subset_union_left _ hs)),
      Clean.mono ψ h2 (Set.union_subset_union_left _ (Set.union_subset_union_left _ hs))⟩
  | .«until» _ φ ψ, _, _, ⟨h1, h2⟩, hs =>
    ⟨Clean.mono φ h1 (Set.union_subset_union_left _ (Set.union_subset_union_left _ hs)),
      Clean.mono ψ h2 (Set.union_subset_union_left _ (Set.union_subset_union_left _ hs))⟩

theorem covers_mono {v : Val Voc} {X Y : Set Voc.𝕍} (h : v.Covers X) (hY : Y ⊆ X) : v.Covers Y :=
  fun x hx => h x (hY hx)

/-- `v`, with `d₀` where it is undefined. -/
def extV (v : Val Voc) (d₀ : Voc.𝔻) : Val Voc := fun y => (v y).or (some d₀)

theorem extV_covers (v : Val Voc) (d₀ : Voc.𝔻) (X : Set Voc.𝕍) : (extV v d₀).Covers X := by
  intro x _; cases h : v x <;> simp [extV, h]

theorem extV_agree {v : Val Voc} (d₀ : Voc.𝔻) {X : Set Voc.𝕍} (h : v.Covers X) :
    ∀ y ∈ X, extV v d₀ y = v y := by
  intro y hy
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h y hy)
  simp [extV, ha]

theorem depOn_agree {Θ : Val Voc → Prop} {G : Set Voc.𝕍} (hdep : DepOn Θ G) (v : Val Voc)
    (F : Set Voc.𝕍) : DepOn (fun w => Θ w ∧ ∀ y ∈ F, w y = v y) (G ∪ F) := by
  intro w w' hw
  have h1 := hdep w w' fun y hy => hw y (.inl hy)
  constructor
  · rintro ⟨a, b⟩; exact ⟨h1.1 a, fun y hy => (hw y (.inr hy)).symm.trans (b y hy)⟩
  · rintro ⟨a, b⟩; exact ⟨h1.2 a, fun y hy => (hw y (.inr hy)).trans (b y hy)⟩

theorem depOn_upd {Θ : Val Voc → Prop} {G : Set Voc.𝕍} (hdep : DepOn Θ G) {x : Voc.𝕍} (hx : x ∉ G)
    (v : Val Voc) (d : Voc.𝔻) (h : Θ v) : Θ (v.upd x d) := by
  refine (hdep _ _ fun y hy => ?_).1 h
  rw [Val.upd_ne _ _ (by rintro rfl; exact hx hy)]

theorem covers_upd {v : Val Voc} {X : Set Voc.𝕍} (x : Voc.𝕍) (d : Voc.𝔻) (h : v.Covers (X \ {x})) :
    (v.upd x d).Covers X := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp [Val.upd]
  · rw [Val.upd_ne _ _ hyx]; exact h y ⟨hy, hyx⟩

/-! ## Alternatives -/

abbrev CSet (Voc : Vocabulary) := Set (Set (LClause Voc))

/-- Both alternatives at once. -/
def tensor (𝒞₁ 𝒞₂ : CSet Voc) : CSet Voc := {C | ∃ C₁ ∈ 𝒞₁, ∃ C₂ ∈ 𝒞₂, C = C₁ ∪ C₂}

/-- The clauses, with the filter `χ` added to their triggers. -/
def filt (χ : UFormula Voc) (𝒞 : CSet Voc) : CSet Voc :=
  {C' | ∃ C ∈ 𝒞, C' = (fun c => (⟨.and c.trig χ, c.eff⟩ : LClause Voc)) '' C}

/-- The clauses take effect now, whatever the trigger. -/
def Uncond (C : Set (LClause Voc)) : Prop :=
  ∀ c ∈ C, c.trig = .top ∧ ∃ α e ts, c.eff = .now α e ts

def deferEv (b : ℕ) (ξ : UFormula Voc) (c : LClause Voc) : LClause Voc :=
  ⟨.top, match c.eff with | .now α e ts => .ev α b e ts ξ | eff => eff⟩

def deferNx (n : ℕ) (ξ : UFormula Voc) (c : LClause Voc) : LClause Voc :=
  ⟨.top, match c.eff with | .now α e ts => .nexts α n e ts ξ | eff => eff⟩

/-- `○_{I₁} … ○_{Iₙ} φ`. -/
def nextsL : List Interval → UFormula Voc → UFormula Voc
  | [], φ => φ
  | I :: Is, φ => .next I (nextsL Is φ)

theorem fv_nextsL (φ : UFormula Voc) : ∀ Is, (nextsL Is φ).fv = φ.fv
  | [] => rfl
  | _ :: Is => fv_nextsL φ Is

theorem sat_nextsL_imp (S : Str Voc.toSignature) (φ : UFormula Voc) (v : Val Voc) :
    ∀ Is i, (nextsL Is φ).sat S v i → φ.sat S v (i + Is.length)
  | [], i, h => h
  | _ :: Is, i, h => by
    have := sat_nextsL_imp S φ v Is (i + 1) h.1
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem sat_nextsL_full (S : Str Voc.toSignature) (φ : UFormula Voc) (v : Val Voc) :
    ∀ Is, (∀ I ∈ Is, ∀ k : ℕ, k ∈ I) → ∀ i, φ.sat S v (i + Is.length) → (nextsL Is φ).sat S v i
  | [], _, i, h => h
  | I :: Is, hU, i, h =>
    ⟨sat_nextsL_full S φ v Is (fun J hJ => hU J (List.mem_cons_of_mem _ hJ)) (i + 1)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using h), hU I List.mem_cons_self _⟩

theorem clean_nextsL (φ : UFormula Voc) : ∀ (Is : List Interval) (G : Set Voc.𝕍), Is ≠ [] →
    Clean (nextsL Is φ) G → Clean φ (G ∪ φ.fv)
  | [], _, h, _ => absurd rfl h
  | [_], _, _, h => by simpa [nextsL, Clean] using h
  | _ :: J :: Is, G, _, h => by
    have := clean_nextsL φ (J :: Is) (G ∪ φ.fv) (by simp) (by
      simp only [nextsL, Clean, fv_nextsL, UFormula.fv] at h ⊢; exact h)
    exact this.mono φ (by intro y hy; rcases hy with hy | hy <;> simp_all)

/-! ## Substitution in clauses -/

def LEff.subst (x : Voc.𝕍) (d : Voc.𝔻) : LEff Voc → Option (LEff Voc)
  | .now α e ts => some (.now α e (Term.substList d x ts))
  | .ev α b e ts ξ => (ξ.substC x d).map (.ev α b e (Term.substList d x ts))
  | .nexts α n e ts ξ => (ξ.substC x d).map (.nexts α n e (Term.substList d x ts))

def LClause.subst (x : Voc.𝕍) (d : Voc.𝔻) (c : LClause Voc) : Option (LClause Voc) := do
  pure ⟨← c.trig.substC x d, ← c.eff.subst x d⟩

theorem signed_subst (α : Sign) (e : Voc.ℰ) (ts : List (Term Voc)) (x : Voc.𝕍) (d : Voc.𝔻)
    (S : Str Voc.toSignature) (w : Val Voc) (j : ℕ) :
    Signed α e (Term.substList d x ts) S w j ↔ Signed α e ts S (w.upd x d) j := by
  cases α <;> simp only [Signed, UFormula.sat, Term.evalList_subst]

theorem LEff.subst_spec {x : Voc.𝕍} {d : Voc.𝔻} {ε ε' : LEff Voc} (h : ε.subst x d = some ε') :
    Term.varsList ε'.args ⊆ Term.varsList ε.args ∧
      ∀ S dl w i, ε'.Holds S dl w i ↔ ε.Holds S dl (w.upd x d) i := by
  cases ε with
  | now α e ts =>
    cases h
    exact ⟨by simp [LEff.args, Term.varsList_subst], fun S dl w i => signed_subst α e ts x d S w i⟩
  | ev α b e ts ξ =>
    simp only [LEff.subst, Option.map_eq_some_iff] at h
    obtain ⟨ξ', hξ, rfl⟩ := h
    obtain ⟨_, hs⟩ := substC_spec x d ξ ξ' hξ
    refine ⟨by simp [LEff.args, Term.varsList_subst], fun S dl w i => ?_⟩
    simp only [LEff.Holds, hs, signed_subst]
  | nexts α n e ts ξ =>
    simp only [LEff.subst, Option.map_eq_some_iff] at h
    obtain ⟨ξ', hξ, rfl⟩ := h
    obtain ⟨_, hs⟩ := substC_spec x d ξ ξ' hξ
    refine ⟨by simp [LEff.args, Term.varsList_subst], fun S dl w i => ?_⟩
    simp only [LEff.Holds, hs, signed_subst]

theorem LClause.subst_spec {x : Voc.𝕍} {d : Voc.𝔻} {c c' : LClause Voc} (h : c.subst x d = some c') :
    c'.vars ⊆ c.vars ∧ (∀ S w i, c'.trig.sat S w i ↔ c.trig.sat S (w.upd x d) i) ∧
      ∀ S dl w i, c'.eff.Holds S dl w i ↔ c.eff.Holds S dl (w.upd x d) i := by
  simp only [LClause.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨t, ht, e, he, rfl⟩ := h
  obtain ⟨hf, hs⟩ := substC_spec x d _ _ ht
  obtain ⟨ha, hh⟩ := LEff.subst_spec he
  refine ⟨?_, hs, hh⟩
  simp only [LClause.vars, hf]
  exact Set.union_subset_union Set.sdiff_subset ha

/-- The clauses with `d` for `x`. -/
def substSet (x : Voc.𝕍) (d : Voc.𝔻) (𝒞 : CSet Voc) : CSet Voc :=
  {C' | ∃ C ∈ 𝒞, C' = (fun c => (c.subst x d).getD c) '' C}

end EnfflashVerified.Logic
