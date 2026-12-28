/-
  The semantics of the engine (`enfflash/core/src/engine.rs`) as its proofs use it: Algorithm 2 of OneEF
  (`../../trusted/Ef/Algorithm2.lean`), with the obligations kept as duties whose `validate` is given by a number
  (`excuse`) and a condition (`applies`).
  TRANSITIONAL: evaluation (`Interp`, `Eval`, `rows`, the updates of the tables) is `Draft`'s; `mu` and `nu` are still
  written here. This file goes when the engine's proofs are about `Draft.mu` and `Draft.nu`. One difference is known: if a
  `next` obligation is excused, `nu` here inserts a time-point, `Draft.nu` does not.
-/
import EnfflashCore.Eager

namespace EnfflashCore.Ext
open Draft (Vocabulary Program Item Sign SecKind DKind Interpretation Val Tables REv Interp evalList? rows window
  repeatUntilUnchanged)

variable {Voc : Vocabulary}

/-- What a deferred effect requires: the event, whether to cause or suppress it, its
    excuse, and the valuation to evaluate the excuse with. -/
structure Duty (Voc : Vocabulary) where
  event : REv Voc
  sign : Sign
  excuse : ℕ
  val : Val Voc

/-- The duties of an enforcer, with the time or the number of the time-point when they are
    due. -/
abbrev Duties (Voc : Vocabulary) := Set (Duty Voc × (DKind × ℕ))

/-- The state of an enforcer. -/
structure XState (Voc : Vocabulary) where
  T : Tables Voc
  Ω : Duties Voc

/-- A time-point of the output: whether it is inserted, its number, and its time. -/
abbrev Place := Bool × ℕ × ℕ

/-- An EF program whose rules have excuses. -/
structure XProgram (Voc : Vocabulary) where
  prog : Program Voc.toNames
  /-- The excuse of the deferred effects of a rule. -/
  excuse : Item Voc.toNames → ℕ
  /-- Whether an excuse applies, given the rows of the tables and a valuation. -/
  applies : ℕ → Interpretation Voc → Val Voc → Prop
  /-- The relations that never change, such as comparisons: excuses read them as well as
      the tables. -/
  fixed : Voc.ℰ → Set (List Voc.𝔻)
  /-- The rows that the engine's caller adds to a time-point of the output, inserted ones
      included (`_tp(n)`): the semantics does not read them. -/
  outTp : Place → Set (REv Voc) := fun _ => ∅

variable (P : XProgram Voc)

/-- The duties, caused and suppressed events so far. -/
abbrev Acts (Voc : Vocabulary) := Duties Voc × Set (REv Voc) × Set (REv Voc)

/-- An effect takes place. -/
def happen (α : Sign) (A : Set (REv Voc)) (x : Acts Voc) : Acts Voc :=
  match α with
  | .plus => (x.1, x.2.1 ∪ A, x.2.2)
  | .minus => (x.1, x.2.1, x.2.2 ∪ A)

/-- `Update(r, Ω, 𝒮, σ)`.  `last`: no other time-point has this time; `len = |σ|`. -/
def Update (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (r : Item Voc.toNames)
    (x : Acts Voc) : Acts Voc :=
  match r with
  | .rule _ α p ts delay next c _ =>
    let V := c.sem (Interp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅
    let A : Set (REv Voc) := {e | ∃ v ∈ V, ∃ a, evalList? v ts = some a ∧ e = (p, a)}
    let duties : Set (Duty Voc) :=
      {o | ∃ v ∈ V, ∃ a, evalList? v ts = some a ∧ o = ⟨(p, a), α, P.excuse r, v⟩}
    match delay, next with
    | some N, _ =>
      if last = true ∧ N = 0 then happen α A x
      else (x.1 ∪ {o | ∃ d ∈ duties, o = (d, (.ts, τ + N))}, x.2)
    | none, some N => (x.1 ∪ {o | ∃ d ∈ duties, o = (d, (.tp, len + N))}, x.2)
    | none, none => happen α A x
  | _ => x

/-- `for all rule r ∈ s: (Ω, C, S) ← Update(r, Ω, 𝒮, σ)`. -/
def pass (last : Bool) (len : ℕ) (rs : List (Item Voc.toNames)) (T : Tables Voc) (τ : ℕ)
    (D : Set (REv Voc)) (x : Acts Voc) : Acts Voc :=
  rs.foldl (fun x r => Update P last len T τ D r x) x

/-- `repeat … until (Ω, C, S) unchanged or s is once`. -/
noncomputable def runSection (last : Bool) (len : ℕ) (s : SecKind × List (Item Voc.toNames))
    (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (x : Acts Voc) : Option (Acts Voc) :=
  match s.1 with
  | .once => some (pass P last len s.2 T τ D x)
  | .fixpoint => repeatUntilUnchanged (pass P last len s.2 T τ D) x

noncomputable def runSections (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ)
    (D : Set (REv Voc)) : List (SecKind × List (Item Voc.toNames)) → Acts Voc → Option (Acts Voc)
  | [], x => some x
  | s :: ss, x => (runSection P last len s T τ D x).bind (runSections last len T τ D ss)

/-- The tables after a time-point, as in `Draft.Saturate` (what `T^○` was does not matter). -/
def commit (T : Tables Voc) (τ : ℕ) (D C S : Set (REv Voc)) : Tables Voc :=
  let T := P.prog.items.foldl (updTable P.prog τ D C S) T
  P.prog.items.foldl (putLagged (P.prog.items.foldl (updNext P.prog τ D C S T) fun _ => ∅)) T

/-- `Saturate`, when the duties `O` are required. -/
noncomputable def Saturate (last : Bool) (len : ℕ) (T : Tables Voc) (Ω : Duties Voc) (τ : ℕ)
    (D : Set (REv Voc)) (O : Set (Duty Voc)) :
    Option (XState Voc × Set (REv Voc) × Set (REv Voc)) :=
  (runSections P last len T τ D (Draft.sections P.prog.items none)
    (Ω, {e | ∃ o ∈ O, o.sign = .plus ∧ o.event = e}, {e | ∃ o ∈ O, o.sign = .minus ∧ o.event = e})).map
    fun x => (⟨commit P T τ D x.2.1 x.2.2, x.1⟩, x.2)

/-- The tables at the time `τ`, before the events of the time-point, and the relations that
    never change. -/
def tablesAt (T : Tables Voc) (τ : ℕ) : Interpretation Voc := fun p =>
  {r | (∃ ℓ cols w a r', Item.table ℓ false p cols w a r' ∈ P.prog.items ∧
    r ∈ window (T p) τ w) ∨ r ∈ P.fixed p}

/-- The duties due at `k` that are not excused at `τ`. -/
def required (s : XState Voc) (τ : ℕ) (k : DKind × ℕ) : Set (Duty Voc) :=
  {o | (o, k) ∈ s.Ω ∧ ¬ P.applies o.excuse (tablesAt P s.T τ) o.val}

/-- `μ`: the new state, and the events caused and suppressed, after a time-point with the
    events `D` at `τ`.  There have been `len` time-points. -/
noncomputable def mu (s : XState Voc) (len τ : ℕ) (D : Set (REv Voc)) :
    Option (XState Voc × Set (REv Voc) × Set (REv Voc)) :=
  Saturate P false len s.T s.Ω τ D (required P s τ (.tp, len))

/-- `ν`: no time-point is inserted if no effect is required at the end of `τ`, nor due at
    the next time-point.  Otherwise, it has the events `D` and those caused. -/
noncomputable def nu (s : XState Voc) (len τ : ℕ) (D : Set (REv Voc)) :
    Option (XState Voc × Option (Set (REv Voc) × Set (REv Voc))) :=
  open Classical in
  if required P s τ (.ts, τ) = ∅ ∧ {o | (o, (DKind.tp, len)) ∈ s.Ω} = ∅ then some (s, none)
  else (Saturate P true len s.T s.Ω τ D
    (required P s τ (.ts, τ) ∪ required P s τ (.tp, len))).map fun x => (x.1, some x.2)

/-! ### Passes and sections -/

/-- Acts only grow. -/
def Grows (x y : Acts Voc) : Prop := x.1 ⊆ y.1 ∧ x.2.1 ⊆ y.2.1 ∧ x.2.2 ⊆ y.2.2

theorem Grows.refl (x : Acts Voc) : Grows x x := ⟨subset_rfl, subset_rfl, subset_rfl⟩
theorem Grows.trans {x y z : Acts Voc} (h : Grows x y) (h' : Grows y z) : Grows x z :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem happen_grows (α : Sign) (A : Set (REv Voc)) (x : Acts Voc) : Grows x (happen α A x) := by
  cases α
  · exact ⟨subset_rfl, Set.subset_union_left, subset_rfl⟩
  · exact ⟨subset_rfl, subset_rfl, Set.subset_union_left⟩

theorem update_grows (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (r : Item Voc.toNames) (x : Acts Voc) : Grows x (Update P last len T τ D r x) := by
  cases r with
  | rule ℓ α p ts delay next c φ =>
    cases delay with
    | some N =>
      simp only [Update]
      split_ifs
      · exact happen_grows _ _ _
      · exact ⟨Set.subset_union_left, subset_rfl, subset_rfl⟩
    | none =>
      cases next with
      | some N => exact ⟨Set.subset_union_left, subset_rfl, subset_rfl⟩
      | none => exact happen_grows _ _ _
  | table => exact Grows.refl _
  | let_ => exact Grows.refl _
  | agg => exact Grows.refl _
  | sec => exact Grows.refl _

theorem pass_grows (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) :
    ∀ (rs : List (Item Voc.toNames)) (x : Acts Voc), Grows x (pass P last len rs T τ D x)
  | [], x => Grows.refl x
  | r :: rs, x => (update_grows P last len T τ D r x).trans (pass_grows last len T τ D rs _)

/-- If a rule leaves the events unchanged, what it does does not depend on the duties, and
    doing it again changes nothing. -/
theorem update_duties (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (r : Item Voc.toNames) : ∀ (E : Set (REv Voc) × Set (REv Voc)), ∃ (N : Duties Voc) (E' : _),
      ∀ Ω, Update P last len T τ D r (Ω, E) = (Ω ∪ N, E') := by
  rintro ⟨C, S⟩
  cases r with
  | rule ℓ α p ts delay next c φ =>
    cases delay with
    | some N =>
      simp only [Update]
      split_ifs
      · cases α
        · exact ⟨∅, _, fun Ω => by simp only [happen, Set.union_empty]; rfl⟩
        · exact ⟨∅, _, fun Ω => by simp only [happen, Set.union_empty]; rfl⟩
      · exact ⟨_, _, fun Ω => rfl⟩
    | none =>
      cases next with
      | some N =>
        simp only [Update]
        exact ⟨_, _, fun Ω => rfl⟩
      | none =>
        cases α
        · exact ⟨∅, _, fun Ω => by simp only [Update, happen, Set.union_empty]; rfl⟩
        · exact ⟨∅, _, fun Ω => by simp only [Update, happen, Set.union_empty]; rfl⟩
  | table => exact ⟨∅, _, fun Ω => by simp only [Update, Set.union_empty]; rfl⟩
  | let_ => exact ⟨∅, _, fun Ω => by simp only [Update, Set.union_empty]; rfl⟩
  | agg => exact ⟨∅, _, fun Ω => by simp only [Update, Set.union_empty]; rfl⟩
  | sec => exact ⟨∅, _, fun Ω => by simp only [Update, Set.union_empty]; rfl⟩

theorem pass_duties (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) :
    ∀ (rs : List (Item Voc.toNames)) (E : Set (REv Voc) × Set (REv Voc)),
      ∃ (N : Duties Voc) (E' : _), ∀ Ω, pass P last len rs T τ D (Ω, E) = (Ω ∪ N, E')
  | [], E => ⟨∅, E, fun Ω => by simp [pass]⟩
  | r :: rs, E => by
    obtain ⟨N₁, E₁, h₁⟩ := update_duties P last len T τ D r E
    obtain ⟨N₂, E₂, h₂⟩ := pass_duties last len T τ D rs E₁
    refine ⟨N₁ ∪ N₂, E₂, fun Ω => ?_⟩
    show pass P last len rs T τ D (Update P last len T τ D r (Ω, E)) = _
    rw [h₁, h₂, Set.union_assoc]

/-- A pass that leaves the events unchanged cannot change anything the next time. -/
theorem pass_stable (last : Bool) (len : ℕ) (rs : List (Item Voc.toNames)) (T : Tables Voc) (τ : ℕ)
    (D : Set (REv Voc)) (x : Acts Voc) (h : (pass P last len rs T τ D x).2 = x.2) :
    pass P last len rs T τ D (pass P last len rs T τ D x) = pass P last len rs T τ D x := by
  obtain ⟨Ω, E⟩ := x
  obtain ⟨N, E', hN⟩ := pass_duties P last len T τ D rs E
  rw [hN] at h ⊢
  have h : E' = E := h
  subst h
  rw [hN, Set.union_assoc, Set.union_self]

theorem repeat_inv {α : Type} {f : α → α} (inv : α → Prop) (hf : ∀ x, inv x → inv (f x)) {x y : α}
    (hx : inv x) (h : repeatUntilUnchanged f x = some y) : inv y := by
  classical
  have hi : ∀ k, inv (f^[k] x) := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  unfold repeatUntilUnchanged at h
  split_ifs at h with hk
  rw [← Option.some.inj h]; exact hi _

theorem sectionsAux_mem : ∀ (its : List (Item Voc.toNames)) (g : Option (SecKind × List (Item Voc.toNames))),
    ∀ s ∈ Draft.sections its g, ∀ r ∈ s.2, r ∈ its ∨ ∃ g' ∈ g, r ∈ g'.2
  | [], none => by simp [Draft.sections]
  | [], some g => by
    intro s hs r hr
    simp only [Draft.sections, List.mem_singleton] at hs
    subst hs; exact Or.inr ⟨s, rfl, hr⟩
  | it :: its, g => by
    intro s hs r hr
    have step : ∀ g', s ∈ Draft.sections its g' → (∀ g₀ ∈ g', ∀ r ∈ g₀.2, r ∈ it :: its ∨ ∃ g' ∈ g, r ∈ g'.2) →
        r ∈ it :: its ∨ ∃ g' ∈ g, r ∈ g'.2 := by
      intro g' hs' hg'
      rcases sectionsAux_mem its g' s hs' r hr with h | ⟨g₀, hg₀, h⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact hg' g₀ hg₀ r h
    have same : ∀ g₀ ∈ g, ∀ r ∈ g₀.2, r ∈ it :: its ∨ ∃ g' ∈ g, r ∈ g'.2 :=
      fun g₀ h₀ r hr => Or.inr ⟨g₀, h₀, hr⟩
    cases it with
    | sec k =>
      cases g with
      | none =>
        refine step (some (k, [])) (by simpa [Draft.sections] using hs) ?_
        rintro g₀ h₀ r hr; cases h₀; cases hr
      | some g =>
        simp only [Draft.sections, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact Or.inr ⟨s, rfl, hr⟩
        · refine step (some (k, [])) hs ?_
          rintro g₀ h₀ r hr; cases h₀; cases hr
    | rule ℓ α p ts d n c φ =>
      refine step (g.map fun g => (g.1, g.2 ++ [.rule ℓ α p ts d n c φ])) (by simpa [Draft.sections, Draft.Item.isRule] using hs) ?_
      rintro g₀ h₀ r hr
      obtain ⟨g₁, h₁, rfl⟩ := Option.mem_map.1 h₀
      rcases List.mem_append.1 hr with h | h
      · exact Or.inr ⟨g₁, h₁, h⟩
      · rw [List.mem_singleton] at h; subst h; exact Or.inl (by simp)
    | table => exact step g (by simpa [Draft.sections, Draft.Item.isRule] using hs) same
    | let_ => exact step g (by simpa [Draft.sections, Draft.Item.isRule] using hs) same
    | agg => exact step g (by simpa [Draft.sections, Draft.Item.isRule] using hs) same

end EnfflashCore.Ext
