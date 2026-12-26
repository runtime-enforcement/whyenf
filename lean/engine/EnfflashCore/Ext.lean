/-
  SPECIFICATION of the engine (`enfflash/core/src/engine.rs`): the semantics of EF
  (`Paper.EFSemantics`, Algorithm 2) with five additions.

  * A deferred effect can be a suppression.
  * It can have an *excuse*: a condition on the tables under which it is not required when
    it is due.
  * `delay 0` takes effect at once in `ν`, after which no time-point has the same time.
  * `ν` can be given events, such as the number of the time-point.
  * A filter let contains the rows for which its clause holds for some extension of the
    valuation of its parameters (`XSem.lean`).

  Without them, `mu` and `nu` are those of the paper: `mu_eq_paper`, `nu_eq_paper`.
-/
import EnfflashCore.XSem

namespace EnfflashCore.Ext
open Paper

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
  prog : Program Voc
  /-- The excuse of the deferred effects of a rule. -/
  excuse : Item Voc → ℕ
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
def Update (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (r : Item Voc)
    (x : Acts Voc) : Acts Voc :=
  match r with
  | .rule _ α p ts delay next c =>
    let V := c.sem (XInterp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩)
    let A : Set (REv Voc) := {e | ∃ v ∈ V, ∃ a, Term.evalList v ts = some a ∧ e = (p, a)}
    let duties : Set (Duty Voc) :=
      {o | ∃ v ∈ V, ∃ a, Term.evalList v ts = some a ∧ o = ⟨(p, a), α, P.excuse r, v⟩}
    match delay, next with
    | some N, _ =>
      if last = true ∧ N = 0 then happen α A x
      else (x.1 ∪ {o | ∃ d ∈ duties, o = (d, (.ts, τ + N))}, x.2)
    | none, some N => (x.1 ∪ {o | ∃ d ∈ duties, o = (d, (.tp, len + N))}, x.2)
    | none, none => happen α A x
  | _ => x

/-- `for all rule r ∈ s: (Ω, C, S) ← Update(r, Ω, 𝒮, σ)`. -/
def pass (last : Bool) (len : ℕ) (rs : List (Item Voc)) (T : Tables Voc) (τ : ℕ)
    (D : Set (REv Voc)) (x : Acts Voc) : Acts Voc :=
  rs.foldl (fun x r => Update P last len T τ D r x) x

/-- `repeat … until (Ω, C, S) unchanged or s is once`. -/
noncomputable def runSection (last : Bool) (len : ℕ) (s : SecKind × List (Item Voc))
    (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (x : Acts Voc) : Option (Acts Voc) :=
  match s.1 with
  | .once => some (pass P last len s.2 T τ D x)
  | .fixpoint => repeatUntilUnchanged (pass P last len s.2 T τ D) x

noncomputable def runSections (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ)
    (D : Set (REv Voc)) : List (SecKind × List (Item Voc)) → Acts Voc → Option (Acts Voc)
  | [], x => some x
  | s :: ss, x => (runSection P last len s T τ D x).bind (runSections last len T τ D ss)

/-- The tables after a time-point. -/
def commit (T : Tables Voc) (τ : ℕ) (D C S : Set (REv Voc)) : Tables Voc :=
  let T := P.prog.items.foldl (XupdTable P.prog τ D C S) T
  (P.prog.items.foldl (XupdLagged P.prog τ D C S T) (T, T)).1

/-- `Saturate`, when the duties `O` are required. -/
noncomputable def Saturate (last : Bool) (len : ℕ) (T : Tables Voc) (Ω : Duties Voc) (τ : ℕ)
    (D : Set (REv Voc)) (O : Set (Duty Voc)) :
    Option (XState Voc × Set (REv Voc) × Set (REv Voc)) :=
  (runSections P last len T τ D P.prog.sections
    (Ω, {e | ∃ o ∈ O, o.sign = .plus ∧ o.event = e}, {e | ∃ o ∈ O, o.sign = .minus ∧ o.event = e})).map
    fun x => (⟨commit P T τ D x.2.1 x.2.2, x.1⟩, x.2)

/-- The tables at the time `τ`, before the events of the time-point, and the relations that
    never change. -/
def tablesAt (T : Tables Voc) (τ : ℕ) : Interpretation Voc := fun p =>
  {r | (∃ ℓ cols w a r', Item.table ℓ false p cols w a r' ∈ P.prog.items ∧
    r ∈ window (T p) τ (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2) ∨ r ∈ P.fixed p}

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

/-! ## Without the additions, this is the paper's semantics -/

/-- `P` uses none of the additions: effects are deferred by at least 1, and then cause
    events without excuse, and filter lets mean the same as in the paper. -/
structure Plain : Prop where
  excuse : ∀ i R v, ¬ P.applies i R v
  /-- Filter lets have the same rows in both semantics (`filterRows_eq_rows`). -/
  filters : ∀ q ℓ p cols c, (q, Item.let_ ℓ true p cols c) ∈ P.prog.defs → ∀ R,
    filterRows R c (cols.map Col.name) = rows R c (cols.map Col.name)
  rules : ∀ ℓ α p ts delay next c, Item.rule ℓ α p ts delay next c ∈ P.prog.items →
    delay ≠ some 0 ∧ (delay ≠ none ∨ next ≠ none → α = .plus)

/-- The obligations of the paper that the duties stand for. -/
def forget (Ω : Duties Voc) : Set (Obligation Voc) := {o | ∃ d ∈ Ω, o = (d.1.event, d.2)}

/-- All duties are to cause an event. -/
def OnlyCause (Ω : Duties Voc) : Prop := ∀ d ∈ Ω, d.1.sign = .plus

theorem update_paper (hP : Plain P) {r : Item Voc} (hr : r ∈ P.prog.items ∨ r.isRule = false)
    (last : Bool) (σ : Trace Voc.toSignature) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (x : Acts Voc) (hx : OnlyCause x.1) :
    let y := Update P last (Trace.len σ) T τ D r x
    Paper.Update P.prog r (forget x.1) ⟨T, τ, D, x.2.1, x.2.2⟩ σ = (forget y.1, y.2.1, y.2.2) ∧
      OnlyCause y.1 := by
  obtain ⟨Ω, C, S⟩ := x
  cases r with
  | rule ℓ α p ts delay next c =>
    have hr' : Item.rule ℓ α p ts delay next c ∈ P.prog.items := by
      rcases hr with h | h
      · exact h
      · cases h
    obtain ⟨h₀, hα⟩ := hP.rules _ _ _ _ _ _ _ hr'
    have hI : XInterp P.prog ⟨T, τ, D, C, S⟩ = Interp P.prog ⟨T, τ, D, C, S⟩ :=
      xinterp_eq P.prog hP.filters _
    have hev : ∀ (k : DKind × ℕ), {o : Obligation Voc | ∃ a, (∃ v ∈ c.sem (Interp P.prog ⟨T, τ, D, C, S⟩),
        Term.evalList v ts = some a) ∧ o = ((p, a), k)} = forget {o | ∃ d ∈ {o : Duty Voc | ∃ v ∈ c.sem (Interp P.prog ⟨T, τ, D, C, S⟩),
          ∃ a, Term.evalList v ts = some a ∧ o = ⟨(p, a), α, P.excuse (.rule ℓ α p ts delay next c), v⟩},
          o = (d, k)} := by
      intro k; ext o
      constructor
      · rintro ⟨a, ⟨v, hv, ha⟩, rfl⟩
        exact ⟨(⟨(p, a), α, _, v⟩, k), ⟨_, ⟨v, hv, a, ha, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨v, hv, a, ha, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a, ⟨v, hv, ha⟩, rfl⟩
    have hun : ∀ A B : Duties Voc, forget (A ∪ B) = forget A ∪ forget B := by
      intro A B; ext o
      constructor
      · rintro ⟨d, h | h, rfl⟩
        · exact Or.inl ⟨d, h, rfl⟩
        · exact Or.inr ⟨d, h, rfl⟩
      · rintro (⟨d, h, rfl⟩ | ⟨d, h, rfl⟩)
        · exact ⟨d, Or.inl h, rfl⟩
        · exact ⟨d, Or.inr h, rfl⟩
    have hA : {e : REv Voc | ∃ a ∈ {a | ∃ v ∈ c.sem (Interp P.prog ⟨T, τ, D, C, S⟩), Term.evalList v ts = some a},
        e = (p, a)} = {e | ∃ v ∈ c.sem (Interp P.prog ⟨T, τ, D, C, S⟩), ∃ a, Term.evalList v ts = some a ∧ e = (p, a)} := by
      ext e
      constructor
      · rintro ⟨a, ⟨v, hv, ha⟩, rfl⟩; exact ⟨v, hv, a, ha, rfl⟩
      · rintro ⟨v, hv, a, ha, rfl⟩; exact ⟨a, ⟨v, hv, ha⟩, rfl⟩
    cases delay with
    | some N =>
      have hN : N ≠ 0 := fun h => h₀ (by rw [h])
      have hα := hα (Or.inl (by simp))
      subst hα
      simp only [Update, hN, and_false, if_false, Paper.Update, hI]
      refine ⟨?_, ?_⟩
      · rw [hun, ← hev]; rfl
      · rintro d (h | ⟨_, ⟨v, hv, a, ha, rfl⟩, rfl⟩)
        · exact hx d h
        · rfl
    | none =>
      cases next with
      | some N =>
        have hα := hα (Or.inr (by simp))
        subst hα
        simp only [Update, Paper.Update, hI]
        refine ⟨?_, ?_⟩
        · rw [hun, ← hev]; rfl
        · rintro d (h | ⟨_, ⟨v, hv, a, ha, rfl⟩, rfl⟩)
          · exact hx d h
          · rfl
      | none =>
        cases α
        · simp only [Update, Paper.Update, happen, hI]
          exact ⟨by rw [hA], hx⟩
        · simp only [Update, Paper.Update, happen, hI]
          exact ⟨by rw [hA], hx⟩
  | table => exact ⟨rfl, hx⟩
  | let_ => exact ⟨rfl, hx⟩
  | agg => exact ⟨rfl, hx⟩
  | sec => exact ⟨rfl, hx⟩

/-! ### Passes and sections -/

/-- What the paper keeps of the acts. -/
def acts (x : Acts Voc) : Set (Obligation Voc) × Set (REv Voc) × Set (REv Voc) :=
  (forget x.1, x.2.1, x.2.2)

theorem pass_paper (hP : Plain P) (last : Bool) (σ : Trace Voc.toSignature) (T : Tables Voc)
    (τ : ℕ) (D : Set (REv Voc)) : ∀ (rs : List (Item Voc)),
    (∀ r ∈ rs, r ∈ P.prog.items ∨ r.isRule = false) → ∀ (x : Acts Voc), OnlyCause x.1 →
    Paper.pass P.prog rs T τ D σ (acts x) = acts (pass P last (Trace.len σ) rs T τ D x) ∧
      OnlyCause (pass P last (Trace.len σ) rs T τ D x).1 := by
  intro rs
  induction rs with
  | nil => intro _ x hx; exact ⟨rfl, hx⟩
  | cons r rs ih =>
    intro hrs x hx
    obtain ⟨h₁, h₂⟩ := update_paper P hP (hrs r (by simp)) last σ T τ D x hx
    have := ih (fun r hr => hrs r (by simp [hr])) _ h₂
    refine ⟨?_, this.2⟩
    rw [show pass P last (Trace.len σ) (r :: rs) T τ D x =
      pass P last (Trace.len σ) rs T τ D (Update P last (Trace.len σ) T τ D r x) from rfl, ← this.1]
    show Paper.pass P.prog rs T τ D σ (Paper.Update P.prog r (acts x).1 ⟨T, τ, D, (acts x).2.1, (acts x).2.2⟩ σ) = _
    rw [show Paper.Update P.prog r (acts x).1 ⟨T, τ, D, (acts x).2.1, (acts x).2.2⟩ σ = _ from h₁]
    rfl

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
    (r : Item Voc) (x : Acts Voc) : Grows x (Update P last len T τ D r x) := by
  cases r with
  | rule ℓ α p ts delay next c =>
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
    ∀ (rs : List (Item Voc)) (x : Acts Voc), Grows x (pass P last len rs T τ D x)
  | [], x => Grows.refl x
  | r :: rs, x => (update_grows P last len T τ D r x).trans (pass_grows last len T τ D rs _)

/-- If a rule leaves the events unchanged, what it does does not depend on the duties, and
    doing it again changes nothing. -/
theorem update_duties (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (r : Item Voc) : ∀ (E : Set (REv Voc) × Set (REv Voc)), ∃ (N : Duties Voc) (E' : _),
      ∀ Ω, Update P last len T τ D r (Ω, E) = (Ω ∪ N, E') := by
  rintro ⟨C, S⟩
  cases r with
  | rule ℓ α p ts delay next c =>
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
    ∀ (rs : List (Item Voc)) (E : Set (REv Voc) × Set (REv Voc)),
      ∃ (N : Duties Voc) (E' : _), ∀ Ω, pass P last len rs T τ D (Ω, E) = (Ω ∪ N, E')
  | [], E => ⟨∅, E, fun Ω => by simp [pass]⟩
  | r :: rs, E => by
    obtain ⟨N₁, E₁, h₁⟩ := update_duties P last len T τ D r E
    obtain ⟨N₂, E₂, h₂⟩ := pass_duties last len T τ D rs E₁
    refine ⟨N₁ ∪ N₂, E₂, fun Ω => ?_⟩
    show pass P last len rs T τ D (Update P last len T τ D r (Ω, E)) = _
    rw [h₁, h₂, Set.union_assoc]

/-- A pass that leaves the events unchanged cannot change anything the next time. -/
theorem pass_stable (last : Bool) (len : ℕ) (rs : List (Item Voc)) (T : Tables Voc) (τ : ℕ)
    (D : Set (REv Voc)) (x : Acts Voc) (h : (pass P last len rs T τ D x).2 = x.2) :
    pass P last len rs T τ D (pass P last len rs T τ D x) = pass P last len rs T τ D x := by
  obtain ⟨Ω, E⟩ := x
  obtain ⟨N, E', hN⟩ := pass_duties P last len T τ D rs E
  rw [hN] at h ⊢
  have h : E' = E := h
  subst h
  rw [hN, Set.union_assoc, Set.union_self]

/-- Iterating two functions that correspond to each other. -/
theorem repeat_corr {α β : Type} {f : α → α} {g : β → β} (h : α → β) (inv : α → Prop)
    (hc : ∀ x, inv x → g (h x) = h (f x) ∧ inv (f x))
    (hs : ∀ x, inv x → g (h x) = h x → f (f x) = f x) (x : α) (hx : inv x) :
    (repeatUntilUnchanged f x).map h = repeatUntilUnchanged g (h x) := by
  classical
  have hi : ∀ k, inv (f^[k] x) ∧ g^[k] (h x) = h (f^[k] x) := by
    intro k
    induction k with
    | zero => exact ⟨hx, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
      exact ⟨(hc _ ih.1).2, (hc _ ih.1).1⟩
  have stay : ∀ {k}, g^[k + 1] (h x) = g^[k] (h x) → ∀ n, g^[k + n] (h x) = g^[k] (h x) := by
    intro k hk n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
      exact (Function.iterate_succ_apply' g k (h x)).symm.trans hk
  unfold repeatUntilUnchanged
  by_cases hg : ∃ k, g^[k + 1] (h x) = g^[k] (h x)
  · have hf : ∃ k, f^[k + 1] x = f^[k] x := by
      obtain ⟨k, hk⟩ := hg
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine hs _ (hi k).1 ?_
      rw [← (hi k).2]; exact (Function.iterate_succ_apply' g k (h x)).symm.trans hk
    rw [dif_pos hf, dif_pos hg]
    simp only [Option.map_some, Option.some.injEq]
    have h1 := Nat.find_spec hf
    have h2 := Nat.find_spec hg
    have hle : Nat.find hg ≤ Nat.find hf := by
      refine Nat.find_min' hg ?_
      rw [(hi _).2, (hi _).2, h1]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
    rw [← (hi _).2, hn, Nat.add_assoc, stay h2, h2]
  · have hf : ¬ ∃ k, f^[k + 1] x = f^[k] x := by
      rintro ⟨k, hk⟩
      exact hg ⟨k, by rw [(hi _).2, (hi _).2, hk]⟩
    rw [dif_neg hf, dif_neg hg]; rfl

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

theorem runSection_paper (hP : Plain P) (last : Bool) (σ : Trace Voc.toSignature) (T : Tables Voc)
    (τ : ℕ) (D : Set (REv Voc)) (s : SecKind × List (Item Voc))
    (hs : ∀ r ∈ s.2, r ∈ P.prog.items ∨ r.isRule = false) (x : Acts Voc) (hx : OnlyCause x.1) :
    (runSection P last (Trace.len σ) s T τ D x).map acts = Paper.runSection P.prog s T τ D σ (acts x) ∧
      ∀ y, runSection P last (Trace.len σ) s T τ D x = some y → OnlyCause y.1 := by
  have hp := pass_paper P hP last σ T τ D s.2 hs
  obtain ⟨k, rs⟩ := s
  cases k with
  | once =>
    refine ⟨?_, ?_⟩
    · show some _ = some _; rw [(hp x hx).1]
    · rintro y h; cases h; exact (hp x hx).2
  | fixpoint =>
    refine ⟨?_, ?_⟩
    · refine repeat_corr acts (fun x => OnlyCause x.1) hp ?_ x hx
      intro y hy h
      rw [(hp y hy).1] at h
      have h' : (pass P last (Trace.len σ) rs T τ D y).2 = y.2 := by
        have h : acts (pass P last (Trace.len σ) rs T τ D y) = acts y := h
        unfold acts at h
        exact (Prod.mk.inj h).2
      exact pass_stable P last _ rs T τ D y h'
    · intro y h
      exact repeat_inv (fun x : Acts Voc => OnlyCause x.1) (fun x hx => (hp x hx).2) hx h

theorem sectionsAux_mem : ∀ (its : List (Item Voc)) (g : Option (SecKind × List (Item Voc))),
    ∀ s ∈ sectionsAux its g, ∀ r ∈ s.2, r ∈ its ∨ ∃ g' ∈ g, r ∈ g'.2
  | [], none => by simp [sectionsAux]
  | [], some g => by
    intro s hs r hr
    simp only [sectionsAux, List.mem_singleton] at hs
    subst hs; exact Or.inr ⟨s, rfl, hr⟩
  | it :: its, g => by
    intro s hs r hr
    have step : ∀ g', s ∈ sectionsAux its g' → (∀ g₀ ∈ g', ∀ r ∈ g₀.2, r ∈ it :: its ∨ ∃ g' ∈ g, r ∈ g'.2) →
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
        refine step (some (k, [])) (by simpa [sectionsAux] using hs) ?_
        rintro g₀ h₀ r hr; cases h₀; cases hr
      | some g =>
        simp only [sectionsAux, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact Or.inr ⟨s, rfl, hr⟩
        · refine step (some (k, [])) hs ?_
          rintro g₀ h₀ r hr; cases h₀; cases hr
    | rule ℓ α p ts d n c =>
      refine step (g.map fun g => (g.1, g.2 ++ [.rule ℓ α p ts d n c])) (by simpa [sectionsAux, Item.isRule] using hs) ?_
      rintro g₀ h₀ r hr
      obtain ⟨g₁, h₁, rfl⟩ := Option.mem_map.1 h₀
      rcases List.mem_append.1 hr with h | h
      · exact Or.inr ⟨g₁, h₁, h⟩
      · rw [List.mem_singleton] at h; subst h; exact Or.inl (by simp)
    | table => exact step g (by simpa [sectionsAux, Item.isRule] using hs) same
    | let_ => exact step g (by simpa [sectionsAux, Item.isRule] using hs) same
    | agg => exact step g (by simpa [sectionsAux, Item.isRule] using hs) same

theorem runSections_paper (hP : Plain P) (last : Bool) (σ : Trace Voc.toSignature) (T : Tables Voc)
    (τ : ℕ) (D : Set (REv Voc)) : ∀ (ss : List (SecKind × List (Item Voc))),
    (∀ s ∈ ss, ∀ r ∈ s.2, r ∈ P.prog.items ∨ r.isRule = false) → ∀ (x : Acts Voc), OnlyCause x.1 →
    (runSections P last (Trace.len σ) T τ D ss x).map acts =
      Paper.runSections P.prog ss T τ D σ (acts x) ∧
      ∀ y, runSections P last (Trace.len σ) T τ D ss x = some y → OnlyCause y.1
  | [], _, x, hx => ⟨rfl, by rintro y h; cases h; exact hx⟩
  | s :: ss, hss, x, hx => by
    obtain ⟨h₁, h₂⟩ := runSection_paper P hP last σ T τ D s (hss s (by simp)) x hx
    simp only [runSections, Paper.runSections]
    rw [← h₁]
    cases h : runSection P last (Trace.len σ) s T τ D x with
    | none => exact ⟨rfl, by rintro y h'; cases h'⟩
    | some y => exact runSections_paper hP last σ T τ D ss (fun s hs => hss s (by simp [hs])) y (h₂ y h)

/-! ### `Saturate`, `μ` and `ν` -/

/-- The old contents of `T^○` do not matter. -/
theorem updLagged_fst (τ : ℕ) (D C S : Set (REv Voc)) (T : Tables Voc) :
    ∀ (its : List (Item Voc)) (T₁ N N' : Tables Voc),
      (its.foldl (XupdLagged P.prog τ D C S T) (T₁, N)).1 =
        (its.foldl (XupdLagged P.prog τ D C S T) (T₁, N')).1
  | [], _, _, _ => rfl
  | it :: its, T₁, N, N' => by
    simp only [List.foldl_cons]
    cases it with
    | table ℓ lagged p cols w c r =>
      cases lagged with
      | true =>
        simp only [XupdLagged, Function.update_self]
        exact updLagged_fst τ D C S T its _ _ _
      | false => exact updLagged_fst τ D C S T its _ _ _
    | let_ => exact updLagged_fst τ D C S T its _ _ _
    | agg => exact updLagged_fst τ D C S T its _ _ _
    | rule => exact updLagged_fst τ D C S T its _ _ _
    | sec => exact updLagged_fst τ D C S T its _ _ _

theorem updLagged_fst' (τ : ℕ) (D C S : Set (REv Voc)) (T : Tables Voc) :
    ∀ (its : List (Item Voc)) (T₁ N N' : Tables Voc),
      (its.foldl (updLagged P.prog τ D C S T) (T₁, N)).1 =
        (its.foldl (updLagged P.prog τ D C S T) (T₁, N')).1
  | [], _, _, _ => rfl
  | it :: its, T₁, N, N' => by
    simp only [List.foldl_cons]
    cases it with
    | table ℓ lagged p cols w c r =>
      cases lagged with
      | true =>
        simp only [updLagged, Function.update_self]
        exact updLagged_fst' τ D C S T its _ _ _
      | false => exact updLagged_fst' τ D C S T its _ _ _
    | let_ => exact updLagged_fst' τ D C S T its _ _ _
    | agg => exact updLagged_fst' τ D C S T its _ _ _
    | rule => exact updLagged_fst' τ D C S T its _ _ _
    | sec => exact updLagged_fst' τ D C S T its _ _ _

theorem saturate_paper (hP : Plain P) (last : Bool) (σ : Trace Voc.toSignature) (T TN : Tables Voc)
    (Ω : Duties Voc) (τ : ℕ) (D : Set (REv Voc)) (O : Set (Duty Voc)) (hΩ : OnlyCause Ω)
    (hO : ∀ o ∈ O, o.sign = .plus) :
    (Saturate P last (Trace.len σ) T Ω τ D O).map (fun x => (x.1.T, x.2.1, x.2.2, forget x.1.Ω)) =
      Paper.Saturate P.prog ⟨T, τ, D, {e | ∃ o ∈ O, o.event = e}, ∅⟩ TN (forget Ω) σ ∧
    ∀ x, Saturate P last (Trace.len σ) T Ω τ D O = some x → OnlyCause x.1.Ω := by
  have hC : {e : REv Voc | ∃ o ∈ O, o.sign = .plus ∧ o.event = e} = {e | ∃ o ∈ O, o.event = e} := by
    ext e; constructor
    · rintro ⟨o, h, _, he⟩; exact ⟨o, h, he⟩
    · rintro ⟨o, h, he⟩; exact ⟨o, h, hO o h, he⟩
  have hS : {e : REv Voc | ∃ o ∈ O, o.sign = .minus ∧ o.event = e} = ∅ := by
    ext e; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨o, h, hm, _⟩; rw [hO o h] at hm; cases hm
  obtain ⟨h₁, h₂⟩ := runSections_paper P hP last σ T τ D P.prog.sections (by
      intro s hs r hr
      rcases sectionsAux_mem P.prog.items none s hs r hr with h | ⟨g, hg, _⟩
      · exact Or.inl h
      · cases hg) (Ω, {e | ∃ o ∈ O, o.event = e}, ∅) hΩ
  unfold Saturate Paper.Saturate
  rw [hC, hS]
  have h₁ : Paper.runSections P.prog P.prog.sections T τ D σ
      (forget Ω, {e | ∃ o ∈ O, o.event = e}, ∅) = _ := h₁.symm
  simp only [h₁, Option.map_map]
  refine ⟨?_, ?_⟩
  · congr 1
    funext x
    simp only [Function.comp_apply, acts, commit, xupdTable_eq P.prog hP.filters,
      xupdLagged_eq P.prog hP.filters]
    congr 1
    exact (updLagged_fst' P τ D x.2.1 x.2.2 _ P.prog.items _ _ _)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact h₂ y hy

/-- The states correspond. -/
structure SameState (s : XState Voc) (st : EState Voc) : Prop where
  T : s.T = st.T
  Ω : forget s.Ω = st.Ω
  cause : OnlyCause s.Ω

theorem due_paper (hP : Plain P) {s : XState Voc} {st : EState Voc} (h : SameState s st) (τ : ℕ)
    (k : DKind × ℕ) : {e | ∃ o ∈ required P s τ k, o.event = e} = {e | (e, k) ∈ st.Ω} := by
  rw [← h.Ω]
  ext e
  constructor
  · rintro ⟨o, ⟨ho, _⟩, rfl⟩; exact ⟨(o, k), ho, rfl⟩
  · rintro ⟨⟨o, k'⟩, ho, he⟩
    cases he
    exact ⟨o, ⟨ho, hP.excuse _ _ _⟩, rfl⟩

/-- For programs without the additions, `mu` is the `μ` of the paper. -/
theorem mu_eq_paper (hP : Plain P) {s : XState Voc} {st : EState Voc} (h : SameState s st)
    (σ : Trace Voc.toSignature) (τ : ℕ) (D : Set (REv Voc)) :
    match mu P s (Trace.len σ) τ D, Paper.mu P.prog st σ τ D with
    | some (s', C, S), some (st', C', S') => C = C' ∧ S = S' ∧ SameState s' st'
    | none, none => True
    | _, _ => False := by
  obtain ⟨h₁, h₂⟩ := saturate_paper P hP false σ s.T st.TN s.Ω τ D (required P s τ (.tp, Trace.len σ))
    h.cause (fun o ho => h.cause _ ho.1)
  rw [due_paper P hP h, h.T, h.Ω] at h₁
  unfold mu Paper.mu
  simp only
  rw [← h₁, h.T]
  rw [h.T] at h₂
  cases hs : Saturate P false (Trace.len σ) st.T s.Ω τ D (required P s τ (.tp, Trace.len σ)) with
  | none => trivial
  | some x => exact ⟨rfl, rfl, rfl, rfl, h₂ x hs⟩

/-- For programs without the additions, and without other events, `nu` is the `ν` of the
    paper (which does not return the suppressed events). -/
theorem nu_eq_paper (hP : Plain P) {s : XState Voc} {st : EState Voc} (h : SameState s st)
    (σ : Trace Voc.toSignature) (τ : ℕ) :
    match nu P s (Trace.len σ) τ ∅, Paper.nu P.prog st σ τ with
    | some (s', none), some (st', none) => SameState s' st'
    | some (s', some (C, _)), some (st', some C') => C = C' ∧ SameState s' st'
    | none, none => True
    | _, _ => False := by
  classical
  have e₁ := due_paper P hP h τ (.ts, τ)
  have e₂ := due_paper P hP h τ (.tp, Trace.len σ)
  have hO : {e | ∃ o ∈ required P s τ (.ts, τ) ∪ required P s τ (.tp, Trace.len σ), o.event = e} =
      {e | (e, (DKind.tp, Trace.len σ)) ∈ st.Ω ∨ (e, (DKind.ts, τ)) ∈ st.Ω} := by
    ext e
    have h₁ := Set.ext_iff.1 e₁ e
    have h₂ := Set.ext_iff.1 e₂ e
    simp only [Set.mem_setOf_eq] at h₁ h₂ ⊢
    rw [← h₁, ← h₂]
    constructor
    · rintro ⟨o, ho | ho, he⟩
      · exact Or.inr ⟨o, ho, he⟩
      · exact Or.inl ⟨o, ho, he⟩
    · rintro (⟨o, ho, he⟩ | ⟨o, ho, he⟩)
      · exact ⟨o, Or.inr ho, he⟩
      · exact ⟨o, Or.inl ho, he⟩
  have hreq : required P s τ (.tp, Trace.len σ) = {o | (o, (DKind.tp, Trace.len σ)) ∈ s.Ω} := by
    ext o; exact ⟨fun h => h.1, fun h => ⟨h, hP.excuse _ _ _⟩⟩
  have hempty : (required P s τ (.ts, τ) = ∅ ∧ {o | (o, (DKind.tp, Trace.len σ)) ∈ s.Ω} = ∅) ↔
      {e | (e, (DKind.tp, Trace.len σ)) ∈ st.Ω ∨ (e, (DKind.ts, τ)) ∈ st.Ω} = ∅ := by
    rw [← hO, ← hreq]
    constructor
    · rintro ⟨h₁, h₂⟩; rw [h₁, h₂]; ext e; simp
    · intro h
      have : ∀ o, ¬ (o ∈ required P s τ (.ts, τ) ∪ required P s τ (.tp, Trace.len σ)) := by
        intro o ho
        have : o.event ∈ (∅ : Set (REv Voc)) := by rw [← h]; exact ⟨o, ho, rfl⟩
        exact this
      exact ⟨Set.eq_empty_iff_forall_notMem.2 fun o ho => this o (Or.inl ho),
        Set.eq_empty_iff_forall_notMem.2 fun o ho => this o (Or.inr ho)⟩
  unfold nu Paper.nu
  simp only
  by_cases h0 : {e | (e, (DKind.tp, Trace.len σ)) ∈ st.Ω ∨ (e, (DKind.ts, τ)) ∈ st.Ω} = ∅
  · rw [if_pos (hempty.2 h0), if_pos h0]; exact h
  · rw [if_neg (fun h => h0 (hempty.1 h)), if_neg h0]
    obtain ⟨h₁, h₂⟩ := saturate_paper P hP true σ s.T st.TN s.Ω τ ∅
      (required P s τ (.ts, τ) ∪ required P s τ (.tp, Trace.len σ)) h.cause (by
        rintro o (ho | ho)
        · exact h.cause _ ho.1
        · exact h.cause _ ho.1)
    rw [hO, h.T, h.Ω] at h₁
    rw [h.T] at h₂ ⊢
    rw [← h₁]
    cases hs : Saturate P true (Trace.len σ) st.T s.Ω τ ∅
      (required P s τ (.ts, τ) ∪ required P s τ (.tp, Trace.len σ)) with
    | none => trivial
    | some x => exact ⟨rfl, rfl, rfl, h₂ x hs⟩

end EnfflashCore.Ext
