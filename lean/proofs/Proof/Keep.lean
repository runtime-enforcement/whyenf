/-
  The program keeps its rules at a time-point: after the sections have run (`runSections`),
  every rule that takes effect at once has done its effect for every valuation of its trigger,
  if no rule run after it touches the events that its trigger reads (`OrderOk`).  In a `once`
  section, this includes the rule itself and the rules after it; a `fixpoint` section keeps
  all of its rules.
-/
import Proof.Engine
import Spec.MFOTL
import Paper.Proof.Loop

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  WorkingSet evalList? DB DBOf InDB shown Event)
open EnfflashVerified.EfNew (Trace runA)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (P : XProgram Voc)

theorem grows_antisymm {x y : Acts Voc} (h : Grows x y) (h' : Grows y x) : x = y := by
  obtain ⟨Ω, C, S⟩ := x
  obtain ⟨Ω', C', S'⟩ := y
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have e1 : Ω = Ω' := Set.Subset.antisymm h1 h1'
  have e2 : C = C' := Set.Subset.antisymm h2 h2'
  have e3 : S = S' := Set.Subset.antisymm h3 h3'
  subst e1 e2 e3; rfl

theorem pass_fix (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) :
    ∀ (rs : List (Item Voc.toNames)) (x : Acts Voc), pass P last len rs T τ D x = x →
      ∀ r ∈ rs, Update P last len T τ D r x = x
  | [], _, _ => by simp
  | r :: rs, x, h => by
    have h1 := update_grows P last len T τ D r x
    have h2 := pass_grows P last len T τ D rs (Update P last len T τ D r x)
    have h' : pass P last len rs T τ D (Update P last len T τ D r x) = x := h
    rw [h'] at h2
    have hz : Update P last len T τ D r x = x := grows_antisymm h2 h1
    intro r' hr'
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact hz
    · rw [hz] at h'; exact pass_fix last len T τ D rs x h' r' hr'

/-! ## Rules that take effect at once -/

/-- `r` takes effect at once: in `μ` (`last = false`) without `delay` or `next`; in `ν` also
    with `delay 0`. -/
def Imm (last : Bool) : Item Voc.toNames → Prop
  | .rule _ _ _ _ none none _ _ => True
  | .rule _ _ _ _ (some N) _ _ _ => last = true ∧ N = 0
  | _ => False

def ws (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (x : Acts Voc) : WorkingSet Voc :=
  ⟨T, τ, D, x.2.1, x.2.2⟩

/-- The events caused (`+`) or suppressed (`−`) so far. -/
def done : Sign → Acts Voc → Set (REv Voc)
  | .plus, x => x.2.1
  | .minus, x => x.2.2

def sign : Item Voc.toNames → Sign
  | .rule _ α .. => α
  | _ => .plus

def writes : Item Voc.toNames → Option Voc.ℰ
  | .rule _ _ p .. => some p
  | _ => none

/-- The effects of `r` for the valuations of its trigger. -/
def effects (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (x : Acts Voc) : Item Voc.toNames → Set (REv Voc)
  | .rule _ _ p ts _ _ c _ =>
    {e | ∃ v ∈ c.sem (Interp P.prog (ws T τ D x)) ∅, ∃ a, evalList? v ts = some a ∧ e = (p, a)}
  | _ => ∅

theorem effects_name (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (x : Acts Voc) (r : Item Voc.toNames)
    (e : REv Voc) (he : e ∈ effects P T τ D x r) : writes r = some e.1 := by
  cases r with
  | rule ℓ α p ts delay next c φ =>
    obtain ⟨_, _, _, _, rfl⟩ := he; rfl
  | _ => exact absurd he (Set.notMem_empty _)

theorem update_imm (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (r : Item Voc.toNames) (x : Acts Voc) (h : Imm last r) :
    Update P last len T τ D r x = happen (sign r) (effects P T τ D x r) x := by
  cases r with
  | rule ℓ α p ts delay next c φ =>
    cases delay with
    | none =>
      cases next with
      | none => rfl
      | some _ => exact h.elim
    | some N =>
      obtain ⟨h1, h2⟩ := h
      simp only [Ext.Update, h1, h2, if_true]; rfl
  | _ => exact h.elim

theorem update_not_imm (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (r : Item Voc.toNames) (x : Acts Voc) (h : ¬ Imm last r) :
    (Update P last len T τ D r x).2 = x.2 := by
  cases r with
  | rule ℓ α p ts delay next c φ =>
    cases delay with
    | none =>
      cases next with
      | none => exact absurd trivial h
      | some _ => rfl
    | some N =>
      have h' : ¬ (last = true ∧ N = 0) := h
      simp only [Ext.Update]
      rw [if_neg h']
  | _ => rfl

theorem happen_done (α : Sign) (A : Set (REv Voc)) (x : Acts Voc) : A ⊆ done α (happen α A x) := by
  cases α
  · exact Set.subset_union_right
  · exact Set.subset_union_right

theorem done_mono {x y : Acts Voc} (h : Grows x y) : ∀ α, done α x ⊆ done α y
  | .plus => h.2.1
  | .minus => h.2.2

/-! ## What a trigger reads -/

/-- The events that the rules see: those given, not suppressed, and those caused. -/
def view (D : Set (REv Voc)) (x : Acts Voc) : Set (REv Voc) := (D \ x.2.2) ∪ x.2.1

/-- `x` and `y` agree on the events with a name in `E`. -/
def Agree (D : Set (REv Voc)) (E : Set Voc.ℰ) (x y : Acts Voc) : Prop :=
  ∀ e : REv Voc, e.1 ∈ E → (e ∈ view D x ↔ e ∈ view D y)

theorem Agree.refl (D : Set (REv Voc)) (E : Set Voc.ℰ) (x : Acts Voc) : Agree D E x x :=
  fun _ _ => Iff.rfl

theorem Agree.trans {D : Set (REv Voc)} {E : Set Voc.ℰ} {x y z : Acts Voc} (h : Agree D E x y)
    (h' : Agree D E y z) : Agree D E x z := fun e he => (h e he).trans (h' e he)

/-- The effects of `r` depend only on the events with a name in `E`. -/
def DependsOn (r : Item Voc.toNames) (E : Set Voc.ℰ) : Prop :=
  ∀ T τ D x y, Agree D E x y → effects P T τ D x r = effects P T τ D y r

/-- `r` takes effect at once on an event with a name in `E`. -/
def Touches (last : Bool) (E : Set Voc.ℰ) (r : Item Voc.toNames) : Prop :=
  Imm last r ∧ ∃ p ∈ E, writes r = some p

theorem happen_agree (D : Set (REv Voc)) (E : Set Voc.ℰ) (α : Sign) (A : Set (REv Voc))
    (x : Acts Voc) (hA : ∀ e ∈ A, e.1 ∉ E) : Agree D E x (happen α A x) := by
  intro e he
  have heA : e ∉ A := fun h => hA e h he
  cases α
  · simp only [view, happen, Set.mem_union, Set.mem_sdiff]; tauto
  · simp only [view, happen, Set.mem_union, Set.mem_sdiff]; tauto

theorem update_agree (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Set Voc.ℰ) (r : Item Voc.toNames) (x : Acts Voc) (h : ¬ Touches last E r) :
    Agree D E x (Update P last len T τ D r x) := by
  by_cases hi : Imm last r
  · rw [update_imm P last len T τ D r x hi]
    refine happen_agree D E _ _ x fun e he hE => h ⟨hi, e.1, hE, ?_⟩
    exact effects_name P T τ D x r e he
  · intro e _
    simp only [view, update_not_imm P last len T τ D r x hi]

theorem pass_agree (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Set Voc.ℰ) : ∀ (rs : List (Item Voc.toNames)) (x : Acts Voc), (∀ r ∈ rs, ¬ Touches last E r) →
      Agree D E x (pass P last len rs T τ D x)
  | [], x, _ => Agree.refl D E x
  | r :: rs, x, h =>
    (update_agree P last len T τ D E r x (h r List.mem_cons_self)).trans
      (pass_agree last len T τ D E rs _ fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

theorem iterate_agree {f : Acts Voc → Acts Voc} {D : Set (REv Voc)} {E : Set Voc.ℰ}
    (hf : ∀ x, Agree D E x (f x) ∧ Grows x (f x)) :
    ∀ (k : ℕ) (x : Acts Voc), Agree D E x (f^[k] x) ∧ Grows x (f^[k] x)
  | 0, x => ⟨Agree.refl D E x, Grows.refl x⟩
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := hf x
    obtain ⟨h3, h4⟩ := iterate_agree hf k (f x)
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem section_agree (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Set Voc.ℰ) (s : SecKind × List (Item Voc.toNames)) (x y : Acts Voc)
    (h : ∀ r ∈ s.2, ¬ Touches last E r) (hs : runSection P last len s T τ D x = some y) :
    Agree D E x y ∧ Grows x y := by
  have hf : ∀ z, Agree D E z (pass P last len s.2 T τ D z) ∧ Grows z (pass P last len s.2 T τ D z) :=
    fun z => ⟨pass_agree P last len T τ D E s.2 z h, pass_grows P last len T τ D s.2 z⟩
  unfold Ext.runSection at hs
  split at hs
  · cases hs; exact hf x
  · obtain ⟨⟨k, rfl⟩, _⟩ := Paper.repeat_spec hs
    exact iterate_agree hf k x

theorem sections_agree (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Set Voc.ℰ) : ∀ (ss : List (SecKind × List (Item Voc.toNames))) (x y : Acts Voc),
      (∀ s ∈ ss, ∀ r ∈ s.2, ¬ Touches last E r) → runSections P last len T τ D ss x = some y →
      Agree D E x y ∧ Grows x y
  | [], x, y, _, h => by cases h; exact ⟨Agree.refl D E x, Grows.refl x⟩
  | s :: ss, x, y, h, hs => by
    simp only [Ext.runSections, Option.bind_eq_some_iff] at hs
    obtain ⟨z, hz, hy⟩ := hs
    obtain ⟨a1, g1⟩ := section_agree P last len T τ D E s x z (h s List.mem_cons_self) hz
    obtain ⟨a2, g2⟩ := sections_agree last len T τ D E ss z y
      (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) hy
    exact ⟨a1.trans a2, g1.trans g2⟩

/-! ## What a trigger reads, syntactically -/

/-- `E` has what the lets of `P` named in `E` read. -/
def Closed (E : Set Voc.ℰ) : Prop := ∀ d ∈ (defsOf P.prog), d.1 ∈ E → itemReads d.2 ⊆ E

open Classical in
/-- One step of `Interp`: the value of a let. -/
def step (T : Tables Voc) (τ : ℕ) (R : Interpretation Voc) (d : Voc.ℰ × Item Voc.toNames) :
    Interpretation Voc :=
  Function.update R d.1 (Eval d.2 R T τ)

theorem interp_eq (W : WorkingSet Voc) :
    Interp P.prog W = (defsOf P.prog).foldl (step W.T W.τ) (fun p => {r | (p, r) ∈ (W.D \ W.S) ∪ W.C}) := by
  rw [interp_evalDefs]; unfold evalDefs; rw [List.foldl_map]; rfl

open Classical in
theorem foldl_agree {E : Set Voc.ℰ} (T : Tables Voc) (τ : ℕ) :
    ∀ (ds : List (Voc.ℰ × Item Voc.toNames)), (∀ d ∈ ds, d.1 ∈ E → itemReads d.2 ⊆ E) →
    ∀ (R R' : Interpretation Voc), (∀ p ∈ E, R p = R' p) →
      ∀ p ∈ E, ds.foldl (step T τ) R p = ds.foldl (step T τ) R' p
  | [], _, _, _, h => h
  | d :: ds, hc, R, R', h => by
    simp only [List.foldl_cons]
    refine foldl_agree T τ ds (fun d' hd' => hc d' (List.mem_cons_of_mem _ hd')) _ _ ?_
    intro p hp
    by_cases hq : p = d.1
    · subst hq
      simp only [step, Function.update_self]
      exact eval_local d.2 T τ fun q hq => h q (hc d List.mem_cons_self hp hq)
    · simp only [step, Function.update_of_ne hq]; exact h p hp

theorem interp_agree {E : Set Voc.ℰ} (hE : Closed P E) (T : Tables Voc) (τ : ℕ)
    (D : Set (REv Voc)) {x y : Acts Voc} (h : Agree D E x y) :
    ∀ p ∈ E, Interp P.prog (ws T τ D x) p = Interp P.prog (ws T τ D y) p := by
  rw [interp_eq, interp_eq]
  refine foldl_agree T τ (defsOf P.prog) hE _ _ ?_
  intro p hp
  ext r
  exact h (p, r) hp

/-- The clause of the trigger of a rule. -/
def trigger : Item Voc.toNames → Option (Clause Voc.toNames)
  | .rule _ _ _ _ _ _ c _ => some c
  | _ => none

theorem dependsOn_of {E : Set Voc.ℰ} (hE : Closed P E) (r : Item Voc.toNames)
    (hr : ∀ c, trigger r = some c → clauseReads c ⊆ E) : DependsOn P r E := by
  intro T τ D x y h
  cases r with
  | rule ℓ α p ts delay next c φ =>
    have hc := clause_local ∅ c fun q hq => interp_agree P hE T τ D h q (hr c rfl hq)
    simp only [effects, hc]
  | _ => rfl

/-! ## The rules hold -/

/-- In a `once` section, no rule touches what the rules before it, or itself, read. -/
def OnceOk (last : Bool) (E : Item Voc.toNames → Set Voc.ℰ) : List (Item Voc.toNames) → Prop
  | [] => True
  | r :: rs => (∀ r' ∈ r :: rs, ¬ Touches last (E r) r') ∧ OnceOk last E rs

/-- No rule of a later section touches what a rule reads, nor in a `once` section a rule after
    it or itself. -/
def OrderOk (last : Bool) (E : Item Voc.toNames → Set Voc.ℰ) : List (SecKind × List (Item Voc.toNames)) → Prop
  | [] => True
  | s :: ss => (∀ r ∈ s.2, ∀ s' ∈ ss, ∀ r' ∈ s'.2, ¬ Touches last (E r) r') ∧
      (s.1 = .once → OnceOk last E s.2) ∧ OrderOk last E ss

/-- `r` holds in `x`: if it takes effect at once, its effects are done. -/
def Holds (last : Bool) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (x : Acts Voc)
    (r : Item Voc.toNames) : Prop :=
  Imm last r → effects P T τ D x r ⊆ done (sign r) x

theorem holds_later {last : Bool} {T : Tables Voc} {τ : ℕ} {D : Set (REv Voc)} {E : Set Voc.ℰ}
    {r : Item Voc.toNames} (hE : DependsOn P r E) {x y : Acts Voc} (ha : Agree D E x y) (hg : Grows x y)
    (h : Holds P last T τ D x r) : Holds P last T τ D y r := by
  intro hi
  rw [← hE T τ D x y ha]
  exact (h hi).trans (done_mono hg _)

theorem once_holds (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Item Voc.toNames → Set Voc.ℰ) (hE : ∀ r, DependsOn P r (E r)) :
    ∀ (rs : List (Item Voc.toNames)) (x : Acts Voc), OnceOk last E rs →
      ∀ r ∈ rs, Holds P last T τ D (pass P last len rs T τ D x) r
  | [], _, _ => by simp
  | r :: rs, x, ⟨h1, h2⟩ => by
    intro r' hr'
    have hp : pass P last len (r :: rs) T τ D x = pass P last len rs T τ D (Update P last len T τ D r x) := rfl
    rw [hp]
    rcases List.mem_cons.1 hr' with rfl | hr'
    · -- the rule itself: done by its update, and nothing after touches what it reads
      have hx1 : Holds P last T τ D (Update P last len T τ D r' x) r' := by
        intro hi
        have ha := update_agree P last len T τ D (E r') r' x (h1 r' List.mem_cons_self)
        rw [← hE r' T τ D x _ ha, update_imm P last len T τ D r' x hi]
        exact happen_done _ _ x
      exact holds_later P (hE r')
        (pass_agree P last len T τ D (E r') rs _ fun r'' hr'' => h1 r'' (List.mem_cons_of_mem _ hr''))
        (pass_grows P last len T τ D rs _) hx1
    · exact once_holds last len T τ D E hE rs _ h2 r' hr'

theorem section_holds (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Item Voc.toNames → Set Voc.ℰ) (hE : ∀ r, DependsOn P r (E r)) (s : SecKind × List (Item Voc.toNames))
    (x y : Acts Voc) (ho : s.1 = .once → OnceOk last E s.2)
    (hs : runSection P last len s T τ D x = some y) : ∀ r ∈ s.2, Holds P last T τ D y r := by
  unfold Ext.runSection at hs
  split at hs
  · next hk => cases hs; exact once_holds P last len T τ D E hE s.2 x (ho hk)
  · obtain ⟨_, hfix⟩ := Paper.repeat_spec hs
    intro r hr hi
    have hu := pass_fix P last len T τ D s.2 y hfix r hr
    rw [update_imm P last len T τ D r y hi] at hu
    have := happen_done (sign r) (effects P T τ D y r) y
    rwa [hu] at this

/-- **The program keeps its rules**: after the sections have run, every rule that takes effect
    at once has done its effects. -/
theorem keep (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Item Voc.toNames → Set Voc.ℰ) (hE : ∀ r, DependsOn P r (E r)) :
    ∀ (ss : List (SecKind × List (Item Voc.toNames))) (x y : Acts Voc), OrderOk last E ss →
      runSections P last len T τ D ss x = some y → ∀ s ∈ ss, ∀ r ∈ s.2, Holds P last T τ D y r
  | [], _, _, _, _ => by simp
  | s :: ss, x, y, ⟨hlater, honce, hrest⟩, hs => by
    simp only [Ext.runSections, Option.bind_eq_some_iff] at hs
    obtain ⟨z, hz, hy⟩ := hs
    intro s' hs' r hr
    rcases List.mem_cons.1 hs' with rfl | hs'
    · have hzr := section_holds P last len T τ D E hE s' x z honce hz r hr
      obtain ⟨ha, hg⟩ := sections_agree P last len T τ D (E r) ss z y
        (fun s'' hs'' r' hr' => hlater r hr s'' hs'' r' hr') hy
      exact holds_later P (hE r) ha hg hzr
    · exact keep last len T τ D E hE ss z y hrest hy s' hs' r hr

end EnfflashVerified.Keep

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  WorkingSet evalList? DB DBOf InDB shown Event)
open EnfflashVerified.EfNew (Trace runA)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (P : XProgram Voc)

/-! ## No event is both caused and suppressed -/

/-- A rule of `P` causes (`+`) or suppresses (`−`) events named `p`. -/
def Signed (α : Sign) (p : Voc.ℰ) : Prop := ∃ r ∈ P.prog.items, sign r = α ∧ writes r = some p

/-- `e` may be an effect of `r`: of its name, with arguments that some valuation gives. -/
def Effect : Item Voc.toNames → REv Voc → Prop
  | .rule _ _ p ts .., e => p = e.1 ∧ ∃ v, evalList? v ts = some e.2
  | _, _ => False

/-- The rule takes effect at once, and has no duties. -/
def Now : Item Voc.toNames → Prop
  | .rule _ _ _ _ none none _ _ => True
  | _ => False

/-- A rule of `P` can have the duty to cause (`+`) or suppress (`−`) `e`. -/
def Due (α : Sign) (e : REv Voc) : Prop := ∃ r ∈ P.prog.items, sign r = α ∧ ¬ Now r ∧ Effect r e

theorem Due.signed {α : Sign} {e : REv Voc} : Due P α e → Signed P α e.1
  | ⟨r, hr, hs, _, he⟩ => ⟨r, hr, hs, by cases r <;> first | exact congrArg some he.1 | exact he.elim⟩

/-- The duties, caused and suppressed events come from rules of the right sign. -/
def Consistent (x : Acts Voc) : Prop :=
  (∀ o ∈ x.1, Due P o.1.sign o.1.event) ∧ (∀ e ∈ x.2.1, Signed P .plus e.1) ∧
    (∀ e ∈ x.2.2, Signed P .minus e.1)

theorem update_consistent (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (r : Item Voc.toNames) (hr : r ∈ P.prog.items) (x : Acts Voc) (h : Consistent P x) :
    Consistent P (Update P last len T τ D r x) := by
  obtain ⟨hΩ, hC, hS⟩ := h
  have hhap : ∀ α A, (∀ e ∈ A, sign r = α ∧ writes r = some e.1) →
      Consistent P (happen α A x) := by
    intro α A hA
    cases α
    · refine ⟨hΩ, ?_, hS⟩
      rintro e (he | he)
      · exact hC e he
      · exact ⟨r, hr, hA e he⟩
    · refine ⟨hΩ, hC, ?_⟩
      rintro e (he | he)
      · exact hS e he
      · exact ⟨r, hr, hA e he⟩
  cases r with
  | rule ℓ α p ts delay next c φ =>
    have hA : ∀ e ∈ {e : REv Voc | ∃ v ∈ Clause.sem (Interp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅ c,
        ∃ a, evalList? v ts = some a ∧ e = (p, a)}, sign (Item.rule ℓ α p ts delay next c φ) = α ∧
          writes (Item.rule ℓ α p ts delay next c φ) = some e.1 := by
      rintro e ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    have hduty : ∀ N, (∀ o ∈ N, Due P o.1.sign o.1.event) →
        Consistent P (x.1 ∪ N, x.2) := fun N hN => by
      refine ⟨?_, hC, hS⟩
      rintro o (ho | ho)
      · exact hΩ o ho
      · exact hN o ho
    have hdut : ¬ Now (Item.rule ℓ α p ts delay next c φ) → ∀ k : DKind × ℕ, ∀ o ∈ {o | ∃ d ∈ {o : Duty Voc | ∃ v ∈ Clause.sem (Interp P.prog
        ⟨T, τ, D, x.2.1, x.2.2⟩) ∅ c, ∃ a, evalList? v ts = some a ∧
          o = ⟨(p, a), α, P.excuse (.rule ℓ α p ts delay next c φ), v⟩}, o = (d, k)},
        Due P o.1.sign o.1.event := by
      rintro hn k o ⟨d, ⟨v, _, a, ha, rfl⟩, rfl⟩
      exact ⟨_, hr, rfl, hn, rfl, v, ha⟩
    cases delay with
    | none =>
      cases next with
      | none => exact hhap α _ hA
      | some N => exact hduty _ (hdut id _)
    | some N =>
      simp only [Ext.Update]
      split
      · exact hhap α _ hA
      · exact hduty _ (hdut id _)
  | _ => exact ⟨hΩ, hC, hS⟩

theorem pass_consistent (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) :
    ∀ (rs : List (Item Voc.toNames)), (∀ r ∈ rs, r ∈ P.prog.items) → ∀ x, Consistent P x →
      Consistent P (pass P last len rs T τ D x)
  | [], _, _, h => h
  | r :: rs, hrs, x, h => pass_consistent last len T τ D rs
      (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _
      (update_consistent P last len T τ D r (hrs r List.mem_cons_self) x h)

theorem sections_consistent (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) :
    ∀ (ss : List (SecKind × List (Item Voc.toNames))), (∀ s ∈ ss, ∀ r ∈ s.2, r ∈ P.prog.items) →
      ∀ x y, Consistent P x → runSections P last len T τ D ss x = some y → Consistent P y
  | [], _, x, y, h, hs => by cases hs; exact h
  | s :: ss, hss, x, y, h, hs => by
    simp only [Ext.runSections, Option.bind_eq_some_iff] at hs
    obtain ⟨z, hz, hy⟩ := hs
    have hin : ∀ r ∈ s.2, r ∈ P.prog.items := hss s List.mem_cons_self
    have hpass : ∀ w, Consistent P w → Consistent P (pass P last len s.2 T τ D w) :=
      fun w hw => pass_consistent P last len T τ D s.2 hin w hw
    have hz' : Consistent P z := by
      unfold Ext.runSection at hz
      split at hz
      · cases hz; exact hpass x h
      · obtain ⟨⟨k, rfl⟩, _⟩ := Paper.repeat_spec hz
        have hit : ∀ k w, Consistent P w → Consistent P ((pass P last len s.2 T τ D)^[k] w) := by
          intro k
          induction k with
          | zero => intro w hw; exact hw
          | succ k ih => intro w hw; rw [Function.iterate_succ_apply]; exact ih _ (hpass w hw)
        exact hit k x h
    exact sections_consistent last len T τ D ss
      (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')) z y hz' hy

end EnfflashVerified.Keep

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  WorkingSet evalList? DB DBOf InDB shown Event)
open EnfflashVerified.EfNew (Trace runA)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (P : XProgram Voc)

theorem sections_items : ∀ s ∈ (Draft.sections P.prog.items none), ∀ r ∈ s.2, r ∈ P.prog.items := by
  intro s hs r hr
  rcases sectionsAux_mem P.prog.items none s hs r hr with h | ⟨_, h, _⟩
  · exact h
  · cases h

/-- The duties of a state come from rules that can have them. -/
def StateOk (s : XState Voc) : Prop := ∀ o ∈ s.Ω, Due P o.1.sign o.1.event

end EnfflashVerified.Keep

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  WorkingSet evalList? DB DBOf InDB shown Event)
open EnfflashVerified.EfNew (Trace runA)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (P : XProgram Voc)

theorem runSections_grows (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) :
    ∀ (ss : List (SecKind × List (Item Voc.toNames))) (x y : Acts Voc),
      runSections P last len T τ D ss x = some y → Grows x y :=
  fun ss x y h => (sections_agree P last len T τ D ∅ ss x y (fun _ _ _ _ ⟨_, _, hp, _⟩ => hp) h).2

/-- **Deferred effects are done when due**: a duty in `O` (those due and not excused) is done
    by `Saturate`. -/
theorem saturate_duties (last : Bool) (len : ℕ) (T : Tables Voc) (Ω : Duties Voc) (τ : ℕ)
    (D : Set (REv Voc)) (O : Set (Duty Voc)) {s' : XState Voc} {C S : Set (REv Voc)}
    (h : Ext.Saturate P last len T Ω τ D O = some (s', C, S)) :
    ∀ o ∈ O, o.event ∈ done o.sign (s'.Ω, C, S) := by
  unfold Ext.Saturate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨y, hy, hys⟩ := h
  simp only [Prod.mk.injEq] at hys
  obtain ⟨hs', hCS⟩ := hys
  have hg := runSections_grows P last len T τ D (Draft.sections P.prog.items none) _ y hy
  have hyeq : y = (s'.Ω, C, S) := by rw [← hs', ← hCS]
  subst hyeq
  intro o ho
  rcases hsg : o.sign with _ | _
  · exact hg.2.1 ⟨o, ho, hsg, rfl⟩
  · exact hg.2.2 ⟨o, ho, hsg, rfl⟩

end EnfflashVerified.Keep

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  WorkingSet evalList? DB DBOf InDB shown Event)
open EnfflashVerified.EfNew (Trace runA)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The events of the output time-point: those given, without the suppressed ones, and the
    caused ones (Algorithm 1: `(Dᵢ ∖ S) ∪ C`). -/
def outDB (D C S : Set (REv Voc)) : Set (REv Voc) := (D \ S) ∪ C

/-- **The effects reach the output**: a caused event is in it, and, if it is not also
    caused, a suppressed event is not. -/
theorem done_out (D C S : Set (REv Voc)) (Ω : Duties Voc) (hS : ∀ e ∈ S, e ∉ C) :
    ∀ (α : Sign) e, e ∈ done α (Ω, C, S) →
      (α = .plus → e ∈ outDB D C S) ∧ (α = .minus → e ∉ outDB D C S)
  | .plus, _, he => ⟨fun _ => Or.inr he, (fun h => nomatch h)⟩
  | .minus, e, he => by
    refine ⟨(fun h => nomatch h), fun _ hout => ?_⟩
    rcases hout with ⟨_, hn⟩ | hc
    · exact hn he
    · exact hS e he hc

end EnfflashVerified.Keep
