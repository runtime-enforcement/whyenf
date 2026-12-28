/-
  The program keeps its rules at a time-point, with polarities: as `Proof/Keep.lean`, but a
  rule run after a rule `r` may cause what `r` reads only negatively, and suppress what it
  reads only positively (`OrderOkPN`): the effects of `r` can then only shrink.
-/
import Proof.Mono

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext Mono

variable {Voc : Vocabulary} (P : XProgram Voc)

/-- From `x` to `y`, the events seen grow at most on `Neg` and shrink at most on `Pos`. -/
def Moves (D : Set (REv Voc)) (Pos Neg : Set Voc.ℰ) (x y : Acts Voc) : Prop :=
  Le Pos Neg (Ord.base D y.2.1 y.2.2) (Ord.base D x.2.1 x.2.2)

theorem Moves.refl (D : Set (REv Voc)) (Pos Neg : Set Voc.ℰ) (x : Acts Voc) : Moves D Pos Neg x x :=
  fun _ => ⟨fun _ => subset_rfl, fun _ => subset_rfl⟩

theorem Moves.trans {D : Set (REv Voc)} {Pos Neg : Set Voc.ℰ} {x y z : Acts Voc}
    (h : Moves D Pos Neg x y) (h' : Moves D Pos Neg y z) : Moves D Pos Neg x z :=
  fun p => ⟨fun hp => ((h' p).1 hp).trans ((h p).1 hp), fun hp => ((h p).2 hp).trans ((h' p).2 hp)⟩

/-- The trigger of `r` reads within the polarities `E`, which the definitions keep. -/
def DepPN (E : Set Voc.ℰ × Set Voc.ℰ) (r : Item Voc.toNames) : Prop :=
  PClosed (defsOf P.prog) E.1 E.2 ∧ ∀ c, trigger r = some c → (clausePN c).1 ⊆ E.1 ∧ (clausePN c).2 ⊆ E.2

theorem effects_mono {E : Set Voc.ℰ × Set Voc.ℰ} {r : Item Voc.toNames} (hE : DepPN P E r) (T : Tables Voc)
    (τ : ℕ) (D : Set (REv Voc)) {x y : Acts Voc} (hm : Moves D E.1 E.2 x y) :
    effects P T τ D y r ⊆ effects P T τ D x r := by
  cases r with
  | rule ℓ α p ts dl nx c vf =>
    have hI := interp_mono T τ _ hE.1 _ _ hm
    have hc : c.sem (Interp P.prog ⟨T, τ, D, y.2.1, y.2.2⟩) ∅ ⊆ c.sem (Interp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅ := by
      rw [Ord.interp_fold, Ord.interp_fold]; exact clause_mono hI c (hE.2 c rfl).1 (hE.2 c rfl).2 ∅
    rintro e ⟨v, hv, a, ha, rfl⟩
    exact ⟨v, hc hv, a, ha, rfl⟩
  | _ => exact subset_rfl

/-- `r` takes effect at once against the polarities `E`. -/
def TouchesPN (last : Bool) (E : Set Voc.ℰ × Set Voc.ℰ) (r : Item Voc.toNames) : Prop :=
  Imm last r ∧ ∃ p, writes r = some p ∧ ((sign r = .plus ∧ p ∈ E.1) ∨ (sign r = .minus ∧ p ∈ E.2))

theorem update_moves (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Set Voc.ℰ × Set Voc.ℰ) (r : Item Voc.toNames) (x : Acts Voc) (h : ¬ TouchesPN last E r) :
    Moves D E.1 E.2 x (Update P last len T τ D r x) := by
  by_cases hi : Imm last r
  · rw [update_imm P last len T τ D r x hi]
    have hn : ∀ e ∈ effects P T τ D x r, writes r = some e.1 := fun e he => effects_name P T τ D x r e he
    intro q
    rcases hs : sign r with _ | _
    · refine ⟨fun hq row hrow => ?_, fun _ row hrow => ?_⟩
      · simp only [happen, Ord.base, Set.mem_setOf_eq, Set.mem_union] at hrow ⊢
        rcases hrow with h1 | h1 | h1
        · exact .inl h1
        · exact .inr h1
        · exact absurd ⟨hi, q, hn _ h1, .inl ⟨hs, hq⟩⟩ h
      · simp only [happen, Ord.base, Set.mem_setOf_eq, Set.mem_union] at hrow ⊢
        rcases hrow with h1 | h1
        · exact .inl h1
        · exact .inr (.inl h1)
    · refine ⟨fun _ row hrow => ?_, fun hq row hrow => ?_⟩
      · simp only [happen, Ord.base, Set.mem_setOf_eq, Set.mem_union, Set.mem_sdiff] at hrow ⊢
        rcases hrow with ⟨h1, h2⟩ | h1
        · exact .inl ⟨h1, fun h' => h2 (.inl h')⟩
        · exact .inr h1
      · simp only [happen, Ord.base, Set.mem_setOf_eq, Set.mem_union, Set.mem_sdiff] at hrow ⊢
        rcases hrow with ⟨h1, h2⟩ | h1
        · refine .inl ⟨h1, fun h' => ?_⟩
          rcases h' with h' | h'
          · exact h2 h'
          · exact h ⟨hi, q, hn _ h', .inr ⟨hs, hq⟩⟩
        · exact .inr h1
  · have := update_not_imm P last len T τ D r x hi
    intro q
    simp only [Ord.base, this]
    exact ⟨fun _ => subset_rfl, fun _ => subset_rfl⟩

theorem pass_moves (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Set Voc.ℰ × Set Voc.ℰ) : ∀ (rs : List (Item Voc.toNames)) (x : Acts Voc),
      (∀ r ∈ rs, ¬ TouchesPN last E r) → Moves D E.1 E.2 x (pass P last len rs T τ D x)
  | [], x, _ => Moves.refl D E.1 E.2 x
  | r :: rs, x, h =>
    (update_moves P last len T τ D E r x (h r List.mem_cons_self)).trans
      (pass_moves last len T τ D E rs _ fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

theorem iterate_moves {f : Acts Voc → Acts Voc} {D : Set (REv Voc)} {E : Set Voc.ℰ × Set Voc.ℰ}
    (hf : ∀ x, Moves D E.1 E.2 x (f x) ∧ Grows x (f x)) :
    ∀ (k : ℕ) (x : Acts Voc), Moves D E.1 E.2 x (f^[k] x) ∧ Grows x (f^[k] x)
  | 0, x => ⟨Moves.refl D E.1 E.2 x, Grows.refl x⟩
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := hf x
    obtain ⟨h3, h4⟩ := iterate_moves hf k (f x)
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem section_moves (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Set Voc.ℰ × Set Voc.ℰ) (s : SecKind × List (Item Voc.toNames)) (x y : Acts Voc)
    (h : ∀ r ∈ s.2, ¬ TouchesPN last E r) (hs : runSection P last len s T τ D x = some y) :
    Moves D E.1 E.2 x y ∧ Grows x y := by
  have hf : ∀ z, Moves D E.1 E.2 z (pass P last len s.2 T τ D z) ∧ Grows z (pass P last len s.2 T τ D z) :=
    fun z => ⟨pass_moves P last len T τ D E s.2 z h, pass_grows P last len T τ D s.2 z⟩
  unfold Ext.runSection at hs
  split at hs
  · cases hs; exact hf x
  · obtain ⟨⟨k, rfl⟩, _⟩ := Paper.repeat_spec hs
    exact iterate_moves hf k x

theorem sections_moves (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Set Voc.ℰ × Set Voc.ℰ) : ∀ (ss : List (SecKind × List (Item Voc.toNames))) (x y : Acts Voc),
      (∀ s ∈ ss, ∀ r ∈ s.2, ¬ TouchesPN last E r) → runSections P last len T τ D ss x = some y →
      Moves D E.1 E.2 x y ∧ Grows x y
  | [], x, y, _, h => by cases h; exact ⟨Moves.refl D E.1 E.2 x, Grows.refl x⟩
  | s :: ss, x, y, h, hs => by
    simp only [Ext.runSections, Option.bind_eq_some_iff] at hs
    obtain ⟨z, hz, hy⟩ := hs
    obtain ⟨a1, g1⟩ := section_moves P last len T τ D E s x z (h s List.mem_cons_self) hz
    obtain ⟨a2, g2⟩ := sections_moves last len T τ D E ss z y
      (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) hy
    exact ⟨a1.trans a2, g1.trans g2⟩

theorem holds_later_pn {last : Bool} {T : Tables Voc} {τ : ℕ} {D : Set (REv Voc)}
    {E : Set Voc.ℰ × Set Voc.ℰ} {r : Item Voc.toNames} (hE : DepPN P E r) {x y : Acts Voc}
    (hm : Moves D E.1 E.2 x y) (hg : Grows x y) (h : Holds P last T τ D x r) : Holds P last T τ D y r :=
  fun hi => (effects_mono P hE T τ D hm).trans ((h hi).trans (done_mono hg _))

/-- In a `once` section, no rule takes effect at once against what a rule before it, or
    itself, reads. -/
def OnceOkPN (last : Bool) (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ) : List (Item Voc.toNames) → Prop
  | [] => True
  | r :: rs => (∀ r' ∈ r :: rs, ¬ TouchesPN last (E r) r') ∧ OnceOkPN last E rs

def OrderOkPN (last : Bool) (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ) : List (SecKind × List (Item Voc.toNames)) → Prop
  | [] => True
  | s :: ss => (∀ r ∈ s.2, ∀ s' ∈ ss, ∀ r' ∈ s'.2, ¬ TouchesPN last (E r) r') ∧
      (s.1 = .once → OnceOkPN last E s.2) ∧ OrderOkPN last E ss

theorem once_holds_pn (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ) (hE : ∀ r, DepPN P (E r) r) :
    ∀ (rs : List (Item Voc.toNames)) (x : Acts Voc), OnceOkPN last E rs →
      ∀ r ∈ rs, Holds P last T τ D (pass P last len rs T τ D x) r
  | [], _, _ => by simp
  | r :: rs, x, ⟨h1, h2⟩ => by
    intro r' hr'
    have hp : pass P last len (r :: rs) T τ D x = pass P last len rs T τ D (Update P last len T τ D r x) := rfl
    rw [hp]
    rcases List.mem_cons.1 hr' with rfl | hr'
    · have hx1 : Holds P last T τ D (Update P last len T τ D r' x) r' := by
        intro hi
        have hm := update_moves P last len T τ D (E r') r' x (h1 r' List.mem_cons_self)
        refine (effects_mono P (hE r') T τ D hm).trans ?_
        rw [update_imm P last len T τ D r' x hi]
        exact happen_done _ _ x
      exact holds_later_pn P (hE r')
        (pass_moves P last len T τ D (E r') rs _ fun r'' hr'' => h1 r'' (List.mem_cons_of_mem _ hr''))
        (pass_grows P last len T τ D rs _) hx1
    · exact once_holds_pn last len T τ D E hE rs _ h2 r' hr'

theorem section_holds_pn (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ) (hE : ∀ r, DepPN P (E r) r) (s : SecKind × List (Item Voc.toNames))
    (x y : Acts Voc) (ho : s.1 = .once → OnceOkPN last E s.2)
    (hs : runSection P last len s T τ D x = some y) : ∀ r ∈ s.2, Holds P last T τ D y r := by
  unfold Ext.runSection at hs
  split at hs
  · next hk => cases hs; exact once_holds_pn P last len T τ D E hE s.2 x (ho hk)
  · obtain ⟨_, hfix⟩ := Paper.repeat_spec hs
    intro r hr hi
    have hu := pass_fix P last len T τ D s.2 y hfix r hr
    rw [update_imm P last len T τ D r y hi] at hu
    have := happen_done (sign r) (effects P T τ D y r) y
    rwa [hu] at this

/-- **The program keeps its rules, with polarities.** -/
theorem keep_pn (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ) (hE : ∀ r, DepPN P (E r) r) :
    ∀ (ss : List (SecKind × List (Item Voc.toNames))) (x y : Acts Voc), OrderOkPN last E ss →
      runSections P last len T τ D ss x = some y → ∀ s ∈ ss, ∀ r ∈ s.2, Holds P last T τ D y r
  | [], _, _, _, _ => by simp
  | s :: ss, x, y, ⟨hlater, honce, hrest⟩, hs => by
    simp only [Ext.runSections, Option.bind_eq_some_iff] at hs
    obtain ⟨z, hz, hy⟩ := hs
    intro s' hs' r hr
    rcases List.mem_cons.1 hs' with rfl | hs'
    · have hzr := section_holds_pn P last len T τ D E hE s' x z honce hz r hr
      obtain ⟨ha, hg⟩ := sections_moves P last len T τ D (E r) ss z y
        (fun s'' hs'' r' hr' => hlater r hr s'' hs'' r' hr') hy
      exact holds_later_pn P (hE r) ha hg hzr
    · exact keep_pn last len T τ D E hE ss z y hrest hy s' hs' r hr

end EnfflashVerified.Keep

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext Mono

variable {Voc : Vocabulary} (P : XProgram Voc)

/-! ## Where an event comes from -/

theorem effects_effect (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (x : Acts Voc) (r : Item Voc.toNames) (e : REv Voc)
    (he : e ∈ effects P T τ D x r) : Effect r e := by
  cases r with
  | rule => obtain ⟨v, _, _, ha, rfl⟩ := he; exact ⟨rfl, v, ha⟩
  | _ => exact he.elim

/-- `e` was done by one of the rules `rs` at once, when the acts were `w`. What `rs` doesn't touch has not changed since. -/
def From (last : Bool) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (rs : List (Item Voc.toNames)) (α : Sign) (e : REv Voc)
    (y : Acts Voc) : Prop :=
  ∃ r ∈ rs, sign r = α ∧ ∃ w, e ∈ effects P T τ D w r ∧
    ∀ E : Set Voc.ℰ × Set Voc.ℰ, (∀ r' ∈ rs, ¬ TouchesPN last E r') → Moves D E.1 E.2 w y

theorem From.later {last : Bool} {T : Tables Voc} {τ : ℕ} {D : Set (REv Voc)} {rs rs' : List (Item Voc.toNames)} {α : Sign}
    {e : REv Voc} {y z : Acts Voc} (h : From P last T τ D rs α e y) (hs : ∀ r ∈ rs, r ∈ rs')
    (hm : ∀ E : Set Voc.ℰ × Set Voc.ℰ, (∀ r' ∈ rs', ¬ TouchesPN last E r') → Moves D E.1 E.2 y z) :
    From P last T τ D rs' α e z := by
  obtain ⟨r, hr, ha, w, he, h⟩ := h
  exact ⟨r, hs r hr, ha, w, he, fun E hE => (h E fun r' hr' => hE r' (hs r' hr')).trans (hm E hE)⟩

theorem update_from (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (r : Item Voc.toNames) (x : Acts Voc)
    (α : Sign) (e : REv Voc) (h : e ∈ done α (Update P last len T τ D r x)) :
    e ∈ done α x ∨ From P last T τ D [r] α e (Update P last len T τ D r x) := by
  have key : e ∈ done α x ∨ sign r = α ∧ e ∈ effects P T τ D x r := by
    by_cases hi : Imm last r
    · rw [update_imm P last len T τ D r x hi] at h
      revert h
      generalize sign r = β
      cases α <;> cases β <;> simp only [happen, done, Set.mem_union] <;> tauto
    · have hu := update_not_imm P last len T τ D r x hi
      left; cases α <;> simp only [done, hu] at h ⊢ <;> exact h
  refine key.imp id fun ⟨hs, he⟩ => ⟨r, List.mem_singleton_self r, hs, x, he, fun E hE => ?_⟩
  exact update_moves P last len T τ D E r x (hE r (List.mem_singleton_self r))

theorem pass_from (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (α : Sign) (e : REv Voc) :
    ∀ (rs : List (Item Voc.toNames)) (x : Acts Voc), e ∈ done α (pass P last len rs T τ D x) →
      e ∈ done α x ∨ From P last T τ D rs α e (pass P last len rs T τ D x)
  | [], _, h => .inl h
  | r :: rs, x, h => by
    have hp : ∀ E : Set Voc.ℰ × Set Voc.ℰ, (∀ r' ∈ r :: rs, ¬ TouchesPN last E r') →
        Moves D E.1 E.2 (Update P last len T τ D r x) (pass P last len (r :: rs) T τ D x) := fun E hE =>
      pass_moves P last len T τ D E rs _ fun r' hr' => hE r' (List.mem_cons_of_mem _ hr')
    rcases pass_from last len T τ D α e rs _ h with h | h
    · refine (update_from P last len T τ D r x α e h).imp id fun h => h.later P (fun r' hr' => ?_) hp
      rw [List.mem_singleton.1 hr']; exact List.mem_cons_self
    · exact .inr (h.later P (fun _ => List.mem_cons_of_mem _) fun E _ => Moves.refl D E.1 E.2 _)

theorem iterate_from (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (α : Sign) (e : REv Voc)
    (rs : List (Item Voc.toNames)) : ∀ (k : ℕ) (x : Acts Voc), e ∈ done α ((pass P last len rs T τ D)^[k] x) →
      e ∈ done α x ∨ From P last T τ D rs α e ((pass P last len rs T τ D)^[k] x)
  | 0, _, h => .inl h
  | k + 1, x, h => by
    rw [Function.iterate_succ_apply] at h ⊢
    rcases iterate_from last len T τ D α e rs k _ h with h | h
    · refine (pass_from P last len T τ D α e rs x h).imp id fun h => h.later P (fun _ => id) fun E hE => ?_
      exact (iterate_moves (fun z => ⟨pass_moves P last len T τ D E rs z hE, pass_grows P last len T τ D rs z⟩) k _).1
    · exact .inr h

theorem sections_from (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (α : Sign) (e : REv Voc) :
    ∀ (ss : List (SecKind × List (Item Voc.toNames))) (x y : Acts Voc), runSections P last len T τ D ss x = some y →
      e ∈ done α y → e ∈ done α x ∨ ∃ pre s post, ss = pre ++ s :: post ∧ ∃ r ∈ s.2, sign r = α ∧
        ∃ w, e ∈ effects P T τ D w r ∧ ∀ E : Set Voc.ℰ × Set Voc.ℰ,
          (∀ s' ∈ s :: post, ∀ r' ∈ s'.2, ¬ TouchesPN last E r') → Moves D E.1 E.2 w y
  | [], x, y, h, he => by cases h; exact .inl he
  | s :: ss, x, y, h, he => by
    simp only [Ext.runSections, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, hy⟩ := h
    rcases sections_from last len T τ D α e ss z y hy he with h | ⟨pre, s', post, rfl, h⟩
    · have hf : e ∈ done α x ∨ From P last T τ D s.2 α e z := by
        unfold Ext.runSection at hz
        split at hz
        · cases hz; exact pass_from P last len T τ D α e s.2 x h
        · obtain ⟨⟨k, rfl⟩, _⟩ := Paper.repeat_spec hz
          exact iterate_from P last len T τ D α e s.2 k x h
      refine hf.imp id fun ⟨r, hr, hs, w, hw, hm⟩ => ⟨[], s, ss, rfl, r, hr, hs, w, hw, fun E hE => ?_⟩
      exact (hm E (hE s List.mem_cons_self)).trans
        (sections_moves P last len T τ D E ss z y (fun s' hs' => hE s' (List.mem_cons_of_mem _ hs')) hy).1
    · exact .inr ⟨s :: pre, s', post, rfl, h⟩

/-! ## No event is both caused and suppressed -/

/-- From the first section with a rule for `p` on, no rule that takes effect at once touches `E`. -/
def Settled (last : Bool) (E : Set Voc.ℰ × Set Voc.ℰ) (p : Voc.ℰ) : Prop :=
  ∀ pre s post, (Draft.sections P.prog.items none) = pre ++ s :: post → (∃ r ∈ s.2, writes r = some p) →
    ∀ s' ∈ s :: post, ∀ r ∈ s'.2, ¬ TouchesPN last E r

/-- `r` and `r'` never do the same event: their arguments differ, or both take effect at once and their triggers exclude
    each other when they see the same of what is settled. -/
def Apart (r r' : Item Voc.toNames) : Prop :=
  (∀ e, Effect r e → ¬ Effect r' e) ∨ Now r ∧ Now r' ∧ ∀ last T τ D (x x' y : Acts Voc) (e : REv Voc),
    (∀ E : Set Voc.ℰ × Set Voc.ℰ, Settled P last E e.1 → Moves D E.1 E.2 x y ∧ Moves D E.1 E.2 x' y) →
      e ∈ effects P T τ D x r → e ∉ effects P T τ D x' r'

def NoConflict : Prop :=
  ∀ r ∈ P.prog.items, ∀ r' ∈ P.prog.items, sign r = .plus → sign r' = .minus → Apart P r r'

theorem not_caused (hP : NoConflict P) (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    {x y : Acts Voc} (h : runSections P last len T τ D (Draft.sections P.prog.items none) x = some y)
    (hx : ∀ α, ∀ e ∈ done α x, Due P α e) {e : REv Voc} (hS : e ∈ y.2.2) : e ∉ y.2.1 := by
  intro hC
  have src : ∀ α, e ∈ done α y → ∃ r ∈ P.prog.items, sign r = α ∧ Effect r e ∧ (Now r →
      ∃ w, e ∈ effects P T τ D w r ∧ ∀ E, Settled P last E e.1 → Moves D E.1 E.2 w y) := by
    intro α he
    rcases sections_from P last len T τ D α e _ x y h he with h | ⟨pre, s, post, hs, r, hr, ha, w, hw, hm⟩
    · obtain ⟨r, hr, hs, hn, hf⟩ := hx α e h
      exact ⟨r, hr, hs, hf, fun h => absurd h hn⟩
    · refine ⟨r, sections_items P s (by rw [hs]; simp) r hr, ha, effects_effect P T τ D w r e hw, fun _ => ⟨w, hw, ?_⟩⟩
      exact fun E hE => hm E (hE pre s post hs ⟨r, hr, effects_name P T τ D w r e hw⟩)
  obtain ⟨r, hr, hs, he, hw⟩ := src .plus hC
  obtain ⟨r', hr', hs', he', hw'⟩ := src .minus hS
  rcases hP r hr r' hr' hs hs' with h | ⟨hn, hn', h⟩
  · exact h e he he'
  · obtain ⟨w, hw, hm⟩ := hw hn
    obtain ⟨w', hw', hm'⟩ := hw' hn'
    exact h last T τ D w w' y e (fun E hE => ⟨hm E hE, hm' E hE⟩) hw hw'

/-- **One step of the enforcer keeps the rules, with polarities.** -/
theorem saturate_keeps_pn (last : Bool) (len : ℕ) (T : Tables Voc) (Ω : Duties Voc) (τ : ℕ)
    (D : Set (REv Voc)) (O : Set (Duty Voc)) (hO : O ⊆ {o | ∃ k, (o, k) ∈ Ω})
    (hΩ : ∀ o ∈ Ω, Due P o.1.sign o.1.event) (hP : NoConflict P)
    (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ) (hE : ∀ r, DepPN P (E r) r)
    (hord : OrderOkPN last E (Draft.sections P.prog.items none))
    {s' : XState Voc} {C S : Set (REv Voc)}
    (h : Ext.Saturate P last len T Ω τ D O = some (s', C, S)) :
    (∀ r ∈ P.prog.items, (∃ sec ∈ (Draft.sections P.prog.items none), r ∈ sec.2) →
      Holds P last T τ D (s'.Ω, C, S) r) ∧ (∀ e ∈ S, e ∉ C) ∧ StateOk P s' := by
  unfold Ext.Saturate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨y, hy, hys⟩ := h
  simp only [Prod.mk.injEq] at hys
  obtain ⟨hs', hCS⟩ := hys
  have hdue : ∀ α, ∀ e ∈ done α (Ω, {e | ∃ o ∈ O, o.sign = .plus ∧ o.event = e},
      {e | ∃ o ∈ O, o.sign = .minus ∧ o.event = e}), Due P α e := by
    rintro (_ | _) e ⟨o, ho, hs, rfl⟩ <;>
    · obtain ⟨k, hk⟩ := hO ho
      have := hΩ _ hk; rw [hs] at this; exact this
  have hx : Consistent P (Ω, {e | ∃ o ∈ O, o.sign = .plus ∧ o.event = e},
      {e | ∃ o ∈ O, o.sign = .minus ∧ o.event = e}) :=
    ⟨fun o ho => hΩ o ho, fun e he => (hdue .plus e he).signed, fun e he => (hdue .minus e he).signed⟩
  have hc := sections_consistent P last len T τ D (Draft.sections P.prog.items none) (sections_items P) _ y hx hy
  have hk := keep_pn P last len T τ D E hE (Draft.sections P.prog.items none) _ y hord hy
  have hyeq : y = (s'.Ω, C, S) := by rw [← hs', ← hCS]
  subst hyeq
  refine ⟨fun r _ ⟨sec, hsec, hr⟩ => hk sec hsec r hr, fun e he => not_caused P hP last len T τ D hy hdue he, ?_⟩
  rw [← hs']
  exact hc.1

end EnfflashVerified.Keep

namespace EnfflashVerified.Keep
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext Mono

variable {Voc : Vocabulary} (P : XProgram Voc)

/-- The rule `r` has recorded its duties: its update adds none. -/
def DHolds (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (x : Acts Voc)
    (r : Item Voc.toNames) : Prop :=
  (Update P last len T τ D r x).1 ⊆ x.1

theorem update_duties_mono {E : Set Voc.ℰ × Set Voc.ℰ} {r : Item Voc.toNames} (hE : DepPN P E r) (last : Bool)
    (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) {x y : Acts Voc} (hm : Moves D E.1 E.2 x y) :
    (Update P last len T τ D r y).1 ⊆ y.1 ∪ (Update P last len T τ D r x).1 := by
  cases r with
  | rule ℓ α p ts dl nx c vf =>
    have hI := interp_mono T τ _ hE.1 _ _ hm
    have hc : c.sem (Interp P.prog ⟨T, τ, D, y.2.1, y.2.2⟩) ∅ ⊆ c.sem (Interp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅ := by
      rw [Ord.interp_fold, Ord.interp_fold]; exact clause_mono hI c (hE.2 c rfl).1 (hE.2 c rfl).2 ∅
    cases dl with
    | none =>
      cases nx with
      | none =>
        intro o ho; left
        simp only [Ext.Update] at ho
        cases α <;> exact ho
      | some N =>
        rintro o (ho | ⟨d, ⟨v, hv, a, ha, rfl⟩, rfl⟩)
        · exact .inl ho
        · exact .inr (.inr ⟨_, ⟨v, hc hv, a, ha, rfl⟩, rfl⟩)
    | some N =>
      simp only [Ext.Update]
      split
      · intro o ho; left; cases α <;> exact ho
      · rintro o (ho | ⟨d, ⟨v, hv, a, ha, rfl⟩, rfl⟩)
        · exact .inl ho
        · exact .inr (.inr ⟨_, ⟨v, hc hv, a, ha, rfl⟩, rfl⟩)
  | _ => exact fun o ho => .inl ho

theorem dholds_later {last : Bool} {len : ℕ} {T : Tables Voc} {τ : ℕ} {D : Set (REv Voc)}
    {E : Set Voc.ℰ × Set Voc.ℰ} {r : Item Voc.toNames} (hE : DepPN P E r) {x y : Acts Voc}
    (hm : Moves D E.1 E.2 x y) (hg : Grows x y) (h : DHolds P last len T τ D x r) :
    DHolds P last len T τ D y r := fun o ho =>
  (update_duties_mono P hE last len T τ D hm ho).elim id fun h' => hg.1 (h h')

theorem dholds_self (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (r : Item Voc.toNames)
    (x : Acts Voc) (h : Update P last len T τ D r x = x) : DHolds P last len T τ D x r := by
  intro o ho; rw [h] at ho; exact ho

theorem dholds_update {E : Set Voc.ℰ × Set Voc.ℰ} {r : Item Voc.toNames} (hE : DepPN P E r) (last : Bool) (len : ℕ)
    (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc)) (x : Acts Voc) (h : ¬ TouchesPN last E r) :
    DHolds P last len T τ D (Update P last len T τ D r x) r := by
  have hm := update_moves P last len T τ D E r x h
  have hd := update_duties_mono P hE last len T τ D hm
  intro o ho
  rcases hd ho with h1 | h1
  · exact h1
  · exact h1

theorem once_dholds (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ) (hE : ∀ r, DepPN P (E r) r) :
    ∀ (rs : List (Item Voc.toNames)) (x : Acts Voc), OnceOkPN last E rs →
      ∀ r ∈ rs, DHolds P last len T τ D (pass P last len rs T τ D x) r
  | [], _, _ => by simp
  | r :: rs, x, ⟨h1, h2⟩ => by
    intro r' hr'
    have hp : pass P last len (r :: rs) T τ D x = pass P last len rs T τ D (Update P last len T τ D r x) := rfl
    rw [hp]
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact dholds_later P (hE r')
        (pass_moves P last len T τ D (E r') rs _ fun r'' hr'' => h1 r'' (List.mem_cons_of_mem _ hr''))
        (pass_grows P last len T τ D rs _)
        (dholds_update P (hE r') last len T τ D x (h1 r' List.mem_cons_self))
    · exact once_dholds last len T τ D E hE rs _ h2 r' hr'

theorem section_dholds (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ) (hE : ∀ r, DepPN P (E r) r) (s : SecKind × List (Item Voc.toNames))
    (x y : Acts Voc) (ho : s.1 = .once → OnceOkPN last E s.2)
    (hs : runSection P last len s T τ D x = some y) : ∀ r ∈ s.2, DHolds P last len T τ D y r := by
  unfold Ext.runSection at hs
  split at hs
  · next hk => cases hs; exact once_dholds P last len T τ D E hE s.2 x (ho hk)
  · obtain ⟨_, hfix⟩ := Paper.repeat_spec hs
    intro r hr
    exact dholds_self P last len T τ D r y (pass_fix P last len T τ D s.2 y hfix r hr)

/-- **The program records the duties of its rules, with polarities.** -/
theorem keep_dholds (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ) (hE : ∀ r, DepPN P (E r) r) :
    ∀ (ss : List (SecKind × List (Item Voc.toNames))) (x y : Acts Voc), OrderOkPN last E ss →
      runSections P last len T τ D ss x = some y → ∀ s ∈ ss, ∀ r ∈ s.2, DHolds P last len T τ D y r
  | [], _, _, _, _ => by simp
  | s :: ss, x, y, ⟨hlater, honce, hrest⟩, hs => by
    simp only [Ext.runSections, Option.bind_eq_some_iff] at hs
    obtain ⟨z, hz, hy⟩ := hs
    intro s' hs' r hr
    rcases List.mem_cons.1 hs' with rfl | hs'
    · have hzr := section_dholds P last len T τ D E hE s' x z honce hz r hr
      obtain ⟨ha, hg⟩ := sections_moves P last len T τ D (E r) ss z y
        (fun s'' hs'' r' hr' => hlater r hr s'' hs'' r' hr') hy
      exact dholds_later P (hE r) ha hg hzr
    · exact keep_dholds last len T τ D E hE ss z y hrest hy s' hs' r hr

/-- **One saturation records the duties of the rules.** -/
theorem saturate_dholds (last : Bool) (len : ℕ) (T : Tables Voc) (Ω : Duties Voc) (τ : ℕ)
    (D : Set (REv Voc)) (O : Set (Duty Voc)) (E : Item Voc.toNames → Set Voc.ℰ × Set Voc.ℰ)
    (hE : ∀ r, DepPN P (E r) r) (hord : OrderOkPN last E (Draft.sections P.prog.items none))
    {s' : XState Voc} {C N : Set (REv Voc)}
    (h : Ext.Saturate P last len T Ω τ D O = some (s', C, N)) :
    ∀ r ∈ P.prog.items, (∃ sec ∈ (Draft.sections P.prog.items none), r ∈ sec.2) → DHolds P last len T τ D (s'.Ω, C, N) r := by
  unfold Ext.Saturate at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨y, hy, hs', hCN⟩ := h
  have hk := keep_dholds P last len T τ D E hE (Draft.sections P.prog.items none) _ y hord hy
  have hyeq : y = (s'.Ω, C, N) := by rw [← hs', ← hCN]
  subst hyeq
  exact fun r _ ⟨sec, hsec, hr⟩ => hk sec hsec r hr

end EnfflashVerified.Keep
