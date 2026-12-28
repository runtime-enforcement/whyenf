/-
  C3, deferred effects: the clauses of `EVENTUALLY` (and of a suppressed `ALWAYS`) that
  `evCls` builds are covered by those of the rule `futEv` of the logic.

  `evCls` keeps clauses whose trigger is trivial (no guards, filter `TT`) and whose effects
  take effect now, and defers their effects. The logic's rule wants clauses with trigger `⊤`
  (`Uncond`), and a nonempty set unless `0 ∈ I`. The clauses of the logic are first weakened
  to trigger `⊤` (`Rw.weaken`); if there are none and `0 ∉ I`, `replay` has checked that a
  compiler clause has an effect, and a clause of the logic is made for it (any set of
  clauses is weaker than the empty one). That clause's effect must be fixed by the renaming
  of lets (`Corr`): the compiler's clauses are renamed (`renCl`), and renaming is idempotent
  (`FixIdem`).
-/
import Proof.Compiler.Guard

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- Renaming the lets twice is renaming them once. -/
def FixIdem (m : Enf.LetMap) : Prop :=
  ∀ b e, Enf.fixPredicateNames m b (Enf.fixPredicateNames m b e) = Enf.fixPredicateNames m b e

theorem fixed_of_ren {m : Enf.LetMap} (hid : FixIdem m) (e : Enf.Effect) :
    Enf.Effect.mapPredicate (Enf.fixPredicateNames m) (Enf.Effect.mapPredicate (Enf.fixPredicateNames m) e) =
      Enf.Effect.mapPredicate (Enf.fixPredicateNames m) e := by
  have h' : ∀ b e, Enf.fixPredicateNames m b (Enf.fixPredicateNames m b e) = Enf.fixPredicateNames m b e := hid
  cases e <;> simp [Enf.Effect.mapPredicate, h']

/-- The effects of renamed clauses are fixed by the renaming. -/
theorem fixed_renCl {m : Enf.LetMap} (hid : FixIdem m) {cs0 : List Enf.Clause} :
    ∀ cl ∈ cs0.map (renCl m), ∀ e ∈ cl.effects, Enf.Effect.mapPredicate (Enf.fixPredicateNames m) e = e := by
  intro cl hcl e he
  obtain ⟨cl0, -, rfl⟩ := List.mem_map.1 hcl
  obtain ⟨e0, -, rfl⟩ := List.mem_map.1 he
  exact fixed_of_ren hid e0

theorem mapM_except_forall₂ {α β ε : Type} {f : α → Except ε β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → List.Forall₂ (fun x y => f x = .ok y) xs ys
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h; cases h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | error e => simp only [hxs] at h; cases h
      | ok ys' =>
        simp only [hxs] at h; cases h
        exact .cons hx (mapM_except_forall₂ hxs)

/-- A trivial trigger: no guards, filter `TT`. -/
def Trivial (t : Enf.Trigger) : Prop := t.guards = [] ∧ t.filter.form = .TT

/-- A clause with a trivial trigger corresponds to any clause of the logic with trigger `⊤`
    and its effect. -/
theorem corr_trivial {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {cl : Enf.Clause}
    {e : Enf.Effect} {l : LEff S.voc} (ht : Trivial cl.trigger)
    (hfix : Enf.Effect.mapPredicate (Enf.fixPredicateNames m) e = e) (hec : EffCorr N ctx m e l) :
    Corr P N ctx m ⟨.top, l⟩ cl e := by
  obtain ⟨hg, hf⟩ := ht
  have htf : EF.triggerFormula cl.trigger = cl.trigger.filter := triggerFormula_nil hg
  rcases hfl : cl.trigger.filter with ⟨ff, fi⟩
  rw [hfl] at hf htf
  have hf' : ff = .TT := hf
  subst hf'
  refine ⟨by rw [htf]; rfl, hec, hfix, .top, by rw [htf]; rfl, ?_, fun _ _ _ _ h => h⟩
  intro y hy; simp [Draft.Formula.fv] at hy

/-- The clauses that `evCls` keeps and how it defers them. -/
def EvRel (i : Efc.Interval) (held : Option Enf.Held) (cl cl' : Enf.Clause) : Prop :=
  Trivial cl.trigger ∧ cl'.trigger = cl.trigger ∧ (∀ e ∈ cl.effects, Enf.Effect.isSimple e = true) ∧
    List.Forall₂ (fun e e' => Enf.Effect.eventualize i held e = .ok e') cl.effects cl'.effects

theorem evCls_rel {i : Efc.Interval} {held : Option Enf.Held} {cauOnly : Bool} {cs cls : List Enf.Clause}
    (h : Enf.evCls i held cauOnly cs = some cls) : List.Forall₂ (EvRel i held) cs cls := by
  refine (mapM_forall₂ h).imp fun cl cl' hc => ?_
  have htt : cl.trigger.filter.form = .TT := by
    cases hff : cl.trigger.filter.form <;> simp_all
  simp only [htt, Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.and_true] at hc
  obtain ⟨⟨hg, hsimp⟩, hc⟩ := hc
  · split at hc
    · rename_i effs heffs
      cases hc
      refine ⟨⟨by simpa using hg, htt⟩, rfl, ?_, mapM_except_forall₂ heffs⟩
      · intro e he
        split at hsimp
        · have := List.all_eq_true.1 hsimp e he
          cases e <;> simp_all [Enf.Effect.isSimple]
        · exact List.all_eq_true.1 hsimp e he
    · cases hc

theorem eventualize_inv {i : Efc.Interval} {held : Option Enf.Held} {e e' : Enf.Effect}
    (h : Enf.Effect.eventualize i held e = .ok e') :
    (∃ r ts, e = .cau r ts ∧ e' = .evCau i r ts held) ∨ (∃ r ts, e = .sup r ts ∧ e' = .evSup i r ts held) := by
  cases e <;> simp [Enf.Effect.eventualize] at h
  · subst h; exact .inl ⟨_, _, rfl, rfl⟩
  · subst h; exact .inr ⟨_, _, rfl, rfl⟩

/-- An interval of a formula has a member. -/
theorem interval_mem {i : Efc.Interval} {I : Draft.Interval} (h : interval i = some I) : ∃ b : ℕ, b ∈ I := by
  cases i with
  | B a b =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, h⟩ := h
    split at h
    · cases h; rename_i hxy; exact ⟨x, le_rfl, fun _ hh => by cases hh; exact_mod_cast hxy⟩
    · cases h
  | U a =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h
    cases h; exact ⟨x, le_rfl, fun _ hh => by cases hh⟩

theorem covers_one' {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {c : LClause S.voc}
    {cs : List Enf.Clause} {cl : Enf.Clause} {e : Enf.Effect} (hcl : cl ∈ cs) (he : e ∈ cl.effects)
    (h : Corr P N ctx m c cl e) : Covers P N ctx m {c} cs := by
  intro c' hc'; rw [Set.mem_singleton_iff] at hc'; subst hc'
  exact ⟨cl, hcl, e, he, h⟩

theorem seconds_min {a : Span} {x : ℕ} (h : seconds a = some x) : a.minSeconds = (x : Int) := by
  cases a <;> simp only [seconds] at h <;> (try split at h) <;> simp_all [Span.minSeconds] <;> omega

/-- The delay of `setB B i0` lies in the interval of `i0`. -/
theorem setB_delay {i0 : Efc.Interval} {I : Draft.Interval} (hI : interval i0 = some I) (B : Span) :
    ∃ b : ℕ, delayOf (Enf.setB B i0) = some (b : Int) ∧ b ∈ I := by
  cases i0 with
  | B a c =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
    obtain ⟨x, hx, y, hy, h⟩ := hI
    split at h
    · cases h; rename_i hxy
      exact ⟨y, by simp [Enf.setB, delayOf, seconds_min hy], by exact_mod_cast hxy, fun _ hh => by cases hh; exact le_rfl⟩
    · cases h
  | U a =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
    obtain ⟨x, hx, h⟩ := hI
    cases h
    have ha := seconds_min hx
    by_cases hle : a.minSeconds ≤ B.minSeconds
    · refine ⟨B.minSeconds.toNat, by simp [Enf.setB, hle, delayOf]; omega, ?_, fun _ hh => by cases hh⟩
      exact_mod_cast (by omega : x ≤ B.minSeconds.toNat)
    · rw [ha] at hle
      exact ⟨x, by simp [Enf.setB, delayOf, ha, hle], le_rfl, fun _ hh => by cases hh⟩

section ev
variable {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {m : Enf.LetMap}

/-- Deferring the effects of covered clauses with trivial triggers covers the deferred clauses. -/
theorem covers_defer {i : Efc.Interval} {held : Option Enf.Held} {C : Set (LClause S.voc)}
    {cs cls : List Enf.Clause} (hcov : Covers P N ctx m C cs) (R : List.Forall₂ (EvRel i held) cs cls) (b : ℕ)
    (ξ : UFormula S.voc) (hevok : EvOk N ctx m i held b ξ) :
    Covers P N ctx m (deferEv b ξ '' C) cls := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨cl, hcl, e, he, hcorr⟩ := hcov c hc
  obtain ⟨cl', hcl', ht, htr, -, RE⟩ := forall₂_right R cl hcl
  obtain ⟨e', he', hev⟩ := forall₂_right RE e he
  obtain ⟨-, hec, hfix, -⟩ := hcorr
  have htriv : Trivial cl'.trigger := htr ▸ ht
  refine ⟨cl', hcl', e', he', ?_⟩
  rcases eventualize_inv hev with ⟨r, ts', rfl, rfl⟩ | ⟨r, ts', rfl, rfl⟩
  · simp only [EffCorr] at hec
    have hd : deferEv b ξ c = ⟨.top, .ev .plus b (N.ev r) (terms N ts') ξ⟩ := by
      unfold deferEv; rw [hec]
    rw [hd]
    exact corr_trivial htriv (by simpa [Enf.Effect.mapPredicate] using hfix) ⟨b, ξ, rfl, hevok⟩
  · simp only [EffCorr] at hec
    have hd : deferEv b ξ c = ⟨.top, .ev .minus b (N.ev r) (terms N ts') ξ⟩ := by
      unfold deferEv; rw [hec]
    rw [hd]
    exact corr_trivial htriv (by simpa [Enf.Effect.mapPredicate] using hfix) ⟨b, ξ, rfl, hevok⟩

/-- **`EVENTUALLY`**: the deferred clauses are covered by those of `futEv`. -/
theorem ev_sound (hid : FixIdem m) (d₀ : S.voc.𝔻) {i : Efc.Interval} {I : Draft.Interval}
    (hI : interval i = some I) {held : Option Enf.Held} {cauOnly : Bool} {φ : UFormula S.voc}
    {g : Enf.TF} {φg : UFormula S.voc} (hpg : g.plain = true) (hφg : formula N g = some φg)
    (hsem : ∀ σ v j, φg.sat σ v j ↔ φ.sat σ v j)
    (hheld : Enf.heldOk ctx m ctx.held (Enf.setB ctx.b i) g held = true)
    {𝒞 : Logic.CSet S.voc} (hr : Rw Γ P .C φ 𝒞) {C : Set (LClause S.voc)} (hC : C ∈ 𝒞)
    {cs0 cls : List Enf.Clause} (hcov : Covers P N ctx m C (cs0.map (renCl m)))
    (he : Enf.evCls (Enf.setB ctx.b i) held cauOnly (cs0.map (renCl m)) = some cls)
    (hne : i.hasZero = true ∨ cls.any (!·.effects.isEmpty) = true) :
    ∃ 𝒞' : Logic.CSet S.voc, Rw Γ P .C (.«until» I .top φ) 𝒞' ∧ ∃ C' ∈ 𝒞', Covers P N ctx m C' cls := by
  have R := evCls_rel he
  have hfixd := fixed_renCl hid (cs0 := cs0)
  obtain ⟨b, hdl, hb⟩ := setB_delay hI ctx.b
  -- clauses with trigger `⊤`, covered by the compiler's, nonempty unless `0 ∈ I`
  obtain ⟨C1, hr1, hcov1, hun1, hne1⟩ : ∃ C1 : Set (LClause S.voc), Rw Γ P .C φ {C1} ∧
      Covers P N ctx m C1 (cs0.map (renCl m)) ∧ Uncond C1 ∧ (C1 ≠ ∅ ∨ 0 ∈ I) := by
    by_cases hC0 : C = ∅
    · subst hC0
      have weak : ∀ C1 : Set (LClause S.voc), Rw Γ P .C φ {C1} := fun C1 =>
        .weaken hr (fun C' hC' => ⟨∅, hC, fun c hc => absurd hc (Set.notMem_empty c)⟩)
      rcases hne with hz | hany
      · exact ⟨∅, weak ∅, fun c hc => absurd hc (Set.notMem_empty c), fun c hc => absurd hc (Set.notMem_empty c),
          .inr ((interval_hasZero hI).1 hz)⟩
      · obtain ⟨cl', hcl', hne'⟩ := List.any_eq_true.1 hany
        obtain ⟨cl, hcl, hrel⟩ := forall₂_left R cl' hcl'
        obtain ⟨ht, -, hsimp, RE⟩ := hrel
        obtain ⟨e, he⟩ : ∃ e, e ∈ cl.effects := by
          cases hce : cl.effects with
          | nil => rw [hce, List.forall₂_nil_left_iff] at RE; simp [RE] at hne'
          | cons e _ => exact ⟨e, .head _⟩
        have hfe := hfixd cl hcl e he
        obtain ⟨l, hl, hnow⟩ : ∃ l : LEff S.voc, EffCorr N ctx m e l ∧ ∃ α e' ts, l = .now α e' ts := by
          have := hsimp e he
          cases e <;> simp [Enf.Effect.isSimple] at this
          · exact ⟨_, rfl, _, _, _, rfl⟩
          · exact ⟨_, rfl, _, _, _, rfl⟩
        refine ⟨{⟨.top, l⟩}, weak _, covers_one' hcl he (corr_trivial ht hfe hl), ?_, .inl (Set.singleton_ne_empty _)⟩
        intro c hc; rw [Set.mem_singleton_iff] at hc; subst hc; exact ⟨rfl, hnow⟩
    · refine ⟨(fun c => (⟨.top, c.eff⟩ : LClause S.voc)) '' C, .weaken hr ?_, ?_, ?_,
        .inl (by simpa [Set.image_eq_empty] using hC0)⟩
      · intro C' hC'; rw [Set.mem_singleton_iff] at hC'; subst hC'
        refine ⟨C, hC, fun c hc => ⟨_, ⟨c, hc, rfl⟩, rfl, ?_, fun _ _ _ _ _ => trivial⟩⟩
        intro y hy
        simp only [LClause.vars, Draft.Formula.fv, Set.empty_union] at hy
        exact .inr hy
      · rintro _ ⟨c, hc, rfl⟩
        obtain ⟨cl, hcl, e, he, hcorr⟩ := hcov c hc
        obtain ⟨cl', -, hrel⟩ := forall₂_right R cl hcl
        exact ⟨cl, hcl, e, he, corr_trivial hrel.1 hcorr.2.2.1 hcorr.2.1⟩
      · rintro _ ⟨c, hc, rfl⟩
        obtain ⟨cl, hcl, e, he, hcorr⟩ := hcov c hc
        obtain ⟨cl', -, hrel⟩ := forall₂_right R cl hcl
        have hec := hcorr.2.1
        have := hrel.2.2.1 e he
        refine ⟨rfl, ?_⟩
        cases e <;> simp [Enf.Effect.isSimple] at this
        · exact ⟨_, _, _, hec⟩
        · exact ⟨_, _, _, hec⟩
  exact ⟨_, .futEv d₀ hb hr1, _, ⟨C1, rfl, hun1, hne1, rfl⟩, covers_defer hcov1 R b _
    ⟨hdl, i, I, g, φ, φg, rfl, hI, hb, rfl, hpg, hφg, hsem, hheld⟩⟩

end ev

end EnfflashVerified
