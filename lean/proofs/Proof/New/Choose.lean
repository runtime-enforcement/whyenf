import Proof.New.Lift
import Efc.Choose

/-! # A policy with values for quantifiers implies the old one (`choose_holds`) -/
namespace EnfflashVerified.Choose
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen
variable {M : Meaning}

/-! ## A term for a variable -/

section
variable {x : String} {s : Term}

mutual
theorem eval_sub {v : String → Value} : ∀ t : Term, (Term.sub x s t).value M v = t.value M (Function.update v x (s.value M v))
  | .var z => by
      by_cases h : z = x
      · subst h; simp [Term.sub, ops]
      · simp [Term.sub, ops, h]
  | .const _ => by simp only [Term.sub, ops]
  | .app f ts => by simp only [Term.sub, ops, evals_sub ts]
theorem evals_sub {v : String → Value} : ∀ ts : List Term,
    (Term.subs x s ts).map (Draft.Term.value M v) = ts.map (Draft.Term.value M (Function.update v x (s.value M v)))
  | [] => rfl
  | t :: ts => by rw [Term.subs, List.map_cons, List.map_cons, eval_sub t, evals_sub ts]
end

theorem same_sat {φ φ' : MFOTL} (hc : (!(fvL φ).contains x && aggOk φ) = true) (h : some φ = some φ') {σ v i} :
    φ'.On M σ v i ↔ φ.On M σ (Function.update v x (s.value M v)) i := by
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hc
  have e : ∀ z ∈ fvL φ, v z = Function.update v x (s.value M v) z := fun z hz => by
    rw [Function.update_of_ne]; exact fun e => hc.1 (e ▸ hz)
  exact ⟨sat_fvL hc.2 e, sat_fvL hc.2 fun z hz => (e z hz).symm⟩

/-- `φ[s/x]` says of `v` what `φ` says of `v` with the value of `s` for `x`. -/
theorem sub_sat : ∀ {φ φ' : MFOTL}, sub x s φ = some φ' → ∀ {σ v i},
    φ'.On M σ v i ↔ φ.On M σ (Function.update v x (s.value M v)) i := by
  intro φ
  induction φ with
  | top | agg => intro φ' h; unfold sub at h; split at h; exacts [same_sat ‹_› h, by cases h]
  | pred e ts =>
    intro φ' h; unfold sub at h; split at h
    · exact same_sat ‹_› h
    · cases h; intro σ v i; simp only [ops, evals_sub]
  | eq t c =>
    intro φ' h; unfold sub at h; split at h
    · exact same_sat ‹_› h
    · cases t with
      | var z =>
        cases s with
        | var y =>
          simp only at h
          split at h
          · rename_i hz; cases h; subst hz; intro σ v i; simp only [ops, Function.update_self]
          · cases h
        | _ => cases h
      | const _ => cases h
      | app f ts => cases h; intro σ v i; simp only [ops, evals_sub]
  | neg φ ih =>
    intro φ' h; unfold sub at h; split at h
    · exact same_sat ‹_› h
    · obtain ⟨χ, h1, rfl⟩ := Option.map_eq_some_iff.1 h; intro σ v i; exact not_congr (ih h1)
  | note _ φ ih =>
    intro φ' h; unfold sub at h; split at h
    · exact same_sat ‹_› h
    · obtain ⟨χ, h1, rfl⟩ := Option.map_eq_some_iff.1 h; intro σ v i; exact ih h1
  | next _ φ ih | prev _ φ ih =>
    intro φ' h; unfold sub at h; split at h
    · exact same_sat ‹_› h
    · obtain ⟨χ, h1, rfl⟩ := Option.map_eq_some_iff.1 h; intro σ v i; simp only [ops, ih h1]
  | and φ ψ ih1 ih2 | since _ φ ψ ih1 ih2 | «until» _ φ ψ ih1 ih2 =>
    intro φ' h; unfold sub at h; split at h
    · exact same_sat ‹_› h
    · obtain ⟨χ, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ω, h2, rfl⟩ := Option.map_eq_some_iff.1 h; intro σ v i; simp only [ops, ih1 h1, ih2 h2]
  | letin e xs φ ψ _ ih =>
    intro φ' h; unfold sub at h; split at h
    · exact same_sat ‹_› h
    · obtain ⟨χ, h1, rfl⟩ := Option.map_eq_some_iff.1 h; intro σ v i; exact ih h1 (σ := ext M σ e xs φ σ)
  | ex z φ ih =>
    intro φ' h; unfold sub at h; split at h
    · exact same_sat ‹_› h
    · dsimp only at h
      split at h
      · cases h
      rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, not_or] at hc
      obtain ⟨χ, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      intro σ v i
      refine on_ex.trans ((exists_congr fun d => (ih h1).trans ?_).trans on_ex.symm)
      have : s.value M (Function.update v z d) = s.value M v := eval_fv s fun y hy => by
        rw [Function.update_of_ne]; exact fun e => hc.2 (e ▸ hy)
      exact iff_of_eq (congrArg (φ.On M σ · i) (by rw [this, Function.update_comm hc.1]))
end

/-! ## More events -/

/-- From `σ` to `σ'`, the events of `G` may only come, those of `H` only go, and the others stay. -/
def More (G H : List String) (σ σ' : Read) : Prop :=
  σ.τ = σ'.τ ∧ ∀ q a j, (q ∉ H → (q, a) ∈ σ.D j → (q, a) ∈ σ'.D j) ∧ (q ∉ G → (q, a) ∈ σ'.D j → (q, a) ∈ σ.D j)

theorem More.sat_iff {G H σ σ' φ} (h : More G H σ σ') (hn : ((names φ).all fun q => !(G ++ H).contains q) = true) {v j} :
    φ.On M σ v j ↔ φ.On M σ' v j :=
  uses_sat (P := {q | q ∈ names φ}) (fun _ h => h) h.1 (fun q hq a j => by
    have := List.all_eq_true.1 hn q hq
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.mem_append, not_or] at this
    exact ⟨(h.2 q a j).1 this.2, (h.2 q a j).2 this.1⟩) v j

/-- `a → b` (`p`), or `b → a`. -/
def To (p : Bool) (a b : Prop) : Prop := if p then a → b else b → a

theorem mono_sat : ∀ {φ : MFOTL} {G H p σ σ'}, mono G H p φ = true → More G H σ σ' → ∀ {v j}, To p (φ.On M σ v j) (φ.On M σ' v j)
  | top, _, _, p, _, _, _, _, _, _ => by cases p <;> exact id
  | eq _ _, _, _, p, _, _, _, _, _, _ => by cases p <;> exact id
  | pred e ts, G, H, p, σ, σ', h, hm, v, j => by
      simp only [mono, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h
      cases p
      · exact (hm.2 e _ j).2 (by simpa using h.1)
      · exact (hm.2 e _ j).1 (by simpa using h.2)
  | neg φ, _, _, p, _, _, h, hm, v, j => by
      have := mono_sat (φ := φ) h hm (v := v) (j := j)
      cases p
      · exact fun g k => g (this k)
      · exact fun g k => g (this k)
  | note _ φ, _, _, _, _, _, h, hm, v, j => mono_sat (φ := φ) h hm (v := v) (j := j)
  | ex x φ, _, _, p, _, _, h, hm, v, j => by
      have := fun d => mono_sat (φ := φ) h hm (v := Function.update v x d) (j := j)
      cases p <;> exact fun ⟨d, g⟩ => ⟨d, this d g⟩
  | next _ φ, _, _, p, _, _, h, hm, v, j => by
      have := mono_sat (φ := φ) h hm (v := v) (j := j + 1)
      cases p <;> simp only [To, ops, hm.1] <;> exact fun g => ⟨this g.1, g.2⟩
  | Draft.Formula.prev _ φ, _, _, p, _, _, h, hm, v, j => by
      have := mono_sat (φ := φ) h hm (v := v) (j := j - 1)
      cases p <;> simp only [To, ops, hm.1] <;> exact fun g => ⟨g.1, this g.2.1, g.2.2⟩
  | .and φ ψ, _, _, p, _, _, h, hm, v, j => by
      simp only [mono, Bool.and_eq_true] at h
      have h1 := mono_sat h.1 hm (v := v) (j := j)
      have h2 := mono_sat h.2 hm (v := v) (j := j)
      cases p <;> exact fun g => ⟨h1 g.1, h2 g.2⟩
  | since _ φ ψ, _, _, p, _, _, h, hm, v, j => by
      simp only [mono, Bool.and_eq_true] at h
      have h1 := fun j => mono_sat h.1 hm (v := v) (j := j)
      have h2 := fun j => mono_sat h.2 hm (v := v) (j := j)
      cases p <;> simp only [To, ops, hm.1] <;> exact fun ⟨k, a, b, c, d⟩ => ⟨k, a, b, h2 k c, fun m x y => h1 m (d m x y)⟩
  | «until» _ φ ψ, _, _, p, _, _, h, hm, v, j => by
      simp only [mono, Bool.and_eq_true] at h
      have h1 := fun j => mono_sat h.1 hm (v := v) (j := j)
      have h2 := fun j => mono_sat h.2 hm (v := v) (j := j)
      cases p <;> simp only [To, ops, hm.1] <;> exact fun ⟨k, a, b, c, d⟩ => ⟨k, a, b, h2 k c, fun m x y => h1 m (d m x y)⟩
  | agg ys op ts gs φ, G, H, p, σ, σ', h, hm, v, j => by
      have : (agg ys op ts gs φ).On M σ v j ↔ (agg ys op ts gs φ).On M σ' v j := hm.sat_iff (φ := agg ys op ts gs φ) h
      cases p
      · exact this.2
      · exact this.1
  | letin e xs φ ψ, G, H, p, σ, σ', h, hm, v, j => by
      unfold mono at h
      split at h
      · rename_i hn
        refine mono_sat (φ := ψ) (σ := ext M σ e xs φ σ) (σ' := ext M σ' e xs φ σ') h ⟨hm.1, fun q a k => ?_⟩
        rw [mem_ext, mem_ext]
        exact ⟨fun hq => Or.imp ((hm.2 q a k).1 hq) fun ⟨x, w, y, z⟩ => ⟨x, w, y, (hm.sat_iff hn).1 z⟩,
          fun hq => Or.imp ((hm.2 q a k).2 hq) fun ⟨x, w, y, z⟩ => ⟨x, w, y, (hm.sat_iff hn).2 z⟩⟩
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨-, h⟩ := h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine mono_sat (φ := ψ) (σ := ext M σ e xs φ σ) (σ' := ext M σ' e xs φ σ') h2 ⟨hm.1, fun q a k => ?_⟩
          rw [mem_ext, mem_ext]
          refine ⟨fun hq => Or.imp ((hm.2 q a k).1 hq) fun ⟨x, w, y, z⟩ => ⟨x, w, y, mono_sat h1 hm z⟩, fun hq => ?_⟩
          simp only [List.mem_cons, not_or] at hq
          exact Or.imp ((hm.2 q a k).2 hq.2) fun h => absurd h.1 hq.1
        · refine mono_sat (φ := ψ) (σ := ext M σ e xs φ σ) (σ' := ext M σ' e xs φ σ') h2 ⟨hm.1, fun q a k => ?_⟩
          rw [mem_ext, mem_ext]
          refine ⟨fun hq => ?_, fun hq => Or.imp ((hm.2 q a k).2 hq) fun ⟨x, w, y, z⟩ => ⟨x, w, y, mono_sat h1 hm z⟩⟩
          simp only [List.mem_cons, not_or] at hq
          exact Or.imp ((hm.2 q a k).1 hq.2) fun h => absurd h.1 hq.1

/-! ## The new policy -/

/-- `φ'` implies `φ` (`p`), or is implied by it, on every trace. -/
def Dir (M : Meaning) (p : Bool) (φ' φ : MFOTL) : Prop := ∀ σ v j, To p (φ'.On M σ v j) (φ.On M σ v j)

theorem Dir.refl {p φ} : Dir M p φ φ := by intro _ _ _; cases p <;> exact id

theorem Dir.neg {p φ' φ} (h : Dir M (!p) φ' φ) : Dir M p (.neg φ') (.neg φ) := by
  intro σ v j
  have := h σ v j
  cases p <;> exact fun g k => g (this k)

theorem Dir.ex {p x φ' φ} (h : Dir M p φ' φ) : Dir M p (.ex x φ') (.ex x φ) := by
  intro σ v j
  have := fun d => h σ (Function.update v x d) j
  cases p <;> exact fun ⟨d, g⟩ => ⟨d, this d g⟩

theorem Dir.and {p φ' φ ψ' ψ} (h1 : Dir M p φ' φ) (h2 : Dir M p ψ' ψ) : Dir M p (.and φ' ψ') (.and φ ψ) := by
  intro σ v j
  have h1 := h1 σ v j
  have h2 := h2 σ v j
  cases p <;> exact fun g => ⟨h1 g.1, h2 g.2⟩

theorem Dir.next {p I φ' φ} (h : Dir M p φ' φ) : Dir M p (.next I φ') (.next I φ) := by
  intro σ v j
  have := h σ v (j + 1)
  cases p <;> exact fun g => ⟨this g.1, g.2⟩

theorem Dir.prev {p I φ' φ} (h : Dir M p φ' φ) : Dir M p (.prev I φ') (.prev I φ) := by
  intro σ v j
  have := h σ v (j - 1)
  cases p <;> exact fun g => ⟨g.1, this g.2.1, g.2.2⟩

theorem Dir.since {p I φ' φ ψ' ψ} (h1 : Dir M p φ' φ) (h2 : Dir M p ψ' ψ) : Dir M p (.since I φ' ψ') (.since I φ ψ) := by
  intro σ v j
  have h1 := h1 σ v
  have h2 := h2 σ v
  cases p <;> exact fun ⟨k, a, b, c, d⟩ => ⟨k, a, b, h2 k c, fun m x y => h1 m (d m x y)⟩

theorem Dir.until {p I φ' φ ψ' ψ} (h1 : Dir M p φ' φ) (h2 : Dir M p ψ' ψ) : Dir M p (.«until» I φ' ψ') (.«until» I φ ψ) := by
  intro σ v j
  have h1 := h1 σ v
  have h2 := h2 σ v
  cases p <;> exact fun ⟨k, a, b, c, d⟩ => ⟨k, a, b, h2 k c, fun m x y => h1 m (d m x y)⟩

theorem Dir.trans {p a b c} (h1 : Dir M p a b) (h2 : Dir M p b c) : Dir M p a c := by
  intro σ v j
  have h1 := h1 σ v j
  have h2 := h2 σ v j
  cases p
  · exact fun h => h1 (h2 h)
  · exact fun h => h2 (h1 h)

/-- The rest of a let. -/
theorem Dir.rest {p e xs φ ψ' ψ} (h : Dir M p ψ' ψ) : Dir M p (.letin e xs φ ψ') (.letin e xs φ ψ) :=
  fun σ v j => h (ext M σ e xs φ σ) v j

/-- The body of a let that is only to be true (`q`), or only to be false. -/
theorem Dir.body {p q e xs φ' φ ψ} (h : Dir M q φ' φ)
    (hq : if q then mono [e] [] p ψ = true else mono [] [e] p ψ = true) : Dir M p (.letin e xs φ' ψ) (.letin e xs φ ψ) := by
  intro σ v j
  cases q
  · refine mono_sat (φ := ψ) (σ := ext M σ e xs φ' σ) (σ' := ext M σ e xs φ σ) hq ⟨rfl, fun q a k => ?_⟩
    rw [mem_ext, mem_ext]
    refine ⟨fun hq => Or.imp id fun g => absurd g.1 (by simpa using hq), fun _ => Or.imp id fun ⟨x, w, y, z⟩ => ⟨x, w, y, h σ w k z⟩⟩
  · refine mono_sat (φ := ψ) (σ := ext M σ e xs φ' σ) (σ' := ext M σ e xs φ σ) hq ⟨rfl, fun q a k => ?_⟩
    rw [mem_ext, mem_ext]
    refine ⟨fun _ => Or.imp id fun ⟨x, w, y, z⟩ => ⟨x, w, y, h σ w k z⟩, fun hq => Or.imp id fun g => absurd g.1 (by simpa using hq)⟩

/-- **A value for `EXISTS`**, whatever the term is. -/
theorem put_ex {t x φ' φ₀ φ} (h : Dir M true φ' φ) (h0 : Dir M true φ₀ (.ex x φ)) : Dir M true (put t x φ' φ₀) (.ex x φ) := by
  unfold put
  rcases h1 : t.bind fun t => sub x t φ' with _ | χ
  · exact h0
  · obtain ⟨s, -, h2⟩ := Option.bind_eq_some_iff.1 h1
    exact fun σ v j g => ⟨s.value M v, h σ _ j ((sub_sat h2).1 g)⟩

/-- **A value for `FORALL`**. -/
theorem put_all {t x φ' φ₀ φ} (h : Dir M false φ' φ) (h0 : Dir M false φ₀ (.neg (.ex x (.neg φ)))) :
    Dir M false (put t x φ' φ₀) (.neg (.ex x (.neg φ))) := by
  unfold put
  rcases h1 : t.bind fun t => sub x t φ' with _ | χ
  · exact h0
  · obtain ⟨s, -, h2⟩ := Option.bind_eq_some_iff.1 h1
    exact fun σ v j g => (sub_sat h2).2 (h σ _ j (Classical.byContradiction fun k => g ⟨s.value M v, k⟩))

theorem Dir.note {p h φ' φ} (g : Dir M p φ' φ) : Dir M p (.note h φ') (.note h φ) := g

/-- `values` goes the way that `p` says, for every choice of the terms, if `weak` gives what an `EXISTS` implies. -/
theorem values_dir {pick : Pick} {weak : Weak} (hw : ∀ {x φ χ}, weak x φ = some χ → Dir M false χ (.ex x φ)) :
    ∀ {φ : MFOTL} {C T s need p}, Dir M p (values pick weak C T s need p φ) φ
  | .note h φ, C, T, s, need, p => by
      unfold values
      split
      · rename_i heq; cases heq
        rename_i x φ
        dsimp only
        split
        · rename_i hc
          have hp : p = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
          subst hp
          exact put_ex (values_dir hw) (Dir.ex (values_dir hw))
        · split
          · rename_i hc
            have hp : p = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1
            subst hp
            rcases h1 : weak x (values pick weak C T none need false φ) with _ | χ
            · exact Dir.ex (values_dir hw)
            · exact (hw h1).trans (Dir.ex (values_dir hw))
          · exact Dir.ex (values_dir hw)
      · rename_i heq; cases heq
        rename_i x φ
        have all : Dir M p (.neg (.ex x (.neg (values pick weak C T none need p φ)))) (.neg (.ex x (.neg φ))) :=
          Dir.neg (Dir.ex (Dir.neg (by rw [Bool.not_not]; exact (values_dir hw))))
        dsimp only
        split
        · rename_i hc
          have hp : p = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1
          subst hp
          exact put_all (values_dir hw) all
        · split
          · rename_i hc
            have hp : p = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
            subst hp
            rcases h1 : weak x (nt (values pick weak C T none need true φ)) with _ | χ
            · exact all
            · exact Dir.neg ((hw h1).trans (Dir.ex (Dir.neg (values_dir hw))))
          · exact all
      · rename_i heq; cases heq; exact values_dir hw (φ := φ)
      all_goals first | exact Dir.refl | (rename_i heq; cases heq)
  | .neg φ, _, _, _, _, _ => Dir.neg (values_dir hw (φ := φ))
  | .ex x φ, _, _, _, _, _ => Dir.ex (values_dir hw (φ := φ))
  | .prev i φ, _, _, _, _, _ => Dir.prev (values_dir hw (φ := φ))
  | .next i φ, _, _, _, _, _ => Dir.next (values_dir hw (φ := φ))
  | .and φ ψ, _, _, _, _, _ => by
      unfold values; dsimp only
      split
      · exact Dir.and (values_dir hw) (values_dir hw)
      · split <;> exact Dir.and (values_dir hw) (values_dir hw)
  | .since i φ ψ, _, _, _, _, _ => Dir.since (values_dir hw) (values_dir hw)
  | .«until» i φ ψ, _, _, _, _, _ => Dir.until (values_dir hw) (values_dir hw)
  | .letin e xs φ ψ, C, T, s, need, p => by
      unfold values; dsimp only
      split
      · exact Dir.rest (values_dir hw)
      · rename_i q hq
        have he : okName e = true := by
          by_contra h; rw [Bool.not_eq_true] at h; simp [way, h] at hq
        have hm : if q then mono [e] [] p ψ = true else mono [] [e] p ψ = true := by
          rw [way, he] at hq
          simp only [Bool.not_true, Bool.false_eq_true, if_false] at hq
          split at hq
          · cases hq; assumption
          · split at hq
            · cases hq; assumption
            · cases hq
        split <;> exact (Dir.rest (values_dir hw)).trans (Dir.body (values_dir hw) hm)
  | .top, _, _, _, _, _ => Dir.refl
  | .pred _ _, _, _, _, _, _ => Dir.refl
  | .eq _ _, _, _, _, _, _ => Dir.refl
  | .agg _ _ _ _ _, _, _, _, _, _ => Dir.refl

theorem chosen_dir {pick : Pick} {weak : Weak} (hw : ∀ {x φ χ}, weak x φ = some χ → Dir M false χ (.ex x φ)) {C T φ} :
    Dir M true (chosen pick weak C T φ) φ := by
  unfold chosen
  split
  · exact Dir.note (Dir.neg (Dir.until Dir.refl (Dir.neg (values_dir hw))))
  · exact values_dir hw

/-- **The policy with values implies the old one**, on every trace and whatever `pick` gives; and it is only made for a policy
    without free variables. -/
theorem choose_holds {pick C T φ φ'} (h : choose pick C T φ = some φ') : φ.fv = ∅ ∧ ∀ {σ v i}, φ'.sat M σ v i → φ.sat M σ v i := by
  unfold choose at h
  dsimp only at h
  split at h
  · cases h
  rename_i hc
  cases h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hc
  have h1 : fvL φ = [] := by simpa using hc.1
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun x hx => by simpa [h1] using mem_fvL.2 hx, fun {σ v i} => ?_⟩
  exact chosen_dir (fun h => by cases h) σ.toRead v i
end EnfflashVerified.Choose
#print axioms EnfflashVerified.Choose.choose_holds
