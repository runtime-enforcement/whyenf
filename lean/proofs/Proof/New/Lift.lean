import Proof.New.Simple
import Efc.Lift

/-! # `lift` keeps the meaning (`prepare_sat`) -/
namespace EnfflashVerified.Lift
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen
variable {M : Meaning}

/-- The trace with the events of the lets, one after the other. -/
def extL (M : Meaning) : List Let → Read → Read
  | [], σ => σ
  | l :: ls, σ => extL M ls (ext M σ l.nm l.xs l.body σ)

theorem extL_append : ∀ {ls ks : List Let} {σ}, extL M (ls ++ ks) σ = extL M ks (extL M ls σ)
  | [], _, _ => rfl
  | _ :: ls, _, _ => extL_append (ls := ls)

theorem extL_time : ∀ {ls : List Let} {σ}, (extL M ls σ).τ = σ.τ
  | [], _ => rfl
  | _ :: ls, _ => (extL_time (ls := ls)).trans rfl

theorem extL_mem {q a j} : ∀ {ls : List Let} {σ}, (∀ l ∈ ls, okName l.nm = true ∧ q ≠ l.nm) →
    ((q, a) ∈ (extL M ls σ).D j ↔ (q, a) ∈ σ.D j)
  | [], _, _ => Iff.rfl
  | l :: ls, σ, h => by
      rw [extL, extL_mem fun k hk => h k (List.mem_cons_of_mem _ hk), mem_ext]
      have := h l List.mem_cons_self
      simp [this.2]

theorem fresh_mem {ls : List Let} {φ} (h : fresh ls φ = true) {q} (hq : q ∈ names φ) : ∀ l ∈ ls, okName l.nm = true ∧ q ≠ l.nm := by
  intro l hl
  have := List.all_eq_true.1 h l hl
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
  exact ⟨this.1, fun e => this.2 (e ▸ hq)⟩

/-- Lets with other names do not matter. -/
theorem fresh_sat {ls : List Let} {φ} (h : fresh ls φ = true) {σ v j} : φ.On M (extL M ls σ) v j ↔ φ.On M σ v j :=
  uses_sat (P := {q | q ∈ names φ}) (fun _ h => h) extL_time (fun _ hq _ _ => extL_mem (fresh_mem h hq)) v j

theorem wrap_sat : ∀ {ls : List Let} {φ σ v j}, (wrap ls φ).On M σ v j ↔ φ.On M (extL M ls σ) v j
  | [], _, _, _, _ => Iff.rfl
  | l :: ls, _, σ, _, _ => wrap_sat (ls := ls) (σ := ext M σ l.nm l.xs l.body σ)

/-- `(ls, φ')` is `φ`, with the lets apart. -/
def Is (M : Meaning) (φ : MFOTL) (r : List Let × MFOTL) : Prop := ∀ {σ v j}, r.2.On M (extL M r.1 σ) v j ↔ φ.On M σ v j

theorem two_sat {f φ ψ a b r} (h : two f ψ a b = some r) (ha : ∀ r, a = some r → Is M φ r) (hb : ∀ r, b = some r → Is M ψ r) :
    ∃ φ' ψ', r.2 = f φ' ψ' ∧ ∀ σ v j, (φ'.On M (extL M r.1 σ) v j ↔ φ.On M σ v j) ∧ (ψ'.On M (extL M r.1 σ) v j ↔ ψ.On M σ v j) := by
  unfold two at h
  split at h
  · rename_i ls φ' ks ψ'
    split at h
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      cases h
      refine ⟨φ', ψ', rfl, fun σ v j => ?_⟩
      dsimp only
      rw [extL_append]
      exact ⟨(fresh_sat hc.1).trans (ha _ rfl), (hb _ rfl).trans (fresh_sat hc.2)⟩
    · cases h
  · cases h

/-- A let, where its body and the rest mean the same. -/
theorem let_sat {e xs φ φ' ψ} {ls : List Let} (hf : fresh ls ψ = true) (h : Is M φ (ls, φ')) {σ v j} :
    ψ.On M (ext M (extL M ls σ) e xs φ' (extL M ls σ)) v j ↔ ψ.On M (ext M σ e xs φ σ) v j :=
  uses_sat (P := {q | q ∈ names ψ}) (σ := ext M (extL M ls σ) e xs φ' (extL M ls σ)) (σ' := ext M σ e xs φ σ) (fun _ h => h)
    (extL_time (ls := ls)) (fun q hq a j => by
    have h' : ∀ w j, φ'.On M (extL M ls σ) w j ↔ φ.On M σ w j := fun _ _ => h
    rw [mem_ext, mem_ext, extL_mem (fresh_mem hf hq)]
    simp only [h']) v j

theorem raise_sat : ∀ {φ : MFOTL} {r}, raise φ = some r → Is M φ r := by
  intro φ
  fun_induction raise φ with
  | case1 h e xs φ ψ ls φ' ks ψ' h2 h1 hc ih1 ih2 =>
    intro r hr; cases hr
    intro σ v j
    have a : Is M φ (ls, φ') := ih1 h1
    have b : Is M ψ (ks, ψ') := ih2 h2
    dsimp only
    rw [extL_append]
    exact b.trans (let_sat hc a)
  | case2 => intro r hr; cases hr
  | case3 => intro r hr; cases hr
  | case4 h φ _ ih =>
    intro r hr
    obtain ⟨⟨ls, χ⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hr
    intro σ v j
    exact ih h1
  | case5 φ ih =>
    intro r hr
    obtain ⟨⟨ls, χ⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hr
    intro σ v j
    exact not_congr (ih h1)
  | case6 x φ ih =>
    intro r hr
    obtain ⟨⟨ls, χ⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hr
    intro σ v j
    exact exists_congr fun _ => ih h1
  | case7 i φ ih =>
    intro r hr
    obtain ⟨⟨ls, χ⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hr
    intro σ v j
    have := fun {v j} => ih h1 (σ := σ) (v := v) (j := j)
    dsimp only at this ⊢
    simp only [ops, extL_time, this]
  | case8 i φ ih =>
    intro r hr
    obtain ⟨⟨ls, χ⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hr
    intro σ v j
    have := fun {v j} => ih h1 (σ := σ) (v := v) (j := j)
    dsimp only at this ⊢
    simp only [ops, extL_time, this]
  | case9 φ ψ ih1 ih2 | case10 i φ ψ ih1 ih2 | case11 i φ ψ ih1 ih2 =>
    intro r hr
    obtain ⟨φ', ψ', h1, h2⟩ := two_sat hr (fun r h => ih1 h) (fun r h => ih2 h)
    intro σ v j
    rw [h1]
    simp only [ops, extL_time, (h2 _ _ _).1, (h2 _ _ _).2]
  | case12 => intro r hr; cases hr; exact Iff.rfl

theorem lift_sat : ∀ {φ : MFOTL} {σ v j}, (lift φ).On M σ v j ↔ φ.On M σ v j := by
  intro φ
  fun_induction lift φ with
  | case1 h e xs φ ψ ls φ' h1 hc ih =>
    intro σ v j
    exact wrap_sat.trans (ih.trans (let_sat hc (raise_sat h1)))
  | case2 h e xs φ ψ _ _ _ _ ih => intro σ v j; exact ih (σ := ext M σ e xs φ σ)
  | case3 h e xs φ ψ _ ih => intro σ v j; exact ih (σ := ext M σ e xs φ σ)
  | case4 h φ _ ih => intro σ v j; exact ih
  | case5 φ ih => intro σ v j; exact not_congr ih
  | case6 x φ ih => intro σ v j; exact exists_congr fun _ => ih
  | case7 i φ ih => intro σ v j; simp only [ops, ih]
  | case8 i φ ih => intro σ v j; simp only [ops, ih]
  | case9 φ ψ ih1 ih2 => intro σ v j; exact and_congr ih1 ih2
  | case10 i φ ψ ih1 ih2 => intro σ v j; simp only [ops, ih1, ih2]
  | case11 i φ ψ ih1 ih2 => intro σ v j; simp only [ops, ih1, ih2]
  | case12 => intro σ v j; exact Iff.rfl

/-- **The new policy means the same**, on every trace; and it is only made for a policy without free variables. -/
theorem prepare_sat {φ φ' : MFOTL} (h : prepare φ = some φ') : φ.fv = ∅ ∧ ∀ {M σ v i}, φ'.sat M σ v i ↔ φ.sat M σ v i := by
  unfold prepare at h
  dsimp only at h
  split at h
  · cases h
  rename_i hc
  cases h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hc
  have h1 : fvL φ = [] := by simpa using hc.1
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun x hx => by simpa [h1] using mem_fvL.2 hx, fun {M σ v i} => sat_on.trans ((lift_sat (σ := σ.toRead)).trans ?_)⟩
  rcases h2 : simple φ with _ | ψ
  · exact Iff.rfl
  · exact (Simple.simple_sat h2).2
end EnfflashVerified.Lift
#print axioms EnfflashVerified.Lift.prepare_sat
