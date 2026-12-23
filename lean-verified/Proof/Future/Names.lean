/-
  **The polarities of the names, from the compiler's names** (`futPol_pos`, `futPol_neg`): with
  the lets of the formula that read the future (`EF.letFuture`) as `Fs` (`futLets`) and the
  obligations of the lets as `Γ`, a name is positive only if it is (after `EF.san`) one of these
  lets or its causation, and negative only if it is the suppression of one. The loader's names
  tell such names apart (`hinjF`, `hinj`, `hinj'`).
-/
import Proof.Future.Cover
import Proof.Front.Link
import Proof.Logic.OblList
import Proof.Compiler.OblGuard

namespace EnfflashVerified
open Paper Efc Logic Front

namespace Future

variable {V : Type} {S : EnfflashCore.Sem V}

/-- The lets of `lf` that read the future, with their bodies, as `Future.FLet`s. -/
noncomputable def futLets (N : Names String V) (lf : LFormula TVar) (tnf : Enf.TNFormula) : List (FLet S.voc) :=
  (lf.lets.filter fun d => EF.letFuture tnf d.name).filterMap fun d =>
    (formula (S := S) (liftN N) d.body).map fun B => ⟨N.ev d.name, d.args.map ((liftN N).var ·.1), B⟩

theorem mem_futLets {N : Names String V} {lf : LFormula TVar} {tnf : Enf.TNFormula} {f : FLet S.voc}
    (h : f ∈ futLets N lf tnf) :
    ∃ d ∈ lf.lets, EF.letFuture tnf d.name = true ∧ ∃ B, formula (S := S) (liftN N) d.body = some B ∧
      f = ⟨N.ev d.name, d.args.map ((liftN N).var ·.1), B⟩ := by
  simp only [futLets, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff] at h
  obtain ⟨d, ⟨hd, hf⟩, B, hB, rfl⟩ := h
  exact ⟨d, hd, hf, B, hB, rfl⟩

theorem futLets_mem {N : Names String V} {lf : LFormula TVar} {tnf : Enf.TNFormula} {d : LetDef TVar}
    (hd : d ∈ lf.lets) (hf : EF.letFuture tnf d.name = true) {B : UFormula S.voc}
    (hB : formula (S := S) (liftN N) d.body = some B) :
    (⟨N.ev d.name, d.args.map ((liftN N).var ·.1), B⟩ : FLet S.voc) ∈ futLets N lf tnf := by
  simp only [futLets, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff]
  exact ⟨d, ⟨hd, hf⟩, B, hB, rfl⟩

theorem mem_letObls' {N : Names String V} {xs : List String} {o : Obl S.voc}
    (h : o ∈ letObls (S := S) N xs) :
    ∃ x ∈ xs, ∃ b : Bool, o = (N.ev x, N.ev ((if b then "Cau_" else "Sup_") ++ x), if b then .plus else .minus) := by
  simp only [letObls, List.mem_flatMap, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  obtain ⟨x, hx, rfl | rfl⟩ := h
  · exact ⟨x, hx, true, rfl⟩
  · exact ⟨x, hx, false, rfl⟩

section
variable {M : EFNames V} {N : Names String V} (hC : Compat M (liftN N)) {lf : LFormula TVar}
  {tnf : Enf.TNFormula}
  (hinjF : ∀ d ∈ lf.lets, ∀ B, formula (S := S) (liftN N) d.body = some B → EF.letFuture tnf d.name = true →
    ∀ a, a ≠ EF.san d.name → M.rel a ≠ M.rel (EF.san d.name))
  {Xs : Set String} (hXs : ∀ x ∈ tnf.letNames, x ∈ Xs)
  (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
  (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
include hC hinjF

/-- Two names of the same event, one of them a let that reads the future, are the same after `san`. -/
theorem san_of_ev {d : LetDef TVar} (hd : d ∈ lf.lets) {B : UFormula S.voc}
    (hB : formula (S := S) (liftN N) d.body = some B) (hf : EF.letFuture tnf d.name = true) {a : String}
    (h : N.ev a = N.ev d.name) : EF.san a = EF.san d.name := by
  by_contra hne
  exact hinjF d hd B hB hf _ hne (by rw [hC.rel, hC.rel]; exact h)

include hXs hinj hinj'

/-- A name positive for the lets that read the future is one of them or its causation. -/
theorem futPol_pos {n : String} (h : futPol (Voc := S.voc) {o | o ∈ letObls (S := S) N tnf.letNames}
      (futLets N lf tnf) (N.ev n) = .pos) :
    ∃ d ∈ lf.lets, EF.letFuture tnf d.name = true ∧
      (EF.san n = EF.san d.name ∨ EF.san n = EF.san ("Cau_" ++ d.name)) := by
  unfold futPol at h
  by_cases h1 : ∃ f ∈ futLets (S := S) N lf tnf, N.ev n = f.e
  · obtain ⟨f, hf, he⟩ := h1
    obtain ⟨d, hd, hfx, B, hB, rfl⟩ := mem_futLets hf
    exact ⟨d, hd, hfx, .inl (san_of_ev hC hinjF hd hB hfx he)⟩
  rw [if_neg h1] at h
  by_cases h2 : ∃ o ∈ {o | o ∈ letObls (S := S) N tnf.letNames}, o.2.1 = N.ev n ∧
      (∃ f ∈ futLets (S := S) N lf tnf, o.1 = f.e) ∧ o.2.2 = Sign.plus
  · obtain ⟨o, ho, he, ⟨f, hf, h1⟩, hs⟩ := h2
    obtain ⟨d, hd, hfx, B, hB, rfl⟩ := mem_futLets hf
    obtain ⟨x, hx, b, rfl⟩ := mem_letObls' ho
    cases b
    · simp at hs
    simp only [if_true] at he h1
    have hsx : EF.san x = EF.san d.name := san_of_ev hC hinjF hd hB hfx h1
    refine ⟨d, hd, hfx, .inr ?_⟩
    have : EF.san n = EF.san ("Cau_" ++ x) := by
      by_contra hne
      exact hinj _ x (hXs x hx) hne (by rw [hC.rel, hC.rel]; exact he.symm)
    rw [this, san_append, san_append, hsx]
  rw [if_neg h2] at h
  split_ifs at h

/-- A name negative for the lets that read the future is the suppression of one. -/
theorem futPol_neg {n : String} (h : futPol (Voc := S.voc) {o | o ∈ letObls (S := S) N tnf.letNames}
      (futLets N lf tnf) (N.ev n) = .neg) :
    ∃ d ∈ lf.lets, EF.letFuture tnf d.name = true ∧ EF.san n = EF.san ("Sup_" ++ d.name) := by
  unfold futPol at h
  by_cases h1 : ∃ f ∈ futLets (S := S) N lf tnf, N.ev n = f.e
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : ∃ o ∈ {o | o ∈ letObls (S := S) N tnf.letNames}, o.2.1 = N.ev n ∧
      (∃ f ∈ futLets (S := S) N lf tnf, o.1 = f.e) ∧ o.2.2 = Sign.plus
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : ∃ o ∈ {o | o ∈ letObls (S := S) N tnf.letNames}, o.2.1 = N.ev n ∧
      (∃ f ∈ futLets (S := S) N lf tnf, o.1 = f.e) ∧ o.2.2 = Sign.minus
  swap
  · rw [if_neg h3] at h; cases h
  obtain ⟨o, ho, he, ⟨f, hf, h1⟩, hs⟩ := h3
  obtain ⟨d, hd, hfx, B, hB, rfl⟩ := mem_futLets hf
  obtain ⟨x, hx, b, rfl⟩ := mem_letObls' ho
  cases b
  swap
  · simp at hs
  simp only [Bool.false_eq_true, if_false] at he h1
  have hsx : EF.san x = EF.san d.name := san_of_ev hC hinjF hd hB hfx h1
  refine ⟨d, hd, hfx, ?_⟩
  have : EF.san n = EF.san ("Sup_" ++ x) := by
    by_contra hne
    exact hinj' _ x (hXs x hx) hne (by rw [hC.rel, hC.rel]; exact he.symm)
  rw [this, san_append, san_append, hsx]

end

end Future
end EnfflashVerified
