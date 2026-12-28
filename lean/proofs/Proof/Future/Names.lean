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
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic Front

namespace Future

variable {V : Type} {S : EnfflashCore.Sem V}

/-- A let without rows: the `_pos` version `n` of a let with a negative switch, which no trigger
    and no effect reads (`posUnread`); its rows are none on the logic's structure. -/
noncomputable def deadLet (N : Names String V) (n : String) : FLet S.voc :=
  ⟨N.ev n, List.replicate (S.voc.ι (N.ev n)) (N.var ""), .neg .top⟩

/-- The lets of `lf` that read the future, with their bodies, as `Future.FLet`s, and the `_pos`
    versions of those with a negative switch, without rows (`deadLet`). -/
noncomputable def futLets (N : Names String V) (lf : LFormula TVar) (tnf : Enf.TNFormula) : List (FLet S.voc) :=
  ((lf.lets.filter fun d => EF.letFuture tnf d.name).filterMap fun d =>
    (formula (S := S) (liftN N) d.body).map fun B => ⟨N.ev d.name, d.args.map ((liftN N).var ·.1), B⟩) ++
  (EF.negLets tnf).map fun x => deadLet N (x ++ "_pos")

theorem mem_futLets {N : Names String V} {lf : LFormula TVar} {tnf : Enf.TNFormula} {f : FLet S.voc}
    (h : f ∈ futLets N lf tnf) :
    (∃ d ∈ lf.lets, EF.letFuture tnf d.name = true ∧ ∃ B, formula (S := S) (liftN N) d.body = some B ∧
      f = ⟨N.ev d.name, d.args.map ((liftN N).var ·.1), B⟩) ∨
    ∃ x ∈ EF.negLets tnf, f = deadLet N (x ++ "_pos") := by
  simp only [futLets, List.mem_append, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff,
    List.mem_map] at h
  rcases h with ⟨d, ⟨hd, hf⟩, B, hB, rfl⟩ | ⟨x, hx, rfl⟩
  · exact .inl ⟨d, hd, hf, B, hB, rfl⟩
  · exact .inr ⟨x, hx, rfl⟩

theorem deadLet_mem {N : Names String V} {lf : LFormula TVar} {tnf : Enf.TNFormula} {x : String}
    (hx : x ∈ EF.negLets tnf) : deadLet (S := S) N (x ++ "_pos") ∈ futLets N lf tnf :=
  List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)

/-- What the `_pos` versions of the lets with a negative switch need: the loader's names tell them
    apart, they are distinct from the lets and name no obligation once sanitized, the lets are
    ones that read the future, and neither the lets' and held lets' bodies nor the triggers and
    effects read them. -/
structure DeadOk (M : EFNames V) (lf : LFormula TVar) (tnf : Enf.TNFormula) : Prop where
  inj : ∀ x ∈ EF.negLets tnf, ∀ a, a ≠ EF.san (x ++ "_pos") → M.rel a ≠ M.rel (EF.san (x ++ "_pos"))
  nodup : ((tnf.letNames ++ (EF.negLets tnf).map (· ++ "_pos") ++ (EF.negLets tnf).map (· ++ "_neg")).map EF.san).Nodup
  fut : ∀ x ∈ EF.negLets tnf, x ∈ tnf.letNames ∧ EF.letFuture tnf x = true
  pre : ∀ x ∈ EF.negLets tnf, EF.isPrefix (EF.san (x ++ "_pos")) "Cau_" = false ∧
    EF.isPrefix (EF.san (x ++ "_pos")) "Sup_" = false
  bodies : ∀ d ∈ lf.lets, ∀ n ∈ fNames d.body, ∀ x ∈ EF.negLets tnf, EF.san n ≠ EF.san (x ++ "_pos")
  held : ∀ c m f d, tnf.mainReplay = some (c, m, f, d) → ∀ ld ∈ c.2.2, ∀ n ∈ fNames ld.body,
    ∀ x ∈ EF.negLets tnf, EF.san n ≠ EF.san (x ++ "_pos")
  unread : EF.posUnread tnf = true

section dead
variable {M : EFNames V} {N : Names String V} {lf : LFormula TVar} {tnf : Enf.TNFormula}

theorem DeadOk.san_ne (hD : DeadOk M lf tnf) {x y : String} (hx : x ∈ EF.negLets tnf) (hy : y ∈ tnf.letNames) :
    EF.san y ≠ EF.san (x ++ "_pos") := by
  have h := hD.nodup
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at h
  intro e
  exact h.1.2.2 (EF.san y) (List.mem_map_of_mem hy) _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩) e

/-- A name of the event of a `_pos` version is that version once sanitized. -/
theorem DeadOk.san_of (hD : DeadOk M lf tnf) (hC : Compat M (liftN N)) {x : String} (hx : x ∈ EF.negLets tnf)
    {a : String} (h : N.ev a = N.ev (x ++ "_pos")) : EF.san a = EF.san (x ++ "_pos") := by
  by_contra hne
  exact hD.inj x hx _ hne (by rw [hC.rel, hC.rel]; exact h)

theorem DeadOk.let_ne (hD : DeadOk M lf tnf) (hC : Compat M (liftN N)) {x y : String} (hx : x ∈ EF.negLets tnf)
    (hy : y ∈ tnf.letNames) : N.ev y ≠ N.ev (x ++ "_pos") := fun h => hD.san_ne hx hy (hD.san_of hC hx h)

end dead

theorem futLets_mem {N : Names String V} {lf : LFormula TVar} {tnf : Enf.TNFormula} {d : LetDef TVar}
    (hd : d ∈ lf.lets) (hf : EF.letFuture tnf d.name = true) {B : UFormula S.voc}
    (hB : formula (S := S) (liftN N) d.body = some B) :
    (⟨N.ev d.name, d.args.map ((liftN N).var ·.1), B⟩ : FLet S.voc) ∈ futLets N lf tnf := by
  simp only [futLets, List.mem_append, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff]
  exact .inl ⟨d, ⟨hd, hf⟩, B, hB, rfl⟩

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

variable (hDd : DeadOk M lf tnf)
include hXs hinj hinj' hDd

/-- A name positive for the lets that read the future is one of them or its causation, or the
    `_pos` version of a let with a negative switch. -/
theorem futPol_pos {n : String} (h : futPol (Voc := S.voc) {o | o ∈ letObls (S := S) N tnf.letNames}
      (futLets N lf tnf) (N.ev n) = .pos) :
    (∃ d ∈ lf.lets, EF.letFuture tnf d.name = true ∧
      (EF.san n = EF.san d.name ∨ EF.san n = EF.san ("Cau_" ++ d.name))) ∨
    ∃ x ∈ EF.negLets tnf, EF.san n = EF.san (x ++ "_pos") := by
  unfold futPol at h
  by_cases h1 : ∃ f ∈ futLets (S := S) N lf tnf, N.ev n = f.e
  · obtain ⟨f, hf, he⟩ := h1
    rcases mem_futLets hf with ⟨d, hd, hfx, B, hB, rfl⟩ | ⟨x, hx, rfl⟩
    · exact .inl ⟨d, hd, hfx, .inl (san_of_ev hC hinjF hd hB hfx he)⟩
    · exact .inr ⟨x, hx, hDd.san_of hC hx he⟩
  rw [if_neg h1] at h
  by_cases h2 : ∃ o ∈ {o | o ∈ letObls (S := S) N tnf.letNames}, o.2.1 = N.ev n ∧
      (∃ f ∈ futLets (S := S) N lf tnf, o.1 = f.e) ∧ o.2.2 = Sign.plus
  · obtain ⟨o, ho, he, ⟨f, hf, h1⟩, hs⟩ := h2
    obtain ⟨x, hx, b, rfl⟩ := mem_letObls' ho
    rcases mem_futLets hf with ⟨d, hd, hfx, B, hB, rfl⟩ | ⟨z, hz, rfl⟩
    swap
    · exact absurd h1 (hDd.let_ne hC hz hx)
    cases b
    · simp at hs
    simp only [if_true] at he h1
    have hsx : EF.san x = EF.san d.name := san_of_ev hC hinjF hd hB hfx h1
    refine .inl ⟨d, hd, hfx, .inr ?_⟩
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
  obtain ⟨x, hx, b, rfl⟩ := mem_letObls' ho
  rcases mem_futLets hf with ⟨d, hd, hfx, B, hB, rfl⟩ | ⟨z, hz, rfl⟩
  swap
  · exact absurd h1 (hDd.let_ne hC hz hx)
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
