/-
  **The other lets are read alike** (`means_off`): from `EF.futureOk`, a let that does not read
  the future is neither one that does nor an obligation of one (`name_off`), and no let's body
  names these (`body_off`), so a let that does not read the future means on the logic's
  structure what it means on the engine's (`letMeansFor_off`).
-/
import Proof.Future.Discharge
import Proof.Compiler.FormNames
import Proof.Compiler.LetGlobal
import Proof.Future.HeldNames

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic Front EnfflashCore

variable {V : Type} [Vals V]

namespace Future

variable {Voc : Vocabulary}

/-- A let whose event and body avoid the lets `Fs` and their obligations means alike. -/
theorem letMeansFor_off {σ B : Draft.Str Voc} {Γ : Set (Obl Voc)} {Fs : List (FLet Voc)} {sg : Sign}
    {e : Voc.ℰ} {xs : List Voc.𝕍} {body : UFormula Voc} (he : e ∉ futNames Γ Fs)
    (hb : ∀ e ∈ body.names, e ∉ futNames Γ Fs) (h : LetMeansFor (withObl σ Γ) sg e xs body) :
    LetMeansFor (withObl (withFut σ B Fs) Γ) sg e xs body := by
  cases sg
  · intro i ds ⟨v, hv, hs⟩
    exact (withObl_fut_off he).2 (h i ds ⟨v, hv, (sat_fut_off _ hb v i).1 hs⟩)
  · intro i ds hev
    obtain ⟨v, hv, hs⟩ := h i ds ((withObl_fut_off he).1 hev)
    exact ⟨v, hv, (sat_fut_off _ hb v i).2 hs⟩

variable {S : EnfflashCore.Sem V}
set_option linter.unusedSectionVars false

section
variable {M : EFNames V} {N : Names String V} (hC : Compat M (liftN N)) {lf : LFormula TVar}
  {tnf : Enf.TNFormula}
  {Xs : Set String} (hXs : ∀ x ∈ tnf.letNames, x ∈ Xs)
  (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
  (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
  (hln : ∀ d ∈ lf.lets, d.name ∈ tnf.letNames)

include hC hXs hinj hinj' hln in
/-- No obligation of a let is the event of a let. -/
theorem xo (hon : EF.oblNamesOk tnf = true) {d : LetDef TVar} (hd : d ∈ lf.lets) {o : Obl S.voc}
    (ho : o ∈ letObls (S := S) N tnf.letNames) : N.ev d.name ≠ o.2.1 := by
  obtain ⟨x, hx, b, rfl⟩ := mem_letObls' ho
  have ha := oblNamesOk_apart hon (hln d hd) hx
  intro h
  cases b
  · exact hinj' _ x (hXs x hx) ha.2 (by rw [hC.rel, hC.rel]; exact h)
  · exact hinj _ x (hXs x hx) ha.1 (by rw [hC.rel, hC.rel]; exact h)

variable (hinjF : ∀ d ∈ lf.lets, ∀ B, formula (S := S) (liftN N) d.body = some B → EF.letFuture tnf d.name = true →
    ∀ a, a ≠ EF.san d.name → M.rel a ≠ M.rel (EF.san d.name))
  (hfo : EF.futureOk lf tnf = true) (hDd : DeadOk M lf tnf)
include hC hXs hinj hinj' hln hinjF hfo hDd

theorem futLets_nil' (he : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true) :
    futLets (S := S) N lf tnf = [] := by
  rcases hF : futLets (S := S) N lf tnf with _ | ⟨f, _⟩
  · rfl
  simp only [List.isEmpty_iff] at he
  rcases mem_futLets (hF ▸ List.mem_cons_self : f ∈ futLets (S := S) N lf tnf) with ⟨d, hd, hf, -⟩ | ⟨x, hx, -⟩
  · have := List.mem_filter.2 ⟨hln d hd, hf⟩
    rw [he] at this; cases this
  · have := List.mem_filter.2 (hDd.fut x hx)
    rw [he] at this; cases this

/-- A let that does not read the future is none that does, nor an obligation's event. -/
theorem name_off (hon : EF.oblNamesOk tnf = true) {d : LetDef TVar} (hd : d ∈ lf.lets)
    (hnf : EF.letFuture tnf d.name = false) :
    N.ev d.name ∉ futNames {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) := by
  rintro (⟨f, hf, he⟩ | ⟨o, ho, he, -⟩)
  · obtain ⟨d', hd', hf', B, hB, rfl⟩ | ⟨x, hx, rfl⟩ := mem_futLets hf
    swap
    · exact hDd.let_ne hC hx (hln d hd) he
    have hs := san_of_ev hC hinjF hd' hB hf' he
    by_cases hE : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true
    · have := futLets_nil' hC hXs hinj hinj' hln hinjF hfo hDd hE
      rw [this] at hf; cases hf
    simp only [EF.futureOk, hE, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hfo
    have h := hfo.1.1.2 d hd d'.name (List.mem_filter.2 ⟨hln d' hd', hf'⟩)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · rw [h, hf'] at hnf; cases hnf
    · exact h hs
  · exact xo hC hXs hinj hinj' hln hon hd ho he.symm

/-- No let's body names a let that reads the future or one of its obligations. -/
theorem body_off {d : LetDef TVar} (hd : d ∈ lf.lets) {B : UFormula S.voc}
    (hB : formula (S := S) (liftN N) d.body = some B) :
    ∀ e ∈ B.names, e ∉ futNames {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) := by
  intro e he
  by_cases hE : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true
  · rw [futLets_nil' hC hXs hinj hinj' hln hinjF hfo hDd hE]
    rintro (⟨f, hf, -⟩ | ⟨o, -, -, f, hf, -⟩) <;> cases hf
  simp only [EF.futureOk, hE, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hfo
  obtain ⟨n, hn, rfl⟩ := formula_names _ hB e he
  have hff := hfo.1.1.1.2 d hd n hn
  simp only [EF.futFree, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hff
  rintro (⟨f, hf, he⟩ | ⟨o, ho, he, f, hf, h1⟩)
  · obtain ⟨d', hd', hf', B', hB', rfl⟩ | ⟨z, hz, rfl⟩ := mem_futLets hf
    · exact (hff d'.name (List.mem_filter.2 ⟨hln d' hd', hf'⟩)).1.1 (san_of_ev hC hinjF hd' hB' hf' he)
    · exact hDd.bodies d hd n hn z hz (hDd.san_of hC hz he)
  · obtain ⟨x, hx, b, rfl⟩ := mem_letObls' ho
    obtain ⟨d', hd', hf', B', hB', rfl⟩ | ⟨z, hz, rfl⟩ := mem_futLets hf
    swap
    · exact hDd.let_ne hC hz hx h1
    have hsx : EF.san x = EF.san d'.name := san_of_ev hC hinjF hd' hB' hf' h1
    have h2 := hff d'.name (List.mem_filter.2 ⟨hln d' hd', hf'⟩)
    cases b
    · have : EF.san n = EF.san ("Sup_" ++ x) := by
        by_contra hne
        exact hinj' _ x (hXs x hx) hne (by rw [hC.rel, hC.rel]; exact he.symm)
      rw [san_append, hsx, ← san_append] at this
      exact h2.2 this
    · have : EF.san n = EF.san ("Cau_" ++ x) := by
        by_contra hne
        exact hinj _ x (hXs x hx) hne (by rw [hC.rel, hC.rel]; exact he.symm)
      rw [san_append, hsx, ← san_append] at this
      exact h2.1.2 this

/-- A name that `futFree` accepts is neither a let that reads the future nor an obligation of one. -/
theorem free_off {n : String} (hn : EF.futFree (tnf.letNames.filter (EF.letFuture tnf)) n = true)
    (hp : ∀ x ∈ EF.negLets tnf, EF.san n ≠ EF.san (x ++ "_pos")) :
    N.ev n ∉ futNames {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) := by
  simp only [EF.futFree, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hn
  rintro (⟨f, hf, he⟩ | ⟨o, ho, he, f, hf, h1⟩)
  · obtain ⟨d', hd', hf', B', hB', rfl⟩ | ⟨z, hz, rfl⟩ := mem_futLets hf
    · exact (hn d'.name (List.mem_filter.2 ⟨hln d' hd', hf'⟩)).1.1 (san_of_ev hC hinjF hd' hB' hf' he)
    · exact hp z hz (hDd.san_of hC hz he)
  · obtain ⟨x, hx, b, rfl⟩ := mem_letObls' ho
    obtain ⟨d', hd', hf', B', hB', rfl⟩ | ⟨z, hz, rfl⟩ := mem_futLets hf
    swap
    · exact hDd.let_ne hC hz hx h1
    have hsx : EF.san x = EF.san d'.name := san_of_ev hC hinjF hd' hB' hf' h1
    have h2 := hn d'.name (List.mem_filter.2 ⟨hln d' hd', hf'⟩)
    cases b
    · have : EF.san n = EF.san ("Sup_" ++ x) := by
        by_contra hne
        exact hinj' _ x (hXs x hx) hne (by rw [hC.rel, hC.rel]; exact he.symm)
      rw [san_append, hsx, ← san_append] at this
      exact h2.2 this
    · have : EF.san n = EF.san ("Cau_" ++ x) := by
        by_contra hne
        exact hinj _ x (hXs x hx) hne (by rw [hC.rel, hC.rel]; exact he.symm)
      rw [san_append, hsx, ← san_append] at this
      exact h2.1.2 this

/-- **The held excuses carry over**: their formulas name only what the held lets' bodies name,
    which `futureOk` checked avoid the lets that read the future and their obligations. -/
theorem effAll_fut {σA : Draft.Str S.voc} {ctx : Enf.Ctx} {b : Span} {at' : Bool} {hl : List Enf.LetD}
    {m0 : Enf.LetMap} {f0 : Enf.TF} {d0 : Enf.Deriv}
    (hmr : tnf.mainReplay = some ((b, at', hl), m0, f0, d0)) (hctx : ctx.held = hl) :
    EffAll S (liftN N) σA {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) tnf ctx := by
  intro cl hcl e he hh m' lf' hec v j h
  have hfo0 := hfo
  by_cases hE : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = true
  · rw [futLets_nil' hC hXs hinj hinj' hln hinjF hfo hDd hE, withFut_nil]
    exact h
  simp only [EF.futureOk, hE, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hfo
  have hG := hfo.2
  unfold EF.heldFree at hG
  rw [hmr] at hG
  simp only [List.all_eq_true] at hG
  have key : ∀ (i : Efc.Interval) (ho : Option Enf.Held) (b' : ℕ) (ξ : UFormula S.voc), ho.isSome = true →
      EvOk (liftN N) ctx m' i ho b' ξ → ξ.sat (withObl σA {o | o ∈ letObls (S := S) N tnf.letNames}) v j →
      ξ.sat (withObl (withFut σA (withObl σA {o | o ∈ letObls (S := S) N tnf.letNames}) (futLets (S := S) N lf tnf))
        {o | o ∈ letObls (S := S) N tnf.letNames}) v j := by
    intro i ho b' ξ hs hev hξ
    obtain ⟨-, i0, I, g, ψ, φg, -, -, -, rfl, -, hφg, hψ, hok⟩ := hev
    obtain ⟨h0, rfl⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨ld, hld, hnames⟩ := heldOk_names hok
    have hoff : ∀ e ∈ φg.names, e ∉ futNames {o | o ∈ letObls (S := S) N tnf.letNames} (futLets (S := S) N lf tnf) := by
      intro e he
      obtain ⟨n, hn, rfl⟩ := formula_names _ hφg e he
      exact free_off hC hXs hinj hinj' hln hinjF hfo0 hDd (hG ld (hctx ▸ hld) n (hnames n hn))
        (hDd.held _ _ _ _ hmr ld (hctx ▸ hld) n (hnames n hn))
    obtain ⟨k, hk, hI, hs, -⟩ := hξ
    exact ⟨k, hk, hI, (hψ _ v k).1 ((sat_fut_off φg hoff v k).2 ((hψ _ v k).2 hs)), fun _ _ _ => trivial⟩
  cases e with
  | evCau i r ts ho =>
    obtain ⟨b', ξ, rfl, hev⟩ := hec
    exact key i ho b' ξ hh hev h
  | evSup i r ts ho =>
    obtain ⟨b', ξ, rfl, hev⟩ := hec
    exact key i ho b' ξ hh hev h
  | _ => simp [EF.Effect.held] at hh

/-- The lets that read the future are determined by their events. -/
theorem fut_nd : ∀ f ∈ futLets (S := S) N lf tnf, ∀ g ∈ futLets (S := S) N lf tnf, f.e = g.e → f = g := by
  intro f hf g hg he
  obtain ⟨d, hd, hf', B, hB, rfl⟩ | ⟨x, hx, rfl⟩ := mem_futLets hf <;>
    obtain ⟨d', hd', hg', B', hB', rfl⟩ | ⟨y, hy, rfl⟩ := mem_futLets hg
  rotate_left
  · exact absurd he (hDd.let_ne hC hy (hln d hd))
  · exact absurd he.symm (hDd.let_ne hC hx (hln d' hd'))
  · simp only [deadLet] at he ⊢; rw [he]
  have hs := san_of_ev hC hinjF hd' hB' hg' he
  have hE : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty = false := by
    cases h : (tnf.letNames.filter (EF.letFuture tnf)).isEmpty
    · rfl
    · simp only [List.isEmpty_iff] at h
      have := List.mem_filter.2 ⟨hln d hd, hf'⟩
      rw [h] at this; cases this
  simp only [EF.futureOk, hE, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfo
  have h := hfo.1.1.2 d hd d'.name (List.mem_filter.2 ⟨hln d' hd', hg'⟩)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  have hn : d.name = d'.name := h.elim id (fun h => absurd hs h)
  have hdd : d = d' := List.inj_on_of_nodup_map hfo.1.2 hd hd' hn
  subst hdd
  rw [hB] at hB'; cases hB'
  rfl

end

end Future
end EnfflashVerified
