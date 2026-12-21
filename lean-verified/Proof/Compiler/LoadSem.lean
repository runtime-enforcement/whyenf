/-
  C1, fourth step: what `Load.clause` gives, lifted to the engine (`Spec/Lift.lean`), means
  what its `.ef` clause means, with the numbers of the final state of the loader (`Agree`)
  and the arguments of each relation in the order of its columns (`feC`).
-/
import Proof.Compiler.Load
import Proof.Compiler.Guards
import Proof.Basics
import Proof.Meaning

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof

variable {S : Sem V}

/-- The names of `M` are the numbers of the state `sf`. -/
structure Agree (M : EFNames V) (sf : Load.St) : Prop where
  rel : ∀ n p, sf.numbers.find n = some p → u32 p = some (M.rel n)
  var : ∀ x k, sf.vars.find x = some k → u32 k = some (M.var x)
  fn : ∀ f i, sf.calls.findIdx? (· == f) = some i → u32 i = some (M.fn f)
  cmp : ∀ op p, CmpIs sf op p → u32 p = some (M.cmp op)
  val : ∀ c, M.val c = c

/-- The arguments in the order of the columns `o`. -/
def ordFn {α : Type} [Inhabited α] (o : Option (List Nat)) (args : List α) : List α :=
  match o with
  | none => args
  | some order => (List.range args.length).map fun j => args[order.idxOf j]!

theorem OrdList.eq {α : Type} [Inhabited α] {o : Option (List Nat)} {args out : List α}
    (h : OrdList o args out) : out = ordFn o args := by
  cases o with
  | none => exact h
  | some order => exact h.2.2

variable (M : EFNames V)

/-- The meaning of a filter whose lookups give their arguments in the order of the columns
    of their relations (`ord`). -/
def feC (ord : AMap (List Nat)) : EF.FE → UFormula S.voc
  | .bool true => .top
  | .bool false => UFormula.bot
  | .lookup n ts => .pred (M.rel n) (teTs M (ordFn (ord.find n) ts))
  | .cmp l op r => .pred (M.cmp op) [teT M l, teT M r]
  | .and a b => .and (feC ord a) (feC ord b)
  | .or a b => UFormula.or (feC ord a) (feC ord b)
  | .not a => .neg (feC ord a)

variable {M} {sf : Load.St} (hA : Agree M sf)
include hA

mutual
theorem lift_term : ∀ {e : EF.TE} {ct : Core.Term} {et : eval.Term V}, TermIs sf e ct →
    liftTerm ct = some et → Term.abs S et = teT M e
  | .var x, .var k, et, h, hl => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at hl
    obtain ⟨y, hy, rfl⟩ := hl
    rw [hA.var x k h] at hy; cases hy; rfl
  | .lit v, .const w, et, h, hl => by
    simp only [liftTerm, Option.some.injEq] at hl; subst hl
    simp only [TermIs] at h; subst h
    simp [Term.abs, teT, hA.val]
  | .app f es, .app i cts, et, h, hl => by
    obtain ⟨hi, hts⟩ := h
    simp only [liftTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨g, hg, ts, hts', rfl⟩ := hl
    rw [hA.fn f i hi] at hg; cases hg
    simp only [Term.abs, teT, lift_terms hts hts']
  | .var _, .const _, _, h, _ | .var _, .app .., _, h, _ | .lit _, .var _, _, h, _
  | .lit _, .app .., _, h, _ | .app .., .var _, _, h, _ | .app .., .const _, _, h, _ => h.elim

theorem lift_terms : ∀ {es : List EF.TE} {cts : List Core.Term} {ets : eval.Terms V},
    TermIs.TermsIs sf es cts → liftTerms cts = some ets → Terms.abs S ets = teTs M es
  | [], [], ets, _, hl => by
    simp only [liftTerms, Option.some.injEq] at hl; subst hl; rfl
  | e :: es, ct :: cts, ets, ⟨h1, h2⟩, hl => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨a, ha, bs, hbs, rfl⟩ := hl
    simp only [Terms.abs, teTs, lift_term h1 ha, lift_terms h2 hbs]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
end

/-- **A filter of the loader, lifted, is its `.ef` filter.** -/
theorem lift_filter {ord : AMap (List Nat)} : ∀ (e : EF.FE) {cf : Core.Filter} {ef : eval.Filter V},
    FilterIs sf ord e cf → liftFilter cf = some ef → Mean.filterF (Filter.abs S ef) = feC M ord e
  | .bool b, cf, ef, h, hl => by
    cases b <;> cases cf <;> first | exact h.elim | skip
    · simp only [liftFilter, Option.some.injEq] at hl; subst hl; rfl
    · simp only [liftFilter, Option.some.injEq] at hl; subst hl; rfl
  | .lookup n args, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    rename_i p cts
    obtain ⟨hn, out, ho, hts⟩ := h
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨q, hq, ts, hts', rfl⟩ := hl
    rw [hA.rel n p hn] at hq; cases hq
    simp only [Filter.abs, Mean.filterF, feC, lift_terms hA hts hts', OrdList.eq ho]
  | .cmp l op r, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    rename_i p cts
    rcases cts with _ | ⟨cl, _ | ⟨cr, _ | ⟨_, _⟩⟩⟩ <;> first | exact h.elim | skip
    obtain ⟨hc, h1, h2⟩ := h
    simp only [liftFilter, liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨q, hq, ts, ⟨a, ha, cs, ⟨b, hb, bs, hbs, rfl⟩, rfl⟩, rfl⟩ := hl
    subst hbs
    rw [hA.cmp op p hc] at hq; cases hq
    simp only [Filter.abs, Terms.abs, Mean.filterF, feC, lift_term hA h1 ha, lift_term hA h2 hb]
  | .and a b, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨h1, h2⟩ := h
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨x, hx, y, hy, rfl⟩ := hl
    simp only [Filter.abs, Mean.filterF, feC, lift_filter a h1 hx, lift_filter b h2 hy]
  | .or a b, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨h1, h2⟩ := h
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨x, hx, y, hy, rfl⟩ := hl
    simp only [Filter.abs, Mean.filterF, feC, lift_filter a h1 hx, lift_filter b h2 hy]; rfl
  | .not a, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨x, hx, rfl⟩ := hl
    simp only [Filter.abs, Mean.filterF, feC, lift_filter a h hx]

end EnfflashVerified
