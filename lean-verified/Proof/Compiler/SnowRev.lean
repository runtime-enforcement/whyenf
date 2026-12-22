/-
  The converse of `snowTriggerToClause_weaker` for exact triggers: where a let's clause holds,
  so does its trigger (`snowTriggerToClause_exact`), for the rows of a suppressed let.
-/
import Proof.Compiler.Exact

namespace EnfflashVerified
open Paper Efc

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}
  (hC : Compat M N) {σ : Str S.voc.toSignature} (hσ : CmpOk M N σ)
include hC hσ

/-- **The arguments of an event pattern**: if they match the values `ds`, and the equalities of
    the fresh variables hold, the terms evaluate to `ds`. -/
theorem snowArgs_rev {w : Val S.voc} {i : ℕ} :
    ∀ (args : List Efc.Enf.TT) (n n' : ℕ) (pas : List EF.PA) (exs : List EF.FE) (ds : List V),
      (EF.eventArgs args).run n = .ok ((pas, exs), n') → List.Forall₂ (PAMatch M w) pas ds →
      (∀ e ∈ exs, (feF M e).sat σ w i) → Term.evalList w (terms (S := S) N args) = some ds
  | [], n, n', pas, exs, ds, h, hm, _ => by
    simp only [EF.eventArgs, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    cases hm; rfl
  | t :: ts, n, n', pas, exs, ds, h, hm, hex => by
    cases t with
    | var x =>
      simp only [EF.eventArgs, StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind,
        Except.pure] at h
      cases hr : EF.eventArgs ts n with
      | error e => rw [hr] at h; cases h
      | ok r =>
        obtain ⟨⟨pas', exs'⟩, n''⟩ := r
        rw [hr] at h
        simp only [Except.ok.injEq, Prod.mk.injEq, List.nil_append] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        cases hm with
        | cons h1 hs =>
          rename_i d ds'
          have := snowArgs_rev ts n n'' pas' exs' ds' hr hs hex
          simp only [PAMatch, hC.var] at h1
          simp [terms, Term.evalList, term, Term.eval, h1, this]
    | const c =>
      simp only [EF.eventArgs, StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind,
        Except.pure] at h
      cases hr : EF.eventArgs ts n with
      | error e => rw [hr] at h; cases h
      | ok r =>
        obtain ⟨⟨pas', exs'⟩, n''⟩ := r
        rw [hr] at h
        simp only [Except.ok.injEq, Prod.mk.injEq, List.nil_append] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        cases hm with
        | cons h1 hs =>
          rename_i d ds'
          have := snowArgs_rev ts n n'' pas' exs' ds' hr hs hex
          simp only [PAMatch, hC.val] at h1
          simp [terms, Term.evalList, term, Term.eval, h1, this]
    | app f us =>
      simp only [EF.eventArgs, EF.freshVar, StateT.run, bind, StateT.bind, pure, StateT.pure,
        Except.bind, Except.pure, get, set, getThe, MonadStateOf.get, StateT.get, MonadStateOf.set,
        StateT.set] at h
      cases hr : EF.eventArgs ts (n + 1) with
      | error e => rw [hr] at h; cases h
      | ok r =>
        obtain ⟨⟨pas', exs'⟩, n''⟩ := r
        rw [hr] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        cases hm with
        | cons h1 hs =>
          rename_i d ds'
          have := snowArgs_rev ts (n + 1) n'' pas' exs' ds' hr hs (fun e he => hex e (.tail _ he))
          have he0 := hex _ (.head _)
          simp only [feF, teT, teT_term hC] at he0
          rw [hσ.eqT] at he0
          obtain ⟨d', h2, h3⟩ := he0
          simp only [PAMatch] at h1
          simp only [Term.eval] at h2
          rw [h1, Option.some.injEq] at h2; subst h2
          simp only [terms, Term.evalList, Option.bind_eq_bind, h3, this, Option.bind_some,
            Option.pure_def]

/-- **The event conjuncts**: if their patterns and the equalities of their fresh variables
    hold, so do they. -/
theorem eventPatterns_rev {w : Val S.voc} {i : ℕ} :
    ∀ (fs : List Efc.Enf.TF) (n n' : ℕ) (gps : List EF.GP) (efs : List EF.FE),
      (EF.eventPatterns fs).run n = .ok ((gps, efs), n') → (∀ g ∈ gps, GPHolds M σ w i g) →
      (∀ e ∈ efs, (feF M e).sat σ w i) → ∀ f ∈ fs, EvHolds (N := N) σ w i f
  | [], _, _, _, _, _, _, _, f, hf => by cases hf
  | f :: fs, n, n', gps, efs, h, hg, he, f0, hf0 => by
    obtain ⟨g, u⟩ := f
    cases g
    case pred nm args =>
      simp only [EF.eventPatterns, EF.predicateToEventPattern, Efc.F.form] at h
      simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at h
      cases ha : EF.eventArgs args n with
      | error e => rw [ha] at h; cases h
      | ok r =>
        obtain ⟨⟨pas, exs⟩, n1⟩ := r
        rw [ha] at h
        simp only at h
        cases hr : EF.eventPatterns fs n1 with
        | error e => rw [hr] at h; cases h
        | ok r' =>
          obtain ⟨⟨gps', efs'⟩, n2⟩ := r'
          rw [hr] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          rcases List.mem_cons.1 hf0 with rfl | hf0
          · intro nm' args' u' heq
            cases heq
            obtain ⟨ev, hev, hee, hm⟩ := hg _ (.head _)
            have hds := snowArgs_rev hC hσ args n n1 pas exs ev.args ha hm
              (fun e hx => he e (List.mem_append_left _ (List.mem_reverse.2 hx)))
            exact ⟨ev.args, hds, ev, hev, by rw [hee]; exact hC.rel nm, rfl⟩
          · exact eventPatterns_rev fs n1 n2 gps' efs' hr (fun g hx => hg g (.tail _ hx))
              (fun e hx => he e (List.mem_append_right _ hx)) f0 hf0
    all_goals
      simp only [EF.eventPatterns, Efc.F.form] at h
      rcases List.mem_cons.1 hf0 with rfl | hf0
      · intro nm' args' u' heq; cases heq
      · exact eventPatterns_rev fs n n' gps efs h hg he f0 hf0

omit hC hσ in
theorem mergeFilters_split {w : Val S.voc} {i : ℕ} :
    ∀ (rest : List EF.FE) (f : EF.FE), (feF M (rest.foldl EF.FE.and f)).sat σ w i →
      (feF M f).sat σ w i ∧ ∀ e ∈ rest, (feF M e).sat σ w i
  | [], f, h => ⟨h, fun _ h => by cases h⟩
  | e :: rest, f, h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mergeFilters_split rest (.and f e) h
    exact ⟨h1, fun e' he => by
      rcases List.mem_cons.1 he with rfl | he
      · exact h2
      · exact h3 e' he⟩

omit hC hσ in
mutual
theorem weaker_flatten (p : Bool) : ∀ (f : Efc.Enf.TF), EF.filterWeaker p f = true →
    ∀ g ∈ EF.flattenConj f, EF.filterWeaker p g = true
  | .mk (.and s fs) u, h, g, hg => by
    simp only [EF.flattenConj] at hg
    simp only [EF.filterWeaker, EF.filterWeakerForm] at h
    exact weakerList_flatten p fs h g hg
  | .mk (.TT) u, h, g, hg | .mk (.FF) u, h, g, hg | .mk (.eqConst ..) u, h, g, hg
  | .mk (.pred ..) u, h, g, hg | .mk (.pred' ..) u, h, g, hg
  | .mk (.flet ..) u, h, g, hg | .mk (.flet' ..) u, h, g, hg
  | .mk (.agg ..) u, h, g, hg | .mk (.top ..) u, h, g, hg | .mk (.neg _) u, h, g, hg
  | .mk (.or ..) u, h, g, hg | .mk (.imp ..) u, h, g, hg | .mk (.exists ..) u, h, g, hg
  | .mk (.forall ..) u, h, g, hg | .mk (.prev ..) u, h, g, hg | .mk (.next ..) u, h, g, hg
  | .mk (.once ..) u, h, g, hg | .mk (.eventually ..) u, h, g, hg
  | .mk (.historically ..) u, h, g, hg | .mk (.always ..) u, h, g, hg
  | .mk (.since ..) u, h, g, hg | .mk (.until ..) u, h, g, hg
  | .mk (.type ..) u, h, g, hg | .mk (.label ..) u, h, g, hg => by
    simp only [EF.flattenConj, List.mem_singleton] at hg; subst hg; exact h

theorem weakerList_flatten (p : Bool) : ∀ (fs : List Efc.Enf.TF), EF.filterWeakerList p fs = true →
    ∀ g ∈ EF.flattenConjList fs, EF.filterWeaker p g = true
  | [], _, g, hg => by simp [EF.flattenConjList] at hg
  | f :: fs, h, g, hg => by
    simp only [EF.filterWeakerList, Bool.and_eq_true] at h
    simp only [EF.flattenConjList, List.mem_append] at hg
    rcases hg with hg | hg
    · exact weaker_flatten p f h.1 g hg
    · exact weakerList_flatten p fs h.2 g hg
end

omit hC hσ in
theorem weakerList_all (p : Bool) : ∀ (fs : List Efc.Enf.TF), (∀ g ∈ fs, EF.filterWeaker p g = true) →
    EF.filterWeakerList p fs = true
  | [], _ => rfl
  | f :: fs, h => by
    simp only [EF.filterWeakerList, Bool.and_eq_true]
    exact ⟨h f (.head _), weakerList_all p fs (fun g hg => h g (.tail _ hg))⟩

omit hC hσ in
theorem weaker_rebuild (p : Bool) (fs : List Efc.Enf.TF) (h : ∀ g ∈ fs, EF.filterWeaker p g = true) :
    EF.filterWeaker p (EF.rebuildConj fs) = true := by
  match fs, h with
  | [], _ => rfl
  | [f], h => exact h f (.head _)
  | f :: g :: fs, h =>
    simp only [EF.rebuildConj, Enf.mkF, EF.filterWeaker, EF.filterWeakerForm]
    exact weakerList_all p _ h

omit hC hσ in
theorem conj_each {w : Val S.voc} {i : ℕ} : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc},
    conj (S := S) N fs = some φ → φ.sat σ w i → ∀ g ∈ fs, ∃ ψ, formula (S := S) N g = some ψ ∧ ψ.sat σ w i
  | [], _, _, _, g, hg => by cases hg
  | [f], φ, h, hs, g, hg => by
    simp only [List.mem_singleton] at hg; subst hg
    simp only [conj] at h; exact ⟨φ, h, hs⟩
  | f :: f' :: fs, φ, h, hs, g, hg => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨a, ha, hs.1⟩
    · exact conj_each (f' :: fs) hb hs.2 g hg

omit hC hσ in
theorem rebuild_each {w : Val S.voc} {i : ℕ} (fs : List Efc.Enf.TF) {φ : UFormula S.voc}
    (h : formula (S := S) N (EF.rebuildConj fs) = some φ) (hs : φ.sat σ w i) :
    ∀ g ∈ fs, ∃ ψ, formula (S := S) N g = some ψ ∧ ψ.sat σ w i := by
  match fs, h with
  | [], _ => intro g hg; cases hg
  | [f], h => intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨φ, h, hs⟩
  | f :: g :: fs, h =>
    simp only [EF.rebuildConj, Enf.mkF, formula, form] at h
    exact conj_each _ h hs

omit hC hσ in
mutual
theorem unflatten_sat {w : Val S.voc} {i : ℕ} : ∀ (f : Efc.Enf.TF) {φ : UFormula S.voc},
    formula (S := S) N f = some φ →
    (∀ g ∈ EF.flattenConj f, ∃ ψ, formula (S := S) N g = some ψ ∧ ψ.sat σ w i) → φ.sat σ w i
  | .mk (.and _ fs) _, φ, h, hs => by
    simp only [formula, form] at h
    exact unflattenList_sat fs h (by simpa [EF.flattenConj] using hs)
  | .mk (.TT) u, φ, h, hs | .mk (.FF) u, φ, h, hs | .mk (.eqConst ..) u, φ, h, hs
  | .mk (.pred ..) u, φ, h, hs | .mk (.pred' ..) u, φ, h, hs
  | .mk (.flet ..) u, φ, h, hs | .mk (.flet' ..) u, φ, h, hs
  | .mk (.agg ..) u, φ, h, hs | .mk (.top ..) u, φ, h, hs | .mk (.neg _) u, φ, h, hs
  | .mk (.or ..) u, φ, h, hs | .mk (.imp ..) u, φ, h, hs | .mk (.exists ..) u, φ, h, hs
  | .mk (.forall ..) u, φ, h, hs | .mk (.prev ..) u, φ, h, hs | .mk (.next ..) u, φ, h, hs
  | .mk (.once ..) u, φ, h, hs | .mk (.eventually ..) u, φ, h, hs
  | .mk (.historically ..) u, φ, h, hs | .mk (.always ..) u, φ, h, hs
  | .mk (.since ..) u, φ, h, hs | .mk (.until ..) u, φ, h, hs
  | .mk (.type ..) u, φ, h, hs | .mk (.label ..) u, φ, h, hs => by
    simp only [EF.flattenConj, List.mem_singleton, forall_eq] at hs
    obtain ⟨ψ, hψ, hs⟩ := hs
    rw [h, Option.some.injEq] at hψ; subst hψ; exact hs

theorem unflattenList_sat {w : Val S.voc} {i : ℕ} : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc},
    conj (S := S) N fs = some φ →
    (∀ g ∈ EF.flattenConjList fs, ∃ ψ, formula (S := S) N g = some ψ ∧ ψ.sat σ w i) → φ.sat σ w i
  | [], φ, h, _ => by simp only [conj, Option.some.injEq] at h; subst h; trivial
  | [f], φ, h, hs => by
    simp only [conj] at h
    exact unflatten_sat f h (by simpa [EF.flattenConjList] using hs)
  | f :: f' :: fs, φ, h, hs => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨unflatten_sat f ha (fun g hg => hs g (by simp [EF.flattenConjList, hg])),
      unflattenList_sat (f' :: fs) hb (fun g hg => hs g (by
        simp only [EF.flattenConjList, List.mem_append] at hg ⊢; exact .inr hg))⟩
end

omit hC hσ in
mutual
theorem flatten_some : ∀ (f : Efc.Enf.TF) {φ : UFormula S.voc}, formula (S := S) N f = some φ →
    ∀ g ∈ EF.flattenConj f, ∃ ψ, formula (S := S) N g = some ψ
  | .mk (.and _ fs) _, φ, h, g, hg => by
    simp only [EF.flattenConj] at hg
    simp only [formula, form] at h
    exact flattenList_some fs h g hg
  | .mk (.TT) u, φ, h, g, hg | .mk (.FF) u, φ, h, g, hg | .mk (.eqConst ..) u, φ, h, g, hg
  | .mk (.pred ..) u, φ, h, g, hg | .mk (.pred' ..) u, φ, h, g, hg
  | .mk (.flet ..) u, φ, h, g, hg | .mk (.flet' ..) u, φ, h, g, hg
  | .mk (.agg ..) u, φ, h, g, hg | .mk (.top ..) u, φ, h, g, hg | .mk (.neg _) u, φ, h, g, hg
  | .mk (.or ..) u, φ, h, g, hg | .mk (.imp ..) u, φ, h, g, hg | .mk (.exists ..) u, φ, h, g, hg
  | .mk (.forall ..) u, φ, h, g, hg | .mk (.prev ..) u, φ, h, g, hg | .mk (.next ..) u, φ, h, g, hg
  | .mk (.once ..) u, φ, h, g, hg | .mk (.eventually ..) u, φ, h, g, hg
  | .mk (.historically ..) u, φ, h, g, hg | .mk (.always ..) u, φ, h, g, hg
  | .mk (.since ..) u, φ, h, g, hg | .mk (.until ..) u, φ, h, g, hg
  | .mk (.type ..) u, φ, h, g, hg | .mk (.label ..) u, φ, h, g, hg => by
    simp only [EF.flattenConj, List.mem_singleton] at hg; subst hg; exact ⟨φ, h⟩

theorem flattenList_some : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, conj (S := S) N fs = some φ →
    ∀ g ∈ EF.flattenConjList fs, ∃ ψ, formula (S := S) N g = some ψ
  | [], _, _, g, hg => by simp [EF.flattenConjList] at hg
  | [f], φ, h, g, hg => by
    simp only [EF.flattenConjList, List.append_nil] at hg
    simp only [conj] at h
    exact flatten_some f h g hg
  | f :: f' :: fs, φ, h, g, hg => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [EF.flattenConjList, List.mem_append] at hg
    rcases hg with hg | hg
    · exact flatten_some f ha g hg
    · exact flattenList_some (f' :: fs) hb g (by simpa [EF.flattenConjList] using hg)
end

omit hC hσ in
theorem conjF_some : ∀ (fs : List Efc.Enf.TF), (∀ g ∈ fs, ∃ ψ, formula (S := S) N g = some ψ) →
    ∃ φ, conj (S := S) N fs = some φ
  | [], _ => ⟨.top, rfl⟩
  | [f], h => by simpa [conj] using h f (.head _)
  | f :: g :: fs, h => by
    obtain ⟨a, ha⟩ := h f (.head _)
    obtain ⟨b, hb⟩ := conjF_some (g :: fs) (fun x hx => h x (.tail _ hx))
    exact ⟨.and a b, by simp only [conj, ha, hb, Option.bind_eq_bind, Option.bind_some]⟩

omit hC hσ in
theorem rebuild_some (fs : List Efc.Enf.TF) (h : ∀ g ∈ fs, ∃ ψ, formula (S := S) N g = some ψ) :
    ∃ φ, formula (S := S) N (EF.rebuildConj fs) = some φ := by
  match fs, h with
  | [], _ => exact ⟨.top, rfl⟩
  | [f], h => exact h f (.head _)
  | f :: g :: fs, h =>
    simp only [EF.rebuildConj, Enf.mkF, formula, form]
    exact conjF_some _ h

omit hC hσ in
theorem snowPatterns_rev {P : EF.GP → Prop} (base : List (List EF.GP)) (evps : List EF.GP)
    (h : snowPatterns base evps = [] ∨ ∃ p ∈ snowPatterns base evps, ∀ q ∈ p, P q) :
    (base = [] ∨ ∃ b ∈ base, ∀ q ∈ b, P q) ∧ ∀ q ∈ evps, P q := by
  cases evps with
  | nil =>
    cases base with
    | nil => exact ⟨.inl rfl, fun q hq => by cases hq⟩
    | cons b bs =>
      rcases h with h | h
      · simp [snowPatterns] at h
      · exact ⟨.inr (by simpa [snowPatterns] using h), fun q hq => by cases hq⟩
  | cons e es =>
    cases base with
    | nil =>
      rcases h with h | ⟨p, hp, hall⟩
      · simp [snowPatterns] at h
      · simp only [snowPatterns, List.mem_singleton] at hp; subst hp
        exact ⟨.inl rfl, hall⟩
    | cons b bs =>
      rcases h with h | ⟨p, hp, hall⟩
      · simp [snowPatterns] at h
      · simp only [snowPatterns, List.mem_map] at hp
        obtain ⟨b', hb', rfl⟩ := hp
        exact ⟨.inr ⟨b', hb', fun q hq => hall q (List.mem_append_left _ hq)⟩,
          fun q hq => hall q (List.mem_append_right _ hq)⟩

/-- **The core of the converse**, for any split of the conjuncts into events (which `q` picks,
    all of them predicates) and the rest. -/
theorem snow_core_rev {t : Efc.Enf.Trigger} {base : List (List EF.GP)}
    (hd : EF.decompose t.guards = .ok base)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φ : UFormula S.voc} (hφ : formula N t.filter = some φ) (q : Efc.Enf.TF → Bool)
    (hq : ∀ f, q f = true → ∃ nm args u, f = .mk (.pred nm args) u)
    {n n' : ℕ} {evps : List EF.GP} {extraFs : List EF.FE}
    (hep : (EF.eventPatterns ((EF.flattenConj t.filter).filter q)).run n = .ok ((evps, extraFs), n'))
    {w : Val S.voc} {i : ℕ}
    (hbase : base = [] ∨ ∃ b ∈ base, ∀ q ∈ b, GPHolds M σ w i q) (hevps : ∀ q ∈ evps, GPHolds M σ w i q)
    (hf0 : (feF M (EF.filterOf (EF.rebuildConj ((EF.flattenConj t.filter).filter (fun x => !q x))))).sat σ w i)
    (hext : ∀ e ∈ extraFs, (feF M e).sat σ w i) : THolds N σ w i t := by
  have hsome := flatten_some (S := S) (N := N) t.filter hφ
  refine ⟨?_, φ, hφ, ?_⟩
  · -- the guards
    have hF := decompose_ok hd
    rcases hbase with hb | ⟨p, hp, hall⟩
    · left; rw [hb] at hF; exact List.forall₂_nil_right_iff.1 hF
    · right
      obtain ⟨g, hg, hgp⟩ := f2_right hF p hp
      refine ⟨g, hg, fun f hf => ?_⟩
      obtain ⟨r, hr, hfr⟩ := f2_left hgp f hf
      have hexf : EF.exactGuard f = true := by
        simp only [List.all_eq_true] at hex; exact hex g hg f hf
      exact pattern_guard hC hfr hexf (hall r hr)
  · -- the filter, conjunct by conjunct
    have hev := eventPatterns_rev hC hσ _ n n' evps extraFs hep hevps hext
    have hrw : EF.filterWeaker false (EF.rebuildConj ((EF.flattenConj t.filter).filter (fun x => !q x))) = true :=
      weaker_rebuild false _ fun g hg => weaker_flatten false t.filter hwf g (List.mem_filter.1 hg).1
    obtain ⟨φr, hφr⟩ := rebuild_some (S := S) (N := N) _ fun g hg => hsome g (List.mem_filter.1 hg).1
    have hrest := rebuild_each _ hφr (filterOf_stronger hC hσ hrw hφr w i hf0)
    refine unflatten_sat t.filter hφ fun g hg => ?_
    cases hqg : q g with
    | false => exact hrest g (List.mem_filter.2 ⟨hg, by simp [hqg]⟩)
    | true =>
      obtain ⟨nm, args, u, rfl⟩ := hq g hqg
      obtain ⟨ds, hds, ev, hev', he, ha⟩ := hev _ (List.mem_filter.2 ⟨hg, hqg⟩) nm args u rfl
      exact ⟨_, rfl, ds, hds, ev, hev', he, ha⟩

/-- **An exact let clause implies its trigger.** -/
theorem snowTriggerToClause_exact {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {n n' : ℕ} {c : EF.EClause} (h : (EF.snowTriggerToClause sg letMap t).run n = .ok (c, n'))
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φ : UFormula S.voc} (hφ : formula N t.filter = some φ) (w : Val S.voc) (i : ℕ)
    (hs : EHolds M σ w i c) : THolds N σ w i t := by
  simp only [EF.snowTriggerToClause] at h
  split at h
  · simp [StateT.run, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, StateT.lift,
      Except.bind] at h
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind,
    Except.pure] at h
  cases hd : EF.decompose t.guards with
  | error e =>
    simp only [hd, liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, Except.bind] at h
    cases h
  | ok base =>
    simp only [hd, liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i r hep
    obtain ⟨⟨evps, extraFs⟩, n1⟩ := r
    split at h
    · simp only [throw, throwThe, MonadExceptOf.throw, StateT.bind, StateT.lift, bind, Except.bind] at h
      cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hpat, hfil⟩ := hs
    obtain ⟨hbase, hevps⟩ := snowPatterns_rev base evps hpat
    simp only [EF.mergeFilters] at hfil
    obtain ⟨hf0, hext⟩ := mergeFilters_split _ _ hfil
    refine snow_core_rev hC hσ hd hwf hex hφ _ ?_ hep hbase hevps hf0 hext
    intro f hf
    obtain ⟨g, u⟩ := f
    cases g
    case pred nm args => exact ⟨nm, args, u, rfl⟩
    all_goals (simp only [Efc.F.form] at hf; cases hf)

omit hC hσ in
theorem evalList_var_some {w : Val S.voc} : ∀ {ts : List (Term S.voc)} {ds : List S.voc.𝔻},
    Term.evalList w ts = some ds → ∀ y, Paper.Term.var y ∈ ts → (w y).isSome
  | [], _, _, y, hy => by cases hy
  | t :: ts, ds, h, y, hy => by
    simp only [Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', rfl⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [Term.eval] at hd; simp [hd]
    · exact evalList_var_some hds' y hy

omit hC hσ in
/-- **Where an atom holds, the variables it binds have values.** -/
theorem atom_bound {f : Efc.Enf.TF} {φ : UFormula S.voc} (hφ : formula N f = some φ) {w : Val S.voc} {i : ℕ}
    (hs : φ.sat σ w i) : ∀ z ∈ EF.atomVars f, (w (N.var z)).isSome := by
  intro z hz
  obtain ⟨g, u⟩ := f
  simp only [EF.atomVars, Efc.F.form] at hz
  split at hz
  · rename_i _ nm args
    simp only [formula, form, Option.some.injEq] at hφ; subst hφ
    obtain ⟨ds, hds, -⟩ := hs
    obtain ⟨a, ha, hza⟩ := List.mem_filterMap.1 hz
    cases a with
    | var x =>
      simp only [Option.some.injEq] at hza; subst hza
      refine evalList_var_some hds _ ?_
      have key : ∀ l : List (Efc.Term Efc.TVar), Efc.Term.var x ∈ l →
          term (S := S) N (Efc.Term.var x) ∈ terms N l := by
        intro l h
        induction l with
        | nil => cases h
        | cons a l ih =>
          rcases List.mem_cons.1 h with rfl | h
          · exact .head _
          · exact .tail _ (ih h)
      simpa [term] using key args ha
    | _ => simp at hza
  · rename_i _ x c
    simp only [List.mem_singleton] at hz; subst hz
    simp only [formula, form, Option.some.injEq] at hφ; subst hφ
    simp only [UFormula.sat, term, Term.eval] at hs
    simp [hs]
  · cases hz

omit hC hσ in
/-- **Where the trigger holds, the variables `switchBinds` checks have values.** -/
theorem switch_bound {args : List (Efc.TVar × Option Efc.Ty)} {t : Efc.Enf.Trigger}
    (hb : EF.switchBinds args t = true) {w : Val S.voc} {i : ℕ} (hs : THolds N σ w i t) :
    ∀ z ∈ (Efc.fv (t.toFormula true)).filter (fun x => !(args.map (·.1)).contains x), (w (N.var z)).isSome := by
  obtain ⟨hg, φ, hφ, hφs⟩ := hs
  have hconj := flatten_sat t.filter hφ hφs
  have hcv : ∀ z ∈ (EF.flattenConj t.filter).flatMap EF.atomVars, (w (N.var z)).isSome := by
    intro z hz
    obtain ⟨g, hg, hzg⟩ := List.mem_flatMap.1 hz
    obtain ⟨ψ, hψ, hψs⟩ := hconj g hg
    exact atom_bound hψ hψs z hzg
  intro z hz
  unfold EF.switchBinds at hb
  simp only at hb
  split at hb
  · rename_i hgn
    simp only [List.all_eq_true, List.contains_iff_mem] at hb
    exact hcv z (hb z hz)
  · rename_i gs hgn
    rcases hg with hg | ⟨g, hgm, hall⟩
    · exact absurd hg hgn
    simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hb
    rcases hb g hgm z hz with h1 | h1
    · obtain ⟨f, hf, hzf⟩ := List.mem_flatMap.1 h1
      obtain ⟨ψ, hψ, hψs⟩ := hall f hf
      exact atom_bound hψ hψs z hzf
    · exact hcv z h1

end EnfflashVerified
