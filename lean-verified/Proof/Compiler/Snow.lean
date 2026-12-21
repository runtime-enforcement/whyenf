/-
  C2, first step: the trigger of a let without a temporal operator
  (`Efc.EF.snowTriggerToClause`). Its filter is split into conjuncts; the events among them
  become patterns (an argument that is not a variable or a constant becomes a fresh variable
  `_ep…`, equal to it in the filter), the rest stays the filter. A trigger implies its clause
  under a valuation that gives the fresh variables the values of their terms.
-/
import Proof.Compiler.Clause

namespace EnfflashVerified
open Paper Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

section
variable {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ}

theorem conj_all : ∀ fs : List Efc.Enf.TF,
    (∀ g ∈ fs, ∃ ψ, formula (S := S) N g = some ψ ∧ ψ.sat σ v i) →
    ∃ φ, conj (S := S) N fs = some φ ∧ φ.sat σ v i
  | [], _ => ⟨.top, rfl, trivial⟩
  | [f], h => by simpa [conj] using h f (.head _)
  | f :: g :: fs, h => by
    obtain ⟨a, ha, hsa⟩ := h f (.head _)
    obtain ⟨b, hb, hsb⟩ := conj_all (g :: fs) (fun x hx => h x (.tail _ hx))
    refine ⟨.and a b, ?_, hsa, hsb⟩
    simp only [conj, ha, hb, Option.bind_eq_bind, Option.bind_some]

mutual
theorem flatten_sat : ∀ (f : Efc.Enf.TF) {φ : UFormula S.voc}, formula (S := S) N f = some φ →
    φ.sat σ v i → ∀ g ∈ EF.flattenConj f, ∃ ψ, formula (S := S) N g = some ψ ∧ ψ.sat σ v i
  | .mk (.and _ fs) _, φ, h, hs, g, hg => by
    simp only [EF.flattenConj] at hg
    simp only [formula, form] at h
    exact flattenList_sat fs h hs g hg
  | .mk (.TT) u, φ, h, hs, g, hg | .mk (.FF) u, φ, h, hs, g, hg | .mk (.eqConst ..) u, φ, h, hs, g, hg
  | .mk (.pred ..) u, φ, h, hs, g, hg | .mk (.pred' ..) u, φ, h, hs, g, hg
  | .mk (.flet ..) u, φ, h, hs, g, hg | .mk (.flet' ..) u, φ, h, hs, g, hg
  | .mk (.agg ..) u, φ, h, hs, g, hg | .mk (.top ..) u, φ, h, hs, g, hg | .mk (.neg _) u, φ, h, hs, g, hg
  | .mk (.or ..) u, φ, h, hs, g, hg | .mk (.imp ..) u, φ, h, hs, g, hg | .mk (.exists ..) u, φ, h, hs, g, hg
  | .mk (.forall ..) u, φ, h, hs, g, hg | .mk (.prev ..) u, φ, h, hs, g, hg | .mk (.next ..) u, φ, h, hs, g, hg
  | .mk (.once ..) u, φ, h, hs, g, hg | .mk (.eventually ..) u, φ, h, hs, g, hg
  | .mk (.historically ..) u, φ, h, hs, g, hg | .mk (.always ..) u, φ, h, hs, g, hg
  | .mk (.since ..) u, φ, h, hs, g, hg | .mk (.until ..) u, φ, h, hs, g, hg
  | .mk (.type ..) u, φ, h, hs, g, hg | .mk (.label ..) u, φ, h, hs, g, hg => by
    simp only [EF.flattenConj, List.mem_singleton] at hg; subst hg; exact ⟨φ, h, hs⟩

theorem flattenList_sat : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, conj (S := S) N fs = some φ →
    φ.sat σ v i → ∀ g ∈ EF.flattenConjList fs, ∃ ψ, formula (S := S) N g = some ψ ∧ ψ.sat σ v i
  | [], _, _, _, g, hg => by simp [EF.flattenConjList] at hg
  | [f], φ, h, hs, g, hg => by
    simp only [EF.flattenConjList, List.append_nil] at hg
    simp only [conj] at h
    exact flatten_sat f h hs g hg
  | f :: f' :: fs, φ, h, hs, g, hg => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [EF.flattenConjList, List.mem_append] at hg
    rcases hg with hg | hg
    · exact flatten_sat f ha hs.1 g hg
    · have : g ∈ EF.flattenConjList (f' :: fs) := by
        simpa [EF.flattenConjList] using hg
      exact flattenList_sat (f' :: fs) hb hs.2 g this
end

theorem rebuild_sat (fs : List Efc.Enf.TF)
    (h : ∀ g ∈ fs, ∃ ψ, formula (S := S) N g = some ψ ∧ ψ.sat σ v i) :
    ∃ φ, formula (S := S) N (EF.rebuildConj fs) = some φ ∧ φ.sat σ v i := by
  match fs, h with
  | [], _ => exact ⟨.top, rfl, trivial⟩
  | [f], h => exact h f (.head _)
  | f :: g :: fs, h =>
    simp only [EF.rebuildConj, Enf.mkF, formula, form]
    exact conj_all _ h

end

/-! ### Fresh variables -/

/-- The name of the `k`-th fresh variable. -/
def fname (k : ℕ) : String := s!"_ep{k}"

/-- The fresh variables have numbers of their own. -/
structure FreshOk (M : EFNames V) (N : Names Efc.TVar V) : Prop where
  apart : ∀ k x, M.var (fname k) ≠ N.var x
  inj : ∀ k k', M.var (fname k) = M.var (fname k') → k = k'

mutual
theorem term_agree {v w : Val S.voc} (h : ∀ x, w (N.var x) = v (N.var x)) :
    ∀ t : Efc.Enf.TT, Term.eval w (term (S := S) N t) = Term.eval v (term N t)
  | .var x => by simp [term, Term.eval, h]
  | .const _ => rfl
  | .app f ts => by simp only [term, Term.eval, terms_agree h ts]

theorem terms_agree {v w : Val S.voc} (h : ∀ x, w (N.var x) = v (N.var x)) :
    ∀ ts : List Efc.Enf.TT, Term.evalList w (terms (S := S) N ts) = Term.evalList v (terms N ts)
  | [] => rfl
  | t :: ts => by simp only [terms, Term.evalList, term_agree h t, terms_agree h ts]
end

variable {M : EFNames V}

/-- An argument of an event pattern: a source variable, a constant, or the fresh variable `k`
    of `[lo, hi)`. -/
def ArgShape (lo hi : ℕ) : EF.PA → Prop
  | .var y => (∃ x : Efc.TVar, y = EF.san x.1) ∨ ∃ k, lo ≤ k ∧ k < hi ∧ y = fname k
  | .lit _ => True
  | .wild => False

theorem pamatch_upd (hC : Compat M N) (hF : FreshOk M N) {v : Val S.voc} {k0 : ℕ} {d0 : V} {lo hi : ℕ}
    {pa : EF.PA} {d : V} (hs : ArgShape lo hi pa) (hk : k0 < lo ∨ hi ≤ k0) (h : PAMatch M v pa d) :
    PAMatch M (Function.update v (M.var (fname k0)) (some d0)) pa d := by
  cases pa with
  | var y =>
    simp only [PAMatch] at h ⊢
    rw [Function.update_of_ne]; exact h
    rcases hs with ⟨x, rfl⟩ | ⟨k, h1, h2, rfl⟩
    · rw [hC.var x]; exact fun e => hF.apart k0 x e.symm
    · intro e; have := hF.inj _ _ e; omega
  | lit c => exact h
  | wild => exact h

theorem forall2_imp_mem {α β : Type} {R R' : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, ∀ b, R a b → R' a b) → List.Forall₂ R l l' →
      List.Forall₂ R' l l'
  | _, _, _, .nil => .nil
  | _, _, h, .cons hab hs => .cons (h _ (.head _) _ hab) (forall2_imp_mem (fun a ha => h a (.tail _ ha)) hs)

/-- The arguments of an event pattern, for the values `ds` of the event: the valuation `v'`
    is `v` but for the fresh variables of `[n, n')`, which have the values of their terms. -/
theorem eventArgs_sem (hC : Compat M N) (hF : FreshOk M N) {v : Val S.voc} :
    ∀ (args : List Efc.Enf.TT) (n n' : ℕ) (pas : List EF.PA) (exs : List EF.FE) (ds : List V),
      (EF.eventArgs args).run n = .ok ((pas, exs), n') →
      Term.evalList v (terms (S := S) N args) = some ds →
      n ≤ n' ∧ ∃ v' : Val S.voc, (∀ y, (∀ k, n ≤ k → k < n' → y ≠ M.var (fname k)) → v' y = v y) ∧
        List.Forall₂ (PAMatch M v') pas ds ∧ (∀ pa ∈ pas, ArgShape n n' pa) ∧
        ∀ e ∈ exs, ∃ k t d, e = .cmp (.var (fname k)) .eq (EF.termToEf t) ∧ n ≤ k ∧ k < n' ∧
          Term.eval v (term (S := S) N t) = some d ∧ v' (M.var (fname k)) = some d
  | [], n, n', pas, exs, ds, h, hd => by
    simp only [EF.eventArgs, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp only [terms, Term.evalList, Option.some.injEq] at hd; subst hd
    exact ⟨Nat.le_refl _, v, fun _ _ => rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | t :: ts, n, n', pas, exs, ds, h, hd => by
    simp only [terms, Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨d, hdt, ds', hds', rfl⟩ := hd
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
        obtain ⟨hle, v', hv', hm, hsh, hex⟩ := eventArgs_sem hC hF ts n n'' pas' exs' ds' hr hds'
        refine ⟨hle, v', hv', .cons ?_ hm, fun pa hpa => ?_, hex⟩
        · simp only [PAMatch, hC.var]
          rw [hv' _ (fun k _ _ e => hF.apart k x e.symm)]
          simpa [term, Term.eval] using hdt
        · rcases List.mem_cons.1 hpa with rfl | hpa
          · exact .inl ⟨x, rfl⟩
          · exact hsh pa hpa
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
        obtain ⟨hle, v', hv', hm, hsh, hex⟩ := eventArgs_sem hC hF ts n n'' pas' exs' ds' hr hds'
        refine ⟨hle, v', hv', .cons ?_ hm, fun pa hpa => ?_, hex⟩
        · simp only [term, Term.eval, Option.some.injEq] at hdt
          simp only [PAMatch, hC.val, hdt]
        · rcases List.mem_cons.1 hpa with rfl | hpa
          · trivial
          · exact hsh pa hpa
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
        obtain ⟨hle, v1, hv1, hm, hsh, hex⟩ :=
          eventArgs_sem hC hF ts (n + 1) n'' pas' exs' ds' hr hds'
        refine ⟨by omega, Function.update v1 (M.var (fname n)) (some d), fun y hy => ?_,
          .cons ?_ ?_, fun pa hpa => ?_, fun e he => ?_⟩
        · rw [Function.update_of_ne (hy n (Nat.le_refl _) (by omega))]
          exact hv1 y (fun k h1 h2 => hy k (by omega) h2)
        · simp only [PAMatch]; exact Function.update_self ..
        · exact forall2_imp_mem (fun pa hpa d' h =>
            pamatch_upd hC hF (hsh pa hpa) (.inl (by omega)) h) hm
        · rcases List.mem_cons.1 hpa with rfl | hpa
          · exact .inr ⟨n, Nat.le_refl _, by omega, rfl⟩
          · rcases (hsh pa hpa) with h
            cases pa with
            | var y =>
              rcases h with ⟨x, rfl⟩ | ⟨k, h1, h2, rfl⟩
              · exact .inl ⟨x, rfl⟩
              · exact .inr ⟨k, by omega, h2, rfl⟩
            | lit _ => trivial
            | wild => exact h.elim
        · rcases List.mem_cons.1 he with rfl | he
          · exact ⟨n, .app f us, d, rfl, Nat.le_refl _, by omega, hdt, Function.update_self ..⟩
          · obtain ⟨k, t, d', rfl, h1, h2, h3, h4⟩ := hex e he
            refine ⟨k, t, d', rfl, by omega, h2, h3, ?_⟩
            rw [Function.update_of_ne (fun e => by have := hF.inj _ _ e; omega)]; exact h4

theorem fresh_agree (hC : Compat M N) (hF : FreshOk M N) {v w : Val S.voc} {lo' hi' : ℕ}
    (hw : ∀ y, (∀ k, lo' ≤ k → k < hi' → y ≠ M.var (fname k)) → w y = v y) :
    (∀ x, w (N.var x) = v (N.var x)) ∧ ∀ k, (k < lo' ∨ hi' ≤ k) → w (M.var (fname k)) = v (M.var (fname k)) :=
  ⟨fun x => hw _ (fun k _ _ e => hF.apart k x e.symm),
   fun k hk => hw _ (fun k' h1 h2 e => by have := hF.inj _ _ e; omega)⟩

theorem pamatch_agree (hC : Compat M N) (hF : FreshOk M N) {v w : Val S.voc} {lo hi lo' hi' : ℕ}
    (hw : ∀ y, (∀ k, lo' ≤ k → k < hi' → y ≠ M.var (fname k)) → w y = v y) {pa : EF.PA} {d : V}
    (hs : ArgShape lo hi pa) (hdis : hi ≤ lo' ∨ hi' ≤ lo) (h : PAMatch M v pa d) : PAMatch M w pa d := by
  obtain ⟨h1, h2⟩ := fresh_agree hC hF hw
  cases pa with
  | var y =>
    simp only [PAMatch] at h ⊢
    rcases hs with ⟨x, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
    · rw [hC.var] at h ⊢; rw [h1]; exact h
    · rw [h2 k (by omega)]; exact h
  | lit _ => exact h
  | wild => exact h

/-- The shape of a pattern of an event conjunct. -/
def GShape (lo hi : ℕ) : EF.GP → Prop
  | .event ep => ∀ pa ∈ ep.args, ArgShape lo hi pa
  | .eqConst .. => False

/-- An event conjunct holds. -/
def EvHolds (σ : Str S.voc.toSignature) (v : Val S.voc) (i : ℕ) (f : Efc.Enf.TF) : Prop :=
  ∀ nm args u, f = .mk (.pred nm args) u →
    ∃ ds, Term.evalList v (terms (S := S) N args) = some ds ∧ ∃ ev ∈ σ.D i, ev.e = N.ev nm ∧ ev.args = ds

/-- **The event conjuncts.** -/
theorem eventPatterns_sem (hC : Compat M N) (hF : FreshOk M N) {σ : Str S.voc.toSignature} {i : ℕ} :
    ∀ (fs : List Efc.Enf.TF) {v : Val S.voc} (n n' : ℕ) (gps : List EF.GP) (efs : List EF.FE),
      (EF.eventPatterns fs).run n = .ok ((gps, efs), n') → (∀ f ∈ fs, EvHolds (N := N) σ v i f) →
      n ≤ n' ∧ ∃ v' : Val S.voc, (∀ y, (∀ k, n ≤ k → k < n' → y ≠ M.var (fname k)) → v' y = v y) ∧
        (∀ g ∈ gps, GPHolds M σ v' i g ∧ GShape n n' g) ∧
        ∀ e ∈ efs, ∃ k t d, e = .cmp (.var (fname k)) .eq (EF.termToEf t) ∧ n ≤ k ∧ k < n' ∧
          Term.eval v (term (S := S) N t) = some d ∧ v' (M.var (fname k)) = some d
  | [], v, n, n', gps, efs, h, _ => by
    simp only [EF.eventPatterns, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨Nat.le_refl _, v, fun _ _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | f :: fs, v, n, n', gps, efs, h, hev => by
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
          obtain ⟨ds, hds, ev, hev', he, hargs⟩ := hev _ (.head _) nm args u rfl
          -- the tail first, from `v`
          obtain ⟨hle2, v1, hv1, hg1, hx1⟩ :=
            eventPatterns_sem hC hF fs n1 n2 gps' efs' hr (fun f hf => hev f (.tail _ hf))
          have hds1 : Term.evalList v1 (terms (S := S) N args) = some ds := by
            rw [terms_agree (fresh_agree hC hF hv1).1]; exact hds
          obtain ⟨hle1, v', hv', hm, hsh, hx⟩ := eventArgs_sem hC hF args n n1 pas exs ds ha hds1
          have hv'n := fresh_agree hC hF hv'
          refine ⟨by omega, v', fun y hy => ?_, fun g hg => ?_, fun e he => ?_⟩
          · rw [hv' y (fun k h1 h2 => hy k h1 (by omega)), hv1 y (fun k h1 h2 => hy k (by omega) h2)]
          · rcases List.mem_cons.1 hg with rfl | hg
            · refine ⟨⟨ev, hev', by rw [he]; exact (hC.rel nm).symm, by rw [hargs]; exact hm⟩, fun pa hpa => ?_⟩
              have := hsh pa hpa
              cases pa with
              | var y =>
                rcases this with ⟨x, rfl⟩ | ⟨k, h1, h2, rfl⟩
                · exact .inl ⟨x, rfl⟩
                · exact .inr ⟨k, h1, by omega, rfl⟩
              | lit _ => trivial
              | wild => exact this.elim
            · obtain ⟨hgh, hgs⟩ := hg1 g hg
              refine ⟨?_, ?_⟩
              · cases g with
                | event ep =>
                  obtain ⟨ev1, hev1, he1, hm1⟩ := hgh
                  exact ⟨ev1, hev1, he1, forall2_imp_mem (fun pa hpa d h =>
                    pamatch_agree hC hF hv' (hgs pa hpa) (.inr (Nat.le_refl _)) h) hm1⟩
                | eqConst _ _ => exact hgs.elim
              · cases g with
                | event ep =>
                  intro pa hpa
                  have := hgs pa hpa
                  cases pa with
                  | var y =>
                    rcases this with ⟨x, rfl⟩ | ⟨k, h1, h2, rfl⟩
                    · exact .inl ⟨x, rfl⟩
                    · exact .inr ⟨k, by omega, h2, rfl⟩
                  | lit _ => trivial
                  | wild => exact this.elim
                | eqConst _ _ => exact hgs.elim
          · rcases List.mem_append.1 he with he | he
            · obtain ⟨k, t, d, rfl, h1, h2, h3, h4⟩ := hx e (List.mem_reverse.1 he)
              refine ⟨k, t, d, rfl, h1, by omega, ?_, h4⟩
              rw [← term_agree (fresh_agree hC hF hv1).1]; exact h3
            · obtain ⟨k, t, d, rfl, h1, h2, h3, h4⟩ := hx1 e he
              refine ⟨k, t, d, rfl, by omega, h2, h3, ?_⟩
              rw [hv'n.2 k (.inr h1)]; exact h4
    all_goals
      simp only [EF.eventPatterns, Efc.F.form] at h
      obtain ⟨hle, v', h1, h2, h3⟩ := eventPatterns_sem hC hF fs n n' gps efs h
        (fun f hf => hev f (.tail _ hf))
      exact ⟨hle, v', h1, h2, h3⟩

end EnfflashVerified
