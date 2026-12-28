/-
  C2, first step: the trigger of a let without a temporal operator
  (`Efc.EF.snowTriggerToClause`). Its filter is split into conjuncts; the events among them
  become patterns (an argument that is not a variable or a constant becomes a fresh variable
  `_ep…`, equal to it in the filter), the rest stays the filter. A trigger implies its clause
  under a valuation that gives the fresh variables the values of their terms.
-/
import Proof.Compiler.Clause
import Proof.Compiler.AllVars

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

section
variable {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}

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

theorem fname_inj {k k' : ℕ} (h : fname k = fname k') : k = k' := by
  simp only [fname] at h
  have h2 := congrArg String.toList h
  simp only [String.toList_append] at h2
  have h3 := List.append_cancel_left h2
  exact Nat.repr_inj.mp (by simpa [toString] using String.ext_iff.mpr h3)

/-- The fresh variables below `B` have numbers of their own: no other name has them. -/
structure FreshOk (M : EFNames V) (B : ℕ) : Prop where
  reserved : ∀ k < B, ∀ s, s ≠ fname k → M.var s ≠ M.var (fname k)

/-- A source variable whose name is not that of a fresh variable. -/
def Apart (x : Efc.TVar) : Prop := ∀ k, EF.san x.1 ≠ fname k

theorem FreshOk.inj {M : EFNames V} {B : ℕ} (hF : FreshOk M B) {k k' : ℕ} (hk : k < B) (hk' : k' < B)
    (e : M.var (fname k) = M.var (fname k')) : k = k' := by
  by_contra hne
  exact hF.reserved k' hk' (fname k) (fun h => hne (fname_inj h)) e

theorem FreshOk.apart {M : EFNames V} {N : Names Efc.TVar V} {B : ℕ} (hC : Compat M N)
    (hF : FreshOk M B) {k : ℕ} (hk : k < B) {x : Efc.TVar} (hx : Apart x) : M.var (fname k) ≠ N.var x := by
  rw [← hC.var x]; exact (hF.reserved k hk _ (hx k)).symm

mutual
theorem term_agree {v w : (S.voc.𝕍 → S.voc.𝔻)} (h : ∀ x, w (N.var x) = v (N.var x)) :
    ∀ t : Efc.Enf.TT, Term.eval S.voc w (term (S := S) N t) = Term.eval S.voc v (term N t)
  | .var x => by simp [term, Term.eval, h]
  | .const _ => by simp [term, Term.eval]
  | .app f ts => by simp only [term, Term.eval, terms_agree h ts]

theorem terms_agree {v w : (S.voc.𝕍 → S.voc.𝔻)} (h : ∀ x, w (N.var x) = v (N.var x)) :
    ∀ ts : List Efc.Enf.TT, (terms (S := S) N ts).map (Term.eval S.voc w) = (terms N ts).map (Term.eval S.voc v)
  | [] => rfl
  | t :: ts => by simp only [terms, List.map_cons, term_agree h t, terms_agree h ts]
end

variable {M : EFNames V}

theorem term_agree_apart {v w : (S.voc.𝕍 → S.voc.𝔻)} (h : ∀ x, Apart x → w (N.var x) = v (N.var x))
    (t : Efc.Enf.TT) (hA : ∀ x ∈ Efc.Term.allVars t, Apart x) :
    Term.eval S.voc w (term (S := S) N t) = Term.eval S.voc v (term N t) :=
  Term.eval_congr w v _ fun y hy => by obtain ⟨x, hx, rfl⟩ := term_all t y hy; exact h x (hA x hx)

theorem terms_agree_apart {v w : (S.voc.𝕍 → S.voc.𝔻)} (h : ∀ x, Apart x → w (N.var x) = v (N.var x))
    (ts : List Efc.Enf.TT) (hA : ∀ x ∈ Efc.Term.allVarsL ts, Apart x) :
    (terms (S := S) N ts).map (Term.eval S.voc w) = (terms N ts).map (Term.eval S.voc v) :=
  List.map_congr_left fun t ht => Term.eval_congr w v _ fun y hy => by
    obtain ⟨x, hx, rfl⟩ := terms_all ts t ht y hy; exact h x (hA x hx)

theorem fname_prefix (k : ℕ) : EF.isPrefix (fname k) "_ep" = true := by
  simp only [EF.isPrefix, fname, String.toList_append, List.isPrefixOf_iff_prefix]
  exact List.prefix_append _ _

theorem apart_of_check {x : Efc.TVar} (h : (!EF.isPrefix (EF.san x.1) "_ep") = true) : Apart x := by
  intro k e
  rw [e, fname_prefix] at h
  cases h

mutual
theorem flatten_vars : ∀ (f : Efc.Enf.TF), ∀ g ∈ EF.flattenConj f, ∀ x ∈ Efc.F.allVars g,
    x ∈ Efc.F.allVars f
  | .mk (.and sd fs) u, g, hg, x, hx => by
    simp only [EF.flattenConj] at hg
    simpa [Efc.F.allVars, Efc.Form.allVars] using flattenList_vars fs g hg x hx
  | .mk .TT _, g, hg, x, hx | .mk .FF _, g, hg, x, hx | .mk (.eqConst ..) _, g, hg, x, hx
  | .mk (.pred ..) _, g, hg, x, hx | .mk (.pred' ..) _, g, hg, x, hx | .mk (.flet ..) _, g, hg, x, hx
  | .mk (.flet' ..) _, g, hg, x, hx | .mk (.agg ..) _, g, hg, x, hx | .mk (.top ..) _, g, hg, x, hx
  | .mk (.neg _) _, g, hg, x, hx | .mk (.or ..) _, g, hg, x, hx | .mk (.imp ..) _, g, hg, x, hx
  | .mk (.exists ..) _, g, hg, x, hx | .mk (.forall ..) _, g, hg, x, hx | .mk (.prev ..) _, g, hg, x, hx
  | .mk (.next ..) _, g, hg, x, hx | .mk (.once ..) _, g, hg, x, hx | .mk (.eventually ..) _, g, hg, x, hx
  | .mk (.historically ..) _, g, hg, x, hx | .mk (.always ..) _, g, hg, x, hx
  | .mk (.since ..) _, g, hg, x, hx | .mk (.until ..) _, g, hg, x, hx | .mk (.type ..) _, g, hg, x, hx
  | .mk (.label ..) _, g, hg, x, hx => by
    simp only [EF.flattenConj, List.mem_singleton] at hg; subst hg; exact hx

theorem flattenList_vars : ∀ (fs : List Efc.Enf.TF), ∀ g ∈ EF.flattenConjList fs, ∀ x ∈ Efc.F.allVars g,
    x ∈ Efc.F.allVarsL fs
  | [], g, hg, _, _ => by simp [EF.flattenConjList] at hg
  | f :: fs, g, hg, x, hx => by
    simp only [EF.flattenConjList, List.mem_append] at hg
    rcases hg with hg | hg
    · simp [Efc.F.allVarsL, flatten_vars f g hg x hx]
    · simp [Efc.F.allVarsL, flattenList_vars fs g hg x hx]
end

theorem allVarsL_mem : ∀ {fs : List Efc.Enf.TF} {x : Efc.TVar}, x ∈ Efc.F.allVarsL fs →
    ∃ g ∈ fs, x ∈ Efc.F.allVars g
  | [], _, h => by simp [Efc.F.allVarsL] at h
  | f :: fs, x, h => by
    simp only [Efc.F.allVarsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨f, .head _, h⟩
    · obtain ⟨g, hg, hx⟩ := allVarsL_mem h; exact ⟨g, .tail _ hg, hx⟩

theorem rebuild_vars (fs : List Efc.Enf.TF) {x : Efc.TVar} (h : x ∈ Efc.F.allVars (EF.rebuildConj fs)) :
    ∃ g ∈ fs, x ∈ Efc.F.allVars g := by
  match fs, h with
  | [], h => simp [EF.rebuildConj, Efc.Enf.mkF, Efc.F.allVars, Efc.Form.allVars] at h
  | [f], h => exact ⟨f, .head _, h⟩
  | f :: g :: fs, h =>
    simp only [EF.rebuildConj, Efc.Enf.mkF, Efc.F.allVars, Efc.Form.allVars] at h
    exact allVarsL_mem h

/-- An argument of an event pattern: a source variable, a constant, or the fresh variable `k`
    of `[lo, hi)`. -/
def ArgShape (lo hi : ℕ) : EF.PA → Prop
  | .var y => (∃ x : Efc.TVar, Apart x ∧ y = EF.san x.1) ∨ ∃ k, lo ≤ k ∧ k < hi ∧ y = fname k
  | .lit _ => True
  | .wild => False

theorem pamatch_upd (hC : Compat M N) {B : ℕ} (hF : FreshOk M B) {v : (S.voc.𝕍 → S.voc.𝔻)} {k0 : ℕ} {d0 : V}
    {lo hi : ℕ} (hk0 : k0 < B) (hhi : hi ≤ B)
    {pa : EF.PA} {d : V} (hs : ArgShape lo hi pa) (hk : k0 < lo ∨ hi ≤ k0) (h : PAMatch M v pa d) :
    PAMatch M (Function.update v (M.var (fname k0)) d0) pa d := by
  cases pa with
  | var y =>
    simp only [PAMatch] at h ⊢
    rw [Function.update_of_ne]; exact h
    rcases hs with ⟨x, hx, rfl⟩ | ⟨k, h1, h2, rfl⟩
    · rw [hC.var x]; exact fun e => hF.apart hC hk0 hx e.symm
    · intro e; have := hF.inj (by omega) hk0 e; omega
  | lit c => exact h
  | wild => exact h

theorem forall2_imp_mem {α β : Type} {R R' : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, ∀ b, R a b → R' a b) → List.Forall₂ R l l' →
      List.Forall₂ R' l l'
  | _, _, _, .nil => .nil
  | _, _, h, .cons hab hs => .cons (h _ (.head _) _ hab) (forall2_imp_mem (fun a ha => h a (.tail _ ha)) hs)

/-- The arguments of an event pattern, for the values `ds` of the event: the valuation `v'`
    is `v` but for the fresh variables of `[n, n')`, which have the values of their terms. -/
theorem eventArgs_sem (hC : Compat M N) {B : ℕ} (hF : FreshOk M B) {v : (S.voc.𝕍 → S.voc.𝔻)} :
    ∀ (args : List Efc.Enf.TT) (n n' : ℕ) (pas : List EF.PA) (exs : List EF.FE) (ds : List V),
      (EF.eventArgs args).run n = .ok ((pas, exs), n') →
      (terms (S := S) N args).map (Term.eval S.voc v) = ds →
      (∀ x ∈ Efc.Term.allVarsL args, Apart x) → n' ≤ B →
      n ≤ n' ∧ ∃ v' : (S.voc.𝕍 → S.voc.𝔻), (∀ y, (∀ k, n ≤ k → k < n' → y ≠ M.var (fname k)) → v' y = v y) ∧
        List.Forall₂ (PAMatch M v') pas ds ∧ (∀ pa ∈ pas, ArgShape n n' pa) ∧
        ∀ e ∈ exs, ∃ k t d, e = .cmp (.var (fname k)) .eq (EF.termToEf t) ∧ n ≤ k ∧ k < n' ∧
          Term.eval S.voc v (term (S := S) N t) = d ∧ v' (M.var (fname k)) = d ∧
          ∀ x ∈ Efc.Term.allVars t, Apart x
  | [], n, n', pas, exs, ds, h, hd, _, _ => by
    simp only [EF.eventArgs, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp only [terms, List.map_nil] at hd; subst hd
    exact ⟨Nat.le_refl _, v, fun _ _ => rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | t :: ts, n, n', pas, exs, ds, h, hd, hA, hB => by
    have hAt : ∀ x ∈ Efc.Term.allVarsL ts, Apart x := fun x hx => hA x (by simp [Efc.Term.allVarsL, hx])
    have hA0 : ∀ x ∈ Efc.Term.allVars t, Apart x := fun x hx => hA x (by simp [Efc.Term.allVarsL, hx])
    obtain ⟨d, ds', hdt, hds', rfl⟩ : ∃ d ds', Term.eval S.voc v (term (S := S) N t) = d ∧
        (terms (S := S) N ts).map (Term.eval S.voc v) = ds' ∧ ds = d :: ds' :=
      ⟨_, _, rfl, rfl, by rw [← hd]; rfl⟩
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
        obtain ⟨hle, v', hv', hm, hsh, hex⟩ := eventArgs_sem hC hF ts n n'' pas' exs' ds' hr hds' hAt hB
        have hx : Apart x := hA0 x (by simp [Efc.Term.allVars])
        refine ⟨hle, v', hv', .cons ?_ hm, fun pa hpa => ?_, hex⟩
        · simp only [PAMatch, hC.var]
          rw [hv' _ (fun k _ h2 e => hF.apart hC (by omega) hx e.symm)]
          simpa [term, Term.eval] using hdt
        · rcases List.mem_cons.1 hpa with rfl | hpa
          · exact .inl ⟨x, hx, rfl⟩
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
        obtain ⟨hle, v', hv', hm, hsh, hex⟩ := eventArgs_sem hC hF ts n n'' pas' exs' ds' hr hds' hAt hB
        refine ⟨hle, v', hv', .cons ?_ hm, fun pa hpa => ?_, hex⟩
        · simp only [term, Term.eval] at hdt; subst hdt
          simp [PAMatch, hC.val]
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
          eventArgs_sem hC hF ts (n + 1) n'' pas' exs' ds' hr hds' hAt hB
        refine ⟨by omega, Function.update v1 (M.var (fname n)) d, fun y hy => ?_,
          .cons ?_ ?_, fun pa hpa => ?_, fun e he => ?_⟩
        · rw [Function.update_of_ne (hy n (Nat.le_refl _) (by omega))]
          exact hv1 y (fun k h1 h2 => hy k (by omega) h2)
        · simp only [PAMatch]; exact Function.update_self ..
        · exact forall2_imp_mem (fun pa hpa d' h =>
            pamatch_upd hC hF (by omega) hB (hsh pa hpa) (.inl (by omega)) h) hm
        · rcases List.mem_cons.1 hpa with rfl | hpa
          · exact .inr ⟨n, Nat.le_refl _, by omega, rfl⟩
          · rcases (hsh pa hpa) with h
            cases pa with
            | var y =>
              rcases h with ⟨x, hx, rfl⟩ | ⟨k, h1, h2, rfl⟩
              · exact .inl ⟨x, hx, rfl⟩
              · exact .inr ⟨k, by omega, h2, rfl⟩
            | lit _ => trivial
            | wild => exact h.elim
        · rcases List.mem_cons.1 he with rfl | he
          · exact ⟨n, .app f us, d, rfl, Nat.le_refl _, by omega, hdt, Function.update_self .., hA0⟩
          · obtain ⟨k, t, d', rfl, h1, h2, h3, h4, h5⟩ := hex e he
            refine ⟨k, t, d', rfl, by omega, h2, h3, ?_, h5⟩
            rw [Function.update_of_ne (fun e => by have := hF.inj (by omega) (by omega) e; omega)]
            exact h4

theorem fresh_agree (hC : Compat M N) {B : ℕ} (hF : FreshOk M B) {v w : (S.voc.𝕍 → S.voc.𝔻)} {lo' hi' : ℕ}
    (hhi : hi' ≤ B) (hw : ∀ y, (∀ k, lo' ≤ k → k < hi' → y ≠ M.var (fname k)) → w y = v y) :
    (∀ x, Apart x → w (N.var x) = v (N.var x)) ∧
      ∀ k < B, (k < lo' ∨ hi' ≤ k) → w (M.var (fname k)) = v (M.var (fname k)) :=
  ⟨fun x hx => hw _ (fun k _ h2 e => hF.apart hC (by omega) hx e.symm),
   fun k hkB hk => hw _ (fun k' h1 h2 e => by have := hF.inj hkB (by omega) e; omega)⟩

theorem pamatch_agree (hC : Compat M N) {B : ℕ} (hF : FreshOk M B) {v w : (S.voc.𝕍 → S.voc.𝔻)}
    {lo hi lo' hi' : ℕ} (hhi : hi ≤ B) (hhi' : hi' ≤ B)
    (hw : ∀ y, (∀ k, lo' ≤ k → k < hi' → y ≠ M.var (fname k)) → w y = v y) {pa : EF.PA} {d : V}
    (hs : ArgShape lo hi pa) (hdis : hi ≤ lo' ∨ hi' ≤ lo) (h : PAMatch M v pa d) : PAMatch M w pa d := by
  obtain ⟨h1, h2⟩ := fresh_agree hC hF hhi' hw
  cases pa with
  | var y =>
    simp only [PAMatch] at h ⊢
    rcases hs with ⟨x, hx, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
    · rw [hC.var] at h ⊢; rw [h1 x hx]; exact h
    · rw [h2 k (by omega) (by omega)]; exact h
  | lit _ => exact h
  | wild => exact h

/-- The shape of a pattern of an event conjunct. -/
def GShape (lo hi : ℕ) : EF.GP → Prop
  | .event ep => ∀ pa ∈ ep.args, ArgShape lo hi pa
  | .eqConst .. => False

/-- An event conjunct holds. -/
def EvHolds (σ : Draft.Str S.voc) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) (f : Efc.Enf.TF) : Prop :=
  ∀ nm args u, f = .mk (.pred nm args) u →
    (N.ev nm, (terms (S := S) N args).map (Term.eval S.voc v)) ∈ σ.D i

/-- **The event conjuncts.** -/
theorem eventPatterns_sem (hC : Compat M N) {B : ℕ} (hF : FreshOk M B) {σ : Draft.Str S.voc}
    {i : ℕ} :
    ∀ (fs : List Efc.Enf.TF) {v : (S.voc.𝕍 → S.voc.𝔻)} (n n' : ℕ) (gps : List EF.GP) (efs : List EF.FE),
      (EF.eventPatterns fs).run n = .ok ((gps, efs), n') → (∀ f ∈ fs, EvHolds (N := N) σ v i f) →
      (∀ f ∈ fs, ∀ x ∈ Efc.F.allVars f, Apart x) → n' ≤ B →
      n ≤ n' ∧ ∃ v' : (S.voc.𝕍 → S.voc.𝔻), (∀ y, (∀ k, n ≤ k → k < n' → y ≠ M.var (fname k)) → v' y = v y) ∧
        (∀ g ∈ gps, GPHolds M σ v' i g ∧ GShape n n' g) ∧
        ∀ e ∈ efs, ∃ k t d, e = .cmp (.var (fname k)) .eq (EF.termToEf t) ∧ n ≤ k ∧ k < n' ∧
          Term.eval S.voc v (term (S := S) N t) = d ∧ v' (M.var (fname k)) = d ∧
          ∀ x ∈ Efc.Term.allVars t, Apart x
  | [], v, n, n', gps, efs, h, _, _, _ => by
    simp only [EF.eventPatterns, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨Nat.le_refl _, v, fun _ _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | f :: fs, v, n, n', gps, efs, h, hev, hA, hB => by
    have hAt : ∀ f ∈ fs, ∀ x ∈ Efc.F.allVars f, Apart x := fun f hf => hA f (.tail _ hf)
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
          have hev' := hev _ (.head _) nm args u rfl
          -- the tail first, from `v`
          have hAa : ∀ x ∈ Efc.Term.allVarsL args, Apart x := fun x hx =>
            hA _ (.head _) x (by simpa [Efc.F.allVars, Efc.Form.allVars] using hx)
          obtain ⟨hle2, v1, hv1, hg1, hx1⟩ :=
            eventPatterns_sem hC hF fs n1 n2 gps' efs' hr (fun f hf => hev f (.tail _ hf)) hAt hB
          have hds1 : (terms (S := S) N args).map (Term.eval S.voc v1) =
              (terms (S := S) N args).map (Term.eval S.voc v) :=
            terms_agree_apart (fresh_agree hC hF hB hv1).1 args hAa
          obtain ⟨hle1, v', hv', hm, hsh, hx⟩ :=
            eventArgs_sem hC hF args n n1 pas exs _ ha hds1 hAa (by omega)
          have hv'n := fresh_agree hC hF (by omega) hv'
          refine ⟨by omega, v', fun y hy => ?_, fun g hg => ?_, fun e he => ?_⟩
          · rw [hv' y (fun k h1 h2 => hy k h1 (by omega)), hv1 y (fun k h1 h2 => hy k (by omega) h2)]
          · rcases List.mem_cons.1 hg with rfl | hg
            · refine ⟨⟨_, hev', (hC.rel nm).symm, hm⟩, fun pa hpa => ?_⟩
              have := hsh pa hpa
              cases pa with
              | var y =>
                rcases this with ⟨x, hx, rfl⟩ | ⟨k, h1, h2, rfl⟩
                · exact .inl ⟨x, hx, rfl⟩
                · exact .inr ⟨k, h1, by omega, rfl⟩
              | lit _ => trivial
              | wild => exact this.elim
            · obtain ⟨hgh, hgs⟩ := hg1 g hg
              refine ⟨?_, ?_⟩
              · cases g with
                | event ep =>
                  obtain ⟨ev1, hev1, he1, hm1⟩ := hgh
                  exact ⟨ev1, hev1, he1, forall2_imp_mem (fun pa hpa d h =>
                    pamatch_agree hC hF hB (by omega) hv' (hgs pa hpa) (.inr (Nat.le_refl _)) h) hm1⟩
                | eqConst _ _ => exact hgs.elim
              · cases g with
                | event ep =>
                  intro pa hpa
                  have := hgs pa hpa
                  cases pa with
                  | var y =>
                    rcases this with ⟨x, hx, rfl⟩ | ⟨k, h1, h2, rfl⟩
                    · exact .inl ⟨x, hx, rfl⟩
                    · exact .inr ⟨k, by omega, h2, rfl⟩
                  | lit _ => trivial
                  | wild => exact this.elim
                | eqConst _ _ => exact hgs.elim
          · rcases List.mem_append.1 he with he | he
            · obtain ⟨k, t, d, rfl, h1, h2, h3, h4, h5⟩ := hx e (List.mem_reverse.1 he)
              refine ⟨k, t, d, rfl, h1, by omega, ?_, h4, h5⟩
              rw [← term_agree_apart (fresh_agree hC hF hB hv1).1 t h5]; exact h3
            · obtain ⟨k, t, d, rfl, h1, h2, h3, h4, h5⟩ := hx1 e he
              refine ⟨k, t, d, rfl, by omega, h2, h3, ?_, h5⟩
              rw [hv'n.2 k (by omega) (.inr h1)]; exact h4
    all_goals
      simp only [EF.eventPatterns, Efc.F.form] at h
      obtain ⟨hle, v', h1, h2, h3⟩ := eventPatterns_sem hC hF fs n n' gps efs h
        (fun f hf => hev f (.tail _ hf)) hAt hB
      exact ⟨hle, v', h1, h2, h3⟩

theorem mergeFilters_sat {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} :
    ∀ (rest : List EF.FE) (f : EF.FE), (feF M f).sat σ v i → (∀ e ∈ rest, (feF M e).sat σ v i) →
      (feF M (rest.foldl EF.FE.and f)).sat σ v i
  | [], f, hf, _ => hf
  | e :: rest, f, hf, he => mergeFilters_sat rest (.and f e) ⟨hf, he e (.head _)⟩
      (fun e' h => he e' (.tail _ h))

/-- The guards of a trigger that hold give patterns that hold. -/
theorem guards_hold (hC : Compat M N) {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}
    {gs : List (List Efc.Enf.TF)} {ps : List (List EF.GP)} (h : EF.decompose gs = .ok ps)
    (hg : gs = [] ∨ ∃ g ∈ gs, ∀ f ∈ g, ∃ φ, formula (S := S) N f = some φ ∧ φ.sat σ v i) :
    (gs = [] ↔ ps = []) ∧ (ps = [] ∨ ∃ p ∈ ps, ∀ q ∈ p, GPHolds M σ v i q) := by
  have hF := decompose_ok h
  refine ⟨⟨fun e => by subst e; cases hF; rfl, fun e => by subst e; cases hF; rfl⟩, ?_⟩
  rcases hg with hg | ⟨g, hg, hall⟩
  · left; rw [hg] at hF; cases hF; rfl
  · right
    obtain ⟨p, hp, hgp⟩ := f2_left hF g hg
    refine ⟨p, hp, fun q hq => ?_⟩
    obtain ⟨f, hf, hfq⟩ := f2_right hgp q hq
    obtain ⟨ψ, hψ, hψs⟩ := hall f hf
    exact guard_pattern hC hfq hψ hψs

/-- The patterns of a let trigger: those of its guards, each with the event patterns. -/
def snowPatterns (base : List (List EF.GP)) (evps : List EF.GP) : List (List EF.GP) :=
  match base, evps with
  | _, [] => base
  | [], es => [es]
  | disjs, es => disjs.map (· ++ es)

/-- **The core of a let trigger**, for any choice of the event conjuncts `events ⊆ cs` and the
    others `rest ⊆ cs`: if all of `cs` hold, so does the clause, under a valuation that gives the
    fresh variables their values. -/
theorem snow_core (hC : Compat M N) {σ : Draft.Str S.voc} (hσ : CmpOk M N σ) {B : ℕ}
    (hF : FreshOk M B) {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} {t : Efc.Enf.Trigger} {base : List (List EF.GP)}
    (hb : EF.decompose t.guards = .ok base)
    (hg : t.guards = [] ∨ ∃ g ∈ t.guards, ∀ f ∈ g, ∃ φ, formula (S := S) N f = some φ ∧ φ.sat σ v i)
    {cs events rest : List Efc.Enf.TF}
    (hcs : ∀ g ∈ cs, ∃ ψ, formula (S := S) N g = some ψ ∧ ψ.sat σ v i)
    (hev : ∀ g ∈ events, g ∈ cs) (hrest : ∀ g ∈ rest, g ∈ cs)
    {n n' : ℕ} {evps : List EF.GP} {extraFs : List EF.FE}
    (hep : (EF.eventPatterns events).run n = .ok ((evps, extraFs), n'))
    (hw : EF.filterWeaker true (EF.rebuildConj rest) = true) (hB : n' ≤ B)
    (hAg : ∀ g ∈ t.guards, ∀ f ∈ g, ∀ x ∈ Efc.F.allVars f, Apart x)
    (hAc : ∀ g ∈ cs, ∀ x ∈ Efc.F.allVars g, Apart x) :
    ∃ v' : (S.voc.𝕍 → S.voc.𝔻), (∀ x, Apart x → v' (N.var x) = v (N.var x)) ∧
      EHolds M σ v' i { patterns := snowPatterns base evps,
                        filter := EF.mergeFilters (EF.filterOf (EF.rebuildConj rest) :: extraFs) } := by
  have hevh : ∀ f ∈ events, EvHolds (N := N) σ v i f := by
    intro f hf nm args u rfl
    obtain ⟨ψ, hψ, hψs⟩ := hcs _ (hev _ hf)
    simp only [formula, form, Option.some.injEq] at hψ; subst hψ
    exact hψs
  obtain ⟨_, v', hv', hgps, hext⟩ := eventPatterns_sem hC hF events n n' evps extraFs hep hevh
    (fun f hf => hAc f (hev f hf)) hB
  have hvN := (fresh_agree hC hF hB hv').1
  refine ⟨v', hvN, ?_, ?_⟩
  · -- the guards
    have hg' : t.guards = [] ∨ ∃ g ∈ t.guards, ∀ f ∈ g, ∃ φ, formula (S := S) N f = some φ ∧ φ.sat σ v' i := by
      rcases hg with hg | ⟨g, hg, hall⟩
      · exact .inl hg
      · refine .inr ⟨g, hg, fun f hf => ?_⟩
        obtain ⟨φ, hφ, hs⟩ := hall f hf
        exact ⟨φ, hφ, (formula_congr_all hφ σ i (fun x hx => (hvN x (hAg g hg f hf x hx)).symm)).1 hs⟩
    obtain ⟨hnil, hbase⟩ := guards_hold hC hb hg'
    have hevs : ∀ q ∈ evps, GPHolds M σ v' i q := fun q hq => (hgps q hq).1
    clear hep hgps
    cases evps with
    | nil => cases base <;> exact hbase
    | cons e es =>
      cases base with
      | nil => right; exact ⟨_, .head _, hevs⟩
      | cons b bs =>
        rcases hbase with hb0 | ⟨p, hp, hph⟩
        · cases hb0
        · right
          refine ⟨p ++ e :: es, List.mem_map.2 ⟨p, hp, rfl⟩, fun q hq => ?_⟩
          rcases List.mem_append.1 hq with hq | hq
          · exact hph q hq
          · exact hevs q hq
  · -- the filter
    obtain ⟨φr, hφr, hsr⟩ := rebuild_sat (S := S) (N := N) rest (fun g hg => hcs g (hrest g hg))
    have hsr' := (formula_congr_all hφr σ i (fun x hx => by
      obtain ⟨g, hg, hxg⟩ := rebuild_vars rest hx
      exact (hvN x (hAc g (hrest g hg) x hxg)).symm)).1 hsr
    have hf0 := filterOf_weaker hC hσ hw hφr v' i hsr'
    unfold EF.mergeFilters
    refine mergeFilters_sat extraFs _ hf0 fun e he => ?_
    obtain ⟨k, t', d, rfl, _, _, h3, h4, h5⟩ := hext e he
    simp only [feF, teT, teT_term hC]
    rw [hσ.eqT]
    simp only [Term.eval]
    rw [h4, term_agree_apart hvN t' h5, h3]

/-- **A let trigger implies its clause**, under a valuation that is the trigger's but for the
    fresh variables of the clause. -/
theorem snowTriggerToClause_weaker (hC : Compat M N) {σ : Draft.Str S.voc} (hσ : CmpOk M N σ)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {n n' : ℕ} {c : EF.EClause} (h : (EF.snowTriggerToClause sg letMap t).run n = .ok (c, n'))
    (hB : n' ≤ B) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) (hs : THolds N σ v i t) :
    ∃ v' : (S.voc.𝕍 → S.voc.𝔻), (∀ x, Apart x → v' (N.var x) = v (N.var x)) ∧ EHolds M σ v' i c := by
  obtain ⟨hg, φ, hφ, hsφ⟩ := hs
  have hcs := flatten_sat t.filter hφ hsφ
  simp only [EF.snowTriggerToClause] at h
  split at h
  · simp [StateT.run, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, StateT.lift,
      Except.bind] at h
  rename_i hfa
  have hA : ∀ f ∈ t.filter :: t.guards.flatten, ∀ x ∈ Efc.F.allVars f, Apart x := by
    intro f hf x hx
    simp only [Bool.not_eq_true', Bool.not_eq_false, EF.freshApart, List.all_eq_true,
      List.mem_flatMap] at hfa
    exact apart_of_check (by simpa using hfa x ⟨f, hf, hx⟩)
  have hAg : ∀ g ∈ t.guards, ∀ f ∈ g, ∀ x ∈ Efc.F.allVars f, Apart x := fun g hg f hf =>
    hA f (.tail _ (List.mem_flatten.2 ⟨g, hg, hf⟩))
  have hAc : ∀ g ∈ EF.flattenConj t.filter, ∀ x ∈ Efc.F.allVars g, Apart x := fun g hg x hx =>
    hA t.filter (.head _) x (flatten_vars t.filter g hg x hx)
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
    rename_i hw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
    exact snow_core hC hσ hF hd hg hcs (fun g hg => (List.mem_filter.1 hg).1)
      (fun g hg => (List.mem_filter.1 hg).1) hep (by simpa using hw) hB hAg hAc

end EnfflashVerified
