/-
  Rules whose arguments differ, or whose triggers exclude each other (`Efc.Check.constsApart`, `Efc.Check.excluded`), do not
  do the same event: what the check compares, in the semantics of the program read back.
-/
import Proof.KeepPN
import Proof.ReadMean

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

namespace Excl
open Paper

/-! ### Guards -/

section
variable {Voc : Vocabulary}

/-- `w` says nothing that `v` doesn't say. -/
def Sub (w v : Val Voc) : Prop := ∀ x a, w x = some a → v x = some a

theorem fold_atoms {R : Interpretation Voc} : ∀ (L : List (Atom Voc)) (A : Set (Val Voc)) {v : Val Voc},
    v ∈ L.foldl (fun A γ => join A (γ.sem R)) A →
      (∃ w ∈ A, Sub w v) ∧ ∀ γ ∈ L, ∃ w ∈ γ.sem R, Sub w v
  | [], _, v, h => ⟨⟨v, h, fun _ _ h => h⟩, by simp⟩
  | γ :: L, A, v, h => by
    obtain ⟨⟨u, ⟨a, ha, b, hb, hc, rfl⟩, hu⟩, hL⟩ := fold_atoms L _ h
    have h1 : Sub a v := fun x d hx => hu x d (by simp [Val.union, hx])
    have h2 : Sub b v := fun x d hx => hu x d (by
      cases hax : a x with
      | none => simp [Val.union, hax, hx]
      | some d' => simp [Val.union, hax, hc x d' d hax hx])
    refine ⟨⟨a, ha, h1⟩, fun γ' hγ' => ?_⟩
    rcases List.mem_cons.1 hγ' with rfl | hγ'
    · exact ⟨b, hb, h2⟩
    · exact hL γ' hγ'

theorem guard_atoms {R : Interpretation Voc} {κ : EGuard Voc} {v : Val Voc} (h : v ∈ κ.sem R) :
    ∀ γ ∈ κ.toList, ∃ w ∈ γ.sem R, Sub w v := by
  obtain ⟨h1, h2⟩ := fold_atoms κ.tail _ h
  intro γ hγ
  rcases List.mem_cons.1 hγ with rfl | hγ
  · exact h1
  · exact h2 γ hγ

end

/-! ### Terms of the compiler's program -/

variable {V : Type} [Vals V] (S : Sem V)

/-- The value of a term of the compiler's program. -/
def cval (v : Val S.voc) (t : Efc.Core.Term) : Option V := (liftTerm t).bind fun t' => (Term.abs S t').eval v

theorem evalList_cval {v : Val S.voc} : ∀ {ts : List Efc.Core.Term} {ts' : eval.Terms V}, liftTerms ts = some ts' →
    Term.evalList v (Terms.abs S ts') = ts.mapM (cval S v)
  | [], ts', h => by simp only [liftTerms, Option.some.injEq] at h; subst h; rfl
  | t :: ts, ts', h => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, bs, has, rfl⟩ := h
    simp only [Terms.abs, Term.evalList, List.mapM_cons, cval, ha, Option.bind_some, evalList_cval has]

theorem valSame_eq {a b : Efc.EF.Val} (h : Efc.Check.valSame a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [Efc.Check.valSame]

theorem constSame_cval {v v' : Val S.voc} {a b : Efc.Core.Term} (h : Efc.Check.constSame a b = true) :
    cval S v a = cval S v' b := by
  cases a <;> cases b <;> simp only [Efc.Check.constSame, Bool.false_eq_true] at h
  rw [valSame_eq h]; rfl

theorem termSame_eq {a b : Efc.Core.Term} (h : Efc.Check.termSame a b = true) : a = b := by
  cases a <;> cases b <;> simp only [Efc.Check.termSame, Bool.false_eq_true, beq_iff_eq] at h
  · rw [h]
  · rw [valSame_eq h]

theorem mapM_zip {α β γ : Type} {f : α → Option γ} {g : β → Option γ} : ∀ {l : List α} {l' : List β} {r : List γ},
    l.mapM f = some r → l'.mapM g = some r → ∀ x ∈ l.zip l', ∃ d, f x.1 = some d ∧ g x.2 = some d
  | [], _, _, _, _, x, hx => by simp at hx
  | _ :: _, [], _, _, _, x, hx => by simp at hx
  | a :: l, b :: l', r, h, h', x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h h'
    obtain ⟨d, hd, ds, hds, rfl⟩ := h
    obtain ⟨d', hd', ds', hds', he⟩ := h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, hd, hd'⟩
    · exact mapM_zip hds hds' x hx

theorem mapM_congr {α β γ : Type} {f : α → Option γ} {g : β → Option γ} : ∀ {l : List α} {l' : List β},
    l.length = l'.length → (∀ x ∈ l.zip l', f x.1 = g x.2) → l.mapM f = l'.mapM g
  | [], [], _, _ => rfl
  | a :: l, b :: l', hl, h => by
    simp only [List.mapM_cons]
    rw [h (a, b) List.mem_cons_self, mapM_congr (by simpa using hl) fun x hx => h x (List.mem_cons_of_mem _ hx)]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem sameIf_cval {v v' : Val S.voc} {ts ts' : List Efc.Core.Term} {r : List V} (h : ts.mapM (cval S v) = some r)
    (h' : ts'.mapM (cval S v') = some r) {a b : Efc.Core.Term} (hs : Efc.Check.sameIf ts ts' a b = true) :
    cval S v a = cval S v' b := by
  simp only [Efc.Check.sameIf, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hs
  rcases hs with hs | ⟨x, hx, h1, h2⟩
  · exact constSame_cval S hs
  · obtain ⟨d, h3, h4⟩ := mapM_zip h h' x hx
    rw [← termSame_eq h1, ← termSame_eq h2, h3, h4]

theorem constsApart_cval {v v' : Val S.voc} {ts ts' : List Efc.Core.Term} {r : List V} (h : ts.mapM (cval S v) = some r)
    (h' : ts'.mapM (cval S v') = some r) : Efc.Check.constsApart ts ts' = false := by
  by_contra hs
  simp only [Bool.not_eq_false, Efc.Check.constsApart, List.any_eq_true] at hs
  obtain ⟨⟨a, b⟩, hx, hs⟩ := hs
  obtain ⟨d, h3, h4⟩ := mapM_zip h h' _ hx
  cases a <;> cases b <;> simp only [Bool.false_eq_true] at hs
  simp only [cval, liftTerm, Option.bind_some, Term.abs, Term.eval, Option.some.injEq] at h3 h4
  exact Vals.apart hs (h3.trans h4.symm)

/-! ### What a trigger needs and excludes -/

/-- The relation of the literal has its row (`true`), or doesn't have it. -/
def LitHolds (R : Interpretation S.voc) (v : Val S.voc) (a : ℕ × List Efc.Core.Term × Bool) : Prop :=
  ∃ p, u32 a.1 = some p ∧ ((∃ ds, a.2.1.mapM (cval S v) = some ds ∧ ds ∈ R p) ↔ a.2.2 = true)

theorem filter_lits {R : Interpretation S.voc} {v : Val S.voc} : ∀ {f : Efc.Core.Filter} {f' : eval.Filter V} (b : Bool),
    liftFilter f = some f' → ((Filter.abs S f').holds R v ↔ b = true) → ∀ a ∈ Efc.Check.filterLits b f, LitHolds S R v a
  | .tt, _, b, _, _ | .ff, _, b, _, _ => by cases b <;> simp [Efc.Check.filterLits]
  | .pred p ts, f', b, h, hb => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨p', hp, ts', hts, rfl⟩ := h
    have : Efc.Check.filterLits b (.pred p ts) = [(p, ts, b)] := by cases b <;> rfl
    rw [this]
    simp only [List.mem_singleton, forall_eq]
    simp only [Filter.abs, Filter.holds, evalList_cval S hts] at hb
    exact ⟨p', hp, hb⟩
  | .not f, f', b, h, hb => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨g, hg, rfl⟩ := h
    have : Efc.Check.filterLits b (.not f) = Efc.Check.filterLits (!b) f := by cases b <;> rfl
    rw [this]
    refine filter_lits (!b) hg ?_
    simp only [Filter.abs, Filter.holds] at hb
    cases b <;> simp_all
  | .and f g, f', b, h, hb | .or f g, f', b, h, hb => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨f₁, h1, g₁, h2, rfl⟩ := h
    simp only [Filter.abs, Filter.holds] at hb
    cases b <;> simp only [Efc.Check.filterLits, List.mem_append, List.not_mem_nil, false_imp_iff, implies_true]
    all_goals
      rintro a (ha | ha)
      · exact filter_lits _ h1 (by simp_all) a ha
      · exact filter_lits _ h2 (by simp_all) a ha

theorem arg_cval {v : Val S.voc} : ∀ {bs : List Efc.Core.Arg} {bs' : List (eval.Arg V)},
    List.Forall₂ (fun a a' => liftArg a = some a') bs bs' →
      (bs'.map (Arg.abs S)).mapM (GArg.eval v) = (bs.map Efc.Check.argTerm).mapM (cval S v)
  | [], [], .nil => rfl
  | a :: bs, a' :: bs', .cons h hs => by
    simp only [List.map_cons, List.mapM_cons, arg_cval hs]
    congr 1
    cases a with
    | var x =>
      simp only [liftArg, Option.map_eq_map, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      simp only [Arg.abs, GArg.eval, Efc.Check.argTerm, cval, liftTerm, hy, Option.map_eq_map, Option.map_some, Option.bind_some,
        Term.abs, Term.eval]
    | val c => simp only [liftArg, Option.some.injEq] at h; subst h; rfl

omit [Vals V] in
theorem garg_sub {w v : Val S.voc} (h : Sub w v) : ∀ {bs : List (GArg S.voc)} {ds : List V},
    bs.mapM (GArg.eval w) = some ds → bs.mapM (GArg.eval v) = some ds
  | [], _, e => e
  | a :: bs, ds, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨d, hd, ds', hds, rfl⟩ := e
    refine ⟨d, ?_, ds', garg_sub h hds, rfl⟩
    cases a with
    | var x => exact h x d hd
    | val => exact hd

/-- If a trigger holds, so does what one of its conjunctions needs and excludes. -/
theorem clause_lits {R : Interpretation S.voc} {v : Val S.voc} {c : Efc.Core.Clause} {c' : eval.Clause V}
    (hc : liftClause c = some c') (hconj : ConjOk c') (hv : v ∈ (clauseBack S c').sem R) :
    ∃ κ ∈ Efc.Check.clauseLits c, ∀ a ∈ κ, LitHolds S R v a := by
  have hf := (liftClause_some hc).2
  rcases clauseBack_eq S hconj with ⟨hg, he⟩ | ⟨π, he, _⟩
  · rw [he] at hv
    have hg' : c.guards = [] := by
      have := (liftClause_some hc).1; rw [hg] at this; exact List.forall₂_nil_right_iff.1 this
    exact ⟨_, by simp only [Efc.Check.clauseLits, hg']; exact List.mem_singleton_self _,
      filter_lits S true hf (by simpa using hv.2)⟩
  · rw [he] at hv
    obtain ⟨⟨κ, hκ, hv⟩, hfil⟩ := hv
    obtain ⟨k₀, hk₀, k', hk', hκ'⟩ := guard_src S hc hconj he hκ
    refine ⟨k₀.flatMap Efc.Check.atomLits ++ Efc.Check.filterLits true c.filter, ?_, fun a ha => ?_⟩
    · unfold Efc.Check.clauseLits
      split
      · rename_i h; rw [h] at hk₀; cases hk₀
      · exact List.mem_map.2 ⟨k₀, hk₀, rfl⟩
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨γ₀, hγ₀, ha⟩ := List.mem_flatMap.1 ha
        obtain ⟨γ, hγ, hl⟩ := forall₂_mem_left (liftList_some hk') hγ₀
        cases γ₀ with
        | eq => simp [Efc.Check.atomLits] at ha
        | pred p bs =>
          simp only [Efc.Check.atomLits, List.mem_singleton] at ha
          subst ha
          simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
          obtain ⟨p', hp, bs', has, rfl⟩ := hl
          obtain ⟨w, ⟨_, ds, hds, hm⟩, hw⟩ := guard_atoms hv (Atom.abs S (.Pred p' bs'))
            (by rw [hκ']; exact List.mem_map_of_mem hγ)
          have := garg_sub S hw hds
          rw [arg_cval S (liftList_some has)] at this
          exact ⟨p', hp, iff_of_true ⟨ds, this, hm⟩ rfl⟩
      · exact filter_lits S true hf (by simpa using hfil _ rfl) a ha

end Excl
end EnfflashVerified
