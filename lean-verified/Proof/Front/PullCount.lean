/-
  `pullLetsF` gives at most one let with a type (a user's let) per `flet` of the formula
  (`count_le`): when it gives one per `flet`, it inlined none.
-/
import Proof.Front.PullInv

namespace EnfflashVerified.Front
open Efc

set_option linter.unusedSectionVars false

variable {ν : Type} [VarLike ν]

theorem getLast!_one {α : Type} [Inhabited α] (a : α) : [a].getLast! = a := by
  rw [List.getLast!_cons_eq_getLastD]; rfl

theorem getLast!_cons' {α : Type} [Inhabited α] (a : α) : ∀ {l : List α}, l ≠ [] → (a :: l).getLast! = l.getLast!
  | [], h => absurd rfl h
  | b :: l, _ => by
    rw [List.getLast!_cons_eq_getLastD, List.getLast!_cons_eq_getLastD]
    cases l with
    | nil => rfl
    | cons c l => simp [List.getLastD, List.getLast?_cons]

/-- The number of user's lets. -/
def ucount (lets : List (LetDef ν)) : Nat := (lets.filter (·.enftype.isSome)).length

theorem ucount_append (a b : List (LetDef ν)) : ucount (a ++ b) = ucount a + ucount b := by
  simp [ucount, List.filter_append]

theorem ucount_lift (p : String) (i : Nat) (fvs : List ν) (body : Form ν Unit) (o : G ν) :
    ucount [liftDef p i fvs body o] = 0 := by simp [ucount, liftDef]

theorem ucount_exists (i : Nat) (form b' : G ν) : ucount [existsDef i form b'] = 0 := by
  simp [ucount, existsDef]

/-- A property of formulas that `∃` does not change holds of the body of an `∃` chain. -/
theorem allExists_inv {α : Type} (P : G ν → α) (hP : ∀ x g i, P (.mk (.exists x g) i) = P g) :
    ∀ (h : G ν), (allExists h).2 ≠ [] → P (allExists h).2.getLast! = P h
  | .mk (.exists x g) i, _ => by
    simp only [allExists]
    by_cases hg : (allExists g).2 = []
    · simp only [hg, getLast!_one]; exact (hP x g i).symm
    · rw [getLast!_cons' _ hg, allExists_inv P hP g hg]; exact (hP x g i).symm
  | .mk (.TT) _, h | .mk .FF _, h | .mk (.eqConst ..) _, h | .mk (.pred ..) _, h | .mk (.pred' ..) _, h
  | .mk (.flet ..) _, h | .mk (.flet' ..) _, h | .mk (.agg ..) _, h | .mk (.top ..) _, h | .mk (.neg ..) _, h
  | .mk (.and ..) _, h | .mk (.or ..) _, h | .mk (.imp ..) _, h | .mk (.forall ..) _, h | .mk (.prev ..) _, h
  | .mk (.next ..) _, h | .mk (.once ..) _, h | .mk (.eventually ..) _, h | .mk (.historically ..) _, h
  | .mk (.always ..) _, h | .mk (.since ..) _, h | .mk (.until ..) _, h | .mk (.type ..) _, h
  | .mk (.label ..) _, h => by simp [allExists] at h

/-- A property of formulas that `∀` does not change holds of the body of a `∀` chain. -/
theorem allForall_inv {α : Type} (P : G ν → α) (hP : ∀ x g i, P (.mk (.forall x g) i) = P g) :
    ∀ (h : G ν), P (allForall h).2 = P h
  | .mk (.forall x g) i => by
    simp only [allForall]; rw [allForall_inv P hP g]; exact (hP x g i).symm
  | .mk (.TT) _ | .mk .FF _ | .mk (.eqConst ..) _ | .mk (.pred ..) _ | .mk (.pred' ..) _
  | .mk (.flet ..) _ | .mk (.flet' ..) _ | .mk (.agg ..) _ | .mk (.top ..) _ | .mk (.neg ..) _
  | .mk (.and ..) _ | .mk (.or ..) _ | .mk (.imp ..) _ | .mk (.exists ..) _ | .mk (.prev ..) _
  | .mk (.next ..) _ | .mk (.once ..) _ | .mk (.eventually ..) _ | .mk (.historically ..) _
  | .mk (.always ..) _ | .mk (.since ..) _ | .mk (.until ..) _ | .mk (.type ..) _
  | .mk (.label ..) _ => by simp [allForall]

theorem foldr_exists_inv {α : Type} (P : G ν → α) (hP : ∀ x g, P (dummy (.exists x g)) = P g) :
    ∀ (ys : List ν) (b : G ν), P (ys.foldr (fun y g => dummy (.exists y g)) b) = P b
  | [], _ => rfl
  | y :: ys, b => by simp only [List.foldr_cons]; rw [hP, foldr_exists_inv P hP ys b]

/-- The formula `pullLets` gives for a `∀` (`¬∃ȳ. ¬body`). -/
def forallForm (x : ν) (f : G ν) : G ν :=
  dummy (.neg ((allForall (dummy (.forall x f))).1.foldr (fun y g => dummy (.exists y g))
    (dummy (.neg (allForall (dummy (.forall x f))).2))))

/-- A property that `∀`, `∃` and `¬` do not change holds of `forallForm`. -/
theorem forallForm_inv {α : Type} (P : G ν → α) (hA : ∀ x g i, P (.mk (.forall x g) i) = P g)
    (hE : ∀ x g i, P (.mk (.exists x g) i) = P g) (hN : ∀ g i, P (.mk (.neg g) i) = P g) (x : ν) (f : G ν)
    (i : Unit) : P (forallForm x f) = P (.mk (.forall x f) i) := by
  have hN' : ∀ g, P (dummy (.neg g)) = P g := fun g => hN g ()
  have hA' : ∀ g, P (dummy (.forall x g)) = P g := fun g => hA x g ()
  unfold forallForm
  rw [hN', foldr_exists_inv P (fun x g => hE x g ()), hN', allForall_inv P hA, hA', hA]

theorem pullList_count {k : Nat} {m : AMap (List ν × G ν)}
    (ih : ∀ f n lets g n', PullOk k m f n lets g n' → F.hasPrime f = false → F.hasAgg f = false →
      ucount lets ≤ F.fletCount f) :
    ∀ {fs n lets fs' n'}, PullList k m fs n lets fs' n' → F.hasPrimeL fs = false → F.hasAggL fs = false →
      ucount lets ≤ F.fletCountL fs
  | _, _, _, _, _, .nil _, _, _ => by simp [ucount]
  | _, _, _, _, _, .cons hl ha, hp, hg => by
    simp only [F.hasPrimeL, F.hasAggL, Bool.or_eq_false_iff] at hp hg
    rw [ucount_append, F.fletCountL]
    have := ih _ _ _ _ _ ha hp.1 hg.1
    have := pullList_count ih hl hp.2 hg.2
    omega

/-- **At most one user's let per `flet`.** -/
theorem count_le : ∀ (k : Nat) (m : AMap (List ν × G ν)) (f : G ν) (n : Nat) (lets : List (LetDef ν))
    (g : G ν) (n' : Nat), PullOk k m f n lets g n' → F.hasPrime f = false → F.hasAgg f = false →
    ucount lets ≤ F.fletCount f
  | 0, m, f, n, lets, g, n', h, _, _ => by
    simp [PullOk, pullLetsF, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
    cases h
  | k + 1, m, .mk form0 info, n, lets, g, n', h, hp, ha => by
    have ih := count_le k
    cases form0 with
    | TT => obtain ⟨rfl, -, -⟩ := pull_atom (.inl rfl) h; simp [ucount]
    | FF => obtain ⟨rfl, -, -⟩ := pull_atom (.inr (.inl rfl)) h; simp [ucount]
    | eqConst t c => obtain ⟨rfl, -, -⟩ := pull_atom (.inr (.inr ⟨t, c, rfl⟩)) h; simp [ucount]
    | pred r ts => rw [pull_pred_lets h]; simp [ucount]
    | pred' _ _ _ => simp [F.hasPrime, Form.hasPrime] at hp
    | flet' _ _ _ _ _ => simp [F.hasPrime, Form.hasPrime] at hp
    | agg _ _ _ _ _ => simp [F.hasAgg, Form.hasAgg] at ha
    | top _ _ _ _ _ => simp [F.hasAgg, Form.hasAgg] at ha
    | type f ty =>
      simp only [F.hasPrime, Form.hasPrime, F.hasAgg, Form.hasAgg] at hp ha
      exact ih m f n lets g n' (pull_type h) hp ha
    | neg f | next _ f | eventually _ f | always _ f | label _ f =>
      simp only [F.hasPrime, Form.hasPrime, F.hasAgg, Form.hasAgg] at hp ha
      first
        | obtain ⟨g', h', -⟩ := pull_unary (mk := fun x => .neg x) (.inr (.inr (.inr (.inr fun _ => rfl)))) h
          exact ih m f n lets g' n' h' hp ha
        | obtain ⟨g', h', -⟩ := pull_unary (.inl ⟨_, fun _ => rfl⟩) h
          exact ih m f n lets g' n' h' hp ha
        | obtain ⟨g', h', -⟩ := pull_unary (.inr (.inl ⟨_, fun _ => rfl⟩)) h
          exact ih m f n lets g' n' h' hp ha
        | obtain ⟨g', h', -⟩ := pull_unary (.inr (.inr (.inl ⟨_, fun _ => rfl⟩))) h
          exact ih m f n lets g' n' h' hp ha
        | obtain ⟨g', h', -⟩ := pull_unary (.inr (.inr (.inr (.inl ⟨_, fun _ => rfl⟩)))) h
          exact ih m f n lets g' n' h' hp ha
    | «until» s itv f f2 | imp s f f2 =>
      simp only [F.hasPrime, Form.hasPrime, F.hasAgg, Form.hasAgg, Bool.or_eq_false_iff] at hp ha
      first
        | obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, -⟩ := pull_binary (.inl ⟨_, _, fun _ _ => rfl⟩) h
          rw [ucount_append, F.fletCount, Form.fletCount]
          have := ih m f n l1 g1 n1 h1 hp.1 ha.1; have := ih m f2 n1 l2 g2 n' h2 hp.2 ha.2; omega
        | obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, -⟩ := pull_binary (.inr ⟨_, fun _ _ => rfl⟩) h
          rw [ucount_append, F.fletCount, Form.fletCount]
          have := ih m f n l1 g1 n1 h1 hp.1 ha.1; have := ih m f2 n1 l2 g2 n' h2 hp.2 ha.2; omega
    | prev _ f | once _ f | historically _ f =>
      simp only [F.hasPrime, Form.hasPrime, F.hasAgg, Form.hasAgg] at hp ha
      first
        | obtain ⟨la, f', n1, h1, -, rfl, -⟩ := pull_lift (.inl ⟨⟨_, fun _ => rfl⟩, rfl⟩) h
          rw [ucount_append, ucount_lift]; have := ih m f n la f' n1 h1 hp ha
          simp only [F.fletCount, Form.fletCount]; omega
        | obtain ⟨la, f', n1, h1, -, rfl, -⟩ := pull_lift (.inr (.inl ⟨⟨_, fun _ => rfl⟩, rfl⟩)) h
          rw [ucount_append, ucount_lift]; have := ih m f n la f' n1 h1 hp ha
          simp only [F.fletCount, Form.fletCount]; omega
        | obtain ⟨la, f', n1, h1, -, rfl, -⟩ := pull_lift (.inr (.inr ⟨⟨_, fun _ => rfl⟩, rfl⟩)) h
          rw [ucount_append, ucount_lift]; have := ih m f n la f' n1 h1 hp ha
          simp only [F.fletCount, Form.fletCount]; omega
    | since s itv f f2 =>
      simp only [F.hasPrime, Form.hasPrime, F.hasAgg, Form.hasAgg, Bool.or_eq_false_iff] at hp ha
      obtain ⟨l1, g1, n1, l2, g2, n2, h1, h2, -, -, rfl, -⟩ := pull_since h
      rw [ucount_append, ucount_append, ucount_lift, F.fletCount, Form.fletCount]
      have := ih m f n l1 g1 n1 h1 hp.1 ha.1; have := ih m f2 n1 l2 g2 n2 h2 hp.2 ha.2; omega
    | flet e ty vars a b =>
      simp only [F.hasPrime, Form.hasPrime, F.hasAgg, Form.hasAgg, Bool.or_eq_false_iff] at hp ha
      obtain ⟨la, a', n1, h1, ⟨-, lb, h2, rfl⟩ | ⟨-, lb, h2, rfl⟩⟩ := pull_flet h
      · have e1 := ih m a n la a' n1 h1 hp.1 ha.1; have e2 := ih m b n1 lb g n' h2 hp.2 ha.2
        simp only [ucount, List.filter_append, List.filter_cons, Option.isSome_some, if_true,
          List.length_append, List.length_cons] at e1 e2 ⊢
        simp only [F.fletCount, Form.fletCount]; omega
      · rw [ucount_append, F.fletCount, Form.fletCount]
        have := ih m a n la a' n1 h1 hp.1 ha.1; have := ih _ b n1 lb g n' h2 hp.2 ha.2; omega
    | «exists» x f =>
      simp only [F.hasPrime, Form.hasPrime, F.hasAgg, Form.hasAgg] at hp ha
      rcases pull_exists h with ⟨-, h1⟩ | ⟨-, lb, b', n1, h1, -, rfl, -⟩
      · exact ih m f n lets g n' h1 hp ha
      · have hne : (allExists (F.mk (.exists x f) info)).2 ≠ [] := by simp [allExists]
        have hc := allExists_inv F.fletCount (fun _ _ _ => rfl) _ hne
        have hp' := allExists_inv F.hasPrime (fun _ _ _ => rfl) _ hne
        have ha' := allExists_inv F.hasAgg (fun _ _ _ => rfl) _ hne
        rw [ucount_append, ucount_exists]
        have := ih m _ n lb b' n1 h1 (by rw [hp']; exact hp) (by rw [ha']; exact ha)
        rw [hc] at this; simp only [F.fletCount, Form.fletCount] at this ⊢; omega
    | «forall» x f =>
      simp only [F.hasPrime, Form.hasPrime, F.hasAgg, Form.hasAgg] at hp ha
      rcases pull_forall h with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact ih m f n lets g n' h1 hp ha
      · have hc := forallForm_inv F.fletCount (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have hp' := forallForm_inv F.hasPrime (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have ha' := forallForm_inv F.hasAgg (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have := ih m (forallForm x f) n lets g n' h1 (by rw [hp']; exact hp) (by rw [ha']; exact ha)
        rw [hc] at this; exact this
    | and s fs | or s fs =>
      simp only [F.hasPrime, Form.hasPrime, F.hasAgg, Form.hasAgg] at hp ha
      first
        | obtain ⟨fs', hl, -⟩ := pull_list (mk := Form.and) (.inl fun _ _ => rfl) h
          exact pullList_count (fun f n lets g n' h hp ha => ih m f n lets g n' h hp ha) hl hp ha
        | obtain ⟨fs', hl, -⟩ := pull_list (mk := Form.or) (.inr fun _ _ => rfl) h
          exact pullList_count (fun f n lets g n' h hp ha => ih m f n lets g n' h hp ha) hl hp ha

end EnfflashVerified.Front
