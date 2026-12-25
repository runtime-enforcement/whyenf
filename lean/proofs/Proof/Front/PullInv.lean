/-
  What a successful step of `pullLetsF` (with `sub`: an inlined let is substituted) did, case by case
  (inversion lemmas).
-/
import Efc.Normalize

namespace EnfflashVerified.Front
open Efc

variable {ν : Type} [VarLike ν]

/-- A successful run of `pullLetsF`, with `sub`. -/
abbrev PullOk (fuel : Nat) (m : AMap (List ν × G ν)) (f : G ν) (n : Nat) (lets : List (LetDef ν)) (g : G ν)
    (n' : Nat) : Prop :=
  pullLetsF fuel true m f n = .ok ((lets, g), n')

/-- A lifted let: its name `p ++ i`, columns `fvs` and body. -/
def liftDef (p : String) (i : Nat) (fvs : List ν) (body : Form ν Unit) (origin : G ν) : LetDef ν :=
  { name := p ++ toString i, enftype := none, args := fvs.map (·, none), body := dummy body, origin }

/-- The let of an `∃`. -/
def existsDef (i : Nat) (form b' : G ν) : LetDef ν :=
  { name := "Exists" ++ toString i, enftype := none, args := (fv form).map (·, none),
    body := .mk (addBackExists b' (allExists form).1 (allExists form).2).form b'.info, origin := form }

/-- The lifted let's event. -/
def liftPred (p : String) (i : Nat) (fvs : List ν) : G ν := dummy (.pred (p ++ toString i) (fvs.map .var))

section
variable {k : Nat} {m : AMap (List ν × G ν)} {info : Unit} {n n' : Nat} {lets : List (LetDef ν)} {g : G ν}

macro "pull_unfold" h:ident : tactic =>
  `(tactic| (simp only [PullOk, pullLetsF, F.form] at $h:ident))

theorem pull_atom {form0 : Form ν Unit} (h0 : form0 = .TT ∨ form0 = .FF ∨ ∃ t c, form0 = .eqConst t c)
    (h : PullOk (k + 1) m (.mk form0 info) n lets g n') : lets = [] ∧ g = .mk form0 info ∧ n' = n := by
  rcases h0 with rfl | rfl | ⟨t, c, rfl⟩ <;>
  · pull_unfold h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.1.symm, h.1.2.symm, h.2.symm⟩

theorem pull_pred {r : String} {ts : List (Term ν)} (hm : m.find r = none)
    (h : PullOk (k + 1) m (.mk (.pred r ts) info) n lets g n') :
    lets = [] ∧ g = .mk (.pred r ts) info ∧ n' = n := by
  pull_unfold h
  simp only [hm, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.1.symm, h.1.2.symm, h.2.symm⟩

theorem pull_type {f : G ν} {ty : Enftype} (h : PullOk (k + 1) m (.mk (.type f ty) info) n lets g n') :
    PullOk k m f n lets g n' := by
  pull_unfold h; exact h

theorem pull_unary {f : G ν} {mk : G ν → Form ν Unit}
    (hmk : (∃ itv, ∀ x, mk x = .next itv x) ∨ (∃ itv, ∀ x, mk x = .eventually itv x) ∨
      (∃ itv, ∀ x, mk x = .always itv x) ∨ (∃ s, ∀ x, mk x = .label s x) ∨ (∀ x, mk x = .neg x))
    (h : PullOk (k + 1) m (.mk (mk f) info) n lets g n') :
    ∃ g', PullOk k m f n lets g' n' ∧ g = dummy (mk g') := by
  rcases hmk with ⟨itv, hm⟩ | ⟨itv, hm⟩ | ⟨itv, hm⟩ | ⟨s, hm⟩ | hm <;>
  · simp only [hm] at h ⊢
    pull_unfold h
    rcases h1 : pullLetsF k true m f n with e | ⟨⟨l, g'⟩, n''⟩
    · simp [h1, bind, StateT.bind, Except.bind] at h
    · simp [h1, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨g', h1, rfl⟩

theorem pull_binary {f f2 : G ν} {mk : G ν → G ν → Form ν Unit}
    (hmk : (∃ s itv, ∀ x y, mk x y = .until s itv x y) ∨ (∃ s, ∀ x y, mk x y = .imp s x y))
    (h : PullOk (k + 1) m (.mk (mk f f2) info) n lets g n') :
    ∃ l1 g1 n1 l2 g2, PullOk k m f n l1 g1 n1 ∧ PullOk k m f2 n1 l2 g2 n' ∧ lets = l1 ++ l2 ∧
      g = dummy (mk g1 g2) := by
  rcases hmk with ⟨s, itv, hm⟩ | ⟨s, hm⟩ <;>
  · simp only [hm] at h ⊢
    pull_unfold h
    rcases h1 : pullLetsF k true m f n with e | ⟨⟨l1, g1⟩, n1⟩
    · simp [h1, bind, StateT.bind, Except.bind] at h
    · rcases h2 : pullLetsF k true m f2 n1 with e | ⟨⟨l2, g2⟩, n2⟩
      · simp [h1, h2, bind, StateT.bind, Except.bind] at h
      · simp [h1, h2, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩

theorem pull_lift {f : G ν} {mk : G ν → Form ν Unit} {p : String}
    (hmk : (∃ itv, ∀ x, mk x = .prev itv x) ∧ p = "Prev" ∨ (∃ itv, ∀ x, mk x = .once itv x) ∧ p = "Once" ∨
      (∃ itv, ∀ x, mk x = .historically itv x) ∧ p = "Historically")
    (h : PullOk (k + 1) m (.mk (mk f) info) n lets g n') :
    ∃ la f' n1, PullOk k m f n la f' n1 ∧ n' = n1 + 1 ∧
      lets = la ++ [liftDef p n1 (fv f') (mk f') (.mk (mk f) info)] ∧ g = liftPred p n1 (fv f') := by
  rcases hmk with ⟨⟨itv, hm⟩, rfl⟩ | ⟨⟨itv, hm⟩, rfl⟩ | ⟨⟨itv, hm⟩, rfl⟩ <;>
  · simp only [hm] at h ⊢
    pull_unfold h
    rcases h1 : pullLetsF k true m f n with e | ⟨⟨l, g'⟩, n1⟩
    · simp [h1, bind, StateT.bind, Except.bind] at h
    · simp [h1, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨l, g', n1, h1, rfl, rfl, rfl⟩

/-- An aggregation is lifted to a let (`Agg`, `Top`) at its free variables, its body pulled. -/
theorem pull_aggL {f : G ν} {mk : G ν → Form ν Unit} {p : String}
    (hmk : (∃ s op t gs, ∀ x, mk x = .agg s op t gs x) ∧ p = "Agg" ∨
      (∃ s op ts gs, ∀ x, mk x = .top s op ts gs x) ∧ p = "Top")
    (h : PullOk (k + 1) m (.mk (mk f) info) n lets g n') :
    ∃ la f' n1, PullOk k m f n la f' n1 ∧ n' = n1 + 1 ∧
      lets = la ++ [liftDef p n1 (fv (F.mk (mk f) info)) (mk f') (.mk (mk f) info)] ∧
      g = liftPred p n1 (fv (F.mk (mk f) info)) := by
  rcases hmk with ⟨⟨s, op, t, gs, hm⟩, rfl⟩ | ⟨⟨s, op, t, gs, hm⟩, rfl⟩ <;>
  · simp only [hm] at h ⊢
    pull_unfold h
    rcases h1 : pullLetsF k true m f n with e | ⟨⟨l, g'⟩, n1⟩
    · simp [h1, bind, StateT.bind, Except.bind] at h
    · simp [h1, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨l, g', n1, h1, rfl, rfl, rfl⟩

theorem pull_since {f f2 : G ν} {s : Side} {itv : Interval}
    (h : PullOk (k + 1) m (.mk (.since s itv f f2) info) n lets g n') :
    ∃ l1 g1 n1 l2 g2 n2, PullOk k m f n l1 g1 n1 ∧ PullOk k m f2 n1 l2 g2 n2 ∧
      setEq (fv g1) (fv g2) = true ∧ n' = n2 + 1 ∧
      lets = l1 ++ l2 ++ [liftDef "Since" n2 ((fv g1).filter (fv g2).contains) (.since s itv g1 g2)
        (.mk (.since s itv f f2) info)] ∧
      g = liftPred "Since" n2 ((fv g1).filter (fv g2).contains) := by
  pull_unfold h
  rcases h1 : pullLetsF k true m f n with e | ⟨⟨l1, g1⟩, n1⟩
  · simp [h1, bind, StateT.bind, Except.bind] at h
  · rcases h2 : pullLetsF k true m f2 n1 with e | ⟨⟨l2, g2⟩, n2⟩
    · simp [h1, h2, bind, StateT.bind, Except.bind] at h
    · by_cases hs : setEq (fv g1) (fv g2) = true
      · simp [h1, h2, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
          MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨l1, g1, n1, l2, g2, n2, h1, h2, hs, rfl, by simp [liftDef], rfl⟩
      · simp [h1, h2, hs, bind, StateT.bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
          StateT.lift] at h

theorem pull_flet {a b : G ν} {e : String} {ty : Enftype} {vars : List (ν × Option Ty)}
    (h : PullOk (k + 1) m (.mk (.flet e ty vars a b) info) n lets g n') :
    ∃ la a' n1, PullOk k m a n la a' n1 ∧
      (((Enftype.isSuppressable ty || Enftype.isCausable ty || decide (height a' > 1)) = true ∧
        ∃ lb, PullOk k m b n1 lb g n' ∧
          lets = la ++ { name := e, enftype := some ty, args := vars, body := a', origin := a' } :: lb) ∨
       ((Enftype.isSuppressable ty || Enftype.isCausable ty || decide (height a' > 1)) = false ∧
        F.isAtomPred a' = true ∧ setEq (fv a') (vars.map (·.1)) = true ∧ (F.freeEv a').contains e = false ∧
        (F.letNames b).contains e = false ∧
        (F.freeEv a').all (fun r => (F.freeEv a).contains r || la.any (·.name == r)) = true ∧
        (F.letNames b).any (fun r => (F.freeEv a').contains r || la.any (·.name == r)) = false ∧
        ∃ b1 lb, subE e (vars.map (·.1)) a' b = .ok b1 ∧ PullOk k m b1 n1 lb g n' ∧ lets = la ++ lb)) := by
  pull_unfold h
  rcases h1 : pullLetsF k true m a n with err | ⟨⟨la, a'⟩, n1⟩
  · simp [h1, bind, StateT.bind, Except.bind] at h
  · refine ⟨la, a', n1, h1, ?_⟩
    by_cases hc : (Enftype.isSuppressable ty || Enftype.isCausable ty || decide (height a' > 1)) = true
    · left; refine ⟨hc, ?_⟩
      simp only [h1, hc, bind, StateT.bind, Except.bind, if_true] at h
      rcases h2 : pullLetsF k true m b n1 with err | ⟨⟨lb, b'⟩, n2⟩
      · simp [h2, Except.bind] at h
      · simp [h2, Except.bind, pure, StateT.pure, Except.pure] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨lb, h2, rfl⟩
    · right
      simp only [Bool.not_eq_true] at hc
      refine ⟨hc, ?_⟩
      simp only [h1, hc, bind, StateT.bind, Except.bind, Bool.false_eq_true, if_false, if_true] at h
      by_cases h0 : F.isAtomPred a' = false
      · simp [h0, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, Except.bind, bind] at h
      simp only [Bool.not_eq_false] at h0
      by_cases hs : setEq (fv a') (vars.map (·.1)) = false
      · simp [h0, hs, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, Except.bind, bind,
          pure, StateT.pure, Except.pure] at h
      simp only [Bool.not_eq_false] at hs
      by_cases he : ((F.freeEv a').contains e || (F.letNames b).contains e) = true
      · have he' : e ∈ F.freeEv a' ∨ e ∈ F.letNames b := by simpa using he
        simp [h0, hs, he', throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, Except.bind, bind,
          pure, StateT.pure, Except.pure] at h
      have he' : ¬ (e ∈ F.freeEv a' ∨ e ∈ F.letNames b) := by simpa using he
      by_cases hq : (F.freeEv a').all (fun r => (F.freeEv a).contains r || la.any (·.name == r)) = false
      · have hq' : ∃ x, x ∈ F.freeEv a' ∧ ¬x ∈ F.freeEv a ∧ ∀ (x_1 : LetDef ν), x_1 ∈ la → ¬x_1.name = x := by
          simpa using hq
        simp [h0, hs, he', hq', throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, Except.bind, bind,
          pure, StateT.pure, Except.pure] at h
      simp only [Bool.not_eq_false] at hq
      have hq' : ¬ ∃ x, x ∈ F.freeEv a' ∧ ¬x ∈ F.freeEv a ∧ ∀ (x_1 : LetDef ν), x_1 ∈ la → ¬x_1.name = x := by
        rintro ⟨x, hx, hn, hall⟩
        have := List.all_eq_true.1 hq x hx
        simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at this
        rcases this with h' | ⟨y, hy, hye⟩
        · exact hn h'
        · exact hall y hy hye
      by_cases hl : (F.letNames b).any (fun r => (F.freeEv a').contains r || la.any (·.name == r)) = true
      · have hl' := hl
        simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at hl'
        simp [h0, hs, he', hq', hl', throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, Except.bind, bind,
          pure, StateT.pure, Except.pure] at h
      have hl' := hl
      simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, Bool.not_eq_true] at hl'
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at he hl
      refine ⟨h0, hs, he.1, he.2, hq, hl, ?_⟩
      cases hb : subE e (vars.map (·.1)) a' b with
      | error err =>
        simp [h0, hs, he', hq', hl', hb, StateT.lift, StateT.bind, StateT.pure, Except.bind, Except.pure, bind, pure] at h
      | ok b1 =>
        rcases h2 : pullLetsF k true m b1 n1 with err | ⟨⟨lb, b'⟩, n2⟩
        · simp [h0, hs, he', hq', hl', hb, h2, bind, StateT.bind, StateT.lift, Except.bind, pure, StateT.pure, Except.pure,
            Functor.map, Except.map] at h
        · simp [h0, hs, he', hq', hl', hb, h2, bind, StateT.bind, StateT.lift, Except.bind, pure, StateT.pure, Except.pure,
            Functor.map, Except.map] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨b1, lb, rfl, h2, rfl⟩

theorem pull_exists {f : G ν} {x : ν} (h : PullOk (k + 1) m (.mk (.exists x f) info) n lets g n') :
    ((fv f).contains x = false ∧ PullOk k m f n lets g n') ∨
    ((fv f).contains x = true ∧ ∃ lb b' n1,
      PullOk k m (allExists (.mk (.exists x f) info)).2.getLast! n lb b' n1 ∧ n' = n1 + 1 ∧
      lets = lb ++ [existsDef n1 (.mk (.exists x f) info) b'] ∧
      g = dummy (.pred ("Exists" ++ toString n1) ((fv (F.mk (.exists x f) info)).map .var))) := by
  pull_unfold h
  by_cases hc : (fv f).contains x = true
  · right; refine ⟨hc, ?_⟩
    simp only [hc, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
      MonadStateOf.set, pure, StateT.pure, Except.pure] at h
    split at h
    · simp at h
    · rename_i v hv
      obtain ⟨⟨lb, b'⟩, n1⟩ := v
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨lb, b', n1, by simpa using hv, rfl, rfl, rfl⟩
  · left
    simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.not_false, if_true] at h
    exact ⟨hc, h⟩

theorem pull_forall {f : G ν} {x : ν} (h : PullOk (k + 1) m (.mk (.forall x f) info) n lets g n') :
    ((fv f).contains x = false ∧ PullOk k m f n lets g n') ∨
    ((fv f).contains x = true ∧ PullOk k m (dummy (.neg ((allForall (dummy (.forall x f))).1.foldr
      (fun y g => dummy (.exists y g)) (dummy (.neg (allForall (dummy (.forall x f))).2))))) n lets g n') := by
  pull_unfold h
  by_cases hc : (fv f).contains x = true
  · right; refine ⟨hc, ?_⟩
    simp only [hc, Bool.not_true, Bool.false_eq_true, if_false] at h
    exact h
  · left
    simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.not_false, if_true] at h
    exact ⟨hc, h⟩

/-- `pullLetsF` on each formula of a list, from the last (the lets of each formula before those
    of the next ones). -/
inductive PullList (k : Nat) (m : AMap (List ν × G ν)) :
    List (G ν) → Nat → List (LetDef ν) → List (G ν) → Nat → Prop
  | nil (n : Nat) : PullList k m [] n [] [] n
  | cons {a : G ν} {as : List (G ν)} {n n1 n2 : Nat} {la las : List (LetDef ν)} {a' : G ν} {as' : List (G ν)} :
    PullList k m as n las as' n1 → PullOk k m a n1 la a' n2 → PullList k m (a :: as) n (la ++ las) (a' :: as') n2

theorem pull_foldr {k : Nat} {m : AMap (List ν × G ν)}
    (F : G ν → List (LetDef ν) × List (G ν) → PM ν (List (LetDef ν) × List (G ν)))
    (hF : ∀ a acc n r, F a acc n = .ok r → ∃ la a' n2, PullOk k m a n la a' n2 ∧
      r = ((la ++ acc.1, a' :: acc.2), n2)) :
    ∀ (fs : List (G ν)) (n : Nat) (lets : List (LetDef ν)) (fs' : List (G ν)) (n' : Nat),
    (fs.foldrM F ([], [])) n = .ok ((lets, fs'), n') → PullList k m fs n lets fs' n'
  | [], n, lets, fs', n', h => by
    simp [pure, StateT.pure, Except.pure] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .nil n
  | a :: as, n, lets, fs', n', h => by
    rw [List.foldrM_cons] at h
    simp only [bind, StateT.bind] at h
    rcases h1 : as.foldrM F ([], []) n with e | ⟨⟨las, as'⟩, n1⟩
    · simp [h1, Except.bind] at h
    · simp only [h1, Except.bind] at h
      obtain ⟨la, a', n2, h2, h3⟩ := hF a (las, as') n1 _ h
      cases h3
      exact .cons (pull_foldr F hF as n las as' n1 h1) h2

theorem pull_list {fs : List (G ν)} {s : Side} {mk : Side → List (G ν) → Form ν Unit}
    (hmk : (∀ s fs, mk s fs = .and s fs) ∨ (∀ s fs, mk s fs = .or s fs))
    (h : PullOk (k + 1) m (.mk (mk s fs) info) n lets g n') :
    ∃ fs', PullList k m fs n lets fs' n' ∧ g = dummy (mk s fs') := by
  rcases hmk with hm | hm <;>
  · simp only [hm] at h ⊢
    pull_unfold h
    simp only [bind, StateT.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨⟨ls, fs'⟩, n1⟩ := v
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨fs', pull_foldr _ ?_ fs n ls fs' n1 hv, rfl⟩
      intro a acc n0 r hr
      rcases h1 : pullLetsF k true m a n0 with e | ⟨⟨la, a'⟩, n2⟩
      · simp [h1, bind, StateT.bind, Except.bind] at hr
      · simp [h1, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at hr
        exact ⟨la, a', n2, h1, hr.symm⟩

theorem pull_pred_lets {r : String} {ts : List (Term ν)}
    (h : PullOk (k + 1) m (.mk (.pred r ts) info) n lets g n') : lets = [] := by
  pull_unfold h
  cases hm : m.find r with
  | none =>
    simp only [hm, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1.1.symm
  | some p =>
    obtain ⟨vars, e⟩ := p
    simp only [hm, bind, StateT.bind, StateT.lift, Except.bind, pure, StateT.pure, Except.pure] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact h.1.1.symm

end

end EnfflashVerified.Front
