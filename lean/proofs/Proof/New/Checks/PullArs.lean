import Proof.New.LetOrder
import Proof.New.FrontNames

/-! # `pullLets` keeps the lets' numbers of parameters (`pullRun_ars`): a let that it gives is one of the formula, with as many parameters,
or a made one. And a let that it gives is used with as many arguments, if the lets of the formula are (`pullRun_uses`). -/
set_option linter.unusedSectionVars false
namespace EnfflashVerified.Checks
open Efc EnfflashVerified.Front LetOrder EnfflashVerified.EnfNames
open Efc.Enf (except_bind_ok except_map_ok)
open Efc.EF (startAt stems)

variable {ν : Type} [VarLike ν] [LawfulBEq ν]

/-- What a run of `pullLets` from `n` to `n'` on a formula with the lets `L` says of its lets. -/
def Ars (L : List (String × ℕ)) (n n' : ℕ) (lets : List (LetDef ν)) : Prop :=
  n ≤ n' ∧ ∀ d ∈ lets, (d.name, d.args.length) ∈ L ∨ Made n n' d.name

omit [VarLike ν] [LawfulBEq ν] in
theorem Ars.seq {L L1 L2 : List (String × ℕ)} {n n1 n2 : ℕ} {l1 l2 l : List (LetDef ν)} (h1 : Ars L1 n n1 l1) (h2 : Ars L2 n1 n2 l2)
    (hl : ∀ d ∈ l, d ∈ l1 ∨ d ∈ l2) (hL1 : ∀ p ∈ L1, p ∈ L) (hL2 : ∀ p ∈ L2, p ∈ L) : Ars L n n2 l :=
  ⟨h1.1.trans h2.1, fun d hd => (hl d hd).elim (fun h => (h1.2 d h).imp (hL1 _) (·.mono le_rfl h2.1))
    fun h => (h2.2 d h).imp (hL2 _) (·.mono h1.1 le_rfl)⟩

omit [VarLike ν] [LawfulBEq ν] in
theorem Ars.lift {L : List (String × ℕ)} {n n1 : ℕ} {l : List (LetDef ν)} (h : Ars L n n1 l) {d : LetDef ν} {p : String} (hp : p ∈ own)
    (hd : d.name = p ++ toString n1) : Ars L n (n1 + 1) (l ++ [d]) :=
  h.seq (L2 := []) (l2 := [d]) ⟨Nat.le_succ _, fun d' h => .inr (by rw [List.mem_singleton.1 h]; exact ⟨p, hp, n1, le_rfl, Nat.lt_succ_self _, hd⟩)⟩
    (fun d' h => by simpa using h) (fun _ h => h) (by simp)

/-- What holds of the names in the formula `f`, and of a use of each let that `pullLets` gives, holds of the names in the results. -/
def Uses (f : G ν) (lets : List (LetDef ν)) (g : G ν) : Prop :=
  ∀ A : String → Occ → Prop, HasA (fun _ => True) A f → (∀ d ∈ lets, A d.name (.use d.args.length)) →
    HasA (fun _ => True) A g ∧ ∀ d ∈ lets, HasA (fun _ => True) A d.body

theorem Uses.map {f f' : G ν} {lets : List (LetDef ν)} {g g' : G ν} (h : Uses f lets g)
    (h1 : ∀ A, HasA (fun _ => True) A f' → HasA (fun _ => True) A f) (h2 : ∀ A, HasA (fun _ => True) A g → HasA (fun _ => True) A g') : Uses f' lets g' :=
  fun A hf hl => (h A (h1 A hf) hl).imp_left (h2 A)

theorem Uses.lift {f f' : G ν} {l : List (LetDef ν)} {g : G ν} (h : Uses f l g) {d : LetDef ν} {vs : List ν} (hd : d.args = vs.map (·, none))
    (h1 : ∀ A, HasA (fun _ => True) A f' → HasA (fun _ => True) A f) (h2 : ∀ A, HasA (fun _ => True) A g → HasA (fun _ => True) A d.body) :
    Uses f' (l ++ [d]) (dummy (.pred d.name (vs.map .var))) := fun A hf hl => by
  have h0 := h A (h1 A hf) fun d hd => hl d (List.mem_append_left _ hd)
  refine ⟨mkA ⟨trivial, ?_⟩, fun d' hd' => ?_⟩
  · have := hl d (List.mem_append_right _ (.head _))
    rw [hd, List.length_map] at this; rwa [List.length_map]
  · rcases List.mem_append.1 hd' with h | h
    · exact h0.2 d' h
    · rw [List.mem_singleton.1 h]; exact h2 A h0.1

theorem Uses.pair {f f2 f' : G ν} {l1 l2 : List (LetDef ν)} {g g2 g' : G ν} (h : Uses f l1 g) (h' : Uses f2 l2 g2)
    (h1 : ∀ A, HasA (fun _ => True) A f' → HasA (fun _ => True) A f ∧ HasA (fun _ => True) A f2)
    (h2 : ∀ A, HasA (fun _ => True) A g ∧ HasA (fun _ => True) A g2 → HasA (fun _ => True) A g') : Uses f' (l1 ++ l2) g' := fun A hf hl => by
  have a := h A (h1 A hf).1 fun d hd => hl d (List.mem_append_left _ hd)
  have b := h' A (h1 A hf).2 fun d hd => hl d (List.mem_append_right _ hd)
  exact ⟨h2 A ⟨a.1, b.1⟩, fun d hd => (List.mem_append.1 hd).elim (a.2 d) (b.2 d)⟩

section
variable {A : String → Occ → Prop} {e : String} {vars : List ν} {a : G ν}

mutual
/-- An inlined let (`subE`): the names are those of the formula and those of the let's body. -/
theorem seA (ha : HasA (fun _ => True) A a) : ∀ f : G ν, HasA (fun _ => True) A f → ∀ g, subE e vars a f = .ok g → HasA (fun _ => True) A g
  | .mk f u, h, g, e1 => by
    have h := unA h
    unfold subE at e1
    cases f with
    | TT | FF | eqConst => obtain ⟨_, e', e1⟩ := except_bind_ok e1; cases e'; cases e1; exact mkA trivial
    | pred r ts =>
      dsimp only at e1
      split at e1
      · obtain ⟨c, e3, e1⟩ := except_bind_ok e1; cases e1
        unfold subAtom at e3
        split at e3
        · obtain ⟨v, -, e3⟩ := except_bind_ok e3; obtain ⟨b, e2, e3⟩ := except_bind_ok e3
          cases e3; exact mkA (ofFormA (sbA v a ha b e2))
        · cases e3
      · obtain ⟨_, e', e1⟩ := except_bind_ok e1; cases e'; cases e1; exact mkA h
    | pred' r ts f =>
      obtain ⟨b, e2, e1⟩ := except_bind_ok e1; obtain ⟨_, e', e1⟩ := except_bind_ok e1; cases e'; cases e1
      exact mkA ⟨h.1, seA ha f h.2 b e2⟩
    | flet r _ _ f k | flet' r _ _ f k =>
      obtain ⟨b, e2, e1⟩ := except_bind_ok e1; obtain ⟨c, e3, e1⟩ := except_bind_ok e1; obtain ⟨_, e', e1⟩ := except_bind_ok e1
      cases e'; cases e1
      refine mkA ⟨h.1, seA ha f h.2.1 b e2, ?_⟩
      split at e3
      · cases e3; exact h.2.2
      · exact seA ha k h.2.2 c e3
    | agg _ _ _ _ f | top _ _ _ _ f | neg f | «exists» _ f | «forall» _ f | prev _ f | next _ f | once _ f | eventually _ f
    | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨b, e2, e1⟩ := except_bind_ok e1; obtain ⟨_, e', e1⟩ := except_bind_ok e1; cases e'; cases e1; exact mkA (seA ha f h b e2)
    | and _ fs | or _ fs =>
      obtain ⟨b, e2, e1⟩ := except_bind_ok e1; obtain ⟨_, e', e1⟩ := except_bind_ok e1; cases e'; cases e1; exact mkA (seAL ha fs h b e2)
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨b, e2, e1⟩ := except_bind_ok e1; obtain ⟨c, e3, e1⟩ := except_bind_ok e1; obtain ⟨_, e', e1⟩ := except_bind_ok e1
      cases e'; cases e1
      exact mkA ⟨seA ha f h.1 b e2, seA ha k h.2 c e3⟩
theorem seAL (ha : HasA (fun _ => True) A a) : ∀ fs : List (G ν), AllA (fun _ => True) A fs → ∀ gs, subEL e vars a fs = .ok gs → AllA (fun _ => True) A gs
  | [], _, gs, e1 => by unfold subEL at e1; cases e1; exact la_nil
  | f :: fs, h, gs, e1 => by
    unfold subEL at e1
    obtain ⟨b, e2, e1⟩ := except_bind_ok e1; obtain ⟨c, e3, e1⟩ := except_bind_ok e1; cases e1
    rw [la_cons] at h ⊢; exact ⟨seA ha f h.1 b e2, seAL ha fs h.2 c e3⟩
end

theorem backA (h : HasA (fun _ => True) A a) : ∀ l : List (ν × G ν),
    HasA (fun _ => True) A (l.foldr (fun (x, f') f => .mk (.exists x f) f'.info) a)
  | [] => h
  | _ :: l => mkA (backA h l)
end

def ArsAt (ν : Type) [VarLike ν] (k : ℕ) : Prop := ∀ (f : G ν) n lets g n', PullOk k [] f n lets g n' → F.hasPrime f = false →
  Ars (F.letArs f) n n' lets ∧ Uses f lets g

theorem ars_list {k : ℕ} (IH : ArsAt ν k) {fs : List (G ν)} {n n' : ℕ} {lets : List (LetDef ν)} {fs' : List (G ν)}
    (h : PullList k [] fs n lets fs' n') : F.hasPrimeL fs = false → Ars (F.letArsL fs) n n' lets ∧ Uses (dummy (.and .N fs)) lets (dummy (.and .N fs')) := by
  induction h with
  | nil n => exact fun _ => ⟨⟨le_rfl, by simp⟩, fun A _ _ => ⟨mkA la_nil, by simp⟩⟩
  | @cons a cs n n1 n2 la lc a' cs' _ h2 ih =>
    intro hp
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    simp only [F.letArsL]
    have i := IH a n1 la a' n2 h2 hp.1
    exact ⟨(ih hp.2).1.seq i.1 (fun d h => (List.mem_append.1 h).symm) (fun p h => List.mem_append_right _ h)
      fun p h => List.mem_append_left _ h, i.2.pair (ih hp.2).2 (fun A h => ⟨(la_cons.1 (unA h)).1, mkA (la_cons.1 (unA h)).2⟩)
        fun A h => mkA (la_cons.2 ⟨h.1, unA h.2⟩)⟩

theorem pull_ars : ∀ k, ArsAt ν k
  | 0 => by
    intro f n lets g n' h
    simp [PullOk, pullLetsF, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  | k + 1 => by
    have IH := pull_ars k
    intro f n lets g n' h hp
    obtain ⟨form0, info⟩ := f
    have pair : ∀ {f f2 : G ν} {n1 n2 : ℕ} {l1 l2 : List (LetDef ν)} {g1 g2 : G ν}, PullOk k [] f n l1 g1 n1 → PullOk k [] f2 n1 l2 g2 n2 →
        F.hasPrime f = false → F.hasPrime f2 = false → Ars (F.letArs f ++ F.letArs f2) n n2 (l1 ++ l2) ∧
          Uses (dummy (.imp .N f f2)) (l1 ++ l2) (dummy (.imp .N g1 g2)) := fun h1 h2 p1 p2 =>
      ⟨(IH _ _ _ _ _ h1 p1).1.seq (IH _ _ _ _ _ h2 p2).1 (fun _ h => List.mem_append.1 h) (fun _ h => List.mem_append_left _ h)
        fun _ h => List.mem_append_right _ h, (IH _ _ _ _ _ h1 p1).2.pair (IH _ _ _ _ _ h2 p2).2 (fun _ h => unA h) fun _ h => mkA h⟩
    have nil : ∀ {f : G ν}, Ars (ν := ν) (F.letArs f) n n [] ∧ Uses f [] f := ⟨⟨le_rfl, by simp⟩, fun _ h _ => ⟨h, by simp⟩⟩
    cases form0 with
    | TT => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inl rfl) h; exact nil
    | FF => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inr (.inl rfl)) h; exact nil
    | eqConst t c => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inr (.inr ⟨t, c, rfl⟩)) h; exact nil
    | pred r ts => obtain ⟨rfl, rfl, rfl⟩ := pull_pred rfl h; exact nil
    | pred' _ _ _ => exact absurd hp (by simp [F.hasPrime, Form.hasPrime])
    | flet' _ _ _ _ _ => exact absurd hp (by simp [F.hasPrime, Form.hasPrime])
    | type f ty => exact (IH f n lets g n' (pull_type h) hp).imp_right (·.map (fun _ h => unA h) fun _ h => h)
    | label s f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .label s x) (.inr (.inr (.inr (.inl ⟨s, fun _ => rfl⟩)))) h
      exact (IH f n lets g' n' h' hp).imp_right (·.map (fun _ h => unA h) fun _ h => mkA h)
    | neg f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .neg x) (.inr (.inr (.inr (.inr fun _ => rfl)))) h
      exact (IH f n lets g' n' h' hp).imp_right (·.map (fun _ h => unA h) fun _ h => mkA h)
    | next itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .next itv x) (.inl ⟨itv, fun _ => rfl⟩) h
      exact (IH f n lets g' n' h' hp).imp_right (·.map (fun _ h => unA h) fun _ h => mkA h)
    | eventually itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .eventually itv x) (.inr (.inl ⟨itv, fun _ => rfl⟩)) h
      exact (IH f n lets g' n' h' hp).imp_right (·.map (fun _ h => unA h) fun _ h => mkA h)
    | always itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .always itv x) (.inr (.inr (.inl ⟨itv, fun _ => rfl⟩))) h
      exact (IH f n lets g' n' h' hp).imp_right (·.map (fun _ h => unA h) fun _ h => mkA h)
    | prev itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .prev itv x) (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩) h
      exact ⟨(IH f n la f' n1 h1 hp).1.lift (by simp [own, stems]) rfl, (IH f n la f' n1 h1 hp).2.lift rfl (fun _ h => unA h) fun _ h => mkA h⟩
    | once itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .once itv x) (.inr (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      exact ⟨(IH f n la f' n1 h1 hp).1.lift (by simp [own, stems]) rfl, (IH f n la f' n1 h1 hp).2.lift rfl (fun _ h => unA h) fun _ h => mkA h⟩
    | historically itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .historically itv x) (.inr (.inr ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      exact ⟨(IH f n la f' n1 h1 hp).1.lift (by simp [own, stems]) rfl, (IH f n la f' n1 h1 hp).2.lift rfl (fun _ h => unA h) fun _ h => mkA h⟩
    | agg y op t gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .agg y op t gs x) (.inl ⟨⟨y, op, t, gs, fun _ => rfl⟩, rfl⟩) h
      exact ⟨(IH f n la f' n1 h1 hp).1.lift (by simp [own, stems]) rfl, (IH f n la f' n1 h1 hp).2.lift rfl (fun _ h => unA h) fun _ h => mkA h⟩
    | top ys op ts gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .top ys op ts gs x) (.inr ⟨⟨ys, op, ts, gs, fun _ => rfl⟩, rfl⟩) h
      exact ⟨(IH f n la f' n1 h1 hp).1.lift (by simp [own, stems]) rfl, (IH f n la f' n1 h1 hp).2.lift rfl (fun _ h => unA h) fun _ h => mkA h⟩
    | imp s f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ := pull_binary (mk := fun x y => .imp s x y) (.inr ⟨s, fun _ _ => rfl⟩) h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      exact (pair h1 h2 hp.1 hp.2).imp_right (·.map (fun _ h => mkA (unA (u := info) h)) fun _ h => mkA (unA (u := ()) h))
    | «until» s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ :=
        pull_binary (mk := fun x y => .until s itv x y) (.inl ⟨s, itv, fun _ _ => rfl⟩) h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      exact (pair h1 h2 hp.1 hp.2).imp_right (·.map (fun _ h => mkA (unA (u := info) h)) fun _ h => mkA (unA (u := ()) h))
    | since s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, n2, h1, h2, -, rfl, rfl, rfl⟩ := pull_since h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      exact ⟨(pair h1 h2 hp.1 hp.2).1.lift (by simp [own, stems]) rfl,
        (pair h1 h2 hp.1 hp.2).2.lift rfl (fun _ h => mkA (unA (u := info) h)) fun _ h => mkA (unA (u := ()) h)⟩
    | and s fs =>
      obtain ⟨fs', h1, rfl⟩ := pull_list (mk := fun s fs => .and s fs) (.inl fun _ _ => rfl) h
      exact (ars_list IH h1 hp).imp_right (·.map (fun _ h => mkA (unA (u := info) h)) fun _ h => mkA (unA (u := ()) h))
    | or s fs =>
      obtain ⟨fs', h1, rfl⟩ := pull_list (mk := fun s fs => .or s fs) (.inr fun _ _ => rfl) h
      exact (ars_list IH h1 hp).imp_right (·.map (fun _ h => mkA (unA (u := info) h)) fun _ h => mkA (unA (u := ()) h))
    | «exists» y f =>
      rcases pull_exists h with ⟨-, h'⟩ | ⟨-, lb, b', n1, h1, rfl, rfl, rfl⟩
      · exact (IH f n lets g n' h' hp).imp_right (·.map (fun _ h => unA h) fun _ h => h)
      · have hne : (allExists (F.mk (.exists y f) info)).2 ≠ [] := by simp [allExists]
        have e1 := allExists_inv F.hasPrime (fun _ _ _ => rfl) _ hne
        have e2 := allExists_inv F.letArs (fun _ _ _ => rfl) _ hne
        have e3 := allExists_inv lArs (fun _ _ _ => by simp only [lArs, aForm]) _ hne
        have i := IH _ n lb b' n1 h1 (e1.trans hp)
        rw [e2] at i
        refine ⟨i.1.lift (by simp [own, stems]) rfl, i.2.lift rfl (fun A h => ⟨fun _ _ => trivial, by rw [e3]; exact h.2⟩) fun A h => ?_⟩
        exact ga_mk.2 (ga_form.2 (backA h _))
    | «forall» x f =>
      rcases pull_forall h with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact (IH f n lets g n' h' hp).imp_right (·.map (fun _ h => unA h) fun _ h => h)
      · have e1 := forallForm_inv F.hasPrime (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have e2 := forallForm_inv F.letArs (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have i := IH (forallForm x f) n lets g n' h' (e1.trans hp)
        have e3 := forallForm_inv lArs (fun _ _ _ => by simp only [lArs, aForm]) (fun _ _ _ => by simp only [lArs, aForm]) (fun _ _ => by simp only [lArs, aForm]) x f info
        rw [e2] at i; exact i.imp_right (·.map (fun A h => ⟨fun _ _ => trivial, by rw [e3]; exact h.2⟩) fun _ h => h)
    | flet e ty vars a b =>
      obtain ⟨la, a', n1, h1, hc⟩ := pull_flet h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      simp only [F.letArs, Form.letArs]
      have i1 := IH a n la a' n1 h1 hp.1
      rcases hc with ⟨-, lb, h2, rfl⟩ | ⟨-, hat, hse, -, -, -, hl, b1, lb, hb1, h2, rfl⟩
      · have i2 := IH b n1 lb g n' h2 hp.2
        have i0 : Ars [(e, vars.length)] n1 n1 [(⟨e, some ty, vars, a', a'⟩ : LetDef ν)] := ⟨le_rfl, by simp⟩
        refine ⟨i1.1.seq (L2 := (e, vars.length) :: F.letArs b) (l2 := ⟨e, some ty, vars, a', a'⟩ :: lb)
          (i0.seq i2.1 (fun d h => (List.mem_cons.1 h).imp_left (by simp [·])) (by simp) fun p h => List.mem_cons_of_mem _ h)
          (fun d h => List.mem_append.1 h) (fun p h => by simp [h]) fun p h => ?_, fun A hf hl => ?_⟩
        · rcases List.mem_cons.1 h with rfl | h <;> simp_all
        · have u := unA hf
          have a1 := i1.2 A u.2.1 fun d hd => hl d (by simp [hd])
          have a2 := i2.2 A u.2.2 fun d hd => hl d (by simp [hd])
          refine ⟨a2.1, fun d hd => ?_⟩
          simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with hd | rfl | hd
          exacts [a1.2 d hd, a1.1, a2.2 d hd]
      · obtain ⟨fa, ia⟩ := a'
        cases fa with
        | pred r0 us =>
          have hus : us.all Term.isAtom = true := hat
          have hux : ∀ x ∈ Term.fvList us, x ∈ vars.map (·.1) := by
            intro x hx
            simp only [setEq, Bool.and_eq_true] at hse
            exact isSub_mem hse.1 x (by
              rw [show fv (F.mk (.pred r0 us) ia : G ν) = setOfList (Term.fvList us) from rfl, mem_setOfList]; exact hx)
          obtain ⟨s1, s2, -, -⟩ := syn_formula hus hux ia b hb1 hp.2
          have i2 := IH b1 n1 lb g n' h2 s2
          rw [s1] at i2
          refine ⟨i1.1.seq i2.1 (fun d h => List.mem_append.1 h) (fun p h => by simp [h]) fun p h => by simp [h], fun A hf hl => ?_⟩
          have u := unA hf
          have a1 := i1.2 A u.2.1 fun d hd => hl d (List.mem_append_left _ hd)
          have a2 := i2.2 A (seA a1.1 b u.2.2 b1 hb1) fun d hd => hl d (List.mem_append_right _ hd)
          exact ⟨a2.1, fun d hd => (List.mem_append.1 hd).elim (a1.2 d) (a2.2 d)⟩
        | _ => simp [F.isAtomPred] at hat

/-- **A let that `pullLets` gives** is one of the formula, with as many parameters, or a made one; and what holds of the formula's names and
    of a use of the lets holds of the names in the results. -/
theorem pullRun_ars {f g : G ν} {lets : List (LetDef ν)} {n : ℕ} (h : (pullLets true [] f).run' n = .ok (lets, g))
    (hp : F.hasPrime f = false) : (∀ d ∈ lets, (d.name, d.args.length) ∈ F.letArs f ∨ ∃ n', Made n n' d.name) ∧ Uses f lets g := by
  obtain ⟨n', h'⟩ : ∃ n', PullOk (1000 + 16 * height f) [] f n lets g n' := by
    simp only [StateT.run', pullLets, Functor.map, Except.map] at h
    split at h
    · cases h
    · rename_i v hv
      obtain ⟨⟨l, g0⟩, n'⟩ := v
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨n', hv⟩
  exact ⟨fun d hd => ((pull_ars _ f n lets g n' h' hp).1.2 d hd).imp_right fun h => ⟨n', h⟩, (pull_ars _ f n lets g n' h' hp).2⟩

#print axioms pullRun_ars
end EnfflashVerified.Checks
