import Proof.New.LetOrder

/-! # `pullLets` keeps the lets' numbers of parameters (`pullRun_ars`): a let that it gives is one of the formula, with as many parameters,
or a made one -/
set_option linter.unusedSectionVars false
namespace EnfflashVerified.Checks
open Efc EnfflashVerified.Front LetOrder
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

def ArsAt (ν : Type) [VarLike ν] (k : ℕ) : Prop := ∀ (f : G ν) n lets g n', PullOk k [] f n lets g n' → F.hasPrime f = false →
  Ars (F.letArs f) n n' lets

theorem ars_list {k : ℕ} (IH : ArsAt ν k) {fs : List (G ν)} {n n' : ℕ} {lets : List (LetDef ν)} {fs' : List (G ν)}
    (h : PullList k [] fs n lets fs' n') : F.hasPrimeL fs = false → Ars (F.letArsL fs) n n' lets := by
  induction h with
  | nil n => exact fun _ => ⟨le_rfl, by simp⟩
  | @cons a cs n n1 n2 la lc a' cs' _ h2 ih =>
    intro hp
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    simp only [F.letArsL]
    exact (ih hp.2).seq (IH a n1 la a' n2 h2 hp.1) (fun d h => (List.mem_append.1 h).symm) (fun p h => List.mem_append_right _ h)
      fun p h => List.mem_append_left _ h

theorem pull_ars : ∀ k, ArsAt ν k
  | 0 => by
    intro f n lets g n' h
    simp [PullOk, pullLetsF, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  | k + 1 => by
    have IH := pull_ars k
    intro f n lets g n' h hp
    obtain ⟨form0, info⟩ := f
    have pair : ∀ {f f2 : G ν} {n1 n2 : ℕ} {l1 l2 : List (LetDef ν)} {g1 g2 : G ν}, PullOk k [] f n l1 g1 n1 → PullOk k [] f2 n1 l2 g2 n2 →
        F.hasPrime f = false → F.hasPrime f2 = false → Ars (F.letArs f ++ F.letArs f2) n n2 (l1 ++ l2) := fun h1 h2 p1 p2 =>
      (IH _ _ _ _ _ h1 p1).seq (IH _ _ _ _ _ h2 p2) (fun _ h => List.mem_append.1 h) (fun _ h => List.mem_append_left _ h)
        fun _ h => List.mem_append_right _ h
    cases form0 with
    | TT => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inl rfl) h; exact ⟨le_rfl, by simp⟩
    | FF => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inr (.inl rfl)) h; exact ⟨le_rfl, by simp⟩
    | eqConst t c => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inr (.inr ⟨t, c, rfl⟩)) h; exact ⟨le_rfl, by simp⟩
    | pred r ts => obtain ⟨rfl, rfl, rfl⟩ := pull_pred rfl h; exact ⟨le_rfl, by simp⟩
    | pred' _ _ _ => exact absurd hp (by simp [F.hasPrime, Form.hasPrime])
    | flet' _ _ _ _ _ => exact absurd hp (by simp [F.hasPrime, Form.hasPrime])
    | type f ty => exact IH f n lets g n' (pull_type h) hp
    | label s f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .label s x) (.inr (.inr (.inr (.inl ⟨s, fun _ => rfl⟩)))) h
      exact IH f n lets g' n' h' hp
    | neg f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .neg x) (.inr (.inr (.inr (.inr fun _ => rfl)))) h
      exact IH f n lets g' n' h' hp
    | next itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .next itv x) (.inl ⟨itv, fun _ => rfl⟩) h
      exact IH f n lets g' n' h' hp
    | eventually itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .eventually itv x) (.inr (.inl ⟨itv, fun _ => rfl⟩)) h
      exact IH f n lets g' n' h' hp
    | always itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .always itv x) (.inr (.inr (.inl ⟨itv, fun _ => rfl⟩))) h
      exact IH f n lets g' n' h' hp
    | prev itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .prev itv x) (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩) h
      exact (IH f n la f' n1 h1 hp).lift (by simp [own, stems]) rfl
    | once itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .once itv x) (.inr (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      exact (IH f n la f' n1 h1 hp).lift (by simp [own, stems]) rfl
    | historically itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .historically itv x) (.inr (.inr ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      exact (IH f n la f' n1 h1 hp).lift (by simp [own, stems]) rfl
    | agg y op t gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .agg y op t gs x) (.inl ⟨⟨y, op, t, gs, fun _ => rfl⟩, rfl⟩) h
      exact (IH f n la f' n1 h1 hp).lift (by simp [own, stems]) rfl
    | top ys op ts gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .top ys op ts gs x) (.inr ⟨⟨ys, op, ts, gs, fun _ => rfl⟩, rfl⟩) h
      exact (IH f n la f' n1 h1 hp).lift (by simp [own, stems]) rfl
    | imp s f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ := pull_binary (mk := fun x y => .imp s x y) (.inr ⟨s, fun _ _ => rfl⟩) h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      exact pair h1 h2 hp.1 hp.2
    | «until» s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ :=
        pull_binary (mk := fun x y => .until s itv x y) (.inl ⟨s, itv, fun _ _ => rfl⟩) h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      exact pair h1 h2 hp.1 hp.2
    | since s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, n2, h1, h2, -, rfl, rfl, rfl⟩ := pull_since h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      exact (pair h1 h2 hp.1 hp.2).lift (by simp [own, stems]) rfl
    | and s fs =>
      obtain ⟨fs', h1, rfl⟩ := pull_list (mk := fun s fs => .and s fs) (.inl fun _ _ => rfl) h
      exact ars_list IH h1 hp
    | or s fs =>
      obtain ⟨fs', h1, rfl⟩ := pull_list (mk := fun s fs => .or s fs) (.inr fun _ _ => rfl) h
      exact ars_list IH h1 hp
    | «exists» y f =>
      rcases pull_exists h with ⟨-, h'⟩ | ⟨-, lb, b', n1, h1, rfl, rfl, rfl⟩
      · exact IH f n lets g n' h' hp
      · have hne : (allExists (F.mk (.exists y f) info)).2 ≠ [] := by simp [allExists]
        have e1 := allExists_inv F.hasPrime (fun _ _ _ => rfl) _ hne
        have e2 := allExists_inv F.letArs (fun _ _ _ => rfl) _ hne
        have i := IH _ n lb b' n1 h1 (e1.trans hp)
        rw [e2] at i
        exact i.lift (by simp [own, stems]) rfl
    | «forall» x f =>
      rcases pull_forall h with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact IH f n lets g n' h' hp
      · have e1 := forallForm_inv F.hasPrime (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have e2 := forallForm_inv F.letArs (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have i := IH (forallForm x f) n lets g n' h' (e1.trans hp)
        rw [e2] at i; exact i
    | flet e ty vars a b =>
      obtain ⟨la, a', n1, h1, hc⟩ := pull_flet h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      simp only [F.letArs, Form.letArs]
      have i1 := IH a n la a' n1 h1 hp.1
      rcases hc with ⟨-, lb, h2, rfl⟩ | ⟨-, hat, hse, -, -, -, hl, b1, lb, hb1, h2, rfl⟩
      · have i2 := IH b n1 lb g n' h2 hp.2
        have i0 : Ars [(e, vars.length)] n1 n1 [(⟨e, some ty, vars, a', a'⟩ : LetDef ν)] := ⟨le_rfl, by simp⟩
        refine i1.seq (L2 := (e, vars.length) :: F.letArs b) (l2 := ⟨e, some ty, vars, a', a'⟩ :: lb)
          (i0.seq i2 (fun d h => (List.mem_cons.1 h).imp_left (by simp [·])) (by simp) fun p h => List.mem_cons_of_mem _ h)
          (fun d h => List.mem_append.1 h) (fun p h => by simp [h]) fun p h => ?_
        rcases List.mem_cons.1 h with rfl | h <;> simp_all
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
          exact i1.seq i2 (fun d h => List.mem_append.1 h) (fun p h => by simp [h]) fun p h => by simp [h]
        | _ => simp [F.isAtomPred] at hat

/-- **A let that `pullLets` gives** is one of the formula, with as many parameters, or a made one. -/
theorem pullRun_ars {f g : G ν} {lets : List (LetDef ν)} {n : ℕ} (h : (pullLets true [] f).run' n = .ok (lets, g))
    (hp : F.hasPrime f = false) : ∀ d ∈ lets, (d.name, d.args.length) ∈ F.letArs f ∨ ∃ n', Made n n' d.name := by
  obtain ⟨n', h'⟩ : ∃ n', PullOk (1000 + 16 * height f) [] f n lets g n' := by
    simp only [StateT.run', pullLets, Functor.map, Except.map] at h
    split at h
    · cases h
    · rename_i v hv
      obtain ⟨⟨l, g0⟩, n'⟩ := v
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨n', hv⟩
  exact fun d hd => ((pull_ars _ f n lets g n' h' hp).2 d hd).imp_right fun h => ⟨n', h⟩

#print axioms pullRun_ars
end EnfflashVerified.Checks
