/-
  **The lets that `pullLets` gives are in order** (`pull_inv`, `pullLets_scoped`): their names are pairwise distinct, and each
  let's body names only events and lets before it. So the check `letsScoped` passes.
-/
import Proof.Front.Inline
import Proof.New.FreshNames

namespace EnfflashVerified.LetOrder
open Efc EnfflashVerified.Front EnfflashVerified.FreshNames
open Efc.EF (startAt stems san)

variable {ν : Type} [VarLike ν]

/-! ### Made names -/

/-- What the names that `pullLets` makes begin with: not with `Held`, as the lets for deadlines do. -/
def own : List String := stems.filter (· != "Held")
theorem own_stems {s : String} (h : s ∈ own) : s ∈ stems := List.mem_of_mem_filter h
theorem own_held {s : String} (h : s ∈ own) : s ≠ "Held" := by simpa using (List.mem_filter.1 h).2

/-- A name that `pullLets` makes with its counter from `n` on and before `n'`. -/
def Made (n n' : ℕ) (s : String) : Prop := ∃ stem ∈ own, ∃ k, n ≤ k ∧ k < n' ∧ s = stem ++ toString k

theorem san_made {stem : String} (hs : stem ∈ stems) (k : ℕ) : san (stem ++ toString k) = stem ++ toString k := by
  unfold san
  rw [if_pos]
  rw [String.toList_append, List.all_append, Bool.and_eq_true]
  constructor
  · simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [show toString k = k.repr from rfl, Nat.toList_repr]
    refine List.all_eq_true.2 fun c hc => ?_
    have h : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    have h1 : c.toNat ≤ 57 := by
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    simp only [EF.plainChar, EF.isAlnum, Char.isAlphanum, h, Bool.or_true, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
    exact .inl (by omega)

theorem made_inj {a b : String} (ha : a ∈ stems) (hb : b ∈ stems) {j k : ℕ} (h : a ++ toString j = b ++ toString k) : j = k := by
  have h1 := madeNum_made (s := a ++ toString j) (e := "") ha (by simp [ends]) (by rw [san_made ha, String.append_empty])
  have h2 := madeNum_made (s := a ++ toString j) (e := "") hb (by simp [ends]) (by rw [san_made ha, h, String.append_empty])
  exact Option.some.inj (h1.symm.trans h2)

theorem Made.apart {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a) {s : String} (h1 : Made a b s) (h2 : Made c d s) : False := by
  obtain ⟨x, hx, j, hj, hj', rfl⟩ := h1
  obtain ⟨y, hy, k, hk, hk', e⟩ := h2
  have := made_inj (own_stems hx) (own_stems hy) e
  omega

theorem Made.mono {a b c d : ℕ} (h : c ≤ a) (h' : b ≤ d) {s : String} : Made a b s → Made c d s
  | ⟨x, hx, k, h1, h2, e⟩ => ⟨x, hx, k, h.trans h1, h2.trans_le h', e⟩

/-! ### The order of a list of lets -/

abbrev lnames (l : List (LetDef ν)) : List String := l.map (·.name)

/-- Each let's body names only names of `F` and lets before it. -/
def Reads : (String → Prop) → List (LetDef ν) → Prop
  | _, [] => True
  | F, d :: ds => (∀ x ∈ fNames d.body, F x) ∧ Reads (fun x => F x ∨ x = d.name) ds

theorem Reads.mono : ∀ {l : List (LetDef ν)} {F F' : String → Prop}, (∀ x, F x → F' x) → Reads F l → Reads F' l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨h1, h2⟩ => ⟨fun x hx => h x (h1 x hx), h2.mono fun x => Or.imp_left (h x)⟩

theorem Reads.append : ∀ {a b : List (LetDef ν)} {F : String → Prop}, Reads F a → Reads (fun x => F x ∨ x ∈ lnames a) b →
    Reads F (a ++ b)
  | [], _, _, _, h => h.mono fun x hx => hx.elim id fun h => by simp at h
  | d :: a, b, F, ⟨h1, h2⟩, h => ⟨h1, h2.append (h.mono fun x hx => by
      simp only [lnames, List.map_cons, List.mem_cons] at hx ⊢; tauto)⟩

/-- What a run of `pullLets` gives, for a formula with the free events `F` and the let names `L`; `G`: the names in the
    formula it leaves. -/
structure Inv (F L : List String) (n n' : ℕ) (lets : List (LetDef ν)) (G : List String) : Prop where
  le : n ≤ n'
  made : ∀ s ∈ lnames lets, s ∈ L ∨ Made n n' s
  nodup : (lnames lets).Nodup
  reads : Reads (· ∈ F) lets
  out : ∀ x ∈ G, x ∈ F ∨ x ∈ lnames lets

/-- No name that is still to be made is in `L`. -/
def Fresh (n : ℕ) (L : List String) : Prop := ∀ n' s, Made n n' s → s ∉ L

theorem Fresh.mono {n m : ℕ} {L L' : List String} (h : Fresh n L) (hn : n ≤ m) (hL : ∀ x ∈ L', x ∈ L) : Fresh m L' :=
  fun n' s hs hm => h n' s (hs.mono hn le_rfl) (hL s hm)

/-- Two runs, one list of lets after the other. -/
theorem Inv.seq {F F1 F2 L L1 L2 G G1 G2 : List String} {n n' a b c d : ℕ} {l1 l2 : List (LetDef ν)}
    (h1 : Inv F1 L1 a b l1 G1) (h2 : Inv F2 L2 c d l2 G2) (hf : Fresh n L)
    (hF1 : ∀ x ∈ F1, x ∈ F) (hF2 : ∀ x ∈ F2, x ∈ F ∨ x ∈ lnames l1)
    (hL1 : ∀ x ∈ L1, x ∈ L) (hL2 : ∀ x ∈ L2, x ∈ L) (hd : ∀ x ∈ L1, x ∉ L2)
    (hr : b ≤ c ∨ d ≤ a) (hn : n ≤ n') (ha : n ≤ a ∧ b ≤ n') (hc : n ≤ c ∧ d ≤ n')
    (hG : ∀ x ∈ G, x ∈ F ∨ x ∈ lnames l1 ∨ x ∈ lnames l2) : Inv F L n n' (l1 ++ l2) G where
  le := hn
  made s hs := by
    simp only [lnames, List.map_append, List.mem_append] at hs
    rcases hs with hs | hs
    · exact (h1.made s hs).imp (hL1 s) (·.mono ha.1 ha.2)
    · exact (h2.made s hs).imp (hL2 s) (·.mono hc.1 hc.2)
  nodup := by
    simp only [lnames, List.map_append]
    refine List.nodup_append.2 ⟨h1.nodup, h2.nodup, fun x hx y hy e => ?_⟩
    subst e
    rcases h1.made x hx with p | p <;> rcases h2.made x hy with q | q
    · exact hd x p q
    · exact hf _ x (q.mono hc.1 le_rfl) (hL1 x p)
    · exact hf _ x (p.mono ha.1 le_rfl) (hL2 x q)
    · exact p.apart hr q
  reads := (h1.reads.mono hF1).append (h2.reads.mono hF2)
  out x hx := by
    simp only [lnames, List.map_append, List.mem_append]; exact hG x hx

/-- One made let. -/
theorem inv_one {d : LetDef ν} {p : String} {k : ℕ} (hp : p ∈ own) (hd : d.name = p ++ toString k) :
    Inv (fNames d.body) [] k (k + 1) [d] [d.name] where
  le := Nat.le_succ k
  made s hs := by
    simp only [lnames, List.map_cons, List.map_nil, List.mem_singleton] at hs; subst hs
    exact .inr ⟨p, hp, k, le_rfl, Nat.lt_succ_self k, hd⟩
  nodup := by simp
  reads := ⟨fun _ h => h, trivial⟩
  out x hx := .inr (by simpa using hx)

/-- A run, and one made let that reads what the run leaves. -/
theorem Inv.lift {F L G : List String} {n n1 : ℕ} {la : List (LetDef ν)} (h : Inv F L n n1 la G) (hf : Fresh n L)
    {d : LetDef ν} {p : String} (hp : p ∈ own) (hd : d.name = p ++ toString n1) (hb : ∀ x ∈ fNames d.body, x ∈ G) :
    Inv F L n (n1 + 1) (la ++ [d]) [p ++ toString n1] :=
  h.seq (inv_one hp hd) hf (fun _ h => h) (fun x hx => h.out x (hb x hx)) (fun _ h => h) (by simp) (by simp) (.inl le_rfl)
    (h.le.trans (Nat.le_succ _)) ⟨le_rfl, Nat.le_succ _⟩ ⟨h.le, le_rfl⟩ (by simp [hd])

/-! ### The induction -/

variable [LawfulBEq ν]

/-- `pull_inv` for `k` nested calls. -/
def InvAt (ν : Type) [VarLike ν] (k : ℕ) : Prop := ∀ (f : G ν) n lets g n', PullOk k [] f n lets g n' → F.hasPrime f = false →
  (F.letNames f).Nodup → Fresh n (F.letNames f) → Inv (F.freeEv f) (F.letNames f) n n' lets (fNames g)

omit [LawfulBEq ν] in
theorem fNames_form (f : G ν) (i : Unit) : fNames (F.mk f.form i) = fNames f := by cases f; rfl

omit [LawfulBEq ν] in
theorem fNames_addBack (b : G ν) : ∀ (xs : List ν) (fs : List (G ν)), fNames (addBackExists b xs fs) = fNames b := by
  intro xs fs
  unfold addBackExists
  induction xs.zip fs with
  | nil => rfl
  | cons p l ih => simpa only [List.foldr_cons, fNames, formNames] using ih

theorem inv_pair {k : ℕ} (IH : InvAt ν k) {f f2 : G ν} {n n1 n2 : ℕ} {l1 l2 : List (LetDef ν)} {g1 g2 : G ν}
    (h1 : PullOk k [] f n l1 g1 n1) (h2 : PullOk k [] f2 n1 l2 g2 n2) (p1 : F.hasPrime f = false) (p2 : F.hasPrime f2 = false)
    (hn : (F.letNames f ++ F.letNames f2).Nodup) (hf : Fresh n (F.letNames f ++ F.letNames f2)) :
    Inv (F.freeEv f ++ F.freeEv f2) (F.letNames f ++ F.letNames f2) n n2 (l1 ++ l2) (fNames g1 ++ fNames g2) := by
  obtain ⟨d1, d2, d3⟩ := List.nodup_append.1 hn
  have i1 := IH f n l1 g1 n1 h1 p1 d1 (hf.mono le_rfl fun x h => List.mem_append_left _ h)
  have i2 := IH f2 n1 l2 g2 n2 h2 p2 d2 (hf.mono i1.le fun x h => List.mem_append_right _ h)
  refine i1.seq i2 hf (fun x h => List.mem_append_left _ h) (fun x h => .inl (List.mem_append_right _ h))
    (fun x h => List.mem_append_left _ h) (fun x h => List.mem_append_right _ h) (fun x h h' => d3 x h x h' rfl) (.inl le_rfl)
    (i1.le.trans i2.le) ⟨le_rfl, i2.le⟩ ⟨i1.le, le_rfl⟩ fun x hx => ?_
  have := i1.out x; have := i2.out x
  simp only [List.mem_append] at hx ⊢; tauto

theorem inv_list {k : ℕ} (IH : InvAt ν k) {fs : List (G ν)} {n n' : ℕ} {lets : List (LetDef ν)} {fs' : List (G ν)}
    (h : PullList k [] fs n lets fs' n') : F.hasPrimeL fs = false → (F.letNamesL fs).Nodup → Fresh n (F.letNamesL fs) →
    Inv (F.freeEvL fs) (F.letNamesL fs) n n' lets (fNamesL fs') := by
  induction h with
  | nil n => exact fun _ _ _ => ⟨le_rfl, by simp, by simp, trivial, by simp [fNamesL]⟩
  | @cons a cs n n1 n2 la lc a' cs' _ h2 ih =>
    intro hp hn hf
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    simp only [F.letNamesL] at hn hf ⊢
    obtain ⟨d1, d2, d3⟩ := List.nodup_append.1 hn
    have i1 := ih hp.2 d2 (hf.mono le_rfl fun x h => List.mem_append_right _ h)
    have i2 := IH a n1 la a' n2 h2 hp.1 d1 (hf.mono i1.le fun x h => List.mem_append_left _ h)
    simp only [F.freeEvL, fNamesL]
    refine i2.seq i1 hf (fun x h => List.mem_append_left _ h) (fun x h => .inl (List.mem_append_right _ h))
      (fun x h => List.mem_append_left _ h) (fun x h => List.mem_append_right _ h) (fun x h h' => d3 x h x h' rfl) (.inr le_rfl)
      (i1.le.trans i2.le) ⟨i1.le, le_rfl⟩ ⟨le_rfl, i2.le⟩ fun x hx => ?_
    have := i1.out x; have := i2.out x
    simp only [List.mem_append] at hx ⊢; tauto

/-- **The lets of `pullLetsF`**: distinct names, each reads only what is before it. -/
theorem pull_inv : ∀ k, InvAt ν k
  | 0 => by
    intro f n lets g n' h
    simp [PullOk, pullLetsF, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  | k + 1 => by
    have IH := pull_inv k
    intro f n lets g n' h hp hn hf
    obtain ⟨form0, info⟩ := f
    have atom : ∀ {G : List String}, (∀ x ∈ G, x ∈ F.freeEv (F.mk form0 info)) →
        Inv (ν := ν) (F.freeEv (F.mk form0 info)) (F.letNames (F.mk form0 info)) n n [] G := fun hG =>
      ⟨le_rfl, by simp, by simp, trivial, fun x hx => .inl (hG x hx)⟩
    cases form0 with
    | TT => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inl rfl) h; exact atom (by simp [fNames, formNames])
    | FF => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inr (.inl rfl)) h; exact atom (by simp [fNames, formNames])
    | eqConst t c => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inr (.inr ⟨t, c, rfl⟩)) h; exact atom (by simp [fNames, formNames])
    | pred r ts => obtain ⟨rfl, rfl, rfl⟩ := pull_pred rfl h; exact atom (by simp [fNames, formNames, F.freeEv, Form.freeEv])
    | pred' _ _ _ => exact absurd hp (by simp [F.hasPrime, Form.hasPrime])
    | flet' _ _ _ _ _ => exact absurd hp (by simp [F.hasPrime, Form.hasPrime])
    | type f ty => exact IH f n lets g n' (pull_type h) hp hn hf
    | label s f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .label s x) (.inr (.inr (.inr (.inl ⟨s, fun _ => rfl⟩)))) h
      exact IH f n lets g' n' h' hp hn hf
    | neg f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .neg x) (.inr (.inr (.inr (.inr fun _ => rfl)))) h
      exact IH f n lets g' n' h' hp hn hf
    | next itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .next itv x) (.inl ⟨itv, fun _ => rfl⟩) h
      exact IH f n lets g' n' h' hp hn hf
    | eventually itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .eventually itv x) (.inr (.inl ⟨itv, fun _ => rfl⟩)) h
      exact IH f n lets g' n' h' hp hn hf
    | always itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .always itv x) (.inr (.inr (.inl ⟨itv, fun _ => rfl⟩))) h
      exact IH f n lets g' n' h' hp hn hf
    | prev itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .prev itv x) (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩) h
      exact (IH f n la f' n1 h1 hp hn hf).lift hf (by simp [own, stems]) rfl fun _ h => h
    | once itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .once itv x) (.inr (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      exact (IH f n la f' n1 h1 hp hn hf).lift hf (by simp [own, stems]) rfl fun _ h => h
    | historically itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .historically itv x) (.inr (.inr ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      exact (IH f n la f' n1 h1 hp hn hf).lift hf (by simp [own, stems]) rfl fun _ h => h
    | agg y op t gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .agg y op t gs x) (.inl ⟨⟨y, op, t, gs, fun _ => rfl⟩, rfl⟩) h
      exact (IH f n la f' n1 h1 hp hn hf).lift hf (by simp [own, stems]) rfl fun _ h => h
    | top ys op ts gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .top ys op ts gs x) (.inr ⟨⟨ys, op, ts, gs, fun _ => rfl⟩, rfl⟩) h
      exact (IH f n la f' n1 h1 hp hn hf).lift hf (by simp [own, stems]) rfl fun _ h => h
    | imp s f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ := pull_binary (mk := fun x y => .imp s x y) (.inr ⟨s, fun _ _ => rfl⟩) h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      exact inv_pair IH h1 h2 hp.1 hp.2 hn hf
    | «until» s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ :=
        pull_binary (mk := fun x y => .until s itv x y) (.inl ⟨s, itv, fun _ _ => rfl⟩) h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      exact inv_pair IH h1 h2 hp.1 hp.2 hn hf
    | since s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, n2, h1, h2, -, rfl, rfl, rfl⟩ := pull_since h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      exact (inv_pair IH h1 h2 hp.1 hp.2 hn hf).lift hf (by simp [own, stems]) rfl fun _ h => h
    | and s fs =>
      obtain ⟨fs', h1, rfl⟩ := pull_list (mk := fun s fs => .and s fs) (.inl fun _ _ => rfl) h
      exact inv_list IH h1 hp hn hf
    | or s fs =>
      obtain ⟨fs', h1, rfl⟩ := pull_list (mk := fun s fs => .or s fs) (.inr fun _ _ => rfl) h
      exact inv_list IH h1 hp hn hf
    | «exists» y f =>
      rcases pull_exists h with ⟨-, h'⟩ | ⟨-, lb, b', n1, h1, rfl, rfl, rfl⟩
      · exact IH f n lets g n' h' hp hn hf
      · have hne : (allExists (F.mk (.exists y f) info)).2 ≠ [] := by simp [allExists]
        have e1 := allExists_inv F.hasPrime (fun _ _ _ => rfl) _ hne
        have e2 := allExists_inv F.letNames (fun _ _ _ => rfl) _ hne
        have e3 := allExists_inv F.freeEv (fun _ _ _ => rfl) _ hne
        have i := IH _ n lb b' n1 h1 (e1.trans hp) (by rw [e2]; exact hn) (by rw [e2]; exact hf)
        rw [e2, e3] at i
        refine i.lift hf (by simp [own, stems]) rfl fun x hx => ?_
        have hx' : x ∈ fNames (addBackExists b' (allExists (F.mk (.exists y f) info)).1 (allExists (F.mk (.exists y f) info)).2) :=
          (fNames_form (ν := ν) _ b'.info) ▸ hx
        rwa [fNames_addBack] at hx'
    | «forall» x f =>
      rcases pull_forall h with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact IH f n lets g n' h' hp hn hf
      · have e1 := forallForm_inv F.hasPrime (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have e2 := forallForm_inv F.letNames (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have e3 := forallForm_inv F.freeEv (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
        have i := IH (forallForm x f) n lets g n' h' (e1.trans hp) (by rw [e2]; exact hn) (by rw [e2]; exact hf)
        rw [e2, e3] at i; exact i
    | flet e ty vars a b =>
      obtain ⟨la, a', n1, h1, hc⟩ := pull_flet h
      simp only [F.hasPrime, Form.hasPrime, Bool.or_eq_false_iff] at hp
      simp only [F.letNames, Form.letNames, List.nodup_cons, List.mem_append, not_or] at hn hf ⊢
      obtain ⟨⟨hea, heb⟩, hn⟩ := hn
      obtain ⟨d1, d2, d3⟩ := List.nodup_append.1 hn
      have i1 := IH a n la a' n1 h1 hp.1 d1 (hf.mono le_rfl fun x h => by simp [h])
      simp only [F.freeEv, Form.freeEv]
      rcases hc with ⟨-, lb, h2, rfl⟩ | ⟨-, hat, hse, -, -, -, hl, b1, lb, hb1, h2, rfl⟩
      · have i2 := IH b n1 lb g n' h2 hp.2 d2 (hf.mono i1.le fun x h => by simp [h])
        have i0 : Inv (fNames a') [e] n1 n1 [(⟨e, some ty, vars, a', a'⟩ : LetDef ν)] [e] :=
          ⟨le_rfl, by simp, by simp, ⟨fun _ h => h, trivial⟩, by simp⟩
        have i3 := i1.seq (F := F.freeEv a) (L := e :: F.letNames a) (n := n) (n' := n1) (G := e :: fNames a') i0
          (hf.mono le_rfl fun x h => by simp only [List.mem_cons, List.mem_append] at h ⊢; tauto) (fun _ h => h) i1.out (by simp +contextual) (by simp)
          (fun x h h' => hea (by simp at h'; exact h' ▸ h)) (.inl le_rfl) i1.le ⟨le_rfl, le_rfl⟩ ⟨i1.le, le_rfl⟩
          (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [.inr (.inr (by simp)), (i1.out x hx).imp_right .inl])
        rw [List.append_cons]
        refine i3.seq i2 hf (fun x h => by simp [h]) (fun x h => ?_) (fun x h => by simp only [List.mem_cons, List.mem_append] at h ⊢; tauto)
          (fun x h => by simp [h]) (fun x h h' => ?_) (.inl le_rfl) (i1.le.trans i2.le) ⟨le_rfl, i2.le⟩ ⟨i1.le, le_rfl⟩ fun x hx => ?_
        · by_cases he : x = e
          · exact .inr (by simp [he])
          · exact .inl (by simp [h, he])
        · rcases List.mem_cons.1 h with rfl | h
          exacts [heb h', d3 x h x h' rfl]
        · rcases i2.out x hx with h | h
          · by_cases he : x = e
            · exact .inr (.inl (by simp [he]))
            · exact .inl (by simp [h, he])
          · exact .inr (.inr h)
      · -- the let inlined
        obtain ⟨fa, ia⟩ := a'
        cases fa with
        | pred r0 us =>
          have hus : us.all Term.isAtom = true := hat
          have hux : ∀ x ∈ Term.fvList us, x ∈ vars.map (·.1) := by
            intro x hx
            simp only [setEq, Bool.and_eq_true] at hse
            exact isSub_mem hse.1 x (by
              rw [show fv (F.mk (.pred r0 us) ia : G ν) = setOfList (Term.fvList us) from rfl, mem_setOfList]; exact hx)
          obtain ⟨s1, s2, s3, -⟩ := syn_formula hus hux ia b hb1 hp.2
          have s1' : F.letNames b1 = F.letNames b := by rw [letNames_eq, letNames_eq]; simp only [lnm, s1]
          have i2 := IH b1 n1 lb g n' h2 s2 (s1' ▸ d2) (hf.mono i1.le fun x h => by rw [s1'] at h; simp [h])
          rw [s1'] at i2
          have hr : ∀ x ∈ F.freeEv b1, x ∈ F.freeEv a ++ (F.freeEv b).filter (· != e) ∨ x ∈ lnames la := fun x hx => by
            rcases s3 x hx with ⟨h, he⟩ | rfl
            · exact .inl (by simp [h, he])
            · exact (i1.out x (by simp [fNames, formNames])).imp_left (List.mem_append_left _)
          refine i1.seq i2 hf (fun x h => List.mem_append_left _ h) hr (fun x h => by simp [h]) (fun x h => by simp [h])
            (fun x h h' => d3 x h x h' rfl) (.inl le_rfl) (i1.le.trans i2.le) ⟨le_rfl, i2.le⟩ ⟨i1.le, le_rfl⟩ fun x hx => ?_
          rcases i2.out x hx with h | h
          exacts [(hr x h).imp_right .inl, .inr (.inr h)]
        | _ => simp [F.isAtomPred] at hat

/-! ### The result -/

/-- The names from `startAt used` on are not in `used`. -/
theorem fresh_startAt (used : List String) : Fresh (startAt used) used := by
  rintro n' s ⟨stem, hs, k, hk, -, rfl⟩ h
  exact startAt_fresh (e := "") (own_stems hs) hk (by simp [ends]) h (by rw [san_made (own_stems hs), String.append_empty])

theorem scoped_of : ∀ {l : List (LetDef TVar)} {F : String → Prop}, Reads F l → (lnames l).Nodup → (∀ s ∈ lnames l, ¬ F s) →
    letsScoped l = true
  | [], _, _, _, _ => rfl
  | d :: ds, F, ⟨h1, h2⟩, hn, hF => by
    simp only [lnames, List.map_cons, List.nodup_cons] at hn hF
    rw [letsScoped, Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 fun e he => ?_, scoped_of h2 hn.2 fun s hs h => ?_⟩
    · simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      exact fun h => hF e.name (List.mem_map_of_mem (f := (·.name)) he) (h1 _ h)
    · rcases h with h | rfl
      exacts [hF s (List.mem_cons_of_mem _ hs) h, hn.1 hs]

/-- **The lets of `pullLets` are in order**, for a formula without `pred'` and `flet'` whose let names are pairwise distinct
    if no let has the name of a free event (`pullChecks`): each let's body names neither itself nor a later let. `used`: names that the made
    names avoid, among them those of the formula. -/
theorem pullLets_scoped {f g : G TVar} {lets : List (LetDef TVar)} {used : List String}
    (h : (pullLets true [] f).run' (startAt used) = .ok (lets, g)) (hp : F.hasPrime f = false) (hn : (F.letNames f).Nodup)
    (hd : ∀ d ∈ lets, d.name ∉ F.freeEv f) (hL : ∀ x ∈ F.letNames f, x ∈ used) :
    letsScoped lets = true ∧ (lnames lets).Nodup ∧
      ∀ s ∈ lnames lets, s ∈ F.letNames f ∨ ∃ n, Made (startAt used) n s := by
  obtain ⟨n', h'⟩ : ∃ n', PullOk (1000 + 16 * height f) [] f (startAt used) lets g n' := by
    simp only [StateT.run', pullLets, Functor.map, Except.map] at h
    split at h
    · cases h
    · rename_i v hv
      obtain ⟨⟨l, g0⟩, n'⟩ := v
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨n', hv⟩
  have hf := fresh_startAt used
  have i := pull_inv _ f _ lets g n' h' hp hn (hf.mono le_rfl hL)
  exact ⟨scoped_of i.reads i.nodup fun s hs h => let ⟨d, h1, h2⟩ := List.mem_map.1 hs; hd d h1 (h2 ▸ h), i.nodup,
    fun s hs => (i.made s hs).imp_right fun m => ⟨n', m⟩⟩

section
variable {ν : Type}

mutual
theorem letNames_fNames : ∀ f : F ν Unit, ∀ x ∈ F.letNames f, x ∈ fNames f
  | .mk f _ => letNames_form f
theorem letNames_form : ∀ f : Form ν Unit, ∀ x ∈ Form.letNames f, x ∈ formNames f
  | .TT | .FF | .eqConst .. | .pred .. => by simp [Form.letNames]
  | .pred' _ _ f => fun x h => List.mem_cons_of_mem _ (letNames_fNames f x h)
  | .flet _ _ _ f g | .flet' _ _ _ f g => fun x h => by
    have := letNames_fNames f x; have := letNames_fNames g x
    simp only [Form.letNames, formNames, List.mem_cons, List.mem_append] at h ⊢; tauto
  | .imp _ f g | .since _ _ f g | .until _ _ f g => fun x h => by
    have := letNames_fNames f x; have := letNames_fNames g x
    simp only [Form.letNames, formNames, List.mem_append] at h ⊢; tauto
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => letNames_fNames f
  | .and _ fs | .or _ fs => letNames_list fs
theorem letNames_list : ∀ fs : List (F ν Unit), ∀ x ∈ F.letNamesL fs, x ∈ fNamesL fs
  | [] => by simp [F.letNamesL]
  | f :: fs => fun x h => by
    have := letNames_fNames f x; have := letNames_list fs x
    simp only [F.letNamesL, fNamesL, List.mem_append] at h ⊢; tauto
end

mutual
theorem freeEv_fNames : ∀ f : F ν Unit, ∀ x ∈ F.freeEv f, x ∈ fNames f
  | .mk f _ => freeEv_form f
theorem freeEv_form : ∀ f : Form ν Unit, ∀ x ∈ Form.freeEv f, x ∈ formNames f
  | .TT | .FF | .eqConst .. => by simp [Form.freeEv]
  | .pred _ _ => fun _ h => h
  | .pred' _ _ f => fun x h => by
    have := freeEv_fNames f x
    simp only [Form.freeEv, formNames, List.mem_cons] at h ⊢; tauto
  | .flet _ _ _ f g | .flet' _ _ _ f g => fun x h => by
    have := freeEv_fNames f x; have := freeEv_fNames g x
    simp only [Form.freeEv, formNames, List.mem_cons, List.mem_append, List.mem_filter] at h ⊢; tauto
  | .imp _ f g | .since _ _ f g | .until _ _ f g => fun x h => by
    have := freeEv_fNames f x; have := freeEv_fNames g x
    simp only [Form.freeEv, formNames, List.mem_append] at h ⊢; tauto
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => freeEv_fNames f
  | .and _ fs | .or _ fs => freeEv_list fs
theorem freeEv_list : ∀ fs : List (F ν Unit), ∀ x ∈ F.freeEvL fs, x ∈ fNamesL fs
  | [] => by simp [F.freeEvL]
  | f :: fs => fun x h => by
    have := freeEv_fNames f x; have := freeEv_list fs x
    simp only [F.freeEvL, fNamesL, List.mem_append] at h ⊢; tauto
end
end

/-- `pullLets_scoped` for `pullLetsRun`, if its run with `sub` succeeds (`pullChecks` asks for that). -/
theorem pullLetsRun_scoped {f g : G TVar} {lets : List (LetDef TVar)} {evs : List String}
    (h : pullLetsRun evs f = .ok (lets, g)) (hs : ∃ r, (pullLets true [] f).run' (startAt (evs ++ fNames f)) = .ok r)
    (hp : F.hasPrime f = false) (hn : (F.letNames f).Nodup) (hd : ∀ d ∈ lets, d.name ∉ F.freeEv f) :
    letsScoped lets = true ∧ (lnames lets).Nodup ∧
      ∀ s ∈ lnames lets, s ∈ F.letNames f ∨ ∃ n, Made (startAt (evs ++ fNames f)) n s := by
  obtain ⟨r, hr⟩ := hs
  simp only [pullLetsRun, hr, Except.ok.injEq] at h; subst h
  exact pullLets_scoped hr hp hn hd fun x hx => List.mem_append_right _ (letNames_fNames f x hx)

end EnfflashVerified.LetOrder

#print axioms EnfflashVerified.LetOrder.pullLetsRun_scoped
#print axioms EnfflashVerified.LetOrder.pullLets_scoped
