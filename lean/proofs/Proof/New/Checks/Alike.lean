import Proof.New.Checks.OwnVars
import Proof.FrontLink

/-! **`convertVars` always gives an α-equivalent formula** (`convert_alpha`): for a formula whose `LET` definitions have no other free
variables than their parameters, which are different, `convertVars` succeeds, and the compiler's check `F.alpha` accepts its result. -/

namespace EnfflashVerified.Alike
open Efc FrontNames Front OwnVars

set_option linter.unusedSectionVars false

/-! ### The made names -/

/-- The name with number `k` made from `a`. -/
def nm (a : String) (k : Nat) : String := if EF.ownVar a then s!"{"_" ++ a}.{k}_" else s!"{a}.{k}"

theorem last_sep : ∀ {l l' d d' : List Char}, '.' ∉ d → '.' ∉ d' → l ++ '.' :: d = l' ++ '.' :: d' → l = l' ∧ d = d'
  | [], [], _, _, _, _, h => by simpa using h
  | [], b :: l', d, d', h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ by simp) h1
  | a :: l, [], d, d', _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ by simp) h2
  | a :: l, b :: l', d, d', h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e, e'⟩ := last_sep h1 h2 h.2
    exact ⟨by rw [h.1, e], e'⟩

theorem digits (k : Nat) : ∀ c ∈ (toString k).toList, c.isDigit = true := by
  intro c hc
  rw [show (toString k).toList = Nat.toDigits 10 k by simp [ToString.toString, Nat.repr]] at hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem no_dot (k : Nat) : '.' ∉ (toString k).toList := fun h => absurd (digits k _ h) (by decide)

theorem nm_own {a : String} (h : EF.ownVar a = true) (k : Nat) : (nm a k).toList = ('_' :: a.toList) ++ '.' :: ((toString k).toList ++ ['_']) := by
  unfold nm
  rw [if_pos h, show s!"{"_" ++ a}.{k}_" = s!"{"_" ++ a}.{k}" ++ "_" from rfl, String.toList_append, num_list, String.toList_append]
  simp

theorem nm_other {a : String} (h : ¬ EF.ownVar a = true) (k : Nat) : (nm a k).toList = a.toList ++ '.' :: (toString k).toList := by
  unfold nm; rw [if_neg h, num_list]

theorem no_dot' (k : Nat) : '.' ∉ (toString k).toList ++ ['_'] := by
  rw [List.mem_append]; exact fun h => h.elim (no_dot k) (by decide)

theorem nm_inj {a c : String} {k j : Nat} (h : nm a k = nm c j) : a = c ∧ k = j := by
  have h := congrArg String.toList h
  have num : (toString k).toList = (toString j).toList → k = j := fun e => by
    have e := String.toList_inj.1 e
    exact Nat.repr_inj.1 e
  by_cases ha : EF.ownVar a = true <;> by_cases hc : EF.ownVar c = true
  · rw [nm_own ha, nm_own hc] at h
    obtain ⟨h1, h2⟩ := last_sep (no_dot' k) (no_dot' j) h
    exact ⟨String.toList_inj.1 (List.cons.inj h1).2, num (List.append_cancel_right h2)⟩
  · rw [nm_own ha, nm_other hc] at h
    obtain ⟨-, h2⟩ := last_sep (no_dot' k) (no_dot j) h
    exact absurd (digits j '_' (h2 ▸ by simp)) (by decide)
  · rw [nm_other ha, nm_own hc] at h
    obtain ⟨-, h2⟩ := last_sep (no_dot k) (no_dot' j) h
    exact absurd (digits k '_' (h2 ▸ by simp)) (by decide)
  · rw [nm_other ha, nm_other hc] at h
    obtain ⟨h1, h2⟩ := last_sep (no_dot k) (no_dot j) h
    exact ⟨String.toList_inj.1 h1, num h2⟩

/-- `b` is a name for `a`: `a` itself, or a made one that the formula (`U`) does not have. -/
def N (U : List String) (a b : String) : Prop := b = a ∨ ∃ k, b = nm a k ∧ b ∉ U

theorem N.inj {U : List String} {a c b : String} (ha : a ∈ U) (hc : c ∈ U) (h : N U a b) (h' : N U c b) : a = c := by
  rcases h with rfl | ⟨k, e, hn⟩ <;> rcases h' with e' | ⟨j, e', hn'⟩
  · exact e'
  · exact absurd ha hn'
  · exact absurd (e' ▸ hc) hn
  · exact (nm_inj (e.symm.trans e')).1

/-- Among enough numbers, one is not taken. -/
theorem free_num (U : List String) (a : String) (k : Nat) :
    ∃ n, (((List.range (U.length + 2)).map (k + 1 + ·)).find? (fun n => !U.contains (nm a n))) = some n ∧ nm a n ∉ U := by
  cases h : ((List.range (U.length + 2)).map (k + 1 + ·)).find? (fun n => !U.contains (nm a n)) with
  | some n => exact ⟨n, rfl, by have := List.find?_some h; simpa using this⟩
  | none =>
    exfalso
    rw [List.find?_eq_none] at h
    have hs : ((List.range (U.length + 2)).map (k + 1 + ·)).map (nm a) ⊆ U := fun s hs => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hs
      simpa using h n hn
    have hn : (((List.range (U.length + 2)).map (k + 1 + ·)).map (nm a)).Nodup := by
      refine List.Nodup.map (fun x y e => (nm_inj e).2) (List.Nodup.map (fun x y e => ?_) List.nodup_range)
      exact Nat.add_left_cancel e
    have := (hn.subperm hs).length_le
    simp at this

/-! ### `vrel` for a list of pairs -/

theorem vrel_map {r : String → String} : ∀ (l : List String) {s : String}, s ∈ l → (∀ c ∈ l, r c = r s → c = s) →
    vrel (l.map fun c => (c, r c)) s (r s) = true
  | c :: l, s, hs, h => by
    simp only [List.map_cons, vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
    by_cases e : s = c
    · exact .inl ⟨e, e ▸ rfl⟩
    · exact .inr ⟨⟨e, fun e' => e (h c List.mem_cons_self e'.symm).symm⟩,
        vrel_map l ((List.mem_cons.1 hs).resolve_left e) fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

theorem zip_map {α β : Type} (r : α → β) : ∀ l : List α, l.zip (l.map r) = l.map fun c => (c, r c)
  | [] => rfl
  | a :: l => by simp [zip_map r l]

theorem nodupB_of {α : Type} [VarLike α] [LawfulBEq α] : ∀ {l : List α}, l.Nodup → nodupB l = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.nodup_cons] at h
    simp [nodupB, h.1, nodupB_of h.2]

theorem nodup_uniqB {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, (uniqB l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [uniqB, List.nodup_cons]
    exact ⟨by simp, (nodup_uniqB l).filter _⟩

theorem mem_uniqB' {α : Type} [BEq α] [LawfulBEq α] {x : α} : ∀ {l : List α}, x ∈ uniqB l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: l => by
    rw [uniqB, List.mem_cons, List.mem_filter, mem_uniqB' (l := l), List.mem_cons]
    by_cases e : x = a <;> simp [e]

theorem pairs_map (env : List (String × String)) (r : String → String) : ∀ (l : List String), (∀ s ∈ l, vrel env s (r s) = true) →
    pairsRel env l (l.map r) = true := by
  intro l h
  simp only [pairsRel, List.length_map, beq_self_eq_true, Bool.true_and, zip_map, List.all_map, List.all_eq_true]
  exact h

/-! ### What the renaming does with the variables of a formula -/

/-- For a formula and its renamed copy with the free variables `fa`, `fb` and all variables `va`, `vb`: the variables at the same places
    belong together, and the renaming of the free ones is `r`. -/
structure Rel (U : List String) (r : String → String) (fa va fb vb : List String) : Prop where
  two : List.Forall₂ (N U) va vb
  cov : ∀ s ∈ fa, (s, r s) ∈ va.zip vb
  free : ∀ t, t ∈ fb ↔ ∃ s ∈ fa, t = r s

variable {U : List String} {r : String → String}

theorem Rel.sub {fa va fb vb} (h : Rel U r fa va fb vb) {s} (hs : s ∈ fa) : s ∈ va := (List.of_mem_zip (h.cov s hs)).1

theorem Rel.congr {r'} {fa va fb vb fa' fb'} (h : Rel U r fa va fb vb) (ha : ∀ s, s ∈ fa' ↔ s ∈ fa) (hb : ∀ s, s ∈ fb' ↔ s ∈ fb)
    (hr : ∀ s ∈ fa, r' s = r s) : Rel U r' fa' va fb' vb :=
  ⟨h.two, fun s hs => by have hs := (ha s).1 hs; rw [hr s hs]; exact h.cov s hs, fun t => by
    rw [hb, h.free]
    exact ⟨fun ⟨s, hs, e⟩ => ⟨s, (ha s).2 hs, by rw [hr s hs]; exact e⟩, fun ⟨s, hs, e⟩ => ⟨s, (ha s).1 hs, by rw [← hr s ((ha s).1 hs)]; exact e⟩⟩⟩

theorem Rel.join {fa va fb vb fa' va' fb' vb' FA FB} (h : Rel U r fa va fb vb) (h' : Rel U r fa' va' fb' vb')
    (ha : ∀ s, s ∈ FA ↔ s ∈ fa ∨ s ∈ fa') (hb : ∀ s, s ∈ FB ↔ s ∈ fb ∨ s ∈ fb') : Rel U r FA (va ++ va') FB (vb ++ vb') :=
  ⟨List.rel_append h.two h'.two, fun s hs => by
    rw [List.zip_append h.two.length_eq, List.mem_append]
    exact ((ha s).1 hs).imp (h.cov s) (h'.cov s), fun t => by
    rw [hb, h.free, h'.free]
    constructor
    · rintro (⟨s, hs, e⟩ | ⟨s, hs, e⟩)
      · exact ⟨s, (ha s).2 (.inl hs), e⟩
      · exact ⟨s, (ha s).2 (.inr hs), e⟩
    · rintro ⟨s, hs, e⟩
      exact ((ha s).1 hs).imp (⟨s, ·, e⟩) (⟨s, ·, e⟩)⟩

theorem Rel.none {va vb} (h : List.Forall₂ (N U) va vb) : Rel U r [] va [] vb := ⟨h, by simp, by simp⟩

theorem Rel.map (hr : ∀ s, N U s (r s)) (l : List String) : Rel U r l l (l.map r) (l.map r) :=
  ⟨by rw [List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun s _ => hr s, fun s hs => by
    rw [zip_map]; exact List.mem_map_of_mem hs, fun t => by simp [eq_comm]⟩

/-- A quantifier. -/
theorem Rel.bind {r' : String → String} {fa va fb vb x x'} (h : Rel U r' fa va fb vb) (hU : ∀ s ∈ va, s ∈ U) (hx : x ∈ U)
    (hn : N U x x') (hr : ∀ s, N U s (r s)) (h1 : r' x = x') (h2 : ∀ s, s ≠ x → r' s = r s) :
    Rel U r (fa.filter (· != x)) (x :: va) (fb.filter (· != x')) (x' :: vb) := by
  refine ⟨.cons hn h.two, fun s hs => ?_, fun t => ?_⟩
  · simp only [List.mem_filter, bne_iff_ne, ne_eq] at hs
    rw [List.zip_cons_cons, ← h2 s hs.2]; exact List.mem_cons_of_mem _ (h.cov s hs.1)
  · simp only [List.mem_filter, bne_iff_ne, ne_eq, h.free]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, ht⟩
      have hne : s ≠ x := fun e => ht (by rw [e, h1])
      exact ⟨s, ⟨hs, hne⟩, h2 s hne⟩
    · rintro ⟨s, ⟨hs, hne⟩, rfl⟩
      exact ⟨⟨s, hs, (h2 s hne).symm⟩, fun e => hne (N.inj (hU s (h.sub hs)) hx (hr s) (e ▸ hn))⟩

/-- The environment for a body whose free variables are `fa`. -/
theorem vrel_bind {r' : String → String} {env : List (String × String)} {fa : List String} {x x'} (hU : ∀ s ∈ fa, s ∈ U) (hx : x ∈ U)
    (hn : N U x x') (hr : ∀ s, N U s (r s)) (h1 : r' x = x') (h2 : ∀ s, s ≠ x → r' s = r s)
    (h : ∀ s ∈ fa.filter (· != x), vrel env s (r s) = true) : ∀ s ∈ fa, vrel ((x, x') :: env) s (r' s) = true := by
  intro s hs
  simp only [vrel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  by_cases e : s = x
  · exact .inl ⟨e, e ▸ h1⟩
  · rw [h2 s e]
    exact .inr ⟨⟨e, fun e' => e (N.inj (hU s hs) hx (hr s) (e' ▸ hn))⟩, h s (by simp [hs, e])⟩

/-- **The scope of an aggregation**: each free variable with its new name. -/
theorem scope_ok {gs gs' : List String} {ts ts' : List (Term String)} {f f' : F String Unit}
    (h : Rel U r (gs ++ Term.fvList ts ++ fv f) (gs ++ Term.allVarsL ts ++ F.allVars f) (gs' ++ Term.fvList ts' ++ fv f')
      (gs' ++ Term.allVarsL ts' ++ F.allVars f')) (hU : ∀ s ∈ gs ++ Term.allVarsL ts ++ F.allVars f, s ∈ U) (hr : ∀ s, N U s (r s)) :
    ∃ l : List String, l.Nodup ∧ aggScope ts gs f ts' gs' f' = l.map (fun s => (s, r s)) ∧ (∀ s, s ∈ l ↔ s ∈ gs ++ Term.fvList ts ++ fv f) ∧
      (l.map r).Nodup := by
  generalize hFA : gs ++ Term.fvList ts ++ fv f = FA at h
  generalize hFB : gs' ++ Term.fvList ts' ++ fv f' = FB at h
  have hp : ∀ p ∈ aggScope ts gs f ts' gs' f', p.2 = r p.1 ∧ p.1 ∈ FA := by
    intro p hp
    have hp := mem_uniqB'.1 hp
    rw [hFA, hFB, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem] at hp
    obtain ⟨c, hc, e⟩ := (h.free _).1 hp.2.2
    have hn : N U p.1 p.2 := (List.forall₂_iff_zip.1 h.two).2 hp.1
    have := N.inj (hU _ (List.of_mem_zip hp.1).1) (hU _ (h.sub hc)) hn (e ▸ hr c)
    exact ⟨by rw [this]; exact e, hp.2.1⟩
  have hm : aggScope ts gs f ts' gs' f' = ((aggScope ts gs f ts' gs' f').map (·.1)).map (fun s => (s, r s)) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id (aggScope ts gs f ts' gs' f')]
    exact List.map_congr_left fun p h => Prod.ext rfl (hp p h).1
  have hnd : ((aggScope ts gs f ts' gs' f').map (·.1)).Nodup :=
    List.Nodup.map_on (fun p h q h' e => Prod.ext e (by rw [(hp p h).1, (hp q h').1, e])) (nodup_uniqB _)
  have hmem : ∀ s, s ∈ (aggScope ts gs f ts' gs' f').map (·.1) ↔ s ∈ FA := fun s => by
    constructor
    · intro hs; obtain ⟨p, h, rfl⟩ := List.mem_map.1 hs; exact (hp p h).2
    · intro hs
      refine List.mem_map.2 ⟨(s, r s), mem_uniqB'.2 ?_, rfl⟩
      rw [hFA, hFB, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem]
      exact ⟨h.cov s hs, hs, (h.free _).2 ⟨s, hs, rfl⟩⟩
  refine ⟨_, hnd, hm, hmem, List.Nodup.map_on (fun a ha b hb e => ?_) hnd⟩
  exact N.inj (hU _ (h.sub ((hmem a).1 ha))) (hU _ (h.sub ((hmem b).1 hb))) (hr a) (e ▸ hr b)

/-! ### Terms -/

mutual
theorem term_ok {ν : Type} [VarLike ν] {v : VMap ν (Term ν)} {env : List (String × String)} (hv : ∀ x t, v.find x = some t → ∃ z, t = .var z) :
    ∀ t : Term ν, (∀ x ∈ Term.allVars t, VarLike.ident x ∈ Term.allVars (Term.mapV VarLike.ident t) →
      VarLike.ident ((match v.find x with | some (.var z) => z | _ => x)) = r (VarLike.ident x)) →
      (∀ s ∈ Term.allVars (Term.mapV VarLike.ident t), vrel env s (r s) = true) →
      Term.alpha env (Term.mapV VarLike.ident t) (Term.mapV VarLike.ident (t.subst v)) = true ∧
      Term.allVars (Term.mapV VarLike.ident (t.subst v)) = (Term.allVars (Term.mapV VarLike.ident t)).map r
  | .const (.int _), _, _ | .const (.str _), _, _ | .const (.float _), _, _ => by
    simp [Term.subst, Term.mapV, Term.alpha, Term.allVars, Dom.same]
  | .var x, h, he => by
    have e := h x (by simp [Term.allVars]) (by simp [Term.allVars, Term.mapV])
    have he := he (VarLike.ident x) (by simp [Term.allVars, Term.mapV])
    rw [Term.subst]
    cases hf : v.find x with
    | none => rw [hf] at e; simp only [Option.getD_none, Term.mapV, Term.alpha, Term.allVars, List.map_cons, List.map_nil]
              rw [← e] at he ⊢; exact ⟨he, rfl⟩
    | some t =>
      obtain ⟨z, rfl⟩ := hv _ _ hf
      rw [hf] at e; simp only [Option.getD_some, Term.mapV, Term.alpha, Term.allVars, List.map_cons, List.map_nil]
      rw [← e] at he ⊢; exact ⟨he, rfl⟩
  | .app f ts, h, he => by
    simp only [Term.mapV, Term.allVars] at h he
    have := terms_ok hv ts h he
    simp only [Term.subst, Term.mapV, Term.alpha, Term.allVars, beq_self_eq_true, Bool.true_and]
    exact this
theorem terms_ok {ν : Type} [VarLike ν] {v : VMap ν (Term ν)} {env : List (String × String)} (hv : ∀ x t, v.find x = some t → ∃ z, t = .var z) :
    ∀ ts : List (Term ν), (∀ x ∈ Term.allVarsL ts, VarLike.ident x ∈ Term.allVarsL (Term.mapVList VarLike.ident ts) →
      VarLike.ident ((match v.find x with | some (.var z) => z | _ => x)) = r (VarLike.ident x)) →
      (∀ s ∈ Term.allVarsL (Term.mapVList VarLike.ident ts), vrel env s (r s) = true) →
      Term.alphaList env (Term.mapVList VarLike.ident ts) (Term.mapVList VarLike.ident (ts.map (·.subst v))) = true ∧
      Term.allVarsL (Term.mapVList VarLike.ident (ts.map (·.subst v))) = (Term.allVarsL (Term.mapVList VarLike.ident ts)).map r
  | [], _, _ => by simp [Term.mapVList, Term.alphaList, Term.allVarsL]
  | t :: ts, h, he => by
    simp only [Term.mapVList, Term.allVarsL, List.mem_append] at h he
    obtain ⟨a1, a2⟩ := term_ok hv t (fun x hx hx' => h x (.inl hx) (.inl hx')) fun s hs => he s (.inl hs)
    obtain ⟨b1, b2⟩ := terms_ok hv ts (fun x hx hx' => h x (.inr hx) (.inr hx')) fun s hs => he s (.inr hs)
    simp only [List.map_cons, Term.mapVList, Term.alphaList, Term.allVarsL, a1, a2, b1, b2, List.map_append, Bool.and_self, and_self]
end

theorem mem_fvList (ts : List (Term String)) (s : String) : s ∈ Term.fvList ts ↔ s ∈ Term.allVarsL ts :=
  ⟨fvList_allVars ts s, allVarsL_fvList ts s⟩

/-! ### The state of `convertVars` -/

section
variable {ν : Type} [VarLike ν] [LawfulBEq ν] [LawVar ν]

/-- The new name of `x`. -/
def rn (st : Convert.St ν) (x : ν) : String := VarLike.ident (match st.v.find x with | some (.var z) => z | _ => x)

/-- The state is good: the formula's names are `U`, and each new name is one for the old. -/
structure OK (U : List String) (st : Convert.St ν) : Prop where
  used : st.used = U
  var : ∀ x t, st.v.find x = some t → ∃ z, t = .var z ∧ N U (VarLike.ident x) (VarLike.ident z)

theorem OK.n {st : Convert.St ν} (h : OK U st) (x : ν) : N U (VarLike.ident x) (rn st x) := by
  unfold rn
  cases hf : st.v.find x with
  | none => exact .inl rfl
  | some t => obtain ⟨z, rfl, hn⟩ := h.var _ _ hf; exact hn

theorem fresh_n {st : Convert.St ν} (h : st.used = U) (x : ν) : N U (VarLike.ident x) (VarLike.ident (Convert.fresh st x).2) := by
  have key : ∀ k : Nat, ∃ n, (if st.used.contains (nm (VarLike.ident x) (k + 1)) then
      (((List.range (st.used.length + 2)).map (k + 1 + ·)).find? (fun n => !st.used.contains (nm (VarLike.ident x) n))).getD (k + 1) else k + 1) = n ∧
      nm (VarLike.ident x) n ∉ U := by
    intro k; rw [h]
    split
    · obtain ⟨n, e, hn⟩ := free_num U (VarLike.ident x) k
      exact ⟨n, by rw [e]; rfl, hn⟩
    · rename_i hn; exact ⟨_, rfl, by simpa using hn⟩
  have e : (Convert.fresh st x).2 = VarLike.replace (VarLike.ofIdent (match st.i.find x, EF.ownVar (VarLike.ident x) with
      | none, false => VarLike.ident x
      | k, _ => nm (VarLike.ident x) (if st.used.contains (nm (VarLike.ident x) (k.getD 0 + 1)) then
        (((List.range (st.used.length + 2)).map (k.getD 0 + 1 + ·)).find? (fun n => !st.used.contains (nm (VarLike.ident x) n))).getD (k.getD 0 + 1)
        else k.getD 0 + 1))) x := by
    unfold Convert.fresh nm EF.san
    cases st.i.find x <;> cases EF.ownVar (VarLike.ident x) <;> rfl
  rw [e, LawVar.rep, LawVar.of]
  split
  · exact .inl rfl
  · rename_i k _ _
    obtain ⟨n, e, hn⟩ := key (Option.getD _ 0)
    rw [e]; exact .inr ⟨n, rfl, hn⟩

/-- What a step keeps of the state. -/
def Kept (a b : Convert.St ν) : Prop := b.v = a.v ∧ b.used = a.used ∧ b.own = a.own

theorem Kept.refl (a : Convert.St ν) : Kept a a := ⟨rfl, rfl, rfl⟩
theorem Kept.trans {a b c : Convert.St ν} (h : Kept a b) (h' : Kept b c) : Kept a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem Kept.ok {a b : Convert.St ν} (h : Kept a b) (o : OK U a) : OK U b := ⟨h.2.1.trans o.used, h.1 ▸ o.var⟩
theorem Kept.rn {a b : Convert.St ν} (h : Kept a b) : rn b = rn a := by unfold Alike.rn; rw [h.1]

theorem fresh_ok {st : Convert.St ν} (h : OK U st) (x : ν) :
    OK U (Convert.fresh st x).1 ∧ rn (Convert.fresh st x).1 x = VarLike.ident (Convert.fresh st x).2 ∧
      ∀ y, y ≠ x → rn (Convert.fresh st x).1 y = rn st y := by
  have e : (Convert.fresh st x).1.v = st.v.set x (.var (Convert.fresh st x).2) := rfl
  refine ⟨⟨h.used, fun y t hy => ?_⟩, ?_, fun y hy => ?_⟩
  · rw [e, find_set'] at hy; split at hy
    · rename_i hxy; cases hy; rw [← beq_iff_eq.1 hxy]; exact ⟨_, rfl, fresh_n h.used x⟩
    · exact h.var y t hy
  · unfold rn; rw [e, find_set', if_pos (beq_self_eq_true x)]
  · unfold rn; rw [e, find_set', if_neg (by simpa using fun e => hy e.symm)]

theorem folds_ok : ∀ (xs : List ν) {st : Convert.St ν}, OK U st →
    let a := xs.foldl (fun a z => (Convert.fresh a z).1) st
    OK U a ∧ a.own = st.own ∧ ∀ y, y ∉ xs → rn a y = rn st y
  | [], _, h => ⟨h, rfl, fun _ _ => rfl⟩
  | x :: xs, st, h => by
    obtain ⟨h1, -, h3⟩ := fresh_ok h x
    obtain ⟨g1, g2, g3⟩ := folds_ok xs h1
    exact ⟨g1, g2, fun y hy => (g3 y fun h => hy (List.mem_cons_of_mem _ h)).trans (h3 y fun h => hy (h ▸ List.mem_cons_self))⟩

theorem locals_ok {st : Convert.St ν} (h : OK U st) (ts : List (Term ν)) (gs : List ν) (g : F ν Unit) :
    OK U (Convert.locals ts gs g st) ∧ (Convert.locals ts gs g st).own = st.own ∧ ∀ y ∈ gs, rn (Convert.locals ts gs g st) y = rn st y := by
  unfold Convert.locals
  by_cases ho : st.own = true
  · simp only [ho, Bool.not_true, Bool.false_eq_true, if_false]
    obtain ⟨h1, h2, h3⟩ := folds_ok (((fv g) ++ (Term.fvList ts).filter (!(fv g).contains ·)).filter (!gs.contains ·)) h
    exact ⟨h1, h2.trans ho, fun y hy => h3 y fun h => by simp [hy] at h⟩
  · have ho : st.own = false := by simpa using ho
    simp only [ho, Bool.not_false, if_true]
    exact ⟨⟨h.used, h.var⟩, trivial, fun _ _ => rfl⟩

/-- The parameters of a LET. -/
theorem params_ok : ∀ (xs acc : List (ν × Option Ty)) {st : Convert.St ν}, OK U st → (xs.map (·.1)).Nodup →
    let q := xs.foldl (fun (a, acc) (x, ty) => let (a, xk) := Convert.fresh a x; (a, acc ++ [(xk, ty)])) (st, acc)
    OK U q.1 ∧ q.1.own = st.own ∧ (∀ y, y ∉ xs.map (·.1) → rn q.1 y = rn st y) ∧
      q.2.map (fun p => VarLike.ident p.1) = acc.map (fun p => VarLike.ident p.1) ++ (xs.map (·.1)).map (rn q.1)
  | [], acc, st, h, _ => ⟨h, rfl, fun _ _ => rfl, by simp⟩
  | (x, ty) :: xs, acc, st, h, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h1, h2, h3⟩ := fresh_ok h x
    obtain ⟨g1, g2, g3, g4⟩ := params_ok xs (acc ++ [((Convert.fresh st x).2, ty)]) h1 hn.2
    refine ⟨g1, g2, fun y hy => ?_, ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hy
      exact (g3 y hy.2).trans (h3 y hy.1)
    · simp only [List.foldl_cons, List.map_cons]
      refine g4.trans ?_
      rw [g3 x hn.1, h2]; simp

theorem substVar_ok {st : Convert.St ν} (h : OK U st) (x : ν) : ∃ y, substVar st.v x = .ok y ∧ VarLike.ident y = rn st x := by
  unfold substVar rn
  cases hf : st.v.find x with
  | none => exact ⟨x, rfl, rfl⟩
  | some t => obtain ⟨z, rfl, -⟩ := h.var _ _ hf; exact ⟨_, rfl, LawVar.rep _ _⟩

theorem substVars_ok {st : Convert.St ν} (h : OK U st) : ∀ xs : List ν, ∃ ys, xs.mapM (substVar st.v) = .ok ys ∧
    ys.map VarLike.ident = xs.map (rn st)
  | [] => ⟨[], rfl, rfl⟩
  | x :: xs => by
    obtain ⟨y, h1, h2⟩ := substVar_ok h x
    obtain ⟨ys, g1, g2⟩ := substVars_ok h xs
    exact ⟨y :: ys, by rw [List.mapM_cons, h1]; show (xs.mapM (substVar st.v) >>= fun ys => (.ok (y :: ys) : Except String _)) = _; rw [g1]; rfl, by simp [h2, g2]⟩
end

/-! ### The induction -/

mutual
/-- **The LETs are closed**: a definition has no other free variables than its parameters, which are different. -/
def LP : F String Unit → Prop
  | .mk f _ => LPF f
def LPF : Form String Unit → Prop
  | .TT | .FF | .eqConst .. | .pred .. => True
  | .pred' _ _ f | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f | .exists _ f | .forall _ f | .agg _ _ _ _ f | .top _ _ _ _ f => LP f
  | .flet _ _ ps f g | .flet' _ _ ps f g => (∀ x ∈ fv f, x ∈ ps.map (·.1)) ∧ (ps.map (·.1)).Nodup ∧ LP f ∧ LP g
  | .and _ fs | .or _ fs => LPL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => LP f ∧ LP g
def LPL : List (F String Unit) → Prop
  | [] => True
  | f :: fs => LP f ∧ LPL fs
end

section
variable {ν : Type} [VarLike ν] [LawfulBEq ν] [LawVar ν] {α β : Type}

theorem fw {x : Convert.M ν α} {k : α → Convert.M ν β} {s a s1} (h : x s = .ok (a, s1)) : (x >>= k) s = k a s1 := by
  show (x s >>= fun p => k p.1 p.2) = _; rw [h]; rfl
theorem fwm {x : Convert.M ν α} {k : α → β} {s a s1} (h : x s = .ok (a, s1)) : (k <$> x) s = .ok (k a, s1) := by
  show (x s >>= fun p => (.ok (k p.1, p.2) : Except String _)) = _; rw [h]; rfl
theorem fwl {x : Except String α} {s : Convert.St ν} {a} (h : x = .ok a) : Convert.liftM x s = .ok (a, s) := by subst h; rfl

/-- The formula with names for variables. -/
abbrev nf (f : F ν Unit) : F String Unit := F.mapV VarLike.ident f
abbrev nfF (f : Form ν Unit) : Form String Unit := Form.mapV VarLike.ident f
abbrev nfL (f : List (F ν Unit)) : List (F String Unit) := F.mapVList VarLike.ident f

variable (U : List String) (τ : String → ν)

/-- What the induction needs of the variables: `τ` gives back the variable of a name. -/
structure Vars (l : List ν) : Prop where
  back : ∀ x ∈ l, τ (VarLike.ident x) = x
  mem : ∀ x ∈ l, VarLike.ident x ∈ U

/-- What it proves of a formula, the free variables and all variables of the result included. -/
def Out (st : Convert.St ν) (f : F ν Unit) : Prop := ∃ g s, Convert.aux f st = .ok (g, s) ∧ Kept st s ∧
  Rel U (fun s => rn st (τ s)) (fv (nf f)) (F.allVars (nf f)) (fv (nf g)) (F.allVars (nf g)) ∧
  ∀ env, (∀ s ∈ fv (nf f), vrel env s (rn st (τ s)) = true) → F.alpha env (nf f) (nf g) = true
def OutF (st : Convert.St ν) (f : Form ν Unit) : Prop := ∃ g s, Convert.auxF f st = .ok (g, s) ∧ Kept st s ∧
  Rel U (fun s => rn st (τ s)) (fvForm (nfF f)) (Form.allVars (nfF f)) (fvForm (nfF g)) (Form.allVars (nfF g)) ∧
  ∀ env, (∀ s ∈ fvForm (nfF f), vrel env s (rn st (τ s)) = true) → Form.alpha env (nfF f) (nfF g) = true
def OutL (st : Convert.St ν) (f : List (F ν Unit)) : Prop := ∃ g s, Convert.auxL f st = .ok (g, s) ∧ Kept st s ∧
  Rel U (fun s => rn st (τ s)) (fvs (nfL f)) (F.allVarsL (nfL f)) (fvs (nfL g)) (F.allVarsL (nfL g)) ∧
  ∀ env, (∀ s ∈ fvs (nfL f), vrel env s (rn st (τ s)) = true) → F.alphaList env (nfL f) (nfL g) = true

variable {U τ}

theorem Vars.sub {l l' : List ν} (h : Vars U τ l) (hs : ∀ x ∈ l', x ∈ l) : Vars U τ l' :=
  ⟨fun x hx => h.back x (hs x hx), fun x hx => h.mem x (hs x hx)⟩

theorem Vars.names {l : List ν} (h : Vars U τ l) (st : Convert.St ν) : (l.map VarLike.ident).map (fun s => rn st (τ s)) = l.map (rn st) := by
  rw [List.map_map]; exact List.map_congr_left fun x hx => by simp [h.back x hx]

theorem Vars.inU {l : List ν} (h : Vars U τ l) : ∀ s ∈ l.map VarLike.ident, s ∈ U := fun s hs => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs; exact h.mem x hx

theorem OK.rho {st : Convert.St ν} (h : OK U st) (hτ : ∀ s, VarLike.ident (τ s) = s) (s : String) : N U s (rn st (τ s)) := by
  have := h.n (τ s); rwa [hτ] at this

theorem terms_out {st : Convert.St ν} (h : OK U st) (hτ : ∀ s, VarLike.ident (τ s) = s) (ts : List (Term ν)) (hv : Vars U τ (Term.allVarsL ts)) :
    Rel U (fun s => rn st (τ s)) (Term.fvList (Term.mapVList VarLike.ident ts)) (Term.allVarsL (Term.mapVList VarLike.ident ts))
      (Term.fvList (Term.mapVList VarLike.ident (ts.map (·.subst st.v)))) (Term.allVarsL (Term.mapVList VarLike.ident (ts.map (·.subst st.v)))) ∧
    ∀ env, (∀ s ∈ Term.fvList (Term.mapVList VarLike.ident ts), vrel env s (rn st (τ s)) = true) →
      Term.alphaList env (Term.mapVList VarLike.ident ts) (Term.mapVList VarLike.ident (ts.map (·.subst st.v))) = true := by
  have key := fun env => terms_ok (v := st.v) (r := fun s => rn st (τ s)) (env := env) (fun x t e => (h.var x t e).imp fun _ h => h.1) ts
    (fun x hx _ => by simp only [hv.back x hx]; rfl)
  have e := (terms_ok (v := st.v) (r := fun s => rn st (τ s)) (env := (Term.allVarsL (Term.mapVList VarLike.ident ts)).eraseDups.map
    fun s => (s, rn st (τ s))) (fun x t e => (h.var x t e).imp fun _ h => h.1) ts
    (fun x hx _ => by simp only [hv.back x hx]; rfl) (fun s hs => by
      rw [_root_.EnfflashVerified.terms_vars_mapV] at hs
      exact vrel_map _ (by simpa [List.mem_eraseDups, _root_.EnfflashVerified.terms_vars_mapV] using hs) fun c hc e => by
        rw [List.mem_eraseDups, _root_.EnfflashVerified.terms_vars_mapV] at hc
        exact N.inj (hv.inU c hc) (hv.inU s hs) (h.rho hτ c) (e ▸ h.rho hτ s))).2
  refine ⟨?_, fun env he => (key env fun s hs => he s ((mem_fvList _ s).2 hs)).1⟩
  rw [e]
  exact (Rel.map (h.rho hτ) _).congr (mem_fvList _) (fun s => by rw [mem_fvList, e]) fun _ _ => rfl

theorem Rel.skip {va0 vb0 fa va fb vb} (h0 : List.Forall₂ (N U) va0 vb0) {r} (h : Rel U r fa va fb vb) : Rel U r fa (va0 ++ va) fb (vb0 ++ vb) :=
  (Rel.none h0).join h (by simp) (by simp)
theorem Rel.skipR {va0 vb0 fa va fb vb} {r} (h : Rel U r fa va fb vb) (h0 : List.Forall₂ (N U) va0 vb0) : Rel U r fa (va ++ va0) fb (vb ++ vb0) :=
  h.join (Rel.none h0) (by simp) (by simp)

theorem ident_id (s : String) : VarLike.ident s = s := rfl

/-- The body of a quantifier. -/
theorem quant {st : Convert.St ν} (h : OK U st) (hτ : ∀ s, VarLike.ident (τ s) = s) {x : ν} {g : F ν Unit} (hv : Vars U τ (x :: F.allVars g))
    (ih : Out U τ (Convert.fresh st x).1 g) : ∃ g' s, Convert.aux g (Convert.fresh st x).1 = .ok (g', s) ∧ Kept (Convert.fresh st x).1 s ∧
      Rel U (fun s => rn st (τ s)) ((fv (nf g)).filter (fun y => VarLike.ident y != VarLike.ident (VarLike.ident x))) (VarLike.ident x :: F.allVars (nf g))
        ((fv (nf g')).filter (fun y => VarLike.ident y != VarLike.ident (VarLike.ident (VarLike.replace (Convert.fresh st x).2 x))))
        (VarLike.ident (VarLike.replace (Convert.fresh st x).2 x) :: F.allVars (nf g')) ∧
      ∀ env, (∀ s ∈ (fv (nf g)).filter (fun y => VarLike.ident y != VarLike.ident (VarLike.ident x)), vrel env s (rn st (τ s)) = true) →
        F.alpha ((VarLike.ident x, VarLike.ident (VarLike.replace (Convert.fresh st x).2 x)) :: env) (nf g) (nf g') = true := by
  obtain ⟨g', s, e, k, rl, al⟩ := ih
  obtain ⟨-, h2, h3⟩ := fresh_ok h x
  have hU : ∀ s ∈ F.allVars (nf g), s ∈ U := fun s hs => by
    rw [_root_.EnfflashVerified.formula_vars_mapV] at hs; exact (hv.sub fun y hy => List.mem_cons_of_mem _ hy).inU s hs
  have hx := hv.mem x List.mem_cons_self
  have r1 : rn (Convert.fresh st x).1 (τ (VarLike.ident x)) = VarLike.ident (Convert.fresh st x).2 := by rw [hv.back x List.mem_cons_self, h2]
  have r2 : ∀ s, s ≠ VarLike.ident x → rn (Convert.fresh st x).1 (τ s) = rn st (τ s) := fun s hs => h3 _ fun e => hs (by rw [← e, hτ])
  rw [LawVar.rep]
  exact ⟨g', s, e, k, rl.bind hU hx (fresh_n h.used x) (h.rho hτ) r1 r2, fun env he => al _
    (vrel_bind (fun s hs => hU s (fv_allVars _ s hs)) hx (fresh_n h.used x) (h.rho hτ) r1 r2 he)⟩

/-- The parameters and the definition of a LET. -/
theorem defs {st : Convert.St ν} (h : OK U st) (hτ : ∀ s, VarLike.ident (τ s) = s) {vs : List (ν × Option Ty)} {g : F ν Unit}
    (hv : Vars U τ (vs.map (·.1) ++ F.allVars g)) (hn : ((vs.map (·.1)).map VarLike.ident).Nodup)
    (hc : ∀ s ∈ fv (nf g), s ∈ (vs.map (·.1)).map VarLike.ident) (ih : ∀ a : Convert.St ν, OK U a → Out U τ a g) :
    let q := vs.foldl (fun (a, acc) (x, ty) => let (a, xk) := Convert.fresh a x; (a, acc ++ [(xk, ty)])) (st, [])
    ∃ g' s, Convert.aux g q.1 = .ok (g', s) ∧ List.Forall₂ (N U) ((vs.map (·.1)).map VarLike.ident) ((q.2.map (·.1)).map VarLike.ident) ∧
      List.Forall₂ (N U) (F.allVars (nf g)) (F.allVars (nf g')) ∧ ((vs.map (·.1)).map VarLike.ident).length = ((q.2.map (·.1)).map VarLike.ident).length ∧
      nodupB ((vs.map (·.1)).map VarLike.ident) = true ∧ nodupB ((q.2.map (·.1)).map VarLike.ident) = true ∧
      (∀ s ∈ fv (nf g'), s ∈ (q.2.map (·.1)).map VarLike.ident) ∧
      F.alpha (((vs.map (·.1)).map VarLike.ident).zip ((q.2.map (·.1)).map VarLike.ident)) (nf g) (nf g') = true := by
  obtain ⟨o, -, -, hq⟩ := params_ok vs [] h (List.Nodup.of_map _ hn)
  intro q
  obtain ⟨g', s, e, k, rl, al⟩ := ih q.1 o
  have hv1 : Vars U τ (vs.map (·.1)) := hv.sub fun x hx => List.mem_append_left _ hx
  have hy : (q.2.map (·.1)).map VarLike.ident = ((vs.map (·.1)).map VarLike.ident).map (fun s => rn q.1 (τ s)) := by
    rw [hv1.names, List.map_map]; simpa [Function.comp_def] using hq
  have inj : ∀ a ∈ (vs.map (·.1)).map VarLike.ident, ∀ b ∈ (vs.map (·.1)).map VarLike.ident, rn q.1 (τ a) = rn q.1 (τ b) → a = b :=
    fun a ha b hb e => N.inj (hv1.inU a ha) (hv1.inU b hb) (o.rho hτ a) (e ▸ o.rho hτ b)
  rw [hy]
  refine ⟨g', s, e, (Rel.map (r := fun s => rn q.1 (τ s)) (o.rho hτ) _).two, rl.two, by simp, nodupB_of hn, nodupB_of (List.Nodup.map_on inj hn), ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := (rl.free t).1 ht
    exact List.mem_map.2 ⟨s, hc s hs, rfl⟩
  · rw [zip_map]
    exact al _ fun s hs => vrel_map _ (hc s hs) fun c hc' e => inj c hc' s (hc s hs) e

/-- The terms, groups and body of an aggregation, in the state `a` for them. -/
theorem agg_out {st a : Convert.St ν} (o : OK U a) (hτ : ∀ s, VarLike.ident (τ s) = s) {ts : List (Term ν)} {gs : List ν} {g : F ν Unit}
    (hv : Vars U τ (Term.allVarsL ts ++ gs ++ F.allVars g)) (hg : ∀ y ∈ gs, rn a y = rn st y) (ih : Out U τ a g) :
    ∃ g' s, Convert.aux g a = .ok (g', s) ∧ Kept a s ∧ List.Forall₂ (N U) (F.allVars (nf g)) (F.allVars (nf g')) ∧
      List.Forall₂ (N U) (Term.allVarsL (Term.mapVList VarLike.ident ts)) (Term.allVarsL (Term.mapVList VarLike.ident (ts.map (·.subst a.v)))) ∧
      let gs' := (gs.map VarLike.ident).map (fun s => rn st (τ s))
      let ps := aggScope (Term.mapVList VarLike.ident ts) (gs.map VarLike.ident) (nf g) (Term.mapVList VarLike.ident (ts.map (·.subst a.v))) gs' (nf g')
      nodupB (ps.map (·.1)) = true ∧ nodupB (ps.map (·.2)) = true ∧ pairsRel ((ps.map (·.1)).zip (ps.map (·.2))) (gs.map VarLike.ident) gs' = true ∧
      Term.alphaList ((ps.map (·.1)).zip (ps.map (·.2))) (Term.mapVList VarLike.ident ts) (Term.mapVList VarLike.ident (ts.map (·.subst a.v))) = true ∧
      F.alpha ((ps.map (·.1)).zip (ps.map (·.2))) (nf g) (nf g') = true := by
  obtain ⟨g', s, e, k, rl, al⟩ := ih
  obtain ⟨tl, ta⟩ := terms_out o hτ ts (hv.sub (by simp +contextual))
  have hvg : Vars U τ gs := hv.sub (by simp +contextual)
  have eg : (gs.map VarLike.ident).map (fun s => rn st (τ s)) = (gs.map VarLike.ident).map (fun s => rn a (τ s)) := by
    rw [hvg.names, hvg.names]; exact List.map_congr_left fun y hy => (hg y hy).symm
  refine ⟨g', s, e, k, rl.two, tl.two, ?_⟩
  intro gs' ps
  have R := ((Rel.map (r := fun s => rn a (τ s)) (o.rho hτ) (gs.map VarLike.ident)).join tl (fun _ => List.mem_append) (fun _ => List.mem_append)).join rl
    (fun _ => List.mem_append) (fun _ => List.mem_append)
  rw [← eg] at R
  have hU : ∀ s ∈ gs.map VarLike.ident ++ Term.allVarsL (Term.mapVList VarLike.ident ts) ++ F.allVars (nf g), s ∈ U := fun s hs => by
    rw [_root_.EnfflashVerified.terms_vars_mapV, _root_.EnfflashVerified.formula_vars_mapV, ← List.map_append, ← List.map_append] at hs
    exact (hv.sub (l' := gs ++ Term.allVarsL ts ++ F.allVars g) (by simp +contextual [or_imp])).inU s hs
  obtain ⟨l, h1, h2, h3, h4⟩ := scope_ok R hU (o.rho hτ)
  have e1 : ps.map (·.1) = l := by show List.map _ (aggScope _ _ _ _ _ _) = _; rw [h2, List.map_map]; exact List.map_id l
  have e2 : ps.map (·.2) = l.map (fun s => rn a (τ s)) := by show List.map _ (aggScope _ _ _ _ _ _) = _; rw [h2, List.map_map]; rfl
  have hl : ∀ s ∈ l, s ∈ U := fun s hs => hU s (R.sub ((h3 s).1 hs))
  have he : ∀ s, s ∈ gs.map VarLike.ident ++ Term.fvList (Term.mapVList VarLike.ident ts) ++ fv (nf g) →
      vrel (l.zip (l.map (fun s => rn a (τ s)))) s (rn a (τ s)) = true := fun s hs => by
    rw [zip_map]
    exact vrel_map l ((h3 s).2 hs) fun c hc e => N.inj (hl c hc) (hl s ((h3 s).2 hs)) (o.rho hτ c) (e ▸ o.rho hτ s)
  rw [e1, e2]
  refine ⟨nodupB_of h1, nodupB_of h4, ?_, ta _ fun s hs => he s (by simp [hs]), al _ fun s hs => he s (by simp [hs])⟩
  show pairsRel _ _ ((gs.map VarLike.ident).map (fun s => rn st (τ s))) = true
  rw [eg]
  exact pairs_map _ (fun s => rn a (τ s)) _ fun s hs => he s (by simp only [List.mem_append]; exact .inl (.inl hs))

variable (hτ : ∀ s, VarLike.ident (τ s) = s)
include hτ

set_option maxHeartbeats 1000000 in
mutual
theorem go : ∀ (f : F ν Unit) {st : Convert.St ν}, OK U st → Vars U τ (F.allVars f) → LP (nf f) → Out U τ st f
  | .mk f u, st, h, hv, hl => by
    rw [F.allVars] at hv
    obtain ⟨g, s, e, k, rl, al⟩ := goF f h hv (by simpa only [nf, F.mapV, LP] using hl)
    refine ⟨.mk g u, s, by rw [Convert.aux, fw e]; rfl, k, ?_, fun env he => ?_⟩
    · simp only [nf, F.mapV, fv, F.allVars]; exact rl
    · simp only [nf, F.mapV, fv, F.alpha] at he ⊢; exact al env he
theorem goF : ∀ (f : Form ν Unit) {st : Convert.St ν}, OK U st → Vars U τ (Form.allVars f) → LPF (nfF f) → OutF U τ st f
  | .TT, st, h, hv, hl => ⟨.TT, st, rfl, .refl _, by simpa [nfF, Form.mapV, fvForm, Form.allVars] using Rel.none .nil, fun _ _ => rfl⟩
  | .FF, st, h, hv, hl => ⟨.FF, st, rfl, .refl _, by simpa [nfF, Form.mapV, fvForm, Form.allVars] using Rel.none .nil, fun _ _ => rfl⟩
  | .eqConst t c, st, h, hv, hl => by
    rw [Form.allVars] at hv
    obtain ⟨tl, ta⟩ := terms_out h hτ [t] (by simpa [Term.allVarsL] using hv)
    refine ⟨.eqConst (t.subst st.v) c, st, rfl, .refl _, ?_, fun env he => ?_⟩
    · simp only [nfF, Form.mapV, fvForm, Form.allVars]
      simp only [Term.mapVList, List.map_cons, List.map_nil, Term.allVarsL, List.append_nil] at tl
      exact tl.congr (Front.mem_setOfList · _) (Front.mem_setOfList · _) fun _ _ => rfl
    · have := ta env fun s hs => he s (by
        simp only [nfF, Form.mapV, fvForm, Front.mem_setOfList]; simpa only [Term.mapVList] using hs)
      simp only [Term.mapVList, List.map_cons, List.map_nil, Term.alphaList, Bool.and_true] at this
      simp only [nfF, Form.mapV, Form.alpha, this, Bool.true_and]
      cases c <;> simp [Dom.same]
  | .pred p ts, st, h, hv, hl => by
    rw [Form.allVars] at hv
    obtain ⟨tl, ta⟩ := terms_out h hτ ts hv
    refine ⟨.pred p (ts.map (·.subst st.v)), st, rfl, .refl _, ?_, fun env he => ?_⟩
    · simp only [nfF, Form.mapV, fvForm, Form.allVars]
      exact tl.congr (Front.mem_setOfList · _) (Front.mem_setOfList · _) fun _ _ => rfl
    · simp only [nfF, Form.mapV, Form.alpha, beq_self_eq_true, Bool.true_and]
      exact ta env fun s hs => he s (by simp only [nfF, Form.mapV, fvForm, Front.mem_setOfList]; exact hs)
  | .pred' p ts k, st, h, hv, hl => by
    rw [Form.allVars] at hv
    obtain ⟨tl, ta⟩ := terms_out h hτ ts (hv.sub (by simp +contextual))
    obtain ⟨g, s, e, kp, rl, -⟩ := go k h (hv.sub (by simp +contextual)) (by simpa only [nfF, Form.mapV, LPF] using hl)
    refine ⟨.pred' p (ts.map (·.subst st.v)) g, s, by rw [Convert.auxF, fw (a := st) (s1 := st) rfl, fw e]; rfl, kp, ?_, fun env he => ?_⟩
    · simp only [nfF, Form.mapV, fvForm, Form.allVars]
      exact tl.join rl (Front.mem_setUnion · _ _) (Front.mem_setUnion · _ _)
    · simp only [nfF, Form.mapV, Form.alpha, beq_self_eq_true, Bool.true_and]
      exact ta env fun s hs => he s (by simp only [nfF, Form.mapV, fvForm, Front.mem_setUnion]; exact .inl hs)
  | .flet n ty vs k l, st, h, hv, hl | .flet' n ty vs k l, st, h, hv, hl => by
    simp only [nfF, Form.mapV, LPF] at hl
    rw [Form.allVars] at hv
    have em : ∀ us : List (ν × Option Ty), (us.map fun (x, t) => (VarLike.ident x, t)).map (·.1) = (us.map (·.1)).map VarLike.ident := fun us => by
      simp [List.map_map, Function.comp_def]
    rw [em] at hl
    obtain ⟨g, s, e, d1, d2, d3, d4, d5, d6, d7⟩ := defs h hτ (vs := vs) (g := k) (hv.sub (by simp +contextual [or_imp])) hl.2.1 hl.1
      fun a o => go k o (hv.sub (by simp +contextual)) hl.2.2.1
    generalize hq : List.foldl _ (_, []) vs = q at e d1 d2 d3 d4 d5 d6 d7
    obtain ⟨a, vs'⟩ := q
    have k1 : Kept st { st with i := s.i } := ⟨rfl, rfl, rfl⟩
    obtain ⟨g2, s2, e2, k2, rl, al⟩ := go l (k1.ok h) (hv.sub (by simp +contextual)) hl.2.2.2
    rw [k1.rn] at rl al
    refine ⟨_, s2, by
      rw [Convert.auxF, fw (a := st) (s1 := st) rfl]
      dsimp only
      rw [hq]
      dsimp only at e ⊢
      rw [fw (a := (g, s)) (s1 := st) (by show (Convert.aux k a >>= _) = _; rw [e]; rfl), fw (a := ()) (s1 := { st with i := s.i }) rfl, fw e2]
      rfl, k1.trans k2, ?_, fun env he => ?_⟩
    · simp only [nfF, Form.mapV, fvForm, Form.allVars, em]
      exact Rel.skip (List.rel_append d1 d2) rl
    · simp only [nfF, Form.mapV, fvForm] at he
      simp only [nfF, Form.mapV, Form.alpha, em, d4, d5, d7, al env he, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, List.contains_iff_mem]
      exact ⟨⟨d3, hl.1⟩, d6⟩
  | .agg s0 op t gs k, st, h, hv, hl => by
    rw [Form.allVars] at hv
    obtain ⟨o, ho, hg⟩ := locals_ok h [t] gs k
    obtain ⟨g, s, e, kp, d1, d2, d3, d4, d5, d6, d7⟩ := agg_out (st := st) (ts := [t]) (gs := gs) (g := k) o hτ
      (hv.sub (by simp +contextual [Term.allVarsL, or_imp])) hg (go k o (hv.sub (by simp +contextual)) (by simpa only [nfF, Form.mapV, LPF] using hl))
    obtain ⟨s', e1, i1⟩ := substVar_ok h s0
    obtain ⟨gs', e2, i2⟩ := substVars_ok h gs
    have hvg : Vars U τ gs := hv.sub (by simp +contextual)
    have b0 : τ (VarLike.ident s0) = s0 := hv.back s0 (by simp)
    rw [← hvg.names] at i2
    rw [← i2] at d3 d4 d5 d6 d7
    simp only [Term.mapVList, List.map_cons, List.map_nil, Term.allVarsL, List.append_nil] at d2 d3 d4 d5 d6 d7
    refine ⟨.agg s' op (t.subst (Convert.locals [t] gs k st).v) gs' g, { s with v := st.v }, ?_, ⟨rfl, kp.2.1.trans (o.used.trans h.used.symm), kp.2.2.trans ho⟩,
      ?_, fun env he => ?_⟩
    · rw [Convert.auxF, fw (a := st) (s1 := st) rfl, fw (a := ()) (s1 := Convert.locals [t] gs k st) rfl,
        fw (a := Convert.locals [t] gs k st) (s1 := Convert.locals [t] gs k st) rfl, fw e, fw (a := ()) (s1 := { s with v := st.v }) rfl, fw (fwl e1), fw (fwl e2)]
      rfl
    · simp only [nfF, Form.mapV, fvForm, Form.allVars]
      have R0 : Rel U (fun s => rn st (τ s)) [VarLike.ident s0] [VarLike.ident s0] [VarLike.ident s'] [VarLike.ident s'] := by
        have := Rel.map (r := fun s => rn st (τ s)) (h.rho hτ) [VarLike.ident s0]
        simpa only [List.map_cons, List.map_nil, b0, ← i1] using this
      have R1 := Rel.map (r := fun s => rn st (τ s)) (h.rho hτ) (gs.map VarLike.ident)
      rw [← i2] at R1
      exact (((R0.skipR d2).join R1 (FA := setOfList (VarLike.ident s0 :: gs.map VarLike.ident)) (FB := setOfList (VarLike.ident s' :: gs'.map VarLike.ident))
        (fun s => by simp [Front.mem_setOfList]) (fun s => by simp [Front.mem_setOfList])).skipR d1)
    · simp only [nfF, Form.mapV, fvForm, Front.mem_setOfList] at he
      have v0 := he (VarLike.ident s0) (by simp)
      rw [b0, ← i1] at v0
      have v1 : pairsRel env (gs.map VarLike.ident) (gs'.map VarLike.ident) = true := by
        rw [i2]; exact pairs_map _ _ _ fun s hs => he s (List.mem_cons_of_mem _ hs)
      simp only [Term.alphaList, Bool.and_true] at d6
      simp only [nfF, Form.mapV, Form.alpha, v0, v1, d3, d4, d5, d6, d7, List.length_map, beq_self_eq_true, Bool.and_self]
  | .top ss op ts gs k, st, h, hv, hl => by
    rw [Form.allVars] at hv
    obtain ⟨o, ho, hg⟩ := locals_ok h ts gs k
    obtain ⟨g, s, e, kp, d1, d2, d3, d4, d5, d6, d7⟩ := agg_out (st := st) (ts := ts) (gs := gs) (g := k) o hτ
      (hv.sub (by simp +contextual [or_imp])) hg (go k o (hv.sub (by simp +contextual)) (by simpa only [nfF, Form.mapV, LPF] using hl))
    obtain ⟨ss', e1, i1⟩ := substVars_ok h ss
    obtain ⟨gs', e2, i2⟩ := substVars_ok h gs
    have hvg : Vars U τ gs := hv.sub (by simp +contextual)
    have hvs : Vars U τ ss := hv.sub (by simp +contextual)
    rw [← hvg.names] at i2
    rw [← hvs.names] at i1
    rw [← i2] at d3 d4 d5 d6 d7
    refine ⟨.top ss' op (ts.map (·.subst (Convert.locals ts gs k st).v)) gs' g, { s with v := st.v }, ?_,
      ⟨rfl, kp.2.1.trans (o.used.trans h.used.symm), kp.2.2.trans ho⟩, ?_, fun env he => ?_⟩
    · rw [Convert.auxF, fw (a := st) (s1 := st) rfl, fw (a := ()) (s1 := Convert.locals ts gs k st) rfl,
        fw (a := Convert.locals ts gs k st) (s1 := Convert.locals ts gs k st) rfl, fw e, fw (a := ()) (s1 := { s with v := st.v }) rfl, fw (fwl e1), fw (fwl e2)]
      rfl
    · simp only [nfF, Form.mapV, fvForm, Form.allVars]
      have R0 := Rel.map (r := fun s => rn st (τ s)) (h.rho hτ) (ss.map VarLike.ident)
      have R1 := Rel.map (r := fun s => rn st (τ s)) (h.rho hτ) (gs.map VarLike.ident)
      rw [← i2] at R1; rw [← i1] at R0
      exact (((R0.skipR d2).join R1 (FA := setOfList (ss.map VarLike.ident ++ gs.map VarLike.ident)) (FB := setOfList (ss'.map VarLike.ident ++ gs'.map VarLike.ident))
        (fun s => by simp [Front.mem_setOfList]) (fun s => by simp [Front.mem_setOfList])).skipR d1)
    · simp only [nfF, Form.mapV, fvForm, Front.mem_setOfList] at he
      have v0 : pairsRel env (ss.map VarLike.ident) (ss'.map VarLike.ident) = true := by
        rw [i1]; exact pairs_map _ _ _ fun s hs => he s (List.mem_append_left _ hs)
      have v1 : pairsRel env (gs.map VarLike.ident) (gs'.map VarLike.ident) = true := by
        rw [i2]; exact pairs_map _ _ _ fun s hs => he s (List.mem_append_right _ hs)
      simp only [nfF, Form.mapV, Form.alpha, v0, v1, d3, d4, d5, d6, d7, List.length_map, beq_self_eq_true, Bool.and_self]
  | .neg k, st, h, hv, hl | .prev _ k, st, h, hv, hl | .next _ k, st, h, hv, hl | .once _ k, st, h, hv, hl | .eventually _ k, st, h, hv, hl
  | .historically _ k, st, h, hv, hl | .always _ k, st, h, hv, hl | .type k _, st, h, hv, hl | .label _ k, st, h, hv, hl => by
    rw [Form.allVars] at hv
    obtain ⟨g, s, e, kp, rl, al⟩ := go k h hv (by simpa only [nfF, Form.mapV, LPF] using hl)
    refine ⟨_, s, by rw [Convert.auxF]; exact fwm e, kp, ?_, fun env he => ?_⟩
    · simp only [nfF, Form.mapV, fvForm, Form.allVars]; exact rl
    · simp only [nfF, Form.mapV, fvForm] at he
      simp only [nfF, Form.mapV, Form.alpha, al env he, beq_self_eq_true, Bool.true_and]
  | .and _ fs, st, h, hv, hl | .or _ fs, st, h, hv, hl => by
    rw [Form.allVars] at hv
    obtain ⟨g, s, e, kp, rl, al⟩ := goL fs h hv (by simpa only [nfF, Form.mapV, LPF] using hl)
    refine ⟨_, s, by rw [Convert.auxF]; exact fwm e, kp, ?_, fun env he => ?_⟩
    · simp only [nfF, Form.mapV, fvForm, Form.allVars]
      exact rl.congr (Front.mem_setOfList · _) (Front.mem_setOfList · _) fun _ _ => rfl
    · simp only [nfF, Form.mapV, fvForm, Front.mem_setOfList] at he
      simp only [nfF, Form.mapV, Form.alpha, al env he]
  | .imp _ a b, st, h, hv, hl | .since _ _ a b, st, h, hv, hl | .until _ _ a b, st, h, hv, hl => by
    rw [Form.allVars] at hv
    simp only [nfF, Form.mapV, LPF] at hl
    obtain ⟨g, s, e, kp, rl, al⟩ := go a h (hv.sub (by simp +contextual)) hl.1
    obtain ⟨g2, s2, e2, kp2, rl2, al2⟩ := go b (kp.ok h) (hv.sub (by simp +contextual)) hl.2
    rw [kp.rn] at rl2 al2
    refine ⟨_, s2, by rw [Convert.auxF, fw e, fw e2]; rfl, kp.trans kp2, ?_, fun env he => ?_⟩
    · simp only [nfF, Form.mapV, fvForm, Form.allVars]
      exact rl.join rl2 (Front.mem_setUnion · _ _) (Front.mem_setUnion · _ _)
    · simp only [nfF, Form.mapV, fvForm, Front.mem_setUnion] at he
      simp only [nfF, Form.mapV, Form.alpha, al env fun s hs => he s (.inl hs), al2 env fun s hs => he s (.inr hs), beq_self_eq_true, Bool.and_self]
  | .exists x k, st, h, hv, hl | .forall x k, st, h, hv, hl => by
    rw [Form.allVars] at hv
    obtain ⟨g, s, e, kp, rl, al⟩ := quant h hτ hv
      (go k (fresh_ok h x).1 (hv.sub fun y hy => List.mem_cons_of_mem _ hy) (by simpa only [nfF, Form.mapV, LPF] using hl))
    refine ⟨_, { s with v := st.v }, by
      rw [Convert.auxF, fw (a := st) (s1 := st) rfl]
      dsimp only
      rw [fw (a := ()) (s1 := (Convert.fresh st x).1) rfl, fw e, fw (a := ()) (s1 := { s with v := st.v }) rfl]; rfl, ⟨rfl, kp.2.1, kp.2.2⟩, ?_, fun env he => ?_⟩
    · simp only [nfF, Form.mapV, fvForm, Form.allVars]; exact rl
    · simp only [nfF, Form.mapV, fvForm] at he
      simp only [nfF, Form.mapV, Form.alpha]; exact al env he
theorem goL : ∀ (fs : List (F ν Unit)) {st : Convert.St ν}, OK U st → Vars U τ (F.allVarsL fs) → LPL (nfL fs) → OutL U τ st fs
  | [], st, h, hv, hl => ⟨[], st, rfl, .refl _, by simpa [nfL, F.mapVList, fvs, F.allVarsL] using Rel.none .nil, fun _ _ => rfl⟩
  | f :: fs, st, h, hv, hl => by
    rw [F.allVarsL] at hv
    simp only [nfL, F.mapVList, LPL] at hl
    obtain ⟨g, s, e, kp, rl, al⟩ := goL fs h (hv.sub (by simp +contextual)) hl.2
    obtain ⟨g2, s2, e2, kp2, rl2, al2⟩ := go f (kp.ok h) (hv.sub (by simp +contextual)) hl.1
    rw [kp.rn] at rl2 al2
    refine ⟨g2 :: g, s2, by rw [Convert.auxL, fw e, fw e2]; rfl, kp.trans kp2, ?_, fun env he => ?_⟩
    · simp only [nfL, F.mapVList, fvs, F.allVarsL]
      exact rl2.join rl (fun _ => List.mem_append) (fun _ => List.mem_append)
    · simp only [nfL, F.mapVList, fvs, List.mem_append] at he
      simp only [nfL, F.mapVList, F.alphaList, al2 env fun s hs => he s (.inl hs), al env fun s hs => he s (.inr hs), Bool.and_self]
end

omit hτ in
/-- **`convertVars` succeeds, and its result is α-equivalent**, for a closed formula with closed LETs in which each name has one variable. -/
theorem run_alpha (own : Bool) {f : F ν Unit} (hone : ∀ x ∈ F.allVars f, ∀ y ∈ F.allVars f, VarLike.ident x = VarLike.ident y → x = y)
    (hf : fv f = []) (hl : LP (nf f)) : ∃ g, (Convert.aux f).run' (Convert.start own f) = .ok g ∧ F.alpha [] (nf f) (nf g) = true := by
  classical
  let τ : String → ν := fun s => if h : ∃ x ∈ F.allVars f, VarLike.ident x = s then h.choose else VarLike.ofIdent s
  have hτ : ∀ s, VarLike.ident (τ s) = s := fun s => by
    by_cases h : ∃ x ∈ F.allVars f, VarLike.ident x = s
    · simp only [τ, dif_pos h]; exact h.choose_spec.2
    · simp only [τ, dif_neg h]; exact LawVar.of s
  have hv : Vars ((F.allVars f).map fun x => EF.san (VarLike.ident x)) τ (F.allVars f) := by
    refine ⟨fun x hx => ?_, fun x hx => List.mem_map.2 ⟨x, hx, rfl⟩⟩
    have h : ∃ y ∈ F.allVars f, VarLike.ident y = VarLike.ident x := ⟨x, hx, rfl⟩
    simp only [τ, dif_pos h]; exact hone _ h.choose_spec.1 x hx h.choose_spec.2
  obtain ⟨g, s, e, -, rl, al⟩ := go hτ f (st := Convert.start own f) ⟨rfl, fun x t e => by cases e⟩ hv hl
  refine ⟨g, by show Except.map Prod.fst (Convert.aux f _) = _; rw [e]; rfl, al [] fun s hs => ?_⟩
  show (s == rn (Convert.start own f) (τ s)) = true
  rw [show rn (Convert.start own f) (τ s) = VarLike.ident (τ s) from rfl, hτ, beq_self_eq_true]

omit hτ in
theorem convert_alpha {f : F ν Unit} (hone : ∀ x ∈ F.allVars f, ∀ y ∈ F.allVars f, VarLike.ident x = VarLike.ident y → x = y)
    (hf : fv f = []) (hl : LP (nf f)) : ∃ g, convertVars f = .ok g ∧ F.alpha [] (nf f) (nf g) = true := run_alpha false hone hf hl
end

/-! ### For the two calls of the compiler -/

mutual
theorem term_id : ∀ t : Term String, Term.mapV VarLike.ident t = t
  | .var _ | .const _ => rfl
  | .app f ts => by rw [Term.mapV, terms_id ts]
theorem terms_id : ∀ ts : List (Term String), Term.mapVList VarLike.ident ts = ts
  | [] => rfl
  | t :: ts => by rw [Term.mapVList, term_id t, terms_id ts]
end

theorem names_id (l : List String) : l.map VarLike.ident = l := List.map_id l
theorem params_id (l : List (String × Option Ty)) : (l.map fun (x, t) => (VarLike.ident x, t)) = l := List.map_id l

mutual
theorem nf_id : ∀ f : F String Unit, F.mapV VarLike.ident f = f
  | .mk f _ => by rw [F.mapV, nfF_id f]
theorem nfF_id : ∀ f : Form String Unit, Form.mapV VarLike.ident f = f
  | .TT | .FF => rfl
  | .eqConst t _ => by rw [Form.mapV, term_id t]
  | .pred _ ts => by rw [Form.mapV, terms_id ts]
  | .pred' _ ts f => by rw [Form.mapV, terms_id ts, nf_id f]
  | .flet _ _ ps f g | .flet' _ _ ps f g => by rw [Form.mapV, params_id, nf_id f, nf_id g]
  | .agg _ _ t ys f => by rw [Form.mapV, term_id t, names_id, nf_id f]; rfl
  | .top _ _ ts ys f => by rw [Form.mapV, terms_id ts, names_id, names_id, nf_id f]
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f
  | .always _ f | .type f _ | .label _ f => by rw [Form.mapV, nf_id f]
  | .exists _ f | .forall _ f => by rw [Form.mapV, nf_id f]; rfl
  | .and _ fs | .or _ fs => by rw [Form.mapV, nfL_id fs]
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by rw [Form.mapV, nf_id f, nf_id g]
theorem nfL_id : ∀ fs : List (F String Unit), F.mapVList VarLike.ident fs = fs
  | [] => rfl
  | f :: fs => by rw [F.mapVList, nf_id f, nfL_id fs]
end

/-- **The first call** (`typedCopy`, names without types). -/
theorem convert_first {f : Formula} (hf : fv f = []) (hl : LP f) : ∃ g, convertVars f = .ok g ∧ F.alpha [] f g = true := by
  have := convert_alpha (f := f) (fun _ _ _ _ e => e) hf (by rw [nf, nf_id]; exact hl)
  simpa only [nf, nf_id] using this
theorem convert_first_own {f : Formula} (hf : fv f = []) (hl : LP f) : ∃ g, convertVarsOwn f = .ok g ∧ F.alpha [] f g = true := by
  have := run_alpha true (f := f) (fun _ _ _ _ e => e) hf (by rw [nf, nf_id]; exact hl)
  simpa only [nf, nf_id, convertVarsOwn] using this

/-- **The second call** (`lformula`, variables with types). -/
theorem convert_second {f : TyFormula} (h1 : ∀ x ∈ F.allVars f, ∀ y ∈ F.allVars f, x.1 = y.1 → x = y) (hf : fv f = []) (hl : LP (erase f)) :
    ∃ g, convertVars f = .ok g ∧ F.alpha [] (erase f) (erase g) = true := convert_alpha h1 hf hl

#print axioms convert_first
#print axioms convert_first_own
#print axioms convert_second

end EnfflashVerified.Alike
