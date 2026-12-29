/-
  **C11: the typing accepts** (`types`). `Env`: what the policy, its capabilities `K` and the types `v` satisfy (from B4, the signature and the names).
  `step_ok`: one LET; `fold_ok`: all of them; `types_ok`: `types ctx lf = .ok (.possible [nf])`, with a solution that the search accepts.
-/
import Proof.New.Typing.Rebuild
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
open Efc Efc.Enf AuxAll AuxRules AtomsOf EnfflashVerified.LoadProof EnfflashVerified.LetMapOrder
namespace GuardKeep

abbrev nms (ls : List (LetDef TVar)) : List String := ls.map (·.name)
/-- The names that a LET after `pre` may read. -/
def Allow (Ev : String → Prop) (pre : List (LetDef TVar)) (e : String) : Prop := Ev e ∨ e ∈ nms pre

/-- The premises. `Ev`: the events of the signature. -/
structure Env (ctx : Ctx) (lets : List (LetDef TVar)) (K : Caps) (v : String → Enftype) (Ev : String → Prop) (dC dS : String → List DC) : Prop where
  al : ctx.allowTable = true
  /-- 0.0 keeps its bits (`Representable.zero`; the binary tests it). -/
  zero : ((Float.ofBits 0).toBits == 0) = true
  nodup : (nms lets).Nodup
  parts : ∀ r ∈ lets, ∀ e, e = "_pos" ∨ e = "_neg" → r.name ++ e ∉ nms lets
  notres : ∀ r ∈ lets, EF.reservedName r.name = false
  held : ∀ r ∈ lets, ∀ j, start ctx ≤ j → r.name ≠ heldName j
  ev : ∀ e, Ev e → (∃ p, ctx.sg.find? e = some (.pred p) ∧ v e = p.enftype ∧
      (K.C e → p.enftype.isCausable = true) ∧ (K.S e → p.enftype.isSuppressable = true)) ∧
    e ∉ nms lets ∧ (∀ j, start ctx ≤ j → e ≠ heldName j) ∧ EF.reservedName e = false
  vC : ∀ r ∈ lets, K.C r.name → v r.name = Enftype.cau
  vS : ∀ r ∈ lets, K.S r.name → v r.name = Enftype.sup
  capE : ∀ e, K.E e → e ∉ nms lets
  hash : ∀ r ∈ lets, '#' ∉ r.name.toList
  hashE : ∀ e, Ev e → '#' ∉ e.toList
  ok : ∀ pre le post, lets = pre ++ le :: post →
    LetOkD K (K.G le.name) (K.C le.name) (K.S le.name) (le.args.map (·.1)) le.body (dC le.name) (dS le.name) ∧ ShB (Allow Ev pre) le.body

/-- The compiler's value for a variable without one is canonical. -/
theorem dummy_ok (h : ((Float.ofBits 0).toBits == 0) = true) : ∀ x : TVar, Shape.TOk (dummyForVar x) := by
  rintro ⟨x, t⟩
  cases t with
  | int | str => trivial
  | float => exact Canon.of_bits h
section
variable {ctx : Ctx} {lets : List (LetDef TVar)} {K : Caps} {v : String → Enftype} {Ev : String → Prop} {dC dS : String → List DC}
theorem Env.h21 (_ : Env ctx lets K v Ev dC dS) : P21 := p21
theorem Env.hb (_ : Env ctx lets K v Ev dC dS) : Sat.EtEq := Sat.etEq
theorem Env.hz (E : Env ctx lets K v Ev dC dS) : ∀ x : TVar, Shape.TOk (dummyForVar x) := dummy_ok E.zero
end

def toD (le : LetDef TVar) : LetD :=
  LetD.mk le.name le.enftype le.args le.body le.origin (.impossible (.formula none le.body Enftype.cau)) (.impossible (.formula none le.body Enftype.sup)) none none none
def tagD (n : String) (d : LetD) : LetD :=
  { d with cauSols := d.cauSols.map (tagOptions (n ++ "#cau")), supSols := d.supSols.map (tagOptions (n ++ "#sup")) }

/-- One step of the loop of `types`. -/
def stepM (ctx : Ctx) (r : LetMap × List Err) (le : LetD) : Enf.EM (LetMap × List Err) := do
  let (m, errors) ← typeLet ctx r.1 r.2 le
  let m := match m.find le.name with
    | some df => m.set le.name (tagD le.name df)
    | none => m
  return (m, errors)

/-- `M` has the entries of `m` for the LETs `pre`, and no others but the LETs and the held ones. -/
def Agr (n0 : Nat) (lets pre : List (LetDef TVar)) (m M : LetMap) : Prop :=
  (∀ n ∈ nms pre, M.find n = m.find n) ∧ ∀ n, M.find n ≠ none → n ∈ nms lets ∨ ∃ i, n0 ≤ i ∧ n = heldName i

/-- The types `v'` that agree with `v` on events and on the LETs that are caused or suppressed, and allow the tags `I` of the LETs `pre`. -/
structure Good (lets : List (LetDef TVar)) (K : Caps) (v : String → Enftype) (Ev : String → Prop) (I : String → Bool → Nat) (pre : List (LetDef TVar))
    (v' : String → Enftype) : Prop where
  ev : ∀ e, Ev e → v' e = v e
  lt : ∀ r ∈ lets, K.C r.name ∨ K.S r.name → v' r.name = v r.name
  tag : ∀ r ∈ pre, ∀ k, Sat.Ge (v' (tg r.name (kd k) (I r.name k))) Enftype.obs

/-- The condition on constraints: they hold for all such types and all maps that may come after. -/
def ccA (n0 : Nat) (lets : List (LetDef TVar)) (K : Caps) (v : String → Enftype) (Ev : String → Prop) (I : String → Bool → Nat) (pre : List (LetDef TVar)) (m : LetMap) : CC where
  C c := ∀ v', Good lets K v Ev I pre v' → ∀ M, Agr n0 lets pre m M → (Sat.ccD M v').C c
  tt := fun v' _ M _ => (Sat.ccD M v').tt
  conj := fun h v' hv M hM => (Sat.ccD M v').conj fun c hc => h c hc v' hv M hM

/-- The solution `i` of the tagged ones has the type `t`; its constraint can be met, and it is made from `Δ`. -/
def TSol (C : Constr → Prop) (m0 : LetMap) (le : LetDef TVar) (k : Bool) (i : Nat) (Δ : List DC) (w : Sols) : Prop :=
  ∃ ss s, w = .possible (tagOptions (le.name ++ kd k) ss) ∧ PlainAll.PS ss ∧ (tagOptions (le.name ++ kd k) ss)[i]? = some s ∧ C s.2.1 ∧
    LetMat m0 le.name (le.args.map fun (v, _) => dummyVar v) (et k) Δ s.1

/-- Each entry of `m` is the one that `find` gives. -/
def Own (m : LetMap) : Prop := ∀ q ∈ m, m.find q.1 = some q.2
theorem mem_set {m : LetMap} {k : String} {a : LetD} {q} (h : q ∈ m.set k a) : q = (k, a) ∨ q ∈ m ∧ q.1 ≠ k := by
  unfold AMap.set at h
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 h; exact .inr ⟨h1, by simpa using h2⟩
theorem Own.set {m : LetMap} (h : Own m) (k : String) (a : LetD) : Own (m.set k a) := fun q hq => by
  rcases mem_set hq with rfl | ⟨h1, h2⟩
  · exact find_set_self _ _ _
  · rw [find_set_ne _ _ _ _ h2]; exact h q h1
theorem mem_fold : ∀ (hl : List LetD) {m : LetMap} {q}, q ∈ hl.foldl (fun (m : LetMap) h => AMap.set m h.name h) m → q ∈ m ∨ ∃ h ∈ hl, q = (h.name, h)
  | [], _, _, h => .inl h
  | d :: hl, m, q, h => by
    rcases mem_fold hl h with h | ⟨x, h1, h2⟩
    · rcases mem_set h with rfl | ⟨h, -⟩
      · exact .inr ⟨d, .head _, rfl⟩
      · exact .inl h
    · exact .inr ⟨x, .tail _ h1, h2⟩

/-- The map `m` after the LETs `pre`. -/
structure Done (ctx : Ctx) (lets : List (LetDef TVar)) (K : Caps) (v : String → Enftype) (Ev : String → Prop) (dC dS : String → List DC) (I : String → Bool → Nat)
    (pre : List (LetDef TVar)) (m : LetMap) : Prop where
  out : ∀ n, n ∉ nms pre → m.find n = none
  plain : PlainAll.PM m
  own : Own m
  each : ∀ p le q, pre = p ++ le :: q → ∃ D m0, m.find le.name = some D ∧ D.name = le.name ∧ D.args = le.args ∧ D.body = le.body ∧
    (∀ n ∈ nms p, m0.find n = m.find n) ∧ (∀ n, n ∉ nms p → m0.find n = none) ∧ Src m0 le.body D ∧
    (K.G le.name ∨ K.C le.name ∨ K.S le.name → D.switchPos.isSome = true) ∧
    (K.C le.name → TSol (ccA (start ctx) lets K v Ev I pre m).C m0 le true (I le.name true) (dC le.name) D.cauSols) ∧
    (K.S le.name → TSol (ccA (start ctx) lets K v Ev I pre m).C m0 le false (I le.name false) (dS le.name) D.supSols)

/-- The capabilities for the names in `A`. -/
def Caps.cut (A : String → Prop) (K : Caps) : Caps := ⟨fun e => K.G e ∧ A e, fun e => K.C e ∧ A e, fun e => K.S e ∧ A e, fun e => K.E e ∧ A e⟩
theorem Caps.le_cut (A : String → Prop) (K : Caps) : Caps.Le A K (K.cut A) := ⟨fun _ a h => ⟨h, a⟩, fun _ a h => ⟨h, a⟩, fun _ a h => ⟨h, a⟩, fun _ a h => ⟨h, a⟩⟩
theorem Caps.Le.trans {A : String → Prop} {K K' K'' : Caps} (h : Caps.Le A K K') (h' : Caps.Le A K' K'') : Caps.Le A K K'' :=
  ⟨fun e a x => h'.g e a (h.g e a x), fun e a x => h'.c e a (h.c e a x), fun e a x => h'.s e a (h.s e a x), fun e a x => h'.e e a (h.e e a x)⟩

theorem cst_pre (hb : Sat.EtEq) {C : CC} {M : LetMap} {v : String → Enftype} {e : String} {t : Enftype} {c : Constr} (hv : v e = t)
    (hC : ∀ c, C.C c → (Sat.ccD M v).C c) (h : @Cst C e t c) : Sat.Pre M v e t c := by
  induction h with
  | one h => exact Sat.pre_set hb hv (hC _ h)
  | two _ _ h1 h2 => exact Sat.pre_simp hb (Sat.pre_conj h1 h2)

theorem rn_none {m : LetMap} {a r : String} (h : RN m a r) (hp : m.find (a ++ "_pos") = none) (hn : m.find (a ++ "_neg") = none) :
    r = a ∨ m.find r = none := by
  induction h with
  | refl => exact .inl rfl
  | step pol _ ih =>
    rcases ih with rfl | h0
    · unfold fixPredicateNames
      split
      · cases pol
        · exact .inr (by simpa using hn)
        · exact .inr (by simpa using hp)
      · exact .inl rfl
    · unfold fixPredicateNames; rw [h0]; exact .inr h0

section
variable {ctx : Ctx} {lets : List (LetDef TVar)} {K : Caps} {v : String → Enftype} {Ev : String → Prop} {dC dS : String → List DC} {I : String → Bool → Nat}

theorem gq_none {m : LetMap} {al : Bool} {r : String} (h : m.find r = none) : Gq m al r := by
  unfold Gq guardQuality; rw [h]; exact ⟨rfl, fun h => nomatch h⟩

/-- After the LETs `pre`, the names are as `Caps` says. -/
theorem names_ok (E : Env ctx lets K v Ev dC dS) {pre post : List (LetDef TVar)} (hl : lets = pre ++ post) {m : LetMap}
    (hD : Done ctx lets K v Ev dC dS I pre m) :
    @Names (ccA (start ctx) lets K v Ev I pre m) ctx m ((K.cut (Allow Ev pre)).up m) := by
  letI := ccA (start ctx) lets K v Ev I pre m
  have hev : ∀ e, Ev e → m.find e = none ∧ ∀ M, Agr (start ctx) lets pre m M → M.find e = none := fun e he => by
    obtain ⟨-, h1, h2, -⟩ := E.ev e he
    refine ⟨hD.out e fun h => h1 (by rw [hl]; simpa [nms] using .inl (by simpa [nms] using h)), fun M hM => ?_⟩
    by_contra h
    rcases hM.2 e h with h | ⟨i, h0, h⟩
    · exact h1 h
    · exact h2 i h0 h
  have hle : ∀ e ∈ nms pre, ∃ p le q, pre = p ++ le :: q ∧ le.name = e ∧ le ∈ lets := fun e he => by
    obtain ⟨le, h1, rfl⟩ := List.mem_map.1 he
    obtain ⟨p, q, rfl⟩ := List.append_of_mem h1
    exact ⟨p, le, q, rfl, rfl, by rw [hl]; simp⟩
  refine names_up (fun a r ha hr => ?_) (fun e he => hD.out e fun h => E.capE e he.1 (by rw [hl]; simpa [nms] using .inl (by simpa [nms] using h))) (fun e he => ?_) fun e he => ?_
  · have h1 : Allow Ev pre a ∧ (K.G a ∨ K.C a ∨ K.S a) := ha.elim (fun h => ⟨h.2, .inl h.1⟩) fun h => ⟨h.2, .inr (.inr h.1)⟩
    rcases h1.1 with h | h
    · rw [hr.event (hev a h).1]; exact gq_none (hev a h).1
    · obtain ⟨p, le, q, h2, rfl, h3⟩ := hle a h
      have hx : ∀ x, x = "_pos" ∨ x = "_neg" → m.find (le.name ++ x) = none := fun x hx =>
        hD.out _ fun h => E.parts le h3 x hx (by rw [hl]; simpa [nms] using .inl (by simpa [nms] using h))
      rcases rn_none hr (hx _ (.inl rfl)) (hx _ (.inr rfl)) with rfl | h4
      · obtain ⟨D, m0, h5, -, -, -, -, -, -, h6, -⟩ := hD.each p le q h2
        have h6 := h6 h1.2
        unfold Gq guardQuality; rw [h5]
        refine ⟨?_, fun _ => E.al⟩
        dsimp only
        cases hs : D.switchPos with
        | none => rw [hs] at h6; cases h6
        | some _ => rfl
      · exact gq_none h4
  · rcases he.2 with h | h
    · obtain ⟨⟨p, h1, h2, h4, -⟩, -⟩ := E.ev e h
      exact .inr ⟨(hev e h).1, p, h1, h4 he.1, fun v' hv M hM => Sat.ev_cauD ((hev e h).2 M hM) (by rw [hv.ev e h]; exact h2) (h4 he.1)⟩
    · obtain ⟨p, le, q, h2, rfl, h3⟩ := hle e h
      obtain ⟨D, m0, h5, -, -, -, -, -, -, -, h6, -⟩ := hD.each p le q h2
      obtain ⟨ss, ⟨cs, c, d⟩, h7, -, h8, h9, -⟩ := h6 he.1
      exact .inl ⟨D, h5, cs, d, _, c, h7, List.mem_of_getElem? h8, h9⟩
  · rcases he.2 with h | h
    · obtain ⟨⟨p, h1, h2, -, h4⟩, -⟩ := E.ev e h
      exact .inr ⟨(hev e h).1, p, h1, h4 he.1, fun v' hv M hM => Sat.ev_supD ((hev e h).2 M hM) (by rw [hv.ev e h]; exact h2) (h4 he.1)⟩
    · obtain ⟨p, le, q, h2, rfl, h3⟩ := hle e h
      obtain ⟨D, m0, h5, -, -, -, -, -, -, -, -, h6⟩ := hD.each p le q h2
      obtain ⟨ss, ⟨cs, c, d⟩, h7, -, h8, h9, -⟩ := h6 he.1
      exact .inl ⟨D, h5, cs, d, _, c, h7, List.mem_of_getElem? h8, h9⟩

theorem agr_self {pre post : List (LetDef TVar)} (hl : lets = pre ++ post) {m : LetMap} (hD : Done ctx lets K v Ev dC dS I pre m) : Agr (start ctx) lets pre m m :=
  ⟨fun _ _ => rfl, fun n hn => .inl (by
    by_contra h
    exact hn (hD.out n fun h' => h (by rw [hl]; simpa [nms] using .inl (by simpa [nms] using h'))))⟩

theorem tagged_at (hb : Sat.EtEq) {M : LetMap} {v : String → Enftype} {e t nm} {D : LetD} {sols : List Sol} {i : Nat} {s0 s : Sol} (hD : M.find e = some D) (hv : v e = t)
    (ht : (t = Enftype.cau ∧ D.cauSols = .possible (tagOptions nm sols)) ∨ (t = Enftype.sup ∧ D.supSols = .possible (tagOptions nm sols)))
    (hn : M.find s!"{nm}{i}" = none ∧ Sat.Ge (v s!"{nm}{i}") Enftype.obs) (h0 : sols[i]? = some s0) (hs : (tagOptions nm sols)[i]? = some s)
    (h : Sat.Pre M v e t s0.2.1) : (Sat.ccD M v).C s.2.1 := by
  have hp : Sat.Pre M v e t s.2.1 := by
    obtain ⟨s1, h1, -, -, h2⟩ := tag_get hs
    rw [h0] at h1; cases h1
    rcases h2 with ⟨-, rfl⟩ | h2
    · exact h
    · have h0 : Sat.Has M v (· = e) (.conj [s0.2.1, .geq s!"{nm}{i}" Enftype.obs]) := Sat.has_conj fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h.1
        · exact Sat.has_geq (fun _ => hn.1) hn.2
      have hl := Sat.simp_lv hb _ h0.2.1 h0.1
      rw [h2]
      exact ⟨Sat.has_simp hb h0, (hl _).2 (by rw [Sat.lv, Sat.lvL]; exact List.mem_append_left _ h.2.1), (hl _).2 (by rw [Sat.lv, Sat.lvL]; exact List.mem_append_left _ h.2.2)⟩
  refine ⟨hp.1.1, hp.1.2.1, fun e' d' _ hd he => ?_⟩
  by_cases q : e' = e
  · subst q
    rw [hD] at hd; cases hd
    have o : Sat.OneIn v (.possible (tagOptions nm sols)) (Sat.lv s.2.1) := ⟨_, s, rfl, List.mem_of_getElem? hs, hp.1.2.1, hp.1.1, fun _ h => h⟩
    rw [hv]
    refine ⟨hp.2.1, hp.2.2, ?_⟩
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, by rw [h2]; exact o⟩
    · exact .inr ⟨h1, by rw [h2]; exact o⟩
  · exact hp.1.2.2 e' d' q hd he

/-- The index of a solution as `Sols4` wants it. -/
theorem sols_at {C : CC} {m : LetMap} {e : String} {args : List TT} {t : Enftype} {Δ : List DC} {w : Sols} {q : Prop} (h : q → @Sols4 C m e args t Δ w) :
    ∃ i : Nat, q → ∃ sols s0, w = .possible sols ∧ sols[i]? = some s0 ∧ @Cst C e t s0.2.1 ∧ LetMat m e args t Δ s0.1 := by
  by_cases c : q
  · obtain ⟨sols, cs, c, d, a1, a2, a3, a4⟩ := h c
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 a2
    exact ⟨i, fun _ => ⟨sols, _, a1, hi, a3, a4⟩⟩
  · exact ⟨0, fun h => (c h).elim⟩

theorem TSol.weak {C C' : Constr → Prop} (h : ∀ c, C c → C' c) {m0 le k i Δ w} (t : TSol C m0 le k i Δ w) : TSol C' m0 le k i Δ w := by
  obtain ⟨ss, s, a, b, c, d, e⟩ := t; exact ⟨ss, s, a, b, c, h _ d, e⟩

/-- **One LET of the loop.** -/
theorem step_ok (E : Env ctx lets K v Ev dC dS) {pre post : List (LetDef TVar)} {le : LetDef TVar} (hl : lets = pre ++ le :: post) {m : LetMap}
    (hD : Done ctx lets K v Ev dC dS I pre m) {st : St} (hI : HeldAll.Inv ctx m (Allow Ev pre) st) :
    ∃ I' m' st', stepM ctx (m, []) (toD le) st = .ok ((m', []), st') ∧ Done ctx lets K v Ev dC dS I' (pre ++ [le]) m' ∧
      HeldAll.Inv ctx m' (Allow Ev (pre ++ [le])) st' ∧ (Keeps.Ok ctx st → Keeps.Ok ctx st') := by
  obtain ⟨ok, sh⟩ := E.ok pre le post hl
  have hin : le ∈ lets := by rw [hl]; simp
  have hnd := E.nodup
  have hne : ∀ n ∈ nms pre, n ≠ le.name := fun n hn h => by
    rw [hl] at hnd
    simp only [nms, List.map_append, List.map_cons, List.nodup_append] at hnd
    exact hnd.2.2 n hn le.name (.head _) h
  have hsub : ∀ n ∈ nms pre, n ∈ nms lets := fun n hn => by rw [hl]; simpa [nms] using .inl (by simpa [nms] using hn)
  have run : ∃ ld' st', typeLet ctx m [] (toD le) st = .ok ((m.set le.name ld', []), st') ∧ HeldAll.Inv ctx m (Allow Ev pre) st' ∧
      (Keeps.Ok ctx st → Keeps.Ok ctx st') ∧ @Step (ccA (start ctx) lets K v Ev I pre m) ctx m (toD le) ld' (K.G le.name) (K.C le.name) (K.S le.name) (dC le.name) (dS le.name) := by
    letI := ccA (start ctx) lets K v Ev I pre m
    refine let_step (ld := toD le) E.h21 (names_ok E hl hD) (A := Allow Ev pre) (P := Allow Ev pre) E.hz (fun n hn => ⟨hn, ?_⟩) (fun e he h0 x hx => ?_) sh
      (ok.on ((K.le_cut (Allow Ev pre)).trans (Caps.le_up m _ _)) sh) hI
    · rcases hn with h | h
      · exact (E.ev n h).2.2.2
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (hsub n h); exact E.notres r hr
    · rcases he with h | h
      · obtain ⟨⟨p, h1, -⟩, -⟩ := E.ev e h; rw [hx] at h1; exact ⟨p, Option.some.inj h1⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
        obtain ⟨p, q, e1⟩ := List.append_of_mem hr
        obtain ⟨D, m0, h5, -⟩ := hD.each p r q e1
        rw [h0] at h5; cases h5
  obtain ⟨ld', st', h1, h2, h3, h4, h5, h6, hsrc, h7, h8, h9⟩ := run
  have hfs : (m.set le.name ld').find le.name = some ld' := find_set_self _ _ _
  have hf : ∀ n, n ≠ le.name → ((m.set le.name ld').set le.name (tagD le.name ld')).find n = m.find n := fun n hn => by
    rw [find_set_ne _ _ _ _ hn, find_set_ne _ _ _ _ hn]
  have hpl : PlainAll.PM (m.set le.name ld') := (PlainAll.let_plain hD.plain PlainAll.pv_imp PlainAll.pv_imp st _ _ trivial h1).2
  have hpl1 := hpl _ _ hfs
  obtain ⟨i, hi⟩ := sols_at h8
  obtain ⟨j, hj⟩ := sols_at h9
  let I' : String → Bool → Nat := fun n k => if n = le.name then (if k then i else j) else I n k
  have hI1 : ∀ r ∈ pre, ∀ k, I' r.name k = I r.name k := fun r hr k => if_neg (hne _ (List.mem_map_of_mem hr))
  have hI2 : ∀ k, I' le.name k = if k then i else j := fun k => if_pos rfl
  let m' := (m.set le.name ld').set le.name (tagD le.name ld')
  have hgood : ∀ v', Good lets K v Ev I' (pre ++ [le]) v' → Good lets K v Ev I pre v' := fun v' h =>
    ⟨h.ev, h.lt, fun r hr k => by rw [← hI1 r hr k]; exact h.tag r (List.mem_append_left _ hr) k⟩
  have hagr : ∀ M, Agr (start ctx) lets (pre ++ [le]) m' M → Agr (start ctx) lets pre m M := fun M hM =>
    ⟨fun n hn => by rw [hM.1 n (by simpa [nms] using .inl (by simpa [nms] using hn)), hf n (hne n hn)], hM.2⟩
  have hweak : ∀ c, (ccA (start ctx) lets K v Ev I pre m).C c → (ccA (start ctx) lets K v Ev I' (pre ++ [le]) m').C c := fun c h v' hv M hM => h v' (hgood v' hv) M (hagr M hM)
  have hnew : ∀ (k : Bool) (w : Sols) (Δ : List DC), (K.C le.name ∨ K.S le.name) → v le.name = et k → PlainAll.PV w →
      (∃ sols s0, w = .possible sols ∧ sols[I' le.name k]? = some s0 ∧ @Cst (ccA (start ctx) lets K v Ev I pre m) le.name (et k) s0.2.1 ∧
        LetMat m le.name (le.args.map fun (v, _) => dummyVar v) (et k) Δ s0.1) →
      (if k then ld'.cauSols else ld'.supSols) = w →
      TSol (ccA (start ctx) lets K v Ev I' (pre ++ [le]) m').C m le k (I' le.name k) Δ (w.map (tagOptions (le.name ++ kd k))) := by
    rintro k w Δ hc hv hp ⟨sols, s0, rfl, a2, a3, a4⟩ hw
    obtain ⟨s, b1, b2, -⟩ := tag_put (n := le.name ++ kd k) a2
    refine ⟨sols, s, rfl, hp _ rfl, b1, fun v' hv' M hM => ?_, by rw [b2]; exact a4⟩
    have hMf : M.find le.name = some (tagD le.name ld') := by rw [hM.1 le.name (by simp [nms])]; exact find_set_self _ _ _
    have hvl : v' le.name = et k := by rw [hv'.lt le hin hc]; exact hv
    refine tagged_at E.hb hMf hvl ?_ ⟨?_, hv'.tag le (by simp) k⟩ a2 b1 (cst_pre (C := ccA (start ctx) lets K v Ev I pre m) E.hb hvl (fun c h => h v' (hgood v' hv') M (hagr M hM)) a3)
    · cases k
      · exact .inr ⟨rfl, by simp only [Bool.false_eq_true, if_false] at hw; simp only [tagD, hw]; rfl⟩
      · exact .inl ⟨rfl, by simp only [if_true] at hw; simp only [tagD, hw]; rfl⟩
    · by_contra h
      have hh := tg_hash le.name k (I' le.name k)
      rcases hM.2 _ h with h | ⟨j, -, h⟩
      · obtain ⟨r, hr, e⟩ := List.mem_map.1 h
        exact E.hash r hr (by rw [e]; exact hh)
      · exact held_hash j (by rw [← h]; exact hh)
  refine ⟨I', m', st', ?_, ⟨fun n hn => ?_, ?_, (hD.own.set _ _).set _ _, fun p r q hq => ?_⟩, ?_, h3⟩
  · unfold stepM
    simp only [bind, StateT.bind, h1, Except.bind, pure, StateT.pure, Except.pure]
    have hfs' : (m.set le.name ld').find (toD le).name = some ld' := hfs
    rw [hfs']; rfl
  · simp only [nms, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or] at hn
    show m'.find n = none
    rw [hf n hn.2]; exact hD.out n hn.1
  · have ht : ∀ n (w : Sols), PlainAll.PV w → PlainAll.PV (w.map (tagOptions n)) := fun n w h => by
      cases w with
      | impossible _ => exact PlainAll.pv_imp
      | possible ss => exact PlainAll.pv_pos (PlainAll.ps_tag (h _ rfl))
    exact PlainAll.pm_set hpl (ht _ _ hpl1.1) (ht _ _ hpl1.2)
  · rcases List.eq_nil_or_concat q with rfl | ⟨q', x, rfl⟩
    · obtain ⟨rfl, e⟩ := List.append_inj' hq rfl
      cases e
      refine ⟨tagD le.name ld', m, find_set_self _ _ _, h4, h5, h6, fun n hn => (hf n (hne n hn)).symm, hD.out, fun t rs e => hsrc rfl t rs e, h7, fun c0 => ?_, fun c0 => ?_⟩
      · exact hnew true ld'.cauSols _ (.inl c0) (E.vC le hin c0) hpl1.1 (by rw [hI2]; exact hi c0) rfl
      · exact hnew false ld'.supSols _ (.inr c0) (E.vS le hin c0) hpl1.2 (by rw [hI2]; exact hj c0) rfl
    · have hq' : pre ++ [le] = (p ++ r :: q') ++ [x] := by rw [hq]; simp
      obtain ⟨hp, -⟩ := List.append_inj' hq' rfl
      obtain ⟨D, m0, a1, a2, a3, a4, a5, a6, asrc, a7, a8, a9⟩ := hD.each p r q' hp
      have hr0 : r ∈ pre := by rw [hp]; simp
      have hr : r.name ∈ nms pre := List.mem_map_of_mem hr0
      refine ⟨D, m0, by rw [hf _ (hne _ hr)]; exact a1, a2, a3, a4, fun n hn => ?_, a6, asrc, a7, fun c0 => ?_, fun c0 => ?_⟩
      · rw [hf n (hne n (by rw [hp]; simpa [nms] using .inl (by simpa [nms] using hn)))]; exact a5 n hn
      · rw [hI1 r hr0]; exact (a8 c0).weak hweak
      · rw [hI1 r hr0]; exact (a9 c0).weak hweak
  · refine h2.lets (fun r hr => ?_) fun r hr => hr.imp id fun h => by simpa [nms] using .inl (by simpa [nms] using h)
    have hrn : r ≠ le.name := by
      rcases hr with h | h
      · rintro rfl; exact (E.ev _ h).2.1 (List.mem_map_of_mem hin)
      · exact hne r h
    unfold HeldAll.Same guardQuality; rw [hf r hrn]

/-- **All LETs.** -/
theorem fold_ok (E : Env ctx lets K v Ev dC dS) : ∀ (post pre : List (LetDef TVar)), lets = pre ++ post → ∀ (I : String → Bool → Nat) (m : LetMap) (st : St),
    Done ctx lets K v Ev dC dS I pre m → HeldAll.Inv ctx m (Allow Ev pre) st →
    ∃ I m' st', (post.map toD).foldlM (stepM ctx) (m, []) st = .ok ((m', []), st') ∧ Done ctx lets K v Ev dC dS I lets m' ∧
      HeldAll.Inv ctx m' (Allow Ev lets) st' ∧ (Keeps.Ok ctx st → Keeps.Ok ctx st')
  | [], pre, hl, I, m, st, hD, hI => by
    rw [List.append_nil] at hl; subst hl
    exact ⟨I, m, st, rfl, hD, hI, fun h => h⟩
  | le :: post, pre, hl, I, m, st, hD, hI => by
    obtain ⟨I1, m1, st1, h1, h2, h3, h4⟩ := step_ok E hl hD hI
    obtain ⟨I2, m2, st2, h5, h6, h7, h8⟩ := fold_ok E post (pre ++ [le]) (by rw [hl]; simp) I1 m1 st1 h2 h3
    refine ⟨I2, m2, st2, ?_, h6, h7, fun h => h8 (h4 h)⟩
    rw [List.map_cons, List.foldlM_cons]
    simp only [bind, StateT.bind, h1, Except.bind]
    exact h5

/-! ## The recipes after all LETs (D4) -/
open Reb in
theorem key_inj {n n' : String} {k k' : Bool} (h : '#' ∉ n.toList) (h' : '#' ∉ n'.toList) (e : n ++ kd k = n' ++ kd k') : n = n' := by
  have e := congrArg String.toList e
  rw [String.toList_append, String.toList_append] at e
  have hk : ∀ k, (kd k).toList = '#' :: kc k := fun k => by cases k <;> rfl
  rw [hk, hk] at e
  exact String.toList_inj.1 (cut_hash h h' e).1

theorem look_app {n : String} : ∀ {X R : List (String × LetRecipe)}, (∀ e ∈ X, e.1 ≠ n) → (X ++ R).lookup n = R.lookup n
  | [], _, _ => rfl
  | (a, b) :: X, R, h => by
    have h1 : (n == a) = false := beq_false_of_ne fun e => h (a, b) (.head _) e.symm
    rw [List.cons_append, List.lookup, h1]
    exact look_app fun e he => h e (.tail _ he)

/-- Each LET of `m` has its recipes in the state. -/
def RecAll (sg : Sig) (pre : List (LetDef TVar)) (m : LetMap) (st : St) : Prop :=
  ∀ n D, m.find n = some D → n ∈ nms pre ∧ D.name = n ∧ Reb.Rec sg st.held st.recipes D

theorem rec_tag {sg H rs D} (n : String) (h : Reb.Rec sg H rs D) : Reb.Rec sg H rs (tagD n D) := by
  have key : ∀ (nm : String) (w : Sols) ss, w.map (tagOptions nm) = .possible ss → ∃ ss0, w = .possible ss0 ∧ ∀ s ∈ ss, ∃ s0 ∈ ss0, s.1 = s0.1 ∧ s.2.2 = s0.2.2 := by
    intro nm w ss e
    cases w with
    | impossible _ => cases e
    | possible ss0 =>
      cases e
      refine ⟨ss0, rfl, fun s hs => ?_⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
      obtain ⟨s0, h1, h2, h3, -⟩ := tag_get hj
      exact ⟨s0, List.mem_of_getElem? h1, h2, h3⟩
  intro k ss e
  cases k
  · obtain ⟨ss0, h1, h2⟩ := key _ _ _ e
    obtain ⟨r, h3, h4⟩ := h false ss0 h1
    refine ⟨r, h3, fun ss' e' s hs H' hH => ?_⟩
    rw [e] at e'; cases e'
    obtain ⟨s0, a1, a2, a3⟩ := h2 s hs
    rw [a2, a3]; exact h4 _ h1 s0 a1 H' hH
  · obtain ⟨ss0, h1, h2⟩ := key _ _ _ e
    obtain ⟨r, h3, h4⟩ := h true ss0 h1
    refine ⟨r, h3, fun ss' e' s hs H' hH => ?_⟩
    rw [e] at e'; cases e'
    obtain ⟨s0, a1, a2, a3⟩ := h2 s hs
    rw [a2, a3]; exact h4 _ h1 s0 a1 H' hH

theorem step_rec {ctx : Ctx} {lets pre post : List (LetDef TVar)} {le : LetDef TVar} (hash : ∀ r ∈ lets, '#' ∉ r.name.toList) (hnd : (nms lets).Nodup)
    (hl : lets = pre ++ le :: post) {m : LetMap} {errs : List Err} {st st' : St} {r : LetMap × List Err} (h : RecAll ctx.sg pre m st)
    (e : stepM ctx (m, errs) (toD le) st = .ok (r, st')) : RecAll ctx.sg (pre ++ [le]) r.1 st' := by
  have hin : le ∈ lets := by rw [hl]; simp
  have hle : le.name ∉ nms pre := fun h => by
    rw [hl] at hnd
    simp only [nms, List.map_append, List.map_cons, List.nodup_append] at hnd
    exact hnd.2.2 _ h le.name (.head _) rfl
  unfold stepM at e
  obtain ⟨⟨⟨m1, er1⟩, st1⟩, h1, e⟩ := except_bind_ok (x := typeLet ctx m errs (toD le) st) (k := fun p => _) e
  have h2 := Reb.let_rec (ctx := ctx) (m := m) (errs := errs) (ld := toD le) (H := st.held) (R := st.recipes) rfl rfl st _ _ ⟨List.Subset.refl _, rfl⟩ h1
  cases e
  obtain ⟨a1, ⟨X, a2, a3⟩, a4⟩ := h2
  have old : ∀ n D, m.find n = some D → n ∈ nms pre ∧ D.name = n ∧ Reb.Rec ctx.sg st1.held st1.recipes D := fun n D hD => by
    obtain ⟨b1, b2, b3⟩ := h n D hD
    refine ⟨b1, b2, fun k ss hk => ?_⟩
    obtain ⟨r, c1, c2⟩ := b3 k ss hk
    refine ⟨r, ?_, fun ss e s hs H' hH => c2 ss e s hs H' (List.Subset.trans a1 hH)⟩
    rw [a2, look_app, c1]
    intro e he h
    obtain ⟨k', hk'⟩ := a3 e he
    obtain ⟨r0, hr0, e0⟩ := List.mem_map.1 b1
    have hr0' : r0 ∈ lets := by rw [hl]; exact List.mem_append_left _ hr0
    have := key_inj (hash le hin) (by rw [b2, ← e0]; exact hash r0 hr0') (hk'.symm.trans h)
    exact hle (by rw [this, b2]; exact b1)
  have up : ∀ {n}, n ∈ nms pre → n ∈ nms (pre ++ [le]) := fun h => by simpa [nms] using .inl (by simpa [nms] using h)
  intro n D hD
  dsimp only at a4 hD
  rcases a4 with rfl | ⟨ld', rfl, b1, b2⟩
  · have hno : m1.find (toD le).name = none := by
      cases q : m1.find (toD le).name with
      | none => rfl
      | some D' => exact (hle (h _ _ q).1).elim
    rw [hno] at hD
    obtain ⟨c1, c2⟩ := old n D hD
    exact ⟨up c1, c2⟩
  · rw [find_set_self] at hD
    dsimp only at hD
    by_cases q : n = le.name
    · subst q
      have hD : ((m.set le.name ld').set le.name (tagD le.name ld')).find le.name = some D := hD
      rw [find_set_self] at hD; cases hD
      exact ⟨by simp [nms], b1, rec_tag _ b2⟩
    · have hD : ((m.set le.name ld').set le.name (tagD le.name ld')).find n = some D := hD
      rw [find_set_ne _ _ _ _ q, find_set_ne _ _ _ _ q] at hD
      obtain ⟨c1, c2⟩ := old n D hD
      exact ⟨up c1, c2⟩

theorem fold_rec {ctx : Ctx} {lets : List (LetDef TVar)} (hash : ∀ r ∈ lets, '#' ∉ r.name.toList) (hnd : (nms lets).Nodup) :
    ∀ (post pre : List (LetDef TVar)), lets = pre ++ post → ∀ (r0 : LetMap × List Err) (st : St) r st', RecAll ctx.sg pre r0.1 st →
      (post.map toD).foldlM (stepM ctx) r0 st = .ok (r, st') → RecAll ctx.sg lets r.1 st'
  | [], pre, hl, r0, st, r, st', h, e => by rw [List.append_nil] at hl; subst hl; cases e; exact h
  | le :: post, pre, hl, r0, st, r, st', h, e => by
    rw [List.map_cons, List.foldlM_cons] at e
    obtain ⟨⟨r1, st1⟩, h1, e⟩ := except_bind_ok (x := stepM ctx r0 (toD le) st) (k := fun p => _) e
    exact fold_rec hash hnd post (pre ++ [le]) (by rw [hl]; simp) r1 st1 r st' (step_rec hash hnd hl h h1) e


theorem foldl_find : ∀ (hl : List LetD) (m : LetMap) (n : String),
    (n ∉ hl.map (·.name) → (hl.foldl (fun (m : LetMap) h => AMap.set m h.name h) m).find n = m.find n) ∧
    ((hl.foldl (fun (m : LetMap) h => AMap.set m h.name h) m).find n ≠ none → n ∈ hl.map (·.name) ∨ m.find n ≠ none)
  | [], m, n => ⟨fun _ => rfl, .inr⟩
  | h :: hl, m, n => by
    obtain ⟨h1, h2⟩ := foldl_find hl (m.set h.name h) n
    rw [List.foldl_cons, List.map_cons, List.mem_cons]
    by_cases hn : n = h.name
    · exact ⟨fun h => (h (.inl hn)).elim, fun _ => .inl (.inl hn)⟩
    · rw [find_set_ne _ _ _ _ hn] at h1 h2
      exact ⟨fun h => h1 fun h' => h (.inr h'), fun h => (h2 h).imp .inr id⟩

/-! ## The types for the search: only the chosen tags are allowed -/
def bot : Enftype := (.NonObs, .NonCau)
open Classical in
noncomputable def vI (lets : List (LetDef TVar)) (K : Caps) (v : String → Enftype) (Ev : String → Prop) (I : String → Bool → Nat) (n : String) : Enftype :=
  if Ev n ∨ ∃ r ∈ lets, r.name = n ∧ (K.C n ∨ K.S n) then v n
  else if ∃ r ∈ lets, ∃ k, n = tg r.name (kd k) (I r.name k) then Enftype.obs else bot

theorem tag_not (E : Env ctx lets K v Ev dC dS) (n : String) (k : Bool) (i : Nat) : ¬ (Ev (tg n (kd k) i) ∨ ∃ r ∈ lets, r.name = tg n (kd k) i ∧ (K.C (tg n (kd k) i) ∨ K.S (tg n (kd k) i))) := by
  rintro (h | ⟨r, hr, e, -⟩)
  · exact E.hashE _ h (tg_hash _ _ _)
  · exact E.hash r hr (by rw [e]; exact tg_hash _ _ _)

theorem vI_good (E : Env ctx lets K v Ev dC dS) (I : String → Bool → Nat) : Good lets K v Ev I lets (vI lets K v Ev I) := by
  refine ⟨fun e he => if_pos (.inl he), fun r hr h => if_pos (.inr ⟨r, hr, rfl, h⟩), fun r hr k => ?_⟩
  unfold vI
  rw [if_neg (tag_not E _ _ _), if_pos ⟨r, hr, k, rfl⟩]
  exact Sat.ge_self _

theorem vI_tag (E : Env ctx lets K v Ev dC dS) {I : String → Bool → Nat} {r : LetDef TVar} (hr : r ∈ lets) {k : Bool} {j : Nat}
    (h : Sat.Ge (vI lets K v Ev I (tg r.name (kd k) j)) Enftype.obs) : j = I r.name k := by
  unfold vI at h
  rw [if_neg (tag_not E _ _ _)] at h
  split at h
  · rename_i q
    obtain ⟨r', hr', k', e⟩ := q
    obtain ⟨e1, e2, e3⟩ := tg_inj (E.hash r hr) (E.hash r' hr') e
    rw [e3, e1, e2]
  · exact absurd h.1 (by decide)

/-- What the search takes for a LET: nothing, or the solution of `Done` for its type. -/
def LetGot (lets : List (LetDef TVar)) (K : Caps) (dC dS : String → List DC) (m : LetMap) (rec : List (String × LetRecipe)) (p : String × TLet) : Prop :=
  (p.2.clauses = [] ∧ p.2.checks = []) ∨ ∃ q r post, lets = q ++ r :: post ∧ p.1 = r.name ∧ p.2.name = r.name ∧ ∃ k : Bool, (if k then K.C r.name else K.S r.name) ∧
    ∃ D m0 ss c d, m.find r.name = some D ∧ (∀ n ∈ nms q, m0.find n = m.find n) ∧ (∀ n, n ∉ nms q → m0.find n = none) ∧
      (if k then D.cauSols else D.supSols) = .possible ss ∧ (p.2.clauses, c, d) ∈ ss ∧ p.2.checks = letCheck rec r.name k (some d) ∧
      LetMat m0 r.name (r.args.map fun (v, _) => dummyVar v) (et k) ((if k then dC else dS) r.name) p.2.clauses

theorem lets_got (E : Env ctx lets K v Ev dC dS) {m M : LetMap} (hD : Done ctx lets K v Ev dC dS I lets m) (hA : Agr (start ctx) lets lets m M)
    (hN : ∀ p ∈ M, p.2.name = p.1) {c : Constr} (hC : (ccA (start ctx) lets K v Ev I lets m).C c) {s : BMap} (hs : Constr.solve (Constr.acSimplify c) = [s])
    (hf : Sat.Fits (vI lets K v Ev I) s) {rec : List (String × LetRecipe)} {out : AMap TLet} (ho : compileLets M s rec = .ok (some out)) :
    ∀ p ∈ out, LetGot lets K dC dS m rec p := by
  intro p hp
  have hC := hC _ (vI_good E I) M hA
  obtain ⟨h1, h2, h3⟩ := Sat.has_simp E.hb hC
  have ha : Sat.Ans s (Sat.lv (Constr.acSimplify c)) := Sat.solve_ans E.hb _ h2 s (by rw [hs]; exact .head _)
  obtain ⟨q, hq, e1, e2, -, g1, g2⟩ := out_spec ho p hp
  cases hb : s.find q.2.name with
  | none => exact .inl (g1 hb)
  | some b =>
    right
    obtain ⟨D, hMD⟩ : ∃ D, M.find q.2.name = some D := by
      rw [hN _ hq]
      unfold AMap.find
      cases e : List.find? (·.1 == q.1) M with
      | none => exact absurd (List.find?_eq_none.1 e _ hq) (by simp)
      | some q => exact ⟨_, rfl⟩
    have hk : q.2.name ∈ (Sat.lv (Constr.acSimplify c)).map (·.1) := (ha.names _).1 (List.mem_map.2 ⟨_, Sat.find_mem hb, rfl⟩)
    obtain ⟨a1, a2, a3⟩ := h3 _ D (fun h => h) hMD hk
    have eb := Sat.ans_let ha hf rfl a1 a2 hb
    have hcs : vI lets K v Ev I q.2.name = Enftype.cau ∨ vI lets K v Ev I q.2.name = Enftype.sup := a3.imp (·.1) (·.1)
    have hcap : Ev q.2.name ∨ ∃ r ∈ lets, r.name = q.2.name ∧ (K.C q.2.name ∨ K.S q.2.name) := by
      by_contra h
      unfold vI at hcs
      rw [if_neg h] at hcs
      split at hcs <;> rcases hcs with h | h <;> cases h
    have hnE : ¬ Ev q.2.name := fun h => by
      rcases hA.2 q.2.name (by rw [hMD]; simp) with h' | ⟨j, h0, h'⟩
      · exact (E.ev _ h).2.1 h'
      · exact (E.ev _ h).2.2.1 j h0 h'
    obtain ⟨r, hr, er, hc⟩ := hcap.resolve_left hnE
    have hv : vI lets K v Ev I q.2.name = v r.name := by unfold vI; rw [if_pos hcap, er]
    rw [← er] at hc
    obtain ⟨k, k1, k2⟩ : ∃ k : Bool, (if k then K.C r.name else K.S r.name) ∧ v r.name = et k :=
      hc.elim (fun h => ⟨true, h, E.vC r hr h⟩) fun h => ⟨false, h, E.vS r hr h⟩
    obtain ⟨cs, d, b1, b2, b3⟩ := g2 k (by rw [hb, eb, hv, k2])
    obtain ⟨p0, post, hl⟩ := List.append_of_mem hr
    obtain ⟨D', m0, c1, c2, c3, c4, c5, c6, -, c7, c8, c9⟩ := hD.each p0 r post hl
    have hT : TSol (ccA (start ctx) lets K v Ev I lets m).C m0 r k (I r.name k) ((if k then dC else dS) r.name) (if k then D'.cauSols else D'.supSols) := by
      cases k
      · exact c9 k1
      · exact c8 k1
    obtain ⟨ss, sI, t1, t2, t3, -, t5⟩ := hT
    have hD' : M.find q.2.name = some D' := by rw [← er, hA.1 _ (List.mem_map_of_mem hr)]; exact c1
    rcases find_got b1 with ⟨-, -, h | h⟩ | ⟨D2, sols, s2, d1, d2, d3, d4, d5⟩
    · rw [hD'] at h; cases h
    · rw [hb] at h; cases h
    · rw [hD'] at d1; cases d1
      rw [t1] at d2; cases d2
      have : s2 = sI := found_one E.hb ha hf t2 (i := I r.name k) (fun j hj => vI_tag E hr hj) t3 d3
      subst this
      refine ⟨p0, r, post, hl, by rw [e1, er, hN _ hq], by rw [e2, er], k, k1, D', m0, _, s2.2.1, s2.2.2, c1, c5, c6, t1, ?_, ?_, ?_⟩
      · rw [b2, d4]; exact List.mem_of_getElem? t3
      · rw [b3, d5, er]
      · rw [b2, d4]; exact t5

/-- `rebuildLet` gives back the clauses of the LET `p`, with the held LETs `H`. -/
def LetBack (sg : Sig) (H : List LetD) (p : String × TLet) : Prop := ∃ css, (p.2.checks.mapM fun (r, d) => rebuildLet sg H r d) = some css ∧ css.flatten = p.2.clauses

theorem let_back {sg : Sig} {lets K dC dS m p} {st : St} (h : LetGot lets K dC dS m st.recipes p) (hr : RecAll sg lets m st) : LetBack sg st.held p := by
  rcases h with ⟨h1, h2⟩ | ⟨q, r, post, -, -, -, k, -, D, m0, ss, c, d, a1, -, -, a2, a3, a4, -⟩
  · exact ⟨[], by rw [h2]; rfl, by rw [h1]; rfl⟩
  · obtain ⟨-, b1, b2⟩ := hr _ _ a1
    obtain ⟨rc, b3, b4⟩ := b2 k ss a2
    have h5 := b4 ss a2 _ a3 st.held (List.Subset.refl _)
    rw [b1] at b3
    have h6 : p.2.checks = [(rc, d)] := by
      rw [a4]; unfold letCheck
      have : (r.name ++ if k = true then "#cau" else "#sup") = r.name ++ kd k := by cases k <;> rfl
      rw [this, b3]
    dsimp only at h5
    exact ⟨[p.2.clauses], by rw [h6]; simp [h5], by simp⟩

/-- **C11: the typing accepts**, and one of its solutions, made from the clauses `Δ`, has a constraint with one answer, for which `compileLets` gives a result:
    for each LET no clauses, or those made from its own `Δ`. -/
theorem types_ok {lf : LFormula TVar} (E : Env ctx lf.lets K v Ev dC dS) {u : Kind} {D W : Nat → TVar → Prop} {Δ : List DC}
    (ty : TyD K true u lf.formula D W Δ) (sh : Shape.Sh (Allow Ev lf.lets) lf.formula) :
    ∃ nf m I, types ctx lf = .ok (.possible [nf]) ∧ Done ctx lf.lets K v Ev dC dS I lf.lets m ∧ Agr (start ctx) lf.lets lf.lets m nf.letMap ∧
      ∃ sols cs c d s out, nf.sols = .possible sols ∧ (cs, c, d) ∈ sols ∧ Constr.solve (Constr.acSimplify c) = [s] ∧ Sat.Fits (vI lf.lets K v Ev I) s ∧
        compileLets nf.letMap s nf.recipes = .ok (some out) ∧ InvC m ((K.cut (Allow Ev lf.lets)).up m).G u D W cs ∧ Mat m Δ cs ∧
        (∀ p ∈ out, LetGot lf.lets K dC dS m nf.recipes p) ∧
        ∃ H, nf.mainReplay = some ((ctx.b, ctx.allowTable, H), m, lf.formula) ∧ replay { ctx with held := H } m .cau lf.formula d = some cs ∧ (∀ p ∈ out, LetBack ctx.sg H p) ∧
        ∀ q ∈ nf.letMap, (∃ r ∈ lf.lets, q.1 = r.name ∧ m.find r.name = some q.2) ∨ ∃ j, start ctx ≤ j ∧ q.1 = heldName j ∧ HeldAll.Fit ctx m (Allow Ev lf.lets) q.2 := by
  have hfold := fold_ok E lf.lets [] rfl (fun _ _ => 0) [] {} ⟨fun _ _ => rfl, (fun e d h => by cases h), (fun _ h => nomatch h), fun p le q h => by simp at h⟩ (fun _ h => by cases h)
  obtain ⟨I, m, st1, h1, hD, hI, hU⟩ := hfold
  have hU1 : Keeps.Ok ctx st1 := hU ⟨rfl, fun _ h => nomatch h⟩
  have hP : ∀ n, Allow Ev lf.lets n → Allow Ev lf.lets n ∧ EF.reservedName n = false := fun n hn => ⟨hn, by
    rcases hn with h | h
    · exact (E.ev n h).2.2.2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h; exact E.notres r hr⟩
  have hs : ∀ e, Allow Ev lf.lets e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p := fun e he h0 x hx => by
    rcases he with h | h
    · obtain ⟨⟨p, h1, -⟩, -⟩ := E.ev e h; rw [hx] at h1; exact ⟨p, Option.some.inj h1⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      obtain ⟨p, q, e1⟩ := List.append_of_mem hr
      obtain ⟨D, m0, h5, -⟩ := hD.each p r q e1
      rw [h0] at h5; cases h5
  have hT := Shape.total (P := Allow Ev lf.lets) E.hz hP hs _ lf.formula (Nat.lt_succ_self _) sh
  have pc : Pol true Enftype.cau := by first | exact .inl rfl | exact .inr rfl
  obtain ⟨w, st2, h2⟩ : ∃ w st2, aux ctx m .cau lf.formula st1 = .ok (w, st2) := by
    letI := CC.trivial
    obtain ⟨w, st2, h2, -⟩ := exact_held hT true _ pc st1 hI
    exact ⟨w, st2, h2⟩
  have hU2 : Keeps.Ok ctx st2 := (Keeps.aux (I := Keeps.Ok ctx) Keeps.ok_next _ _ _ (Nat.le_refl _) _ _ _ hU1 h2).1
  generalize hM : st2.held.foldl (fun (m : LetMap) h => AMap.set m h.name h) m = M
  have hheld : ∀ n ∈ nms lf.lets, n ∉ st2.held.map (·.name) := fun n hn h => by
    obtain ⟨d, hd, e⟩ := List.mem_map.1 h
    obtain ⟨j, h0, hj⟩ := hU2.2 d hd
    obtain ⟨r, hr, e2⟩ := List.mem_map.1 hn
    exact E.held r hr j h0 (by rw [e2, ← e, hj])
  have hA : Agr (start ctx) lf.lets lf.lets m M := by
    refine ⟨fun n hn => by rw [← hM]; exact (foldl_find _ _ n).1 (hheld n hn), fun n hn => ?_⟩
    rw [← hM] at hn
    rcases (foldl_find _ _ n).2 hn with h | h
    · obtain ⟨d, hd, e⟩ := List.mem_map.1 h
      obtain ⟨j, h0, hj⟩ := hU2.2 d hd
      exact .inr ⟨j, h0, by rw [← e, hj]⟩
    · left; by_contra h'; exact h (hD.out n h')
  letI := ccA (start ctx) lf.lets K v Ev I lf.lets m
  have hK := names_ok E (List.append_nil _).symm hD
  obtain ⟨δ, k1, k2⟩ := by_ofD E.h21.quant hK (ty.on ((K.le_cut _).trans (Caps.le_up m _ _)) (sh_names _ sh))
  obtain ⟨w', st', h3, hinv, -, h4, h5⟩ := exact_held hT true _ pc st1 hI
  rw [h2] at h3; cases h3
  obtain ⟨cs, d', hi, he⟩ := h5 δ k1
  have hr := (h4 cs d' hi.triv).1 st2.held (List.Subset.refl _)
  obtain ⟨sols, c, rfl, hm, hC⟩ := hi
  have k3 := k2 _ pc _ _ _ he hr
  obtain ⟨s, h7, h8⟩ := Sat.solve_one E.hb (hC _ (vI_good E I) M hA).1 (hC _ (vI_good E I) M hA).2.1
  have hrep := replay_all pc E.hz hP hs sh hI h2
  let nf : NFormula := NFormula.mk ((lf.lets.map toD ++ st2.held).map (·.name)) (st2.held.map (·.name)) M (.possible sols)
    (some ((ctx.b, ctx.allowTable, st2.held), m, lf.formula)) st2.recipes st2.nowReplays st2.tableReplays st2.aggReplays
  have ht : types ctx lf = .ok (.possible [nf]) := by
    have hstep : (fun (r : LetMap × List Err) (le : LetD) => (do
          let (m, errors) := r
          let (m, errors) ← typeLet ctx m errors le
          let tag (kind : String) (v : Sols) := v.map (tagOptions (le.name ++ kind))
          let m := match m.find le.name with
            | some df => m.set le.name { df with cauSols := tag "#cau" df.cauSols, supSols := tag "#sup" df.supSols }
            | none => m
          return (m, errors) : Enf.EM (LetMap × List Err))) = stepM ctx := rfl
    unfold types
    dsimp only
    have h1' := h1
    rw [← hstep] at h1'
    simp only [StateT.run', bind, StateT.bind]
    erw [h1']
    simp only [Except.bind, liftE, StateT.lift, get, getThe, MonadStateOf.get, StateT.get, h2, hrep, pure, StateT.pure, Except.pure, bind, StateT.bind, hU2.1]
    simp only [nf, hM]; rfl
  obtain ⟨stx, -, hin⟩ := types_inv ht nf (.head _)
  obtain ⟨out, h9⟩ := Sat.compile_ok E.hb nf.recipes (fun p hp => (hin.each p hp).1) (hC _ (vI_good E I) M hA) h7 h8
  have hG := lets_got E hD hA (fun p hp => (hin.each p hp).1) hC h7 h8 h9
  have hrec : RecAll ctx.sg lf.lets m st2 := by
    have h := fold_rec E.hash E.nodup lf.lets [] rfl ([], []) {} _ _ (fun n D h => by cases h) h1
    have h2' := Reb.at_aux (H := st1.held) (R := st1.recipes) st1 _ _ ⟨List.Subset.refl _, rfl⟩ h2
    intro n D hD
    obtain ⟨a, b, c⟩ := h n D hD
    refine ⟨a, b, fun k ss hk => ?_⟩
    obtain ⟨r, c1, c2⟩ := c k ss hk
    exact ⟨r, by rw [h2'.2]; exact c1, fun ss e s hs H' hH => c2 ss e s hs H' (List.Subset.trans h2'.1 hH)⟩
  refine ⟨nf, m, I, ht, hD, hA, sols, cs, c, d', s, out, rfl, hm, h7, h8, h9, k3.1, k3.2, hG, st2.held, rfl, hr, fun p hp => let_back (hG p hp) hrec, fun q hq => ?_⟩
  change q ∈ M at hq
  rw [← hM] at hq
  rcases mem_fold _ hq with h | ⟨h, h1, rfl⟩
  · have hf := hD.own q h
    have : q.1 ∈ nms lf.lets := by by_contra h'; rw [hD.out _ h'] at hf; cases hf
    obtain ⟨r, hr1, hr2⟩ := List.mem_map.1 this
    exact .inl ⟨r, hr1, hr2.symm, by rw [hr2]; exact hf⟩
  · obtain ⟨j, h0, hj⟩ := hU2.2 h h1
    exact .inr ⟨j, h0, hj, hinv h h1⟩
end
end GuardKeep
