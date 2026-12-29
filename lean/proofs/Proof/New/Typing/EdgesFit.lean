/-
  **Levels for the compiler's flow graph** (D4, the edges, second part). `Levels`: what the termination test of the paper gives (`flowTest_levels`), said of
  the clauses `Δ`, `dC`, `dS` of the typing and of the LETs. `edges_fit`: then some levels fit each edge of `flowEdges`, so `dataflowViolation` is false.
-/
import Proof.New.Typing.Edges
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
open Efc Efc.Enf AuxAll AuxRules AtomsOf EnfflashVerified.LoadProof EnfflashVerified.LetMapOrder
namespace GuardKeep

/-- `L` fits the flows from the atoms `C` to the arguments `ts` of `n`: a variable at `(a, i)` that `ts[j]` uses. -/
def Flow1 (L : String × Nat → Nat) (sg : Sig) (C : String → List TT → Prop) (ts : List TT) (n : String) : Prop :=
  ∀ a args, C a args → ∀ (i : Nat) x ty, args[i]? = some (.var (x, ty)) → ∀ (j : Nat) t ty', ts[j]? = some t → (x, ty') ∈ Efc.Term.fvList [t] →
    L (a, i) + (if termStable sg t then 0 else 1) ≤ L (n, j)

/-- The event of the effect: the event itself, or the request for a LET. -/
def tgt (lets : List (LetDef TVar)) (d : Eff) : String := open Classical in if d.e ∈ nms lets then req (!d.sup) d.e else d.e

/-- **Levels for the flows of the typing.** -/
structure Levels (sg : Sig) (lets : List (LetDef TVar)) (K : Caps) (dC dS : String → List DC) (Δ : List DC) (L : String × Nat → Nat) : Prop where
  main : ∀ d ∈ Δ, Flow1 L sg (fun a args => (a, args) ∈ ats d.cond) d.eff.ts (tgt lets d.eff)
  part : ∀ r ∈ lets, ∀ k : Bool, (if k then K.C r.name else K.S r.name) → ∀ d ∈ (if k then dC else dS) r.name,
    Flow1 L sg (fun a args => (a, args) ∈ ats d.cond ∨ args = r.args.map (fun (v, _) => dummyVar v) ∧ a = req k r.name) d.eff.ts (tgt lets d.eff)
  rows : ∀ r ∈ lets, ∀ a args, (a, args) ∈ ats r.body → ∀ (k : Nat) z ty, args[k]? = some (.var (z, ty)) → ∀ (i : Nat) y, (r.args.map (·.1.1))[i]? = some y →
    (y ∈ resOf r.body → L (a, k) + 1 ≤ L (r.name, i)) ∧ (z = y → L (a, k) ≤ L (r.name, i))

theorem mem_guardAtoms {P : String → List TT → Prop} {t : Trigger} (h : ∀ g ∈ t.guards, AllA P g) {a args} (ha : (a, args) ∈ guardAtoms t) : P a args := by
  unfold guardAtoms at ha
  obtain ⟨g, hg, e⟩ := List.mem_filterMap.1 ha
  obtain ⟨κ, h1, h2⟩ := List.mem_flatten.1 hg
  have := gparts.1 (gf_form.2 (h κ h1 g h2))
  split at e
  · rename_i hf; cases e; rw [hf] at this; exact this
  · rename_i hf; cases e; rw [hf] at this; exact this.1
  · cases e

theorem mem_occurs {atoms : List (String × List TT)} {x : String} {s} (h : s ∈ occurs atoms x) :
    ∃ args ty, (s.1, args) ∈ atoms ∧ args[s.2]? = some (.var (x, ty)) := by
  unfold occurs at h
  obtain ⟨⟨a, args⟩, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨⟨t, i⟩, h3, h4⟩ := List.mem_filterMap.1 h2
  have h3 := List.mem_zipIdx_iff_getElem?.1 h3
  dsimp only at h3 h4
  split at h4
  · rename_i y ty _ he
    cases he
    split at h4
    · rename_i hx; cases h4; rw [beq_iff_eq] at hx; subst hx; exact ⟨args, ty, h1, h3⟩
    · cases h4
  · cases h4

section
variable {ctx : Ctx} {lets : List (LetDef TVar)} {K : Caps} {v : String → Enftype} {Ev : String → Prop} {dC dS : String → List DC} {I : String → Bool → Nat}

/-- The levels for the compiler's names. -/
noncomputable def lev (n0 : Nat) (lets : List (LetDef TVar)) (L : String × Nat → Nat) (B : Nat) (p : String × Nat) : Nat :=
  open Classical in if ∃ j, n0 ≤ j ∧ p.1 = heldName j then B else L (bs lets p.1, p.2)

theorem lev_nm (E : Env ctx lets K v Ev dC dS) (H : EndsOk lets Ev) {m : LetMap} (hm : ∀ n, m.find n ≠ none → n ∈ nms lets) {L B a e i}
    (ha : Nm lets Ev a) (h : RN m a e) : lev (start ctx) lets L B (e, i) = L (a, i) := by
  unfold lev
  rw [if_neg (by rintro ⟨j, h0, hj⟩; exact nm_held E hm ha h j h0 hj)]
  dsimp only
  rw [rn_bs E H hm ha h]

/-- The names of a clause's effects. -/
theorem em_tgt {m : LetMap} (hm : ∀ n, m.find n ≠ none → n ∈ nms lets) {ef : Effect} {d : Eff} (hd : d.e ∈ nms lets → m.find d.e ≠ none) (h : EM m ef d)
    {r ts} (he : (match ef with
      | .cau r a | .sup r a | .evCau _ r a _ | .evSup _ r a _ | .nextCau _ r a | .nextSup _ r a => some (r, a)
      | .nextTT _ => none) = some (r, ts)) : ts = d.ts ∧ RN m (tgt lets d) r := by
  have base : ∀ {n}, Base m d n → (d.sup = true → (m.find d.e).isSome = true) → n = tgt lets d := by
    rintro n (⟨h1, rfl⟩ | ⟨h1, rfl⟩) _
    · unfold tgt; rw [if_neg fun h => hd h h1]
    · unfold tgt; rw [if_pos (hm _ (Option.isSome_iff_ne_none.1 h1))]; cases d.sup <;> rfl
  cases ef with
  | cau | evCau | nextCau =>
    cases he
    obtain ⟨-, h1, h2, n, h3, h4⟩ := h
    exact ⟨h1, base h3 h2 ▸ h4⟩
  | sup | nextSup =>
    cases he
    obtain ⟨-, h1, h2, h3, h4⟩ := h
    refine ⟨h1, ?_⟩
    unfold tgt; rw [if_neg fun h => hd h h3]; exact h4
  | _ => exact h.elim

theorem tgt_nm {d : Eff} (h : Allow Ev lets d.e) : Nm lets Ev (tgt lets d) := by
  unfold tgt; split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl h

/-- The edges of one clause. -/
theorem clause_fit (E : Env ctx lets K v Ev dC dS) (H : EndsOk lets Ev) {m : LetMap} (hm : ∀ n, m.find n ≠ none → n ∈ nms lets) {L B} {cl : Clause}
    (h : ∀ ef ∈ cl.effects, ∃ d : Eff, EM m ef d ∧ Allow Ev lets d.e ∧ (d.e ∈ nms lets → m.find d.e ≠ none) ∧ ∃ C : String → List TT → Prop,
      (∀ g ∈ cl.trigger.guards, AllA (fun e ts => ∃ a, C a ts ∧ RN m a e) g) ∧ (∀ a ts, C a ts → Nm lets Ev a) ∧ Flow1 L ctx.sg C d.ts (tgt lets d)) :
    ∀ e ∈ clauseEdges ctx.sg cl, lev (start ctx) lets L B e.1 + (if e.2.2 then 1 else 0) ≤ lev (start ctx) lets L B e.2.1 := by
  intro e he
  unfold clauseEdges at he
  obtain ⟨⟨r, ts⟩, h1, h2⟩ := List.mem_flatMap.1 he
  obtain ⟨⟨t, j⟩, h3, h4⟩ := List.mem_flatMap.1 h2
  obtain ⟨⟨x, ty'⟩, h5, h6⟩ := List.mem_flatMap.1 h4
  obtain ⟨⟨a', i⟩, h7, rfl⟩ := List.mem_map.1 h6
  obtain ⟨args, ty, h8, h9⟩ := mem_occurs h7
  have h3 := List.mem_zipIdx_iff_getElem?.1 h3
  unfold effectTargets at h1
  obtain ⟨ef, h10, h11⟩ := List.mem_filterMap.1 h1
  obtain ⟨d, k1, k2, k3, C, k4, k5, k6⟩ := h ef h10
  obtain ⟨rfl, h12⟩ := em_tgt hm k3 k1 h11
  obtain ⟨a, h13, h14⟩ := mem_guardAtoms k4 h8
  dsimp only at h3 h9 h14 ⊢
  rw [lev_nm E H hm (k5 _ _ h13) h14, lev_nm E H hm (tgt_nm k2) h12]
  have := k6 a args h13 i x ty h9 j t ty' h3 h5
  cases hs : termStable ctx.sg t <;> simpa [hs] using this

/-- The names in the guards of a held LET are names of the policy. -/
theorem held_names {m : LetMap} {P : String → Prop} {ld : LetD} (h : HeldAll.Fit ctx m P ld) {t rs} (ht : letSource ld = some (t, rs)) {a args}
    (ha : (a, args) ∈ guardAtoms t) : P a := by
  obtain ⟨i, f, hs, h1, h2, -, -, h3⟩ := h
  simp only [letSource, h3, Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, -⟩ := ht
  obtain ⟨w, a0, ps, inner, args', h4, h5⟩ := HeldAll.spec_way h1
  have hin : EnfflashVerified.EnfNames.NF P inner := by
    cases h5 with
    | own => exact h2.names
    | @cols r trms _ hf _ =>
      intro n hn
      refine h2.names n ?_
      obtain ⟨form, inf⟩ := f
      dsimp only [F.form] at hf
      subst hf
      simpa [mkF, fNames, formNames] using hn
  rw [HeldAll.make_form] at h4
  split at h4
  · cases h4
  split at h4
  · cases h4
  rename_i t1 e1
  split at h4
  · cases h4
  rename_i g0 hg0
  cases h4
  have ht1 : EnfflashVerified.EnfNames.NT P t1 := by
    clear h1 h3 h5 ha hg0
    induction ps generalizing t1 with
    | nil => cases e1; exact EnfflashVerified.EnfNames.nt_make hin
    | cons y ps ih =>
      rw [List.foldr_cons] at e1
      cases e2 : ps.foldr (quantStep ctx m true) (some (Trigger.make inner)) with
      | none => rw [e2] at e1; simp [quantStep] at e1
      | some t2 =>
        rw [e2] at e1
        simp only [quantStep, Option.bind_some] at e1
        split at e1
        · cases e1
        · exact EnfflashVerified.EnfNames.nt_pull (ih _ e2) e1
  unfold guardAtoms at ha
  obtain ⟨g, hg, e⟩ := List.mem_filterMap.1 ha
  obtain ⟨κ, k1, k2⟩ := List.mem_flatten.1 hg
  have := ht1.2 κ k1 g k2
  obtain ⟨form, inf⟩ := g
  dsimp only [F.form] at e
  split at e
  · cases e; exact this a (by simp [fNames, formNames])
  · cases e; exact this a (by simp [fNames, formNames])
  · cases e

theorem tgt_find {m : LetMap} {q : List (LetDef TVar)} (hq : ∀ n ∈ nms q, m.find n ≠ none) {A : String → Prop} {n : String}
    (h : Allow Ev q n) (E : Env ctx lets K v Ev dC dS) : n ∈ nms lets → m.find n ≠ none := fun hn => by
  rcases h with h | h
  · exact ((E.ev n h).2.1 hn).elim
  · exact hq n h

/-- **Some levels fit all edges**, for the solution of `types_ok`. -/
theorem edges_fit (E : Env ctx lets K v Ev dC dS) (H : EndsOk lets Ev) {m : LetMap} (hD : Done ctx lets K v Ev dC dS I lets m) {Δ : List DC} {cs : List Clause}
    (hn : ∀ d ∈ Δ, Allow Ev lets d.eff.e ∧ NamesIn (Allow Ev lets) d.cond) (hM : Mat m Δ cs) {rec : List (String × LetRecipe)} {out : AMap TLet}
    (hG : ∀ p ∈ out, LetGot lets K dC dS m rec p) {NM : LetMap}
    (hN : ∀ q ∈ NM, (∃ r ∈ lets, q.1 = r.name ∧ m.find r.name = some q.2) ∨ ∃ j, start ctx ≤ j ∧ q.1 = heldName j ∧ HeldAll.Fit ctx m (Allow Ev lets) q.2)
    {cls : List Clause} (hC : ∀ c ∈ cls, c ∈ cs ∨ ∃ p ∈ out, c ∈ p.2.clauses) {L} (hL : Levels ctx.sg lets K dC dS Δ L) :
    ∃ L' : String × Nat → Nat, ∀ e ∈ flowEdges ctx.sg NM cls, L' e.1 + (if e.2.2 then 1 else 0) ≤ L' e.2.1 := by
  have hm : ∀ n, m.find n ≠ none → n ∈ nms lets := fun n h => by by_contra h'; exact h (hD.out n h')
  have hm' : ∀ n ∈ nms lets, m.find n ≠ none := fun n h => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    obtain ⟨p, q, e⟩ := List.append_of_mem hr
    obtain ⟨D, m0, h1, -⟩ := hD.each p r q e
    rw [h1]; simp
  have hnm : ∀ {c : TF} {A : String → Prop}, (∀ n, A n → Allow Ev lets n) → NamesIn A c → ∀ a ts, (a, ts) ∈ ats c → Nm lets Ev a := fun hA h a ts ha =>
    .inl (hA _ ((ha_ats _).1 h _ ha))
  -- a bound for the held LETs, which no clause reads
  obtain ⟨B, hB⟩ : ∃ B, ∀ e ∈ flowEdges ctx.sg NM cls, L (bs lets e.1.1, e.1.2) + 1 ≤ B := by
    generalize flowEdges ctx.sg NM cls = es
    induction es with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons e es ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (L (bs lets e.1.1, e.1.2) + 1), fun e' he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact Nat.le_max_right _ _
      · exact (hB e' he).trans (Nat.le_max_left _ _)
  refine ⟨lev (start ctx) lets L B, fun e he => ?_⟩
  have hB := hB e he
  unfold flowEdges at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
    rcases hC c hc with hc | ⟨p, hp, hc⟩
    · refine clause_fit E H hm (cl := c) (fun ef hef => ?_) e he
      obtain ⟨d, h1, h2, h3⟩ := hM c hc ef hef
      exact ⟨d.eff, h2, (hn d h1).1, hm' _, _, h3.2, hnm (fun _ h => h) (hn d h1).2, hL.main d h1⟩
    · rcases hG p hp with ⟨h, -⟩ | ⟨q, r, post, hl, -, -, k, hk, D, m0, ss, c0, d0, h1, h2, h3, -, -, -, h4⟩
      · rw [h] at hc; cases hc
      · have hr : r ∈ lets := by rw [hl]; simp
        have hsub : ∀ n ∈ nms q, n ∈ nms lets := fun n h => by rw [hl]; simpa [nms] using .inl (by simpa [nms] using h)
        have hA : ∀ n, Allow Ev q n → Allow Ev lets n := fun n h => h.imp id (hsub n)
        have hm0 : ∀ n, m0.find n ≠ none → n ∈ nms lets := fun n h => by by_contra h'; exact h (h3 n fun h => h' (hsub n h))
        have hq0 : ∀ n ∈ nms q, m0.find n ≠ none := fun n h => by rw [h2 n h]; exact hm' n (hsub n h)
        obtain ⟨ok, sh⟩ := E.ok q r post hl
        have hnn := letOk_names ok sh
        have hnn : ∀ d ∈ (if k then dC else dS) r.name, Allow Ev q d.eff.e ∧ NamesIn (Allow Ev q) d.cond := by
          cases k
          · exact hnn.2 hk
          · exact hnn.1 hk
        refine clause_fit E H hm0 (cl := c) (fun ef hef => ?_) e he
        obtain ⟨d, k1, k2, -, k3⟩ := h4 c hc ef hef
        refine ⟨d.eff, k2, hA _ (hnn d k1).1, tgt_find (A := Ev) hq0 (hnn d k1).1 E, _, fun g hg => ha_monoL (fun n ts h => ?_) _ (k3 g hg), fun a ts h => ?_,
          hL.part r hr k hk d k1⟩
        · rcases h with ⟨a, h5, h6⟩ | ⟨h5, h6⟩
          · exact ⟨a, .inl h5, h6⟩
          · refine ⟨n, .inr ⟨h5, ?_⟩, .refl⟩
            rw [h6]; cases k <;> rfl
        · rcases h with h | ⟨-, rfl⟩
          · exact hnm hA (hnn d k1).2 a ts h
          · exact .inr ⟨_, _, rfl⟩
  · obtain ⟨⟨n, ld⟩, hq, he⟩ := List.mem_flatMap.1 he
    -- an edge comes from an atom of a guard
    obtain ⟨t, rs, a, args, i, z, ty, j, y, hs, ha, hz, e1, e2, hy, hf⟩ : ∃ t rs a args i z ty j y, letSource ld = some (t, rs) ∧ (a, args) ∈ guardAtoms t ∧
        args[i]? = some (.var (z, ty)) ∧ e.1 = (a, i) ∧ e.2.1 = (n, j) ∧ (ld.args.map (·.1.1))[j]? = some y ∧
        (e.2.2 = true ∧ y ∈ rs ∨ e.2.2 = false ∧ z = y) := by
      dsimp only at he
      unfold letEdges at he
      split at he
      · cases he
      rename_i t rs hs
      obtain ⟨⟨⟨⟨x, tx⟩, ox⟩, j⟩, h1, h2⟩ := List.mem_flatMap.1 he
      have h1 := List.mem_zipIdx_iff_getElem?.1 h1
      dsimp only at h1 h2
      have hy : (ld.args.map (·.1.1))[j]? = some x := by rw [List.getElem?_map, h1]; rfl
      split at h2
      · rename_i hx
        obtain ⟨⟨a, args⟩, h3, h4⟩ := List.mem_flatMap.1 h2
        obtain ⟨⟨t', i⟩, h5, h6⟩ := List.mem_filterMap.1 h4
        have h5 := List.mem_zipIdx_iff_getElem?.1 h5
        dsimp only at h5 h6
        split at h6
        · rename_i u _ he'
          cases he'; cases h6
          exact ⟨t, rs, a, args, i, u.1, u.2, j, x, hs, h3, h5, rfl, rfl, hy, .inl ⟨rfl, by simpa using hx⟩⟩
        · cases h6
      · obtain ⟨⟨a, i⟩, h3, rfl⟩ := List.mem_map.1 h2
        obtain ⟨args, ty, h4, h5⟩ := mem_occurs h3
        exact ⟨t, rs, a, args, i, x, ty, j, x, hs, h4, h5, rfl, rfl, hy, .inr ⟨rfl, rfl⟩⟩
    rw [e1] at hB ⊢
    rw [e2]
    rcases hN _ hq with ⟨r, hr, hq1, h1⟩ | ⟨j', h0, hq1, h1⟩
    · dsimp only at hq1 h1
      obtain ⟨p, q, hl⟩ := List.append_of_mem hr
      obtain ⟨D, m0, d1, -, d3, d4, d5, d6, d7, -⟩ := hD.each p r q hl
      rw [h1] at d1; cases d1
      have hsub : ∀ n ∈ nms p, n ∈ nms lets := fun n h => by rw [hl]; simpa [nms] using .inl (by simpa [nms] using h)
      have hm0 : ∀ n, m0.find n ≠ none → n ∈ nms lets := fun n h => by by_contra h'; exact h (d6 n fun h => h' (hsub n h))
      obtain ⟨d8, rfl⟩ := d7 t rs hs
      obtain ⟨b, h2, h3⟩ := mem_guardAtoms d8 ha
      obtain ⟨-, sh⟩ := E.ok p r q hl
      have hb : Nm lets Ev b := .inl (((ha_ats _).1 (shB_names sh) _ h2).imp id (hsub b))
      rw [lev_nm E H hm0 hb h3, hq1, lev_nm E H hm0 (.inl (.inr (List.mem_map_of_mem hr))) .refl]
      obtain ⟨r1, r2⟩ := hL.rows r hr b args h2 i z ty hz j y (by rw [← d3]; exact hy)
      rcases hf with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rw [f1]; exact r1 f2
      · rw [f1]; exact r2 f2
    · dsimp only at hq1 h1
      have hb : Nm lets Ev a := .inl (held_names h1 hs ha)
      have hx : lev (start ctx) lets L B (n, j) = B := by unfold lev; rw [if_pos ⟨j', h0, hq1⟩]
      rw [hx, lev_nm E H hm hb .refl]
      dsimp only at hB
      rw [bs_self E H hb] at hB
      split <;> omega

/-- **The search does not refuse the solution for its flows** (D4). -/
theorem flows_ok (E : Env ctx lets K v Ev dC dS) (H : EndsOk lets Ev) {m : LetMap} (hD : Done ctx lets K v Ev dC dS I lets m) {Δ : List DC} {cs : List Clause}
    (hn : ∀ d ∈ Δ, Allow Ev lets d.eff.e ∧ NamesIn (Allow Ev lets) d.cond) (hM : Mat m Δ cs) {rec : List (String × LetRecipe)} {out : AMap TLet}
    (hG : ∀ p ∈ out, LetGot lets K dC dS m rec p) {NM : LetMap}
    (hN : ∀ q ∈ NM, (∃ r ∈ lets, q.1 = r.name ∧ m.find r.name = some q.2) ∨ ∃ j, start ctx ≤ j ∧ q.1 = heldName j ∧ HeldAll.Fit ctx m (Allow Ev lets) q.2)
    {cls : List Clause} (hC : ∀ c ∈ cls, c ∈ cs ∨ ∃ p ∈ out, c ∈ p.2.clauses) {L} (hL : Levels ctx.sg lets K dC dS Δ L) :
    dataflowViolation ctx.sg NM cls = false :=
  let ⟨L', h⟩ := edges_fit E H hD hn hM hG hN hC hL; noViolation L' h
end
end GuardKeep
