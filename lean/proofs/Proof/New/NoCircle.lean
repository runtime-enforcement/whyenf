/-
  **No circle among the lets of a policy** (`no_circle`): the rounds of `predMap` and `monMaps` place every let.
  `front_ok`: what `maps_total` asks holds of the result of `lformula`, if `NamesApart` holds of the typed formula.
  `policy_apart`: it does, after `renameLets`.
-/
import Proof.New.TypeNames
import Proof.New.FrontOrder
import Proof.New.LetEnds
import Proof.Front.Chain
import Proof.Front.Checked
import Proof.Compiler.OblGuard
import Efc.Export

namespace EnfflashVerified.NoCircle
open Efc EnfflashVerified.EnfNames EnfflashVerified.FrontNames EnfflashVerified.FreshNames
open EnfflashVerified.LetMapOrder (NamesOk heldName digits start)
open Efc.EF (startAt stems san isEnding)
open Efc.Pol (renameLets resugar lets names)

/-! ### The names that the passes make -/

theorem isEnding_num (k : ℕ) {u : List Char}
    (hu : u ∈ [[], ['_','d','d'], ['_','p','o','s'], ['_','n','e','g'], ['_','d','d','_','p','o','s'], ['_','d','d','_','n','e','g']]) :
    isEnding ('_' :: ((toString k).toList ++ u)) = true := by
  have hd := digits k
  have hne : (toString k).toList ≠ [] := by
    rw [show toString k = k.repr from rfl, Nat.toList_repr]; exact Nat.toDigits_ne_nil
  obtain ⟨c, t, ht⟩ := List.exists_cons_of_ne_nil hne
  rw [ht] at hd ⊢
  have hu' : u.dropWhile Char.isDigit = u := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 : (t ++ u).dropWhile Char.isDigit = u := by
    rw [List.dropWhile_append_of_pos fun c hc => hd c (List.mem_cons_of_mem _ hc), hu']
  simp only [isEnding, List.cons_append, hd c List.mem_cons_self, if_true, h1]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem san_num (k : ℕ) : san (toString k) = toString k := rfl

theorem san_dot (r : String) (k : ℕ) : san s!"{r}_{k}" = san r ++ "_" ++ toString k := rfl

/-- What the passes make of a let `r`: `r` with an ending, also if `_pos` or `_neg` follows. -/
theorem of_ending {r x : String} (h : Of r x) (e : String) (he : e ∈ ends) :
    x = r ∨ ∃ t, san (x ++ e) = san r ++ t ∧ isEnding t.toList = true := by
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨y, rfl | ⟨k, rfl⟩, rfl | rfl⟩ := h
  · exact .inl rfl
  · refine .inr ⟨"_dd" ++ e, ?_, ?_⟩
    · rw [ddName, san_append, san_append, String.append_assoc]
      rcases he with rfl | rfl | rfl <;> rfl
    · rcases he with rfl | rfl | rfl <;> decide
  · refine .inr ⟨"_" ++ toString k ++ e, ?_, ?_⟩
    · rw [san_append, san_dot]; simp only [String.append_assoc]
      rcases he with rfl | rfl | rfl <;> rfl
    · rw [String.toList_append, String.toList_append]
      rcases he with rfl | rfl | rfl <;> exact isEnding_num k (by decide)
  · refine .inr ⟨"_" ++ toString k ++ ("_dd" ++ e), ?_, ?_⟩
    · rw [ddName, san_append, san_append, san_dot]; simp only [String.append_assoc]
      rcases he with rfl | rfl | rfl <;> rfl
    · rw [String.toList_append, String.toList_append]
      rcases he with rfl | rfl | rfl <;> exact isEnding_num k (by decide)

theorem num_last (k : ℕ) (a : String) : ∃ c, (a ++ toString k).toList.getLast? = some c ∧ c.isDigit = true := by
  have hne : (toString k).toList ≠ [] := by
    rw [show toString k = k.repr from rfl, Nat.toList_repr]; exact Nat.toDigits_ne_nil
  refine ⟨(toString k).toList.getLast hne, ?_, digits k _ (List.getLast_mem hne)⟩
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne]

/-- The last character of such a name, other than `r`: a digit after a `_`, or `d`. -/
theorem of_last {r x : String} (h : Of r x) :
    x = r ∨ x.toList.getLast? = some 'd' ∨ '_' ∈ x.toList ∧ ∃ c, x.toList.getLast? = some c ∧ c.isDigit = true := by
  obtain ⟨y, hy, rfl | rfl⟩ := h
  · rcases hy with rfl | ⟨k, rfl⟩
    · exact .inl rfl
    · exact .inr (.inr ⟨by rw [show s!"{r}_{k}" = r ++ "_" ++ toString k from rfl]; simp [String.toList_append], num_last k (r ++ "_")⟩)
  · exact .inr (.inl (by simp [ddName, String.toList_append]))

theorem part_last {a e : String} (he : e = "_pos" ∨ e = "_neg") :
    (a ++ e).toList.getLast? = some 's' ∨ (a ++ e).toList.getLast? = some 'g' := by
  rcases he with rfl | rfl <;> simp [String.toList_append]

/-! ### The whole front end -/

/-- The names of the typed formula are apart from those that the compiler makes: no let with an ending is one of them, and no
    deadline table from `n0` on (after `san`). -/
structure NamesApart (n0 : ℕ) (f : TyFormula) : Prop where
  lets : ∀ r ∈ lNames f, ∀ s ∈ fNames f, ∀ e, isEnding e.toList = true → san s ≠ san r ++ e
  held : ∀ i, n0 ≤ i → ∀ e ∈ ends, ∀ s ∈ fNames f, san s ≠ "Held" ++ toString i ++ e

theorem NamesApart.parts {n0 : ℕ} {f g : TyFormula} (hA : NamesApart n0 f)
    (h1 : ∀ x ∈ fNames g, x ∈ fNames f ∨ ∃ r ∈ lNames f, Of r x) (h2 : ∀ x ∈ lNames g, ∃ r ∈ lNames f, Of r x)
    {x e : String} (hx : x ∈ lNames g) (he : e = "_pos" ∨ e = "_neg") : x ++ e ∉ fNames g := by
  have he' : e ∈ FreshNames.ends := by rcases he with rfl | rfl <;> simp [FreshNames.ends]
  have hi : isEnding e.toList = true := by rcases he with rfl | rfl <;> decide
  have hs : san e = e := by rcases he with rfl | rfl <;> rfl
  obtain ⟨r, hr, ho⟩ := h2 x hx
  have no : x ++ e ∉ fNames f := fun h => by
    rcases of_ending ho e he' with rfl | ⟨t, ht, hi'⟩
    · exact hA.lets _ hr _ h e hi (by rw [san_append, hs])
    · exact hA.lets _ hr _ h t hi' ht
  intro h
  rcases h1 _ h with h | ⟨r', hr', ho'⟩
  · exact no h
  · rcases of_last ho' with h | h | ⟨-, c, h, hc⟩
    · exact no (h ▸ lNames_sub f _ hr')
    · rcases part_last (a := x) he with h' | h' <;> · rw [h] at h'; simp at h'
    · rcases part_last (a := x) he with h' | h' <;> · rw [h] at h'; cases h'; revert hc; decide

theorem NamesApart.table {n0 : ℕ} {f g : TyFormula} (hA : NamesApart n0 f)
    (h1 : ∀ x ∈ fNames g, x ∈ fNames f ∨ ∃ r ∈ lNames f, Of r x) {i : ℕ} (hi : n0 ≤ i) {e : String} (he : e ∈ ["", "_pos", "_neg"]) :
    heldName i ++ e ∉ fNames g := by
  have he' : e ∈ FreshNames.ends := he
  have hs : san (heldName i ++ e) = "Held" ++ toString i ++ e := by
    rw [san_append, show heldName i = "Held" ++ toString i from rfl, san_append, san_num]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> rfl
  have no : heldName i ++ e ∉ fNames f := fun h => hA.held i hi e he' _ h hs
  intro h
  rcases h1 _ h with h | ⟨r, hr, ho⟩
  · exact no h
  · rcases of_last ho with h | h | ⟨h, c, hl, hc⟩
    · exact no (h ▸ lNames_sub f _ hr)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | he
      · obtain ⟨c, hc, hc'⟩ := num_last i "Held"
        rw [String.append_empty, show heldName i = "Held" ++ toString i from rfl, hc] at h
        cases h; revert hc'; decide
      · rcases part_last (a := heldName i) he with h' | h' <;> · rw [h] at h'; simp at h'
    · -- a digit is last, so `e = ""`, but there is no `_` in `Held k`
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | he
      · rw [String.append_empty, show heldName i = "Held" ++ toString i from rfl, String.toList_append, List.mem_append] at h
        rcases h with h | h
        · revert h; decide
        · exact absurd (digits i _ h) (by decide)
      · rcases part_last (a := heldName i) he with h' | h' <;> · rw [hl] at h'; cases h'; revert hc; decide

/-- **What `maps_total` asks of the front end's lets holds**, if the typed formula's names are `NamesApart`. -/
theorem front_ok {n0 : ℕ} {fs : Bool} {f0 : TyFormula} {evs : List String} {lf : LFormula TVar}
    (hc : frontChecks fs false f0 evs = .ok ()) (h : lformula fs false f0 evs = .ok lf) (hA : NamesApart n0 f0) :
    letsScoped lf.lets = true ∧ NamesOk n0 lf := by
  obtain ⟨-, f2, f5, h2, -, -, -, -, -, h5, -, -, -, hp⟩ := Front.frontChecks_spec hc
  obtain ⟨-, hpr, -, -, hnd, ls, g, n', -, hrun, -, hd, -, -⟩ := Front.pullChecks_spec hp
  obtain ⟨e1, e2⟩ := Front.lformula_spec h h2 h5 hrun
  obtain ⟨n1, n2⟩ := front_names (fs := fs) h2 h5
  have := FrontOrder.front_namesOk (n0 := n0) (origin := lf.origin) (drop := false) (Front.pullLetsRun_of hrun) ⟨_, hrun⟩ hpr hnd hd
    (fun r hr => ⟨hA.parts n1 n2 (letNames_sub _ r hr) (.inl rfl), hA.parts n1 n2 (letNames_sub _ r hr) (.inr rfl)⟩) fun i hi e he => hA.table n1 hi he
  obtain ⟨l, fm, o⟩ := lf
  dsimp only at e1 e2 this ⊢
  subst e1; subst e2
  exact this

/-! ### From the policy -/

/-- **After `renameLets`, the names of the typed formula are apart from those that the compiler makes.** -/
theorem policy_apart {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {m : Bool}
    (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (h1 : typedCopy sg (firstPass m f) = .ok f0) : NamesApart (startAt sg.eventNames) f0 := by
  obtain ⟨n1, n2⟩ := TypeNames.front0_names hs h1
  refine ⟨fun r hr' s hs' e he => renameLets_apart hr (n2 r hr') (List.mem_append_right _ (n1 s hs').1) he, fun i hi e he s hs' => ?_⟩
  rcases (n1 s hs').2 with h | h
  · exact held_let hr h i he
  · exact held_event hi he h

theorem front_of {fs : Bool} {sg : Efc.Sig} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} (h : verifiedFront fs sg f = .ok (f0, nf)) :
    ∃ m lf, typedCopy sg (firstPass m f) = .ok f0 ∧
      lformulaChecked fs false f0 (sg.usedNames f0) = .ok lf ∧ Enf.enforce sg Span.zero true lf = .ok nf := by
  have go : ∀ m, (do
      let f0 ← typedCopy sg (firstPass m f)
      let nf ← Enf.enforce sg Span.zero true (← lformulaChecked fs false f0 (sg.usedNames f0))
      pure (f0, nf) : Except String _) = .ok (f0, nf) → ∃ m lf, typedCopy sg (firstPass m f) = .ok f0 ∧
      lformulaChecked fs false f0 (sg.usedNames f0) = .ok lf ∧ Enf.enforce sg Span.zero true lf = .ok nf := fun m h => by
    simp only [Bridge.ok_bind] at h
    obtain ⟨g0, h1, lf, h3, nf', h4, h⟩ := h
    cases h
    exact ⟨m, lf, h1, h3, h4⟩
  unfold verifiedFront at h
  dsimp only at h
  split at h
  · rename_i r hr; cases h; exact go false hr
  · split at h
    · rename_i r hr; cases h; exact go true hr
    · cases h

theorem types_of {sg : Efc.Sig} {lf : LFormula TVar} {nf : Enf.NFormula} (h : Enf.enforce sg Span.zero true lf = .ok nf) :
    ∃ ctx : Enf.Ctx, ctx.sg = sg ∧ Enf.types ctx lf = .ok (.possible [nf]) := by
  have last : ∀ {v : Enf.Verdict Enf.NFormula}, (match v with
      | .impossible _ => throw "this formula is not enforceable"
      | .possible [nf] => pure nf
      | .possible _ => throw "Assert_failure: enforce" : Except String Enf.NFormula) = .ok nf → v = .possible [nf] := fun {v} h => by
    split at h
    · cases h
    · cases h; rfl
    · cases h
  unfold Enf.enforce at h
  dsimp only at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  obtain ⟨w, hw, h⟩ := Bridge.ok_bind.1 h
  split at h
  · obtain ⟨v, hv, h⟩ := Bridge.ok_bind.1 h
    exact ⟨_, rfl, last h ▸ hv⟩
  · rw [pure_bind] at h
    exact ⟨_, rfl, last h ▸ hw⟩

/-- **No circle**, for every policy that comes to the extraction: `renameLets`, `resugar` and `verifiedFront` give `f0` and `nf`. Then the rounds of `predMap` and `monMaps` place every let, for each
    solution `sol`: in the extraction (`lm.filter keep`), after `downgradeFilterLets`, and after `revalidate`. -/
theorem no_circle {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool}
    (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    {sol : Enf.BMap} {lm : AMap Enf.TLet} (hc : Enf.compileLets nf.letMap sol nf.recipes = .ok (some lm))
    (keep : String × Enf.TLet → Bool) (cs : List Enf.Clause) :
    let m := Enf.downgradeFilterLets (lm.filter keep) cs
    (∃ x, Enf.predMap (lm.filter keep) = .ok x) ∧ (∃ x, Enf.predMap m = .ok x) ∧ (∃ x, EF.monMaps m = .ok x) ∧
      ∀ {sg tnf tnf' strict}, tnf.letMap = m → EF.revalidate sg tnf strict = .ok tnf' →
        (∃ x, Enf.predMap tnf'.letMap = .ok x) ∧ ∃ x, EF.monMaps tnf'.letMap = .ok x := by
  obtain ⟨m, lf, h1, h3, h4⟩ := front_of hf
  obtain ⟨hk, h3, -, -⟩ := Front.lformulaChecked_eq h3
  obtain ⟨sc, nk⟩ := front_ok hk h3 (policy_apart hr hs h1)
  obtain ⟨ctx, rfl, ht⟩ := types_of h4
  exact ⟨LetMapOrder.predMap_total sc nk ht List.mem_cons_self hc keep, LetMapOrder.maps_total sc nk ht List.mem_cons_self hc keep cs⟩

/-! ### What the extraction gives

It is in `IO` (it asks z3). `Can X a`: a run of `X` can end with `a`. -/

def Can {α} (X : ExceptT String IO α) (a : α) : Prop := ∃ w w', X w = .ok (.ok a) w'

theorem can_bind {α β} {X : ExceptT String IO α} {f : α → ExceptT String IO β} {b} (h : Can (X >>= f) b) : ∃ a, Can X a ∧ Can (f a) b := by
  obtain ⟨w, w', h⟩ := h
  change (EST.bind X (ExceptT.bindCont f)) w = _ at h
  unfold EST.bind at h
  split at h
  · rename_i r w1 h1
    cases r with
    | error e => cases h
    | ok a => exact ⟨a, ⟨w, w1, h1⟩, w1, w', h⟩
  · cases h

theorem can_pure {α} {a b : α} (h : Can (pure a) b) : a = b := by
  obtain ⟨w, w', h⟩ := h
  cases h; rfl

theorem can_throw {α} {e : String} {b : α} (h : Can (throw e) b) : False := by
  obtain ⟨w, w', h⟩ := h
  cases h

/-- The recipes that `compileLets` gives with the lets' clauses are among those it reads. -/
theorem checks_from {m : Enf.LetMap} {sol : Enf.BMap} {recipes : List (String × Enf.LetRecipe)} {lm : AMap Enf.TLet}
    (h : Enf.compileLets m sol recipes = .ok (some lm)) :
    ∀ q ∈ ((lm.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)).flatMap (·.checks), ∃ k, (k, q.1) ∈ recipes := by
  have look : ∀ {l : List (String × Enf.LetRecipe)} {k r}, l.lookup k = some r → (k, r) ∈ l := by
    intro l
    induction l with
    | nil => intro k r h; cases h
    | cons p l ih =>
      intro k r h
      rw [List.lookup_cons] at h
      split at h
      · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
      · exact .tail _ (ih h)
  have right : ∀ {α β : Type} {R : β → Prop} {l : List α} {l' : List β}, List.Forall₂ (fun _ => R) l l' → ∀ p ∈ l', R p := by
    intro α β R l l' h
    induction h with
    | nil => simp
    | cons h1 _ ih => exact List.forall_mem_cons.2 ⟨h1, ih⟩
  have chk : ∀ key cau d, ∀ q ∈ Enf.letCheck recipes key cau d, ∃ k, (k, q.1) ∈ recipes := by
    intro key cau d q hq
    unfold Enf.letCheck at hq
    split at hq
    · split at hq
      · rename_i r e; rw [List.mem_singleton.1 hq]; exact ⟨_, look e⟩
      · cases hq
    · cases hq
  unfold Enf.compileLets at h
  obtain ⟨out, h1, h2⟩ := Enf.except_bind_ok h
  have h2 : out.mapM id = some lm := Except.ok.inj h2
  have hall := LetMapOrder.mapM_kept (R := fun _ (p : String × Enf.TLet) => ∀ q ∈ p.2.checks, ∃ k, (k, q.1) ∈ recipes) (fun p q h0 => ?_) h1 h2
  · intro q hq
    obtain ⟨tl, htl, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 htl
    rw [List.mem_mergeSort] at hp
    exact right hall p hp q hq
  · obtain ⟨k, le⟩ := p
    dsimp only at h0
    split at h0 <;>
    · obtain ⟨e, -, h0⟩ := Enf.except_bind_ok h0
      have h0 := Except.ok.inj h0
      simp only [Option.map_eq_some_iff] at h0
      obtain ⟨⟨cs, ch⟩, hch, rfl⟩ := h0
      dsimp only
      have one : ∀ (cau : Bool) cs ch, (Enf.findLetClauses m sol le.name cau).map (fun (cs, d) => (cs, Enf.letCheck recipes le.name cau d)) = some (cs, ch) →
          ∀ q ∈ ch, ∃ k, (k, q.1) ∈ recipes := by
        intro cau cs ch h
        obtain ⟨⟨a, b⟩, -, h⟩ := Option.map_eq_some_iff.1 h
        cases h; exact chk _ _ _
      revert hch
      repeat' split
      all_goals first
        | exact one _ _ _
        | intro h; cases h; exact fun _ h => by cases h
        | intro h
          simp only [Seq.seq, Functor.map, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨g, ⟨⟨a, x⟩, ha, rfl⟩, ⟨b, y⟩, hb, h⟩ := h
          cases h
          intro q hq
          exact (List.mem_append.1 hq).elim (one _ _ _ (Option.map_eq_some_iff.2 ha) q) (one _ _ _ (Option.map_eq_some_iff.2 hb) q)

/-- A result of `solution`. -/
def Result (nf : Enf.NFormula) (t : Enf.TNFormula) : Prop :=
  ∃ sol lm, ∃ keep : String × Enf.TLet → Bool, ∃ cs, Enf.compileLets nf.letMap sol nf.recipes = .ok (some lm) ∧
    t.letMap = Enf.downgradeFilterLets (lm.filter keep) cs ∧
    (∃ d, t.mainReplay = nf.mainReplay.map fun (c, m, f) => (c, m, f, d)) ∧ (∀ x ∈ t.letNames, x ∈ nf.letNames) ∧
    ∀ q ∈ t.letChecks, ∃ k, (k, q.1) ∈ nf.recipes

theorem can_lift {α} {x : Except String α} {a : α} (h : Can (liftM x) a) : x = .ok a := by
  obtain ⟨w, w', h⟩ := h
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

theorem ok_bind {α β} {x : Except String α} {f : α → Except String β} {b : β} (h : x >>= f = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem solution_result {sg nf clauses constr d t q} (h : Enf.solution sg nf clauses constr d = .ok (some (t, q))) : Result nf t := by
  unfold Enf.solution at h
  dsimp only at h
  split at h
  · cases h
  · rename_i sol _ _
    obtain ⟨r, h1, h⟩ := ok_bind h
    rcases r with _ | lm
    · cases h
    · dsimp only at h
      obtain ⟨_, -, h⟩ := ok_bind h
      split at h
      · cases h
      · cases h
        exact ⟨sol, lm, _, _, h1, rfl, ⟨_, rfl⟩, fun _ hx => List.mem_of_mem_filter hx, checks_from h1⟩

theorem try_result {sg nf clauses constr d t} (h : Can (Enf.trySolution sg nf clauses constr d) (some t)) : Result nf t := by
  unfold Enf.trySolution at h
  obtain ⟨r, h1, h⟩ := can_bind h
  have h1 := can_lift h1
  rcases r with _ | ⟨t', q⟩
  · cases can_pure h
  · dsimp only at h
    obtain ⟨b, -, h⟩ := can_bind h
    cases b <;> cases can_pure h
    exact solution_result h1

theorem firstGood_result {α} {build : Enf.TNFormula → Except String α} {sg nf a} (h : Enf.firstGood build sg nf = some a) :
    ∃ t, build t = .ok a ∧ Result nf t := by
  unfold Enf.firstGood at h
  split at h
  · cases h
  · obtain ⟨⟨clauses, constr, d⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at h
    split at h
    · rename_i t _ hs
      cases hb : build t with
      | error e => rw [hb] at h; cases h
      | ok b => rw [hb] at h; cases h; exact ⟨t, hb, solution_result hs⟩
    · cases h

theorem can_forIn {α β} {f : α → β → ExceptT String IO (ForInStep β)} {I : β → Prop}
    (hf : ∀ x b, I b → ∀ s, Can (f x b) s → I s.value) : ∀ {l : List α} {b r}, I b → Can (forIn l b f) r → I r
  | [], _, _, hb, h => by rw [List.forIn_nil] at h; exact can_pure h ▸ hb
  | x :: l, b, r, hb, h => by
      rw [List.forIn_cons] at h
      obtain ⟨s, h1, h⟩ := can_bind h
      have := hf x b hb s h1
      cases s with
      | done b' => exact can_pure h ▸ this
      | yield b' => exact can_forIn hf this h

theorem extract_result {good sg nf t} (h : Can (Enf.extractWith good sg nf) t) : Result nf t := by
  unfold Enf.extractWith at h
  split at h
  · exact (can_throw h).elim
  · dsimp only at h
    obtain ⟨⟨a, bad, both⟩, h1, h⟩ := can_bind h
    obtain ⟨ha, hb, hc⟩ := can_forIn
      (I := fun s => (∀ t, s.1 = some t → Result nf t) ∧ (∀ t, s.2.1 = some t → Result nf t) ∧ ∀ t, s.2.2 = some t → Result nf t)
      (by
        rintro ⟨clauses, constr, d⟩ ⟨a, bad, both⟩ ⟨-, hb, hc⟩ s hs
        dsimp only at hb hc hs
        obtain ⟨o, h1, hs⟩ := can_bind hs
        have no : ∀ t, (none : Option Enf.TNFormula) = some t → Result nf t := fun _ h => by cases h
        rcases o with _ | r
        · cases can_pure hs; exact ⟨no, hb, hc⟩
        have hr : ∀ t, some r = some t → Result nf t := fun _ h => by cases h; exact try_result h1
        dsimp only at hs
        split at hs
        · split at hs <;> cases can_pure hs
          · exact ⟨no, hb, hr⟩
          · exact ⟨no, hb, hc⟩
        split at hs
        · cases can_pure hs; exact ⟨hr, hb, hc⟩
        split at hs <;> cases can_pure hs
        · exact ⟨no, hr, hc⟩
        · exact ⟨no, hb, hc⟩)
      ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩ h1
    dsimp only at h ha hb hc
    rcases a with _ | a
    · dsimp only at h
      obtain ⟨_, -, h⟩ := can_bind h
      split at h
      · rename_i r hr
        cases can_pure h
        rcases bad with _ | b
        · exact hc _ hr
        · exact hb _ hr
      · exact (can_throw h).elim
    · cases can_pure h; exact ha _ rfl

/-- **No circle in what the solutions give**: the rounds of `predMap` and `monMaps` place every let of a result `t`, and of
    `t` after `revalidate`, which the compiler makes of it. -/
theorem result_no_circle {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula}
    {fs : Bool} (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    {t : Enf.TNFormula} (ht : Result nf t) :
    (∃ x, Enf.predMap t.letMap = .ok x) ∧ (∃ x, EF.monMaps t.letMap = .ok x) ∧
      ∀ {sg' t' strict}, EF.revalidate sg' t strict = .ok t' →
        (∃ x, Enf.predMap t'.letMap = .ok x) ∧ ∃ x, EF.monMaps t'.letMap = .ok x := by
  obtain ⟨sol, lm, keep, cs, hc, e, -⟩ := ht
  obtain ⟨-, h1, h2, h3⟩ := no_circle hr hs hf hc keep cs
  exact ⟨e ▸ h1, e ▸ h2, fun h => h3 e h⟩

/-- The same for the extraction, whatever z3 answers. -/
theorem extract_no_circle {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula}
    {fs : Bool} (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    {t : Enf.TNFormula} (ht : Can (Enf.extract sg nf) t) :
    (∃ x, Enf.predMap t.letMap = .ok x) ∧ (∃ x, EF.monMaps t.letMap = .ok x) ∧
      ∀ {sg' t' strict}, EF.revalidate sg' t strict = .ok t' →
        (∃ x, Enf.predMap t'.letMap = .ok x) ∧ ∃ x, EF.monMaps t'.letMap = .ok x :=
  result_no_circle hr hs hf (extract_result ht)

/-- The same for the solution that `firstGood` takes, without z3. -/
theorem firstGood_no_circle {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula}
    {fs : Bool} (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    {α : Type} {build : Enf.TNFormula → Except String α} {a : α} (h : Enf.firstGood build sg nf = some a) :
    ∃ t, build t = .ok a ∧ (∃ x, Enf.predMap t.letMap = .ok x) ∧ (∃ x, EF.monMaps t.letMap = .ok x) ∧
      ∀ {sg' t' strict}, EF.revalidate sg' t strict = .ok t' →
        (∃ x, Enf.predMap t'.letMap = .ok x) ∧ ∃ x, EF.monMaps t'.letMap = .ok x := by
  obtain ⟨t, hb, ht⟩ := firstGood_result h
  exact ⟨t, hb, result_no_circle hr hs hf ht⟩
end EnfflashVerified.NoCircle
#print axioms EnfflashVerified.NoCircle.extract_no_circle
#print axioms EnfflashVerified.NoCircle.firstGood_no_circle
#print axioms EnfflashVerified.NoCircle.front_ok
#print axioms EnfflashVerified.NoCircle.policy_apart
#print axioms EnfflashVerified.NoCircle.no_circle
