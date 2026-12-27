/-
  **No circle among the lets of a policy** (`no_circle`): the rounds of `predMap` and `monMaps` place every let.
  `front_ok`: what `maps_total` asks holds of the result of `lformula`, if `NamesApart` holds of the typed formula.
  `policy_apart`: it does, after `renameLets`.
-/
import Proof.New.TypeNames
import Proof.New.FrontOrder
import Proof.New.LetEnds
import Proof.Front.Chain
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

theorem san_num (k : ℕ) : san (toString k) = toString k := by
  unfold san
  refine if_pos (List.all_eq_true.2 fun c hc => ?_)
  have h : c.isDigit = true := digits k c hc
  have h1 : c.toNat ≤ 57 := by simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  simp only [EF.plainChar, EF.isAlnum, Char.isAlphanum, h, Bool.or_true, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
  exact .inl (by omega)

theorem san_dot (r : String) (k : ℕ) : san s!"{r}.{k}" = san r ++ "_" ++ toString k := by
  rw [show s!"{r}.{k}" = r ++ "." ++ toString k from rfl, san_append, san_append, san_num,
    show san "." = "_" by simp [san, EF.sanSlow, EF.plainChar, EF.isAlnum]; decide]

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

/-- The last character of such a name, other than `r`: a digit after a dot, or `d`. -/
theorem of_last {r x : String} (h : Of r x) :
    x = r ∨ x.toList.getLast? = some 'd' ∨ '.' ∈ x.toList ∧ ∃ c, x.toList.getLast? = some c ∧ c.isDigit = true := by
  obtain ⟨y, hy, rfl | rfl⟩ := h
  · rcases hy with rfl | ⟨k, rfl⟩
    · exact .inl rfl
    · exact .inr (.inr ⟨by rw [show s!"{r}.{k}" = r ++ "." ++ toString k from rfl]; simp [String.toList_append], num_last k (r ++ ".")⟩)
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
  · have hd : '.' ∉ (heldName i ++ e).toList := by
      rw [show heldName i = "Held" ++ toString i from rfl, String.toList_append, String.toList_append]
      simp only [List.mem_append, not_or]
      refine ⟨⟨by decide, fun h => absurd (digits i _ h) (by decide)⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    rcases of_last ho with h | h | ⟨h, -⟩
    · exact no (h ▸ lNames_sub f _ hr)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | he
      · obtain ⟨c, hc, hc'⟩ := num_last i "Held"
        rw [String.append_empty, show heldName i = "Held" ++ toString i from rfl, hc] at h
        cases h; revert hc'; decide
      · rcases part_last (a := heldName i) he with h' | h' <;> · rw [h] at h'; simp at h'
    · exact hd h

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
theorem policy_apart {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f f' : Formula} {f0 : TyFormula} {m : Bool}
    (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (h1 : convertVars (firstPass m f) = .ok f')
    (h2 : typeFormula sg f' = .ok f0) : NamesApart (startAt sg.eventNames) f0 := by
  obtain ⟨n1, n2⟩ := TypeNames.front0_names hs h1 h2
  refine ⟨fun r hr' s hs' e he => renameLets_apart hr (n2 r hr') (List.mem_append_right _ (n1 s hs').1) he, fun i hi e he s hs' => ?_⟩
  rcases (n1 s hs').2 with h | h
  · exact held_let hr h i he
  · exact held_event hi he h

theorem front_of {fs : Bool} {sg : Efc.Sig} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} (h : verifiedFront fs sg f = .ok (f0, nf)) :
    ∃ m f' lf, convertVars (firstPass m f) = .ok f' ∧ typeFormula sg f' = .ok f0 ∧
      lformula fs false f0 (sg.usedNames f0) = .ok lf ∧ Enf.enforce sg Span.zero true lf = .ok nf := by
  have go : ∀ m, (do
      let f0 ← typeFormula sg (← convertVars (firstPass m f))
      let nf ← Enf.enforce sg Span.zero true (← lformula fs false f0 (sg.usedNames f0))
      pure (f0, nf) : Except String _) = .ok (f0, nf) → ∃ m f' lf, convertVars (firstPass m f) = .ok f' ∧ typeFormula sg f' = .ok f0 ∧
      lformula fs false f0 (sg.usedNames f0) = .ok lf ∧ Enf.enforce sg Span.zero true lf = .ok nf := fun m h => by
    simp only [Bridge.ok_bind] at h
    obtain ⟨f', h1, g0, h2, lf, h3, nf', h4, h⟩ := h
    cases h
    exact ⟨m, f', lf, h1, h2, h3, h4⟩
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

/-- An accepted policy passed the front end's checks. -/
theorem checks_of {sg : Efc.Sig} {f : Formula} {f0 : TyFormula} {fs : Bool} {py : Option String} {t : Enf.TNFormula} {o : Fragment.Out}
    (hb : verifiedBuild fs sg f f0 py t = .ok o) : frontChecks fs false f0 (sg.usedNames f0) = .ok () := by
  have : ∃ o, Fragment.build fs sg f0 py t = .ok o := by
    unfold verifiedBuild at hb
    dsimp only at hb
    iterate 4
      split at hb
      · exact absurd hb (Front.throw_bind_ne _ _ _)
      rw [pure_bind] at hb
    split at hb
    · exact absurd hb (Front.throw_bind_ne _ _ _)
    rw [pure_bind] at hb
    obtain ⟨o, h, -⟩ := Bridge.ok_bind.1 hb
    exact ⟨o, h⟩
  obtain ⟨o, h⟩ := this
  unfold Fragment.build at h
  obtain ⟨l, h, -⟩ := Bridge.ok_bind.1 h
  unfold lformulaChecked at h
  obtain ⟨_, h, -⟩ := Bridge.ok_bind.1 h
  exact h

/-- **No circle**, for every policy that passes the front end's checks (`checks_of`: every accepted one does): `renameLets`,
    `resugar` and `verifiedFront` give `f0` and `nf`. Then the rounds of `predMap` and `monMaps` place every let, for each
    solution `sol`: in the extraction (`lm.filter keep`), after `downgradeFilterLets`, and after `revalidate`. -/
theorem no_circle {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool}
    (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hk : frontChecks fs false f0 (sg.usedNames f0) = .ok ())
    {sol : Enf.BMap} {lm : AMap Enf.TLet} (hc : Enf.compileLets nf.letMap sol nf.recipes = .ok (some lm))
    (keep : String × Enf.TLet → Bool) (cs : List Enf.Clause) :
    let m := Enf.downgradeFilterLets (lm.filter keep) cs
    (∃ x, Enf.predMap (lm.filter keep) = .ok x) ∧ (∃ x, Enf.predMap m = .ok x) ∧ (∃ x, EF.monMaps m = .ok x) ∧
      ∀ {sg tnf tnf' strict}, tnf.letMap = m → EF.revalidate sg tnf strict = .ok tnf' →
        (∃ x, Enf.predMap tnf'.letMap = .ok x) ∧ ∃ x, EF.monMaps tnf'.letMap = .ok x := by
  obtain ⟨m, f', lf, h1, h2, h3, h4⟩ := front_of hf
  obtain ⟨sc, nk⟩ := front_ok hk h3 (policy_apart hr hs h1 h2)
  obtain ⟨ctx, rfl, ht⟩ := types_of h4
  exact ⟨LetMapOrder.predMap_total sc nk ht List.mem_cons_self hc keep, LetMapOrder.maps_total sc nk ht List.mem_cons_self hc keep cs⟩
end EnfflashVerified.NoCircle
#print axioms EnfflashVerified.NoCircle.front_ok
#print axioms EnfflashVerified.NoCircle.policy_apart
#print axioms EnfflashVerified.NoCircle.no_circle
