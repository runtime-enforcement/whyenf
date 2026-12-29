/-
  **`rebuildLet` gives back the clauses of each LET** (D4): for every run of `typeLet`, the recipe that it records and the derivation of any of the LET's
  solutions give that solution's clauses, with the held LETs of the end or more.
-/
import Proof.New.Typing.ReplayMono
import Proof.New.Typing.Out
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf EnfflashVerified.LetMapOrder EnfflashVerified.LoadProof
namespace Reb
open GuardKeep (kd et)

def Po {α : Type} (I : St → Prop) (x : Enf.EM α) (Q : α → St → Prop) : Prop := ∀ s r s', I s → x s = .ok (r, s') → Q r s'
section
variable {α β : Type} {I : St → Prop} {Q : α → St → Prop} {R : β → St → Prop}
theorem po_bind {x : Enf.EM α} {k : α → Enf.EM β} (hx : Po I x Q) (hk : ∀ a, Po (Q a) (k a) R) : Po I (x >>= k) R := by
  intro s r s' hs h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := except_bind_ok (x := x s) (k := fun p => k p.1 p.2) h
  exact hk a _ _ _ (hx _ _ _ hs h1) h2
theorem po_pure {a : α} (h : ∀ s, I s → Q a s) : Po I (pure a : Enf.EM α) Q := by intro s r s' hs e; cases e; exact h s hs
theorem po_lift {x : Except String α} (h : ∀ a s, x = .ok a → I s → Q a s) : Po I (liftE x) Q := by
  intro s r s' hs e
  have e : (x >>= fun a => (.ok (a, s) : Except String (α × St))) = .ok (r, s') := e
  obtain ⟨a, h1, h2⟩ := except_bind_ok e
  cases h2; exact h _ _ h1 hs
theorem po_get {Q : St → St → Prop} (h : ∀ s, I s → Q s s) : Po I (get : Enf.EM St) Q := by intro s r s' hs e; cases e; exact h _ hs
theorem po_mod {f : St → St} {Q : PUnit → St → Prop} (h : ∀ s, I s → Q ⟨⟩ (f s)) : Po I (modify f : Enf.EM PUnit) Q := by intro s r s' hs e; cases e; exact h _ hs
theorem po_mod' {f : St → St} : Po I (modify f : Enf.EM PUnit) fun _ s' => ∃ s, I s ∧ s' = f s := by intro s r s' hs e; cases e; exact ⟨s, hs, rfl⟩
theorem po_mono {x : Enf.EM α} {I' : St → Prop} {Q' : α → St → Prop} (h : Po I x Q) (hi : ∀ s, I' s → I s) (hq : ∀ a s, Q a s → Q' a s) : Po I' x Q' :=
  fun s r s' hs e => hq _ _ (h _ _ _ (hi _ hs) e)
end

/-- What `rebuildLet` makes of one part. -/
def part (sg : Sig) (H : List LetD) (n : String) (args : List TT) (p : LetPart) (d : Deriv) : Option (List Clause) :=
  (replay { sg, b := p.b, allowTable := p.allowTable, held := H } p.m p.t p.body d).map fun cs =>
    ((fixSols p.m [(cs, Constr.conj [], Deriv.leaf)]).flatMap (·.1)).map (guardLetClause n args p.t)
/-- The part `p` gives back the solutions of `w`. -/
def RP (sg : Sig) (H : List LetD) (n : String) (args : List TT) (p : LetPart) (w : Sols) : Prop :=
  ∀ ss, w = .possible ss → ∀ s ∈ ss, ∀ H', H ⊆ H' → part sg H' n args p s.2.2 = some s.1
theorem RP.up {sg H H1 n args p w} (h : RP sg H n args p w) (hs : H ⊆ H1) : RP sg H1 n args p w := fun ss e s h1 H' h2 => h ss e s h1 H' (List.Subset.trans hs h2)

theorem replay_spec {ctx : Ctx} {m : LetMap} {t : Enftype} {f : TF} {v w : Sols} (e : replaySols ctx m t f v = .ok w) :
    ∀ ss, w = .possible ss → ∀ s ∈ ss, replay ctx m t f s.2.2 = some s.1 := by
  unfold replaySols at e
  cases v with
  | impossible _ => cases e; intro ss h; cases h
  | possible ss =>
    dsimp only at e
    cases hp : f.plain with
    | false => rw [hp] at e; cases e
    | true =>
      rw [hp] at e
      obtain ⟨ss', h1, e⟩ := except_bind_ok (x := ss.mapM _) e
      cases e
      intro ss2 h2; cases h2
      refine PlainAll.mapM_all (P := fun s : Sol => replay ctx m t f s.2.2 = some s.1) (fun s hs b hb => ?_) h1
      obtain ⟨cs, c, d⟩ := s
      split at hb
      · rename_i cs' h3
        split at hb
        · cases hb
        · cases hb; exact h3
      · cases hb

theorem rp_of {ctx : Ctx} {m : LetMap} {t : Enftype} {f : TF} {w : Sols} {H H1 : List LetD} (hs : H ⊆ H1) (n : String) (args : List TT)
    (h : ∀ ss, w = .possible ss → ∀ s ∈ ss, replay { ctx with held := H } m t f s.2.2 = some s.1) (g : Constr → Constr) :
    RP ctx.sg H1 n args { b := ctx.b, allowTable := ctx.allowTable, held := H, m, t, body := f }
      ((w.map (fixSols m)).map (·.map fun (s : Sol) => (s.1.map (guardLetClause n args t), g s.2.1, s.2.2))) := by
  intro ss e s hs1 H' hH
  cases w with
  | impossible _ => cases e
  | possible ss0 =>
    cases e
    obtain ⟨s1, h1, rfl⟩ := List.mem_map.1 hs1
    obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 h1
    have := Mono.mono (ctx := { ctx with held := H }) (m := m) (H := H') (List.Subset.trans hs hH) _ s0.2.2 t f (Nat.le_refl _) _ (h _ rfl s0 h0)
    unfold part
    dsimp only at this ⊢
    rw [this]
    simp [fixSols]

/-- The state holds at least `H`, and its recipes are `R`. -/
def At (H : List LetD) (R : List (String × LetRecipe)) (s : St) : Prop := H ⊆ s.held ∧ s.recipes = R
theorem at_aux {ctx : Ctx} {m : LetMap} {f : TF} {t : Enftype} {H R} : Po (At H R) (aux ctx m t f) fun _ => At H R := fun s r s' hs e =>
  (Keeps.aux (I := At H R) (fun s h hs _ => ⟨fun x hx => List.mem_append_left _ (hs.1 hx), hs.2⟩) _ _ _ (Nat.le_refl _) _ _ _ hs e).1

variable {ctx : Ctx} {m : LetMap}
theorem auxSols_rp {ld : LetD} {H R} : Po (At H R) (typeLetAuxSols ctx m ld) fun r s => At H R s ∧
    RP ctx.sg s.held ld.name (ld.args.map fun (v, _) => dummyVar v) r.2.2.1 r.1 ∧ RP ctx.sg s.held ld.name (ld.args.map fun (v, _) => dummyVar v) r.2.2.2 r.2.1 := by
  unfold typeLetAuxSols
  refine po_bind at_aux fun a => ?_
  refine po_bind (Q := fun st s => At H R s ∧ s = st) (po_get fun s h => ⟨h, rfl⟩) fun st => ?_
  refine po_bind (Q := fun b s => (At H R s ∧ st.held ⊆ s.held) ∧ ∀ ss, b = .possible ss → ∀ s ∈ ss, replay { ctx with held := st.held } m Enftype.cau ld.body s.2.2 = some s.1)
    (po_lift fun b s hb hs => ⟨⟨hs.1, by rw [hs.2]; exact List.Subset.refl _⟩, replay_spec hb⟩) fun b => ?_
  refine po_bind (Q := fun _ s => (At H R s ∧ st.held ⊆ s.held) ∧ ∀ ss, b = .possible ss → ∀ s ∈ ss, replay { ctx with held := st.held } m Enftype.cau ld.body s.2.2 = some s.1)
    (fun s r s' hs e => ⟨⟨at_aux s r s' hs.1.1 e, (at_aux (H := st.held) (R := R) s r s' ⟨hs.1.2, hs.1.1.2⟩ e).1⟩, hs.2⟩) fun c => ?_
  refine po_bind (Q := fun st2 s => (((At H R s ∧ st.held ⊆ s.held) ∧ ∀ ss, b = .possible ss → ∀ s ∈ ss, replay { ctx with held := st.held } m Enftype.cau ld.body s.2.2 = some s.1)) ∧ s = st2)
    (po_get fun s h => ⟨h, rfl⟩) fun st2 => ?_
  refine po_bind (Q := fun d s => ((((At H R s ∧ st.held ⊆ s.held) ∧ ∀ ss, b = .possible ss → ∀ s ∈ ss, replay { ctx with held := st.held } m Enftype.cau ld.body s.2.2 = some s.1)) ∧ s = st2) ∧
      ∀ ss, d = .possible ss → ∀ s ∈ ss, replay { ctx with held := st2.held } m Enftype.sup ld.body s.2.2 = some s.1)
    (po_lift fun d s hd hs => ⟨hs, replay_spec hd⟩) fun d => ?_
  refine po_pure fun s h => ⟨h.1.1.1.1, ?_, ?_⟩
  · exact rp_of h.1.1.1.2 _ _ h.1.1.2 fun c => Constr.acSimplify (.conj [c, .geq ld.name Enftype.cau, .leq ld.name Enftype.cau])
  · exact rp_of (by rw [h.1.2]; exact List.Subset.refl _) _ _ h.2 fun c => Constr.acSimplify (.conj [c, .geq ld.name Enftype.sup, .leq ld.name Enftype.sup])
theorem letAux_rp {ld : LetD} {t : Trigger} {H R} : Po (At H R) (typeLetAux ctx m ld t) fun r s => At H R s ∧
    RP ctx.sg s.held ld.name (ld.args.map fun (v, _) => dummyVar v) r.2.2.2.2.1 r.1 ∧ RP ctx.sg s.held ld.name (ld.args.map fun (v, _) => dummyVar v) r.2.2.2.2.2 r.2.1 := by
  unfold typeLetAux
  refine po_bind auxSols_rp fun a => ?_
  refine po_bind (Q := fun _ s => _) (po_lift fun _ s _ h => h) fun _ => ?_
  refine po_bind (Q := fun _ s => _) (po_lift fun _ s _ h => h) fun _ => ?_
  exact po_pure fun s h => h

/-! ## `rebuildLet` -/

/-- The recipe `r` gives back the solutions of `w`. -/
def RL (sg : Sig) (H : List LetD) (r : LetRecipe) (w : Sols) : Prop := ∀ ss, w = .possible ss → ∀ s ∈ ss, ∀ H', H ⊆ H' → rebuildLet sg H' r s.2.2 = some s.1

theorem rl_one {sg H n p w} {args : List (TVar × Option Ty)} (h : RP sg H n (args.map fun (v, _) => dummyVar v) p w) : RL sg H { «name» := n, args, parts := [p], extra := none } w := by
  intro ss e s hs H' hH
  have := h ss e s hs H' hH
  unfold part at this
  obtain ⟨cs, h1, h2⟩ := Option.map_eq_some_iff.1 this
  unfold rebuildLet
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, h1, Option.map_some, bind, Option.bind, pure, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [h2]
theorem rl_onex {sg H n p w} {x : TF} {args : List (TVar × Option Ty)} (h : RP sg H n (args.map fun (v, _) => dummyVar v) p w) :
    RL sg H { «name» := n, args, parts := [p], extra := some x } (w.map (withFilter fun flt => andN [flt, x])) := by
  intro ss e s hs H' hH
  cases w with
  | impossible _ => cases e
  | possible ss0 =>
    cases e
    obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs
    have := h _ rfl s0 h0 H' hH
    unfold part at this
    obtain ⟨cs, h1, h2⟩ := Option.map_eq_some_iff.1 this
    unfold rebuildLet
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, h1, Option.map_some, bind, Option.bind, pure, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [h2]; simp [withFilter]
theorem two_of {l : List Sol} {A B : List Sol} (h : List.Forall₂ (fun s ss => s ∈ ss) l [A, B]) : ∃ a b, l = [a, b] ∧ a ∈ A ∧ b ∈ B := by
  cases h with
  | cons ha h => cases h with
    | cons hb h => cases h; exact ⟨_, _, rfl, ha, hb⟩
theorem rl_twox {sg H n p p' w w'} {x : TF} {args : List (TVar × Option Ty)} (h : RP sg H n (args.map fun (v, _) => dummyVar v) p w)
    (h' : RP sg H n (args.map fun (v, _) => dummyVar v) p' w') :
    RL sg H { «name» := n, args, parts := [p, p'], extra := some x } ((Verdict.conj mergeClausesConstr w w').map (withFilter fun flt => andN [flt, x])) := by
  intro ss e s hs H' hH
  cases w <;> cases w' <;> first | (cases e; done) | skip
  cases e
  obtain ⟨s0, h0, rfl⟩ := List.mem_map.1 hs
  obtain ⟨l, h1, rfl⟩ := List.mem_map.1 h0
  obtain ⟨a, b, rfl, ha, hb⟩ := two_of (AuxRules.mem_cartesian.1 h1)
  clear h0 h1 hs
  have r1 := h _ rfl a ha H' hH
  have r2 := h' _ rfl b hb H' hH
  unfold part at r1 r2
  obtain ⟨cs, h1, h2⟩ := Option.map_eq_some_iff.1 r1
  obtain ⟨cs', h1', h2'⟩ := Option.map_eq_some_iff.1 r2
  unfold rebuildLet
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, if_true, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, h1, h1', Option.map_some, bind, Option.bind, pure, List.flatten_cons, List.flatten_nil, List.append_nil]
  simp only [List.map_map] at h2 h2' ⊢
  simp only [withFilter, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
  simp only [← h2, ← h2', fixSols, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]

/-! ## `typeLet` -/

/-- For each kind of solutions of `D` there is a recipe in `rs`, and it gives them back. -/
def Rec (sg : Sig) (H : List LetD) (rs : List (String × LetRecipe)) (D : LetD) : Prop :=
  ∀ k : Bool, ∀ ss, (if k then D.cauSols else D.supSols) = .possible ss → ∃ r, rs.lookup (D.name ++ kd k) = some r ∧
    RL sg H r (if k then D.cauSols else D.supSols)

/-- The recipes of the LET `n` stand before those of before. -/
def More (n : String) (R rs : List (String × LetRecipe)) : Prop := ∃ X, rs = X ++ R ∧ ∀ e ∈ X, ∃ k, e.1 = n ++ kd k
theorem more_refl {n R} : More n R R := ⟨[], rfl, fun _ h => nomatch h⟩
theorem more_cons {n R rs r} (k : Bool) (h : More n R rs) : More n R ((n ++ kd k, r) :: rs) := by
  obtain ⟨X, rfl, h⟩ := h
  exact ⟨_ :: X, rfl, fun e he => (List.mem_cons.1 he).elim (fun h => h ▸ ⟨k, rfl⟩) (h e)⟩

theorem kd_ne (n : String) : ¬ (n ++ "#cau" = n ++ "#sup") := fun h => by
  have := congrArg String.toList h
  simp at this

/-- After `typeLet`. -/
def Aft (sg : Sig) (m : LetMap) (n : String) (H : List LetD) (R : List (String × LetRecipe)) (r : LetMap × List Err) (s : St) : Prop :=
  H ⊆ s.held ∧ More n R s.recipes ∧ (r.1 = m ∨ ∃ ld', r.1 = m.set n ld' ∧ ld'.name = n ∧ Rec sg s.held s.recipes ld')

theorem rec_imp {sg H rs} {D : LetD} {e e' : Err} (h : D.cauSols = .impossible e) (h' : D.supSols = .impossible e') : Rec sg H rs D := fun k ss hk => by
  cases k <;> simp only [if_true, Bool.false_eq_true, if_false, h, h'] at hk <;> cases hk

theorem ne1 (n : String) : ((n ++ "#cau") == (n ++ "#sup")) = false := beq_false_of_ne (kd_ne n)
theorem ne2 (n : String) : ((n ++ "#sup") == (n ++ "#cau")) = false := beq_false_of_ne fun h => kd_ne n h.symm
theorem rec_two {sg H n r1 r2 R} {D : LetD} (hn : D.name = n) (h1 : RL sg H r1 D.cauSols) (h2 : RL sg H r2 D.supSols) :
    Rec sg H ((n ++ "#sup", r2) :: (n ++ "#cau", r1) :: R) D := by
  subst hn
  intro k ss _
  cases k
  · exact ⟨r2, by simp [kd, List.lookup], h2⟩
  · exact ⟨r1, by simp [kd, List.lookup, ne1], h1⟩
theorem rl_imp {sg H r} {e : Err} : RL sg H r (.impossible e) := fun _ h => nomatch h

theorem let_rec {errs : List Err} {ld : LetD} {H R} {e1 e2 : Err} (hc : ld.cauSols = .impossible e1) (hs : ld.supSols = .impossible e2) :
    Po (At H R) (typeLet ctx m errs ld) (Aft ctx.sg m ld.name H R) := by
  have same : ∀ r : List Err, Po (At H R) (pure (m, r) : Enf.EM (LetMap × List Err)) (Aft ctx.sg m ld.name H R) := fun r =>
    po_pure fun s h => ⟨h.1, by rw [h.2]; exact more_refl, .inl rfl⟩
  unfold typeLet
  dsimp only
  split
  · -- since
    split
    · exact same _
    · exact same _
    · exact same _
    · refine po_bind letAux_rp fun a => ?_
      refine po_bind (Q := fun b s => (At H R s ∧ RP ctx.sg s.held ld.name (ld.args.map fun (v, _) => dummyVar v) a.2.2.2.2.2 a.2.1) ∧
        RP ctx.sg s.held ld.name (ld.args.map fun (v, _) => dummyVar v) b.2.2.2.2.1 b.1 ∧ RP ctx.sg s.held ld.name (ld.args.map fun (v, _) => dummyVar v) b.2.2.2.2.2 b.2.1)
        (fun s r s' hs e => by
          have h1 := letAux_rp (H := s.held) (R := R) s r s' ⟨List.Subset.refl _, hs.1.2⟩ e
          exact ⟨⟨⟨List.Subset.trans hs.1.1 h1.1.1, h1.1.2⟩, hs.2.2.up h1.1.1⟩, h1.2⟩) fun b => ?_
      unfold recipe
      refine po_bind po_mod' fun _ => po_bind po_mod' fun _ => po_bind po_mod' fun _ => po_pure ?_
      rintro _ ⟨_, ⟨_, ⟨s, ⟨⟨h, r1⟩, r2, r3⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨h.1, ?_, .inr ⟨_, rfl, rfl, rec_two rfl ?_ ?_⟩⟩
      · exact more_cons false (more_cons true (by rw [h.2]; exact more_refl))
      · dsimp only; split
        · exact rl_onex r2
        · exact rl_imp
      · dsimp only; split
        · exact rl_twox r1 r3
        · exact rl_onex r1
    · exact same _
  · -- once
    split
    · exact same _
    · refine po_bind letAux_rp fun a => ?_
      unfold recipe
      refine po_bind po_mod' fun _ => po_bind po_mod' fun _ => po_pure ?_
      rintro _ ⟨_, ⟨s, ⟨h, r1, r2⟩, rfl⟩, rfl⟩
      refine ⟨h.1, more_cons true (by rw [h.2]; exact more_refl), .inr ⟨_, rfl, rfl, fun k ss hk => ?_⟩⟩
      cases k
      · simp only [Bool.false_eq_true, if_false, hs] at hk; cases hk
      · refine ⟨_, by simp [kd, List.lookup]; rfl, ?_⟩
        rw [if_pos rfl]
        dsimp only
        split
        · exact rl_one r1
        · exact rl_imp
    · exact same _
  · -- prev
    split
    · exact same _
    · refine po_bind letAux_rp fun a => ?_
      refine po_bind (Q := fun _ => At H R) (po_mod fun s h => ⟨h.1.1, h.1.2⟩) fun _ => ?_
      exact po_pure fun s h => ⟨h.1, by rw [h.2]; exact more_refl, .inr ⟨_, rfl, rfl, rec_imp hc hs⟩⟩
    · exact same _
  · split
    · exact same _
    · refine po_bind letAux_rp fun a => ?_
      refine po_bind (Q := fun _ => At H R) (po_mod fun s h => ⟨h.1.1, h.1.2⟩) fun _ => ?_
      exact po_pure fun s h => ⟨h.1, by rw [h.2]; exact more_refl, .inr ⟨_, rfl, rfl, rec_imp hc hs⟩⟩
    · exact same _
  · split
    · exact same _
    · refine po_bind letAux_rp fun a => ?_
      refine po_bind (Q := fun _ => At H R) (po_mod fun s h => ⟨h.1.1, h.1.2⟩) fun _ => ?_
      exact po_pure fun s h => ⟨h.1, by rw [h.2]; exact more_refl, .inr ⟨_, rfl, rfl, rec_imp hc hs⟩⟩
    · exact same _
  · split
    · have fin : ∀ o, Po (At H R) (pure (m.set ld.name { ld with filterTrigger := o }, errs) : Enf.EM (LetMap × List Err)) (Aft ctx.sg m ld.name H R) := fun o =>
        po_pure fun s h => ⟨h.1, by rw [h.2]; exact more_refl, .inr ⟨_, rfl, rfl, rec_imp hc hs⟩⟩
      refine po_bind (Q := fun _ => At H R) (po_mod fun s h => ⟨h.1, h.2⟩) fun _ => ?_
      split
      · refine po_bind (Q := fun _ => At H R) (po_mod fun s h => ⟨h.1, h.2⟩) fun _ => ?_
        exact fin _
      · exact po_bind (Q := fun _ => At H R) (po_pure fun s h => h) fun _ => fin _
    · refine po_bind (Q := fun _ => At H R) (po_mod fun s h => ⟨h.1, h.2⟩) fun _ => ?_
      refine po_bind letAux_rp fun a => ?_
      unfold recipe
      refine po_bind po_mod' fun _ => po_bind po_mod' fun _ => po_pure ?_
      rintro _ ⟨_, ⟨s, ⟨h, r1, r2⟩, rfl⟩, rfl⟩
      exact ⟨h.1, more_cons false (more_cons true (by rw [h.2]; exact more_refl)), .inr ⟨_, rfl, rfl, rec_two rfl (rl_one r1) (rl_one r2)⟩⟩
    · exact same _
end Reb
