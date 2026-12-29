/-
  **Where the recipes of the LETs come from** (`types_recipes`): each has the name and the parameters of a LET of the front end, and the bodies
  of its parts are parts of this LET's body.
-/
import Proof.New.InOrder

namespace EnfflashVerified.LetMapOrder
open Efc Efc.Enf EnfflashVerified.EnfNames

/-- What holds of the names in the body of the let holds of those in the part. -/
def PartOf (body : TF) (p : LetPart) : Prop := ∀ E A, HasA E A body → HasA E A p.body

/-- The recipe is one of a let of `ls`. -/
def FromLet (ls : List (LetDef TVar)) (r : LetRecipe) : Prop := ∃ d ∈ ls, r.name = d.name ∧ r.args = d.args ∧ ∀ p ∈ r.parts, PartOf d.body p

/-- All the recipes of the state are. -/
def RecsOk (ls : List (LetDef TVar)) (s : St) : Prop := ∀ q ∈ s.recipes, FromLet ls q.2

variable {ctx : Ctx} {m : LetMap} {ls : List (LetDef TVar)}

theorem RecsOk.upd {s s' : St} (h : RecsOk ls s) (e : s'.recipes = s.recipes) : RecsOk ls s' := fun q hq => h q (e ▸ hq)

theorem held_recs {i : Interval} {f : TF} : Post (RecsOk ls) (fun _ => True) (heldOf ctx m i f) := by
  unfold heldOf
  refine post_bind lift_true fun o _ => ?_
  split
  · exact pure_true
  · refine post_bind post_get fun st hst => ?_
    dsimp only
    split
    · exact post_bind pure_true fun _ _ => pure_true
    · exact post_bind (post_set (RecsOk.upd hst rfl)) fun _ _ => post_bind pure_true fun _ _ => pure_true

theorem aux_recs {t : Enftype} {f : TF} : Post (RecsOk ls) (fun _ => True) (aux ctx m t f) :=
  post_aux_of (P := fun _ => True) (fun _ _ _ => held_recs) _ _ _ le_rfl fun _ _ => trivial

theorem letAux_recs {ld : LetD} {t : Trigger} :
    Post (RecsOk ls) (fun r => r.2.2.2.2.1.body = ld.body ∧ r.2.2.2.2.2.body = ld.body) (typeLetAux ctx m ld t) := by
  unfold typeLetAux
  refine post_bind (post_auxSols_of (P := fun _ => True) (fun _ _ _ => held_recs) fun _ _ => trivial) fun _ h => ?_
  refine post_bind (Q := fun _ => True) lift_true fun _ _ => ?_
  refine post_bind (Q := fun _ => True) lift_true fun _ _ => ?_
  exact post_pure h

theorem recipe_recs {ld : LetD} {k : String} {ps : List LetPart} {x : Option TF} {d : LetDef TVar} (hd : d ∈ ls) (h1 : ld.name = d.name)
    (h2 : ld.args = d.args) (hp : ∀ p ∈ ps, PartOf d.body p) : Post (RecsOk ls) (fun _ => True) (recipe ld k ps x) :=
  post_modify fun s h q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨d, hd, h1, h2, hp⟩
    · exact h q hq

theorem typeLet_recs {errs : List Err} {ld : LetD} {d : LetDef TVar} (hd : d ∈ ls) (h1 : ld.name = d.name) (h2 : ld.args = d.args)
    (h3 : ld.body = d.body) : Post (RecsOk ls) (fun _ => True) (typeLet ctx m errs ld) := by
  have hU : ∀ f : St → St, (∀ s, (f s).recipes = s.recipes) → Post (RecsOk ls) (fun _ => True) (modify f : EM PUnit) :=
    fun f hf => post_modify fun s h => h.upd (hf s)
  have sub : ∀ {g : TF}, (∀ E A, PartsA E A (stripExists ld.body).form → HasA E A g) → ∀ p : LetPart, p.body = g → PartOf d.body p :=
    fun hg p hp E A h => hp ▸ hg E A (ofFormA (stripA (h3 ▸ h)))
  unfold typeLet
  dsimp only
  split
  · rename_i hg
    split
    · exact pure_true
    · exact pure_true
    · exact pure_true
    · refine post_bind letAux_recs fun a ha => post_bind letAux_recs fun b hb => ?_
      have pF := sub (fun E A h => by rw [hg] at h; exact h.1) _ ha.2
      have pG := sub (fun E A h => by rw [hg] at h; exact h.2) _ hb.1
      have pS := sub (fun E A h => by rw [hg] at h; exact h.2) _ hb.2
      refine post_bind (recipe_recs hd h1 h2 fun p hp => by rw [List.mem_singleton.1 hp]; exact pG) fun _ _ => ?_
      refine post_bind (recipe_recs hd h1 h2 fun p hp => ?_) fun _ _ => ?_
      · split at hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        · rcases hp with rfl | rfl
          · exact pF
          · exact pS
        · subst hp; exact pF
      · exact post_bind (hU _ fun _ => rfl) fun _ _ => pure_true
    · exact pure_true
  · rename_i hg
    split
    · exact pure_true
    · refine post_bind letAux_recs fun a ha => ?_
      refine post_bind (recipe_recs hd h1 h2 fun p hp => ?_) fun _ _ => post_bind (hU _ fun _ => rfl) fun _ _ => pure_true
      rw [List.mem_singleton.1 hp]; exact sub (fun E A h => by rw [hg] at h; exact h) _ ha.1
    · exact pure_true
  · split
    · exact pure_true
    · exact post_bind letAux_recs fun _ _ => post_bind (hU _ fun _ => rfl) fun _ _ => pure_true
    · exact pure_true
  · split
    · exact pure_true
    · exact post_bind letAux_recs fun _ _ => post_bind (hU _ fun _ => rfl) fun _ _ => pure_true
    · exact pure_true
  · split
    · exact pure_true
    · exact post_bind letAux_recs fun _ _ => post_bind (hU _ fun _ => rfl) fun _ _ => pure_true
    · exact pure_true
  · split
    · refine post_bind (hU _ fun _ => rfl) fun _ _ => ?_
      split
      · exact post_bind (hU _ fun _ => rfl) fun _ _ => pure_true
      · exact pure_true
    · refine post_bind (hU _ fun _ => rfl) fun _ _ => post_bind letAux_recs fun a ha => ?_
      have pC : PartOf d.body a.2.2.2.2.1 := fun E A h => by rw [ha.1, h3]; exact h
      have pS : PartOf d.body a.2.2.2.2.2 := fun E A h => by rw [ha.2, h3]; exact h
      refine post_bind (recipe_recs hd h1 h2 fun p hp => by rw [List.mem_singleton.1 hp]; exact pC) fun _ _ => ?_
      exact post_bind (recipe_recs hd h1 h2 fun p hp => by rw [List.mem_singleton.1 hp]; exact pS) fun _ _ => pure_true
    · exact pure_true

/-- **The recipes that the typing gives are of the front end's lets.** -/
theorem types_recipes {lf : LFormula TVar} {nfs : List NFormula} (h : types ctx lf = .ok (.possible nfs)) :
    ∀ nf ∈ nfs, ∀ q ∈ nf.recipes, FromLet lf.lets q.2 := by
  unfold types at h
  dsimp only at h
  simp only [StateT.run'] at h
  obtain ⟨⟨v, s1⟩, h1, h2⟩ := except_map_ok h
  cases h2
  refine ((?_ : Post (RecsOk lf.lets) (fun v => ∀ nfs, v = .possible nfs → ∀ nf ∈ nfs, ∀ q ∈ nf.recipes, FromLet lf.lets q.2) _) _ _ _
    (fun q hq => by cases hq) h1).2 _ rfl
  have key : ∀ (l : List (LetDef TVar)) (r : LetMap × List Err), (∀ d ∈ l, d ∈ lf.lets) → Post (RecsOk lf.lets) (fun _ => True)
      ((l.map fun le => LetD.mk le.name le.enftype le.args le.body le.origin (.impossible (.formula none le.body Enftype.cau))
            (.impossible (.formula none le.body Enftype.sup)) none none none).foldlM (fun (m, errors) le => do
          let (m, errors) ← typeLet ctx m errors le
          let tag (kind : String) (v : Sols) := v.map (tagOptions (le.name ++ kind))
          let m := match m.find le.name with
            | some df => m.set le.name { df with cauSols := tag "#cau" df.cauSols, supSols := tag "#sup" df.supSols }
            | none => m
          return (m, errors)) r) := by
    intro l
    induction l with
    | nil => intro r _; exact pure_true
    | cons d l ih =>
      intro r hl
      simp only [List.map_cons, List.foldlM_cons]
      refine post_bind (Q := fun _ => True) ?_ fun r _ => ih r fun d' h' => hl d' (.tail _ h')
      exact post_bind (typeLet_recs (hl d (.head _)) rfl rfl rfl) fun _ _ => pure_true
  refine post_bind (key lf.lets _ fun _ h => h) fun r _ => ?_
  split
  · refine post_bind aux_recs fun _ _ => ?_
    refine post_bind post_get.weak fun _ _ => ?_
    refine post_bind lift_true fun _ _ => ?_
    refine post_bind post_get fun st hst => ?_
    split
    · exact post_pure fun _ e => by cases e
    · exact post_pure fun _ e => by cases e
    · refine post_pure fun _ e nf hnf => ?_
      cases e; rw [List.mem_singleton.1 hnf]; exact hst
  · exact post_pure fun _ e => by cases e

#print axioms types_recipes
end EnfflashVerified.LetMapOrder
