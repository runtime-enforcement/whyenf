/-
  **The guards that the loader takes from a filter** (`Load.guardFilterVariables`), for the syntax of the file: `moveAll`.
  The clause means the same after it (`moveAll_meets`).
-/
import Proof.Named.EfExpand
import Proof.Compiler.Load

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead
open Efc (Load.guardVars Load.guardFilterVariables Load.moveStep Load.movedOf)

variable {V : Type} [Vals V]

variable {M : Meaning V} [NamesOf M]

/-! ### On the syntax of the file -/

/-- The guard that `part` becomes, if it gives a value to a variable. -/
def movedS (params : List String) (ks : List (List GP)) : FE → Option GP
  | .lookup q ts => match plain ts with
    | some zs => if ks.any fun κ => (tesVars ts).any fun x => !(params ++ κ.flatMap gpVars).contains x
      then some (.event q zs) else none
    | none => none
  | _ => none

/-- `part` added to the filter `f`. -/
def addF (part : FE) : FE → FE
  | .bool true => part
  | f => .and f part

def moveS (params : List String) (acc : List (List GP) × FE) (part : FE) : List (List GP) × FE :=
  match movedS params acc.1 part with
  | some g => (acc.1.map (· ++ [g]), acc.2)
  | none => (acc.1, addF part acc.2)

/-- The guards and the filter. -/
def moveAll (params : List String) (c : EClause) : List (List GP) × FE :=
  (split c.filter).foldl (moveS params) (if c.patterns.isEmpty then [[]] else c.patterns, .bool true)

mutual
theorem teVars_te : ∀ t : TE, Efc.Load.teVars (te t) = teVars t
  | .var _ | .lit _ => rfl
  | .app _ ts => by simp only [te, Efc.Load.teVars, teVars, tesVars_tes ts]
theorem tesVars_tes : ∀ ts : List TE, Efc.Load.tesVars (tes ts) = tesVars ts
  | [] => rfl
  | t :: ts => by simp only [tes, Efc.Load.tesVars, tesVars, teVars_te t, tesVars_tes ts]
end

theorem feVars_fe : ∀ f : FE, Efc.Load.feVars (fe f) = feVars f
  | .bool _ => rfl
  | .lookup _ ts => tesVars_tes ts
  | .cmp s _ t => by simp only [fe, Efc.Load.feVars, feVars, teVars_te]
  | .and a b | .or a b => by simp only [fe, Efc.Load.feVars, feVars, feVars_fe a, feVars_fe b]
  | .not a => feVars_fe a

theorem split_fe : ∀ f : FE, Efc.Load.split (fe f) = (split f).map fe
  | .and a b => by simp only [fe, Efc.Load.split, split, split_fe a, split_fe b, List.map_append]
  | .bool _ | .lookup .. | .cmp .. | .or .. | .not _ => rfl

theorem guardVars_gp (κ : List GP) : Efc.Load.guardVars (κ.map gp) = κ.flatMap gpVars := by
  induction κ with
  | nil => rfl
  | cons g κ ih =>
    unfold Efc.Load.guardVars at ih ⊢
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]
    congr 1
    cases g with
    | eqConst x v => rfl
    | event p zs =>
      simp only [gp, gpVars]
      induction zs with
      | nil => rfl
      | cons a zs ih => cases a <;> simp [pa, paVars, List.filterMap_cons, ih]

def noApp : Efc.EF.TE → Bool
  | .app .. => false
  | _ => true

def toPA : Efc.EF.TE → Efc.EF.PA
  | .var x => .var x
  | .lit v => .lit v
  | .app .. => .wild

theorem movedOf_lookup (pats : List (List Efc.EF.GP)) (params : List String) (q : String) (args : List Efc.EF.TE) :
    Efc.Load.movedOf pats params (.lookup q args) =
      if (pats.any fun g => (Efc.Load.tesVars args).any fun x => !(params ++ Efc.Load.guardVars g).contains x) && args.all noApp
      then some (.event ⟨q, args.map toPA⟩) else none := by
  have h1 : args.all (fun | .app .. => false | _ => true) = args.all noApp := by
    refine congrArg _ (funext fun t => ?_); cases t <;> rfl
  have h2 : args.map (fun | .var x => .var x | .lit v => .lit v | .app .. => .wild : Efc.EF.TE → Efc.EF.PA) = args.map toPA := by
    refine congrArg (List.map · args) (funext fun t => ?_); cases t <;> rfl
  rw [← h1, ← h2]; rfl

theorem plain_tes : ∀ ts : List TE, match plain ts with
    | some zs => (tes ts).all noApp = true ∧ (tes ts).map toPA = zs.map pa
    | none => (tes ts).all noApp = false
  | [] => ⟨rfl, rfl⟩
  | .var x :: ts => by
    have ih := plain_tes ts
    simp only [plain]
    cases h : plain ts with
    | none => rw [h] at ih; simp only at ih; simp [tes, te, noApp, ih]
    | some zs => rw [h] at ih; simp only at ih; simp [tes, te, pa, noApp, toPA, ih]
  | .lit x :: ts => by
    have ih := plain_tes ts
    simp only [plain]
    cases h : plain ts with
    | none => rw [h] at ih; simp only at ih; simp [tes, te, noApp, ih]
    | some zs => rw [h] at ih; simp only at ih; simp [tes, te, pa, noApp, toPA, ih]
  | .app f us :: ts => by simp [plain, tes, te, noApp]

theorem movedOf_fe (params : List String) (ks : List (List GP)) (part : FE) :
    Efc.Load.movedOf (ks.map (·.map gp)) params (fe part) = (movedS params ks part).map gp := by
  cases part with
  | lookup q ts =>
    have hb : ((ks.map (·.map gp)).any fun g => (Efc.Load.tesVars (tes ts)).any
        fun x => !(params ++ Efc.Load.guardVars g).contains x) =
        ks.any fun κ => (tesVars ts).any fun x => !(params ++ κ.flatMap gpVars).contains x := by
      rw [List.any_map]
      congr 1; funext κ
      simp only [Function.comp_apply, guardVars_gp, tesVars_tes]
    have h := plain_tes ts
    rw [show fe (.lookup q ts) = .lookup q (tes ts) from rfl, movedOf_lookup, hb]
    cases hp : plain ts with
    | none => rw [hp] at h; simp only at h; simp [h, movedS, hp]
    | some zs =>
      rw [hp] at h; simp only at h
      simp only [h.1, h.2, Bool.and_true, movedS, hp]
      split <;> rfl
  | _ => rfl

theorem moveStep_fe (params : List String) (acc : List (List GP) × FE) (part : FE) :
    Efc.Load.moveStep params (acc.1.map (·.map gp), fe acc.2) (fe part) =
      ((moveS params acc part).1.map (·.map gp), fe (moveS params acc part).2) := by
  unfold Efc.Load.moveStep moveS
  rw [show ((acc.1.map (·.map gp), fe acc.2) : _ × _).1 = acc.1.map (·.map gp) from rfl, movedOf_fe]
  cases movedS params acc.1 part with
  | some g => simp [List.map_map, Function.comp_def]
  | none =>
    simp only [Option.map_none]
    obtain ⟨ks, f⟩ := acc
    cases f with
    | bool b => cases b <;> rfl
    | _ => rfl

/-- **`guardFilterVariables` on the syntax of the file.** -/
theorem guard_ec (params : List String) (c : EClause) : Efc.Load.guardFilterVariables (ec c) params =
    { patterns := if (moveAll params c).1.all (·.isEmpty) then [] else (moveAll params c).1.map (·.map gp)
      filter := fe (moveAll params c).2 } := by
  have hf : ∀ (parts : List FE) (acc : List (List GP) × FE), (parts.map fe).foldl (Efc.Load.moveStep params)
      (acc.1.map (·.map gp), fe acc.2) = ((parts.foldl (moveS params) acc).1.map (·.map gp), fe (parts.foldl (moveS params) acc).2) := by
    intro parts
    induction parts with
    | nil => intro acc; rfl
    | cons p parts ih => intro acc; rw [List.map_cons, List.foldl_cons, List.foldl_cons, moveStep_fe]; exact ih _
  have hs : (if (ec c).patterns.isEmpty then [[]] else (ec c).patterns, (.bool true : Efc.EF.FE)) =
      ((if c.patterns.isEmpty then [[]] else c.patterns).map (·.map gp), fe (.bool true)) := by
    simp only [ec, List.isEmpty_map]
    split <;> rfl
  unfold Efc.Load.guardFilterVariables
  simp only [hs]
  rw [show (ec c).filter = fe c.filter from rfl, split_fe, hf _ (_, .bool true)]
  have he : ∀ ks : List (List GP), (ks.map (·.map gp)).all (·.isEmpty) = ks.all (·.isEmpty) := fun ks => by
    rw [List.all_map]; congr 1; funext κ; simp
  rw [show (split c.filter).foldl (moveS params) _ = moveAll params c from rfl, he]

/-! ### What it means -/

section
variable {R : Rels V} {X : Set String} {params : List String}

theorem meets_snoc {ks : List (List GP)} {g : GP} (hg : ∀ x ∈ gpVars g, x ∈ X) (v : Vl M) :
    Meets R X (ks.map (· ++ [g])) v ↔ Meets R X ks v ∧ atomHolds R v g := by
  have hd : ∀ κ : List GP, (X ∪ {x | ∃ γ ∈ κ ++ [g], x ∈ gpVars γ} : Set String) = X ∪ {x | ∃ γ ∈ κ, x ∈ gpVars γ} := fun κ => by
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | ⟨γ, h | rfl, hx⟩)
      · exact .inl h
      · exact .inr ⟨γ, h, hx⟩
      · exact .inl (hg x hx)
    · rintro (h | ⟨γ, h, hx⟩)
      · exact .inl h
      · exact .inr ⟨γ, .inl h, hx⟩
  constructor
  · rintro ⟨_, hκ0, hat, hdom⟩
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hκ0
    exact ⟨⟨κ, hκ, fun γ h => hat γ (List.mem_append_left _ h), by rw [hdom, hd]⟩, hat g (by simp)⟩
  · rintro ⟨⟨κ, hκ, hat, hdom⟩, h⟩
    refine ⟨κ ++ [g], List.mem_map.2 ⟨κ, hκ, rfl⟩, fun γ hγ => ?_, by rw [hdom, hd]⟩
    rcases List.mem_append.1 hγ with hγ | hγ
    · exact hat γ hγ
    · rw [List.mem_singleton.1 hγ]; exact h

theorem movedS_some {ks : List (List GP)} {part : FE} {g : GP} (h : movedS params ks part = some g) :
    ∃ q zs, part = .lookup q (zs.map argTerm) ∧ g = .event q zs := by
  cases part with
  | lookup q ts =>
    simp only [movedS] at h
    split at h
    · rename_i zs hz
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact ⟨q, zs, by rw [← plain_args hz], rfl⟩
      · cases h
    · cases h
  | _ => simp [movedS] at h

theorem moveS_meets {acc : List (List GP) × FE} {part : FE} (hp : ∀ x ∈ feVars part, x ∈ X) (v : Vl M) :
    (Meets R X (moveS params acc part).1 v ∧ holds R v (moveS params acc part).2) ↔
      (Meets R X acc.1 v ∧ holds R v acc.2) ∧ holds R v part := by
  unfold moveS
  split
  · rename_i g hg
    obtain ⟨q, zs, rfl, rfl⟩ := movedS_some hg
    rw [meets_snoc fun x hx => hp x (by simpa [feVars, tesVars_args, gpVars] using hx)]
    rw [atomHolds_event, ← holds_lookup]; exact and_right_comm
  · obtain ⟨ks, f⟩ := acc
    have : holds R v (addF part f) ↔ holds R v f ∧ holds R v part := by
      cases f with
      | bool b => cases b <;> simp [holds_bool, holds_and, addF]
      | _ => exact holds_and
    exact (and_congr Iff.rfl this).trans and_assoc.symm

theorem split_holds_iff {v : Vl M} : ∀ φ : FE, holds R v φ ↔ ∀ f ∈ split φ, holds R v f
  | .and a b => by
    simp only [split, List.mem_append, holds_and, split_holds_iff a, split_holds_iff b]
    exact ⟨fun h f hf => hf.elim (h.1 f) (h.2 f), fun h => ⟨fun f hf => h f (.inl hf), fun f hf => h f (.inr hf)⟩⟩
  | .bool _ | .lookup .. | .cmp .. | .or .. | .not _ => by simp [split]

theorem moves_meets (v : Vl M) : ∀ (parts : List FE) (acc : List (List GP) × FE), (∀ f ∈ parts, ∀ x ∈ feVars f, x ∈ X) →
    ((Meets R X (parts.foldl (moveS params) acc).1 v ∧ holds R v (parts.foldl (moveS params) acc).2) ↔
      (Meets R X acc.1 v ∧ holds R v acc.2) ∧ ∀ f ∈ parts, holds R v f)
  | [], acc, _ => by simp
  | p :: parts, acc, h => by
    rw [List.foldl_cons, moves_meets v parts _ fun f hf => h f (.tail _ hf), moveS_meets (h p (.head _))]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Each variable of the filter is one of the guards, or of the filter that stays. -/
theorem moves_vars : ∀ (parts : List FE) (acc : List (List GP) × FE), ∀ κ ∈ (parts.foldl (moveS params) acc).1,
    (∃ κ0 ∈ acc.1, ∀ x ∈ κ0.flatMap gpVars, x ∈ κ.flatMap gpVars) ∧
    (∀ x ∈ feVars acc.2, x ∈ feVars (parts.foldl (moveS params) acc).2) ∧
    ∀ f ∈ parts, ∀ x ∈ feVars f, x ∈ κ.flatMap gpVars ∨ x ∈ feVars (parts.foldl (moveS params) acc).2
  | [], acc, κ, hκ => ⟨⟨κ, hκ, fun _ h => h⟩, fun _ h => h, by simp⟩
  | p :: parts, acc, κ, hκ => by
    rw [List.foldl_cons] at hκ ⊢
    obtain ⟨⟨κ1, hκ1, h1⟩, h2, h3⟩ := moves_vars parts _ κ hκ
    cases hg : movedS params acc.1 p with
    | some g =>
      have e : moveS params acc p = (acc.1.map (· ++ [g]), acc.2) := by simp only [moveS, hg]
      rw [e] at hκ1 h2 h3 ⊢
      obtain ⟨q, zs, rfl, rfl⟩ := movedS_some hg
      obtain ⟨κ0, hκ0, rfl⟩ := List.mem_map.1 hκ1
      refine ⟨⟨κ0, hκ0, fun x hx => h1 x (by rw [List.flatMap_append]; exact List.mem_append_left _ hx)⟩, h2, fun f hf x hx => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · refine .inl (h1 x ?_)
        rw [List.flatMap_append]
        exact List.mem_append_right _ (by simpa [feVars, tesVars_args, gpVars] using hx)
      · exact h3 f hf x hx
    | none =>
      have e : moveS params acc p = (acc.1, addF p acc.2) := by simp only [moveS, hg]
      have hκ1 : κ1 ∈ acc.1 := by rw [e] at hκ1; exact hκ1
      have h2' : ∀ x, x ∈ feVars acc.2 ∨ x ∈ feVars p → x ∈ feVars (parts.foldl (moveS params) (moveS params acc p)).2 := fun x hx => by
        refine h2 x ?_
        rw [e]
        obtain ⟨ks, f⟩ := acc
        cases f with
        | bool b => cases b <;> simpa [feVars, addF] using hx
        | _ => exact List.mem_append.2 hx
      refine ⟨⟨κ1, hκ1, h1⟩, fun x hx => h2' x (.inl hx), fun f hf x hx => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · exact .inr (h2' x (.inr hx))
      · exact h3 f hf x hx

/-- The filter that stays has no other variables. -/
theorem split_all_vars : ∀ (φ : FE) (x : String), x ∈ feVars φ → ∃ f ∈ split φ, x ∈ feVars f
  | .and a b, x, h => by
    simp only [feVars, List.mem_append] at h
    simp only [split, List.mem_append]
    rcases h with h | h
    · obtain ⟨f, hf, hx⟩ := split_all_vars a x h; exact ⟨f, .inl hf, hx⟩
    · obtain ⟨f, hf, hx⟩ := split_all_vars b x h; exact ⟨f, .inr hf, hx⟩
  | .bool _, x, h | .lookup .., x, h | .cmp .., x, h | .or .., x, h | .not _, x, h => ⟨_, by simp [split], h⟩

/-- **The clause after the loader's step**, if each variable of the filter that stays is bound: the valuations have
    exactly the variables of the parameters and of the guards. -/
theorem moveAll_meets {c : EClause}
    (hb : ∀ κ ∈ (moveAll params c).1, ∀ x ∈ feVars (moveAll params c).2, x ∈ params ++ κ.flatMap gpVars) (v : Vl M) :
    v ∈ clause M R {x | x ∈ params} c ↔ ∃ κ ∈ (moveAll params c).1, (∀ γ ∈ κ, atomHolds R v γ) ∧
      holds R v (moveAll params c).2 ∧ {x | (v x).isSome} = {x | x ∈ params ++ κ.flatMap gpVars} := by
  have hX : ∀ f ∈ split c.filter, ∀ x ∈ feVars f, x ∈ ({x | x ∈ params} ∪ {x | x ∈ feVars c.filter} : Set String) :=
    fun f hf x hx => .inr (split_vars c.filter f hf x hx)
  have hm := moves_meets (R := R) (params := params) v (split c.filter) (if c.patterns.isEmpty then [[]] else c.patterns, .bool true) hX
  rw [clause_meets, split_holds_iff c.filter]
  have : holds R v (.bool true) := holds_bool.2 rfl
  simp only [this, and_true] at hm
  rw [← hm]
  show (Meets R _ (moveAll params c).1 v ∧ holds R v (moveAll params c).2) ↔ _
  have hd : ∀ κ ∈ (moveAll params c).1, ({x | x ∈ params} ∪ {x | x ∈ feVars c.filter} ∪ {x | ∃ γ ∈ κ, x ∈ gpVars γ} : Set String) =
      {x | x ∈ params ++ κ.flatMap gpVars} := fun κ hκ => by
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, List.mem_flatMap]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · obtain ⟨f, hf, hx⟩ := split_all_vars c.filter x h
        rcases (moves_vars (params := params) (split c.filter) _ κ hκ).2.2 f hf x hx with h | h
        · exact .inr (List.mem_flatMap.1 h)
        · exact (List.mem_append.1 (hb κ hκ x h)).imp id List.mem_flatMap.1
      · exact .inr h
    · rintro (h | h)
      · exact .inl (.inl h)
      · exact .inr h
  constructor
  · rintro ⟨⟨κ, hκ, h1, h2⟩, h3⟩; exact ⟨κ, hκ, h1, h3, by rw [h2, hd κ hκ]⟩
  · rintro ⟨κ, hκ, h1, h3, h2⟩; exact ⟨⟨κ, hκ, h1, by rw [h2, hd κ hκ]⟩, h3⟩

end

end EnfflashVerified.Gen.Ef.EfProof
