/-
  Renaming events by polarity (`mapPredicate`, which `fixSols` applies to triggers): an event
  `r` in a positive position becomes `rn false r`, in a negative one `rn true r`. Where
  `r(t̄)` implies `(rn false r)(t̄)` and `(rn true r)(t̄)` implies `r(t̄)` (`RenOk`), the renamed
  formula holds wherever the formula does (`ren_sound`), with the same free variables.
-/
import Proof.Compiler.AcSimp3

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- The renaming `rn` goes from stronger to weaker events on `σ`. -/
def RenOk (N : Names Efc.TVar V) (rn : Bool → String → String) (σ : Draft.Str S.voc) : Prop :=
  ∀ r ts w i, ((Draft.Formula.pred (N.ev r) ts).sat σ w i → (Draft.Formula.pred (N.ev (rn false r)) ts).sat σ w i) ∧
    ((Draft.Formula.pred (N.ev (rn true r)) ts).sat σ w i → (Draft.Formula.pred (N.ev r) ts).sat σ w i)

/-- `φ` implies `ψ` on `σ`. -/
def Mon (σ : Draft.Str S.voc) (φ ψ : UFormula S.voc) : Prop := ∀ w i, φ.sat σ w i → ψ.sat σ w i

/-- The direction of the implication: `φ → φ'` in a positive position (`pol = false`), the
    converse in a negative one. -/
def Dir (N : Names Efc.TVar V) (rn : Bool → String → String) (pol : Bool) (φ φ' : UFormula S.voc) : Prop :=
  ∀ σ, RenOk (S := S) N rn σ → if pol then Mon σ φ' φ else Mon σ φ φ'

section mono
variable {σ : Draft.Str S.voc} {φ φ' ψ ψ' : UFormula S.voc}

theorem Mon.refl (φ : UFormula S.voc) : Mon σ φ φ := fun _ _ h => h

theorem Mon.neg (h : Mon σ φ φ') : Mon σ (.neg φ') (.neg φ) := fun w i h' hs => h' (h w i hs)

theorem Mon.and (h : Mon σ φ φ') (h' : Mon σ ψ ψ') : Mon σ (.and φ ψ) (.and φ' ψ') :=
  fun w i hs => ⟨h w i hs.1, h' w i hs.2⟩

theorem Mon.ex (x) (h : Mon σ φ φ') : Mon σ (.ex x φ) (.ex x φ') := fun w i ⟨d, hd⟩ => ⟨d, h _ i hd⟩

theorem Mon.next (I) (h : Mon σ φ φ') : Mon σ (.next I φ) (.next I φ') := fun w i hs => ⟨h w _ hs.1, hs.2⟩

theorem Mon.prev (I) (h : Mon σ φ φ') : Mon σ (.prev I φ) (.prev I φ') :=
  fun w i hs => ⟨hs.1, h w _ hs.2.1, hs.2.2⟩

theorem Mon.since (I) (h : Mon σ φ φ') (h' : Mon σ ψ ψ') : Mon σ (.since I φ ψ) (.since I φ' ψ') :=
  fun w i ⟨j, hj, hI, hψ, hφ⟩ => ⟨j, hj, hI, h' w j hψ, fun k hk hk' => h w k (hφ k hk hk')⟩

theorem Mon.«until» (I) (h : Mon σ φ φ') (h' : Mon σ ψ ψ') : Mon σ (.«until» I φ ψ) (.«until» I φ' ψ') :=
  fun w i ⟨j, hj, hI, hψ, hφ⟩ => ⟨j, hj, hI, h' w j hψ, fun k hk hk' => h w k (hφ k hk hk')⟩
end mono

namespace Dir
variable {rn : Bool → String → String} {pol : Bool} {φ φ' ψ ψ' : UFormula S.voc}

theorem refl (pol) (φ : UFormula S.voc) : Dir N rn pol φ φ := fun σ _ => by cases pol <;> exact Mon.refl φ

theorem neg (h : Dir N rn (!pol) φ φ') : Dir N rn pol (.neg φ) (.neg φ') := fun σ hr => by
  have := h σ hr; cases pol <;> simp only [Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false] at this ⊢
  · exact this.neg
  · exact this.neg

theorem and (h : Dir N rn pol φ φ') (h' : Dir N rn pol ψ ψ') : Dir N rn pol (.and φ ψ) (.and φ' ψ') := fun σ hr => by
  have a := h σ hr; have b := h' σ hr
  cases pol <;> simp only [if_true, Bool.false_eq_true, if_false] at a b ⊢
  · exact a.and b
  · exact a.and b

theorem ex (x) (h : Dir N rn pol φ φ') : Dir N rn pol (.ex x φ) (.ex x φ') := fun σ hr => by
  have a := h σ hr
  cases pol <;> simp only [if_true, Bool.false_eq_true, if_false] at a ⊢
  · exact a.ex x
  · exact a.ex x

theorem next (I) (h : Dir N rn pol φ φ') : Dir N rn pol (.next I φ) (.next I φ') := fun σ hr => by
  have a := h σ hr
  cases pol <;> simp only [if_true, Bool.false_eq_true, if_false] at a ⊢
  · exact a.next I
  · exact a.next I

theorem prev (I) (h : Dir N rn pol φ φ') : Dir N rn pol (.prev I φ) (.prev I φ') := fun σ hr => by
  have a := h σ hr
  cases pol <;> simp only [if_true, Bool.false_eq_true, if_false] at a ⊢
  · exact a.prev I
  · exact a.prev I

theorem since (I) (h : Dir N rn pol φ φ') (h' : Dir N rn pol ψ ψ') :
    Dir N rn pol (.since I φ ψ) (.since I φ' ψ') := fun σ hr => by
  have a := h σ hr; have b := h' σ hr
  cases pol <;> simp only [if_true, Bool.false_eq_true, if_false] at a b ⊢
  · exact a.since I b
  · exact a.since I b

theorem «until» (I) (h : Dir N rn pol φ φ') (h' : Dir N rn pol ψ ψ') :
    Dir N rn pol (.«until» I φ ψ) (.«until» I φ' ψ') := fun σ hr => by
  have a := h σ hr; have b := h' σ hr
  cases pol <;> simp only [if_true, Bool.false_eq_true, if_false] at a b ⊢
  · exact a.«until» I b
  · exact a.«until» I b

theorem or (h : Dir N rn pol φ φ') (h' : Dir N rn pol ψ ψ') : Dir N rn pol (UFormula.or φ ψ) (UFormula.or φ' ψ') :=
  neg (and (neg (by simpa using h)) (neg (by simpa using h')))

theorem imp (h : Dir N rn (!pol) φ φ') (h' : Dir N rn pol ψ ψ') :
    Dir N rn pol (UFormula.imp φ ψ) (UFormula.imp φ' ψ') :=
  neg (and h (neg (by simpa using h')))

theorem all (x) (h : Dir N rn pol φ φ') : Dir N rn pol (UFormula.all x φ) (UFormula.all x φ') :=
  neg (ex x (neg (by simpa using h)))

theorem once (I) (h : Dir N rn pol φ φ') : Dir N rn pol (UFormula.once I φ) (UFormula.once I φ') :=
  since I (refl _ _) h

theorem eventually (I) (h : Dir N rn pol φ φ') :
    Dir N rn pol (UFormula.eventually I φ) (UFormula.eventually I φ') := «until» I (refl _ _) h

theorem historically (I) (h : Dir N rn pol φ φ') :
    Dir N rn pol (UFormula.historically I φ) (UFormula.historically I φ') :=
  neg (once I (neg (by simpa using h)))

theorem alwaysI (I) (h : Dir N rn pol φ φ') : Dir N rn pol (UFormula.alwaysI I φ) (UFormula.alwaysI I φ') :=
  neg (eventually I (neg (by simpa using h)))
end Dir

/-- `g` is `f` renamed in the polarity `pol`. -/
def RenR (N : Names Efc.TVar V) (rn : Bool → String → String) (pol : Bool) (φ : UFormula S.voc)
    (g : Enf.TF) : Prop :=
  ∃ φ', formula N g = some φ' ∧ φ'.fv = φ.fv ∧ g.plain = true ∧ Dir (S := S) N rn pol φ φ'

/-- The same for a form. -/
def RenF (N : Names Efc.TVar V) (rn : Bool → String → String) (pol : Bool) (φ : UFormula S.voc)
    (g : Efc.Form Efc.TVar Unit) : Prop :=
  ∃ φ', form N g = some φ' ∧ φ'.fv = φ.fv ∧ g.plain = true ∧ Dir (S := S) N rn pol φ φ'

theorem conj_ren {rn : Bool → String → String} {pol : Bool} : ∀ {fs gs : List Enf.TF},
    List.Forall₂ (fun f g => ∀ φ, formula N f = some φ → RenR (S := S) N rn pol φ g) fs gs →
    ∀ {φ}, conj N fs = some φ → ∃ φ', conj N gs = some φ' ∧ φ'.fv = φ.fv ∧ Dir (S := S) N rn pol φ φ'
  | [], [], .nil, φ, h => by cases h; exact ⟨_, rfl, rfl, Dir.refl _ _⟩
  | [f], [g], .cons hfg .nil, φ, h => by
    obtain ⟨φ', h', hfv, -, hd⟩ := hfg φ h
    exact ⟨φ', h', hfv, hd⟩
  | f :: f2 :: fs, g :: g2 :: gs, .cons hfg hrest, φ, h => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := h
    obtain ⟨ψ1, k1, hfv1, -, hd1⟩ := hfg φ1 h1
    obtain ⟨ψ2, k2, hfv2, hd2⟩ := conj_ren hrest h2
    refine ⟨.and ψ1 ψ2, ?_, ?_, hd1.and hd2⟩
    · simp only [conj] at k2 ⊢; simp [k1, k2]
    · simp only [Draft.Formula.fv, hfv1, hfv2]
  | [_], _ :: _ :: _, .cons _ h, _, _ => by cases h
  | _ :: _ :: _, [_], .cons _ h, _, _ => by cases h

theorem disj_ren {rn : Bool → String → String} {pol : Bool} : ∀ {fs gs : List Enf.TF},
    List.Forall₂ (fun f g => ∀ φ, formula N f = some φ → RenR (S := S) N rn pol φ g) fs gs →
    ∀ {φ}, disj N fs = some φ → ∃ φ', disj N gs = some φ' ∧ φ'.fv = φ.fv ∧ Dir (S := S) N rn pol φ φ'
  | [], [], .nil, φ, h => by cases h; exact ⟨_, rfl, rfl, Dir.refl _ _⟩
  | [f], [g], .cons hfg .nil, φ, h => by
    obtain ⟨φ', h', hfv, -, hd⟩ := hfg φ h
    exact ⟨φ', h', hfv, hd⟩
  | f :: f2 :: fs, g :: g2 :: gs, .cons hfg hrest, φ, h => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := h
    obtain ⟨ψ1, k1, hfv1, -, hd1⟩ := hfg φ1 h1
    obtain ⟨ψ2, k2, hfv2, hd2⟩ := disj_ren hrest h2
    refine ⟨UFormula.or ψ1 ψ2, ?_, ?_, hd1.or hd2⟩
    · simp only [disj] at k2 ⊢; simp [k1, k2]
    · simp only [UFormula.or, Draft.Formula.fv, hfv1, hfv2]
  | [_], _ :: _ :: _, .cons _ h, _, _ => by cases h
  | _ :: _ :: _, [_], .cons _ h, _, _ => by cases h

theorem plainList_ren {rn : Bool → String → String} {pol : Bool} : ∀ {fs gs : List Enf.TF},
    List.Forall₂ (fun f g => ∀ φ, formula N f = some φ → RenR (S := S) N rn pol φ g) fs gs →
    (∀ f ∈ fs, Tr (S := S) N f) → Efc.F.plainList gs = true
  | [], [], .nil, _ => rfl
  | f :: fs, g :: gs, .cons hfg hrest, htr => by
    obtain ⟨φ, hφ⟩ := htr f (.head _)
    obtain ⟨_, _, _, hp, _⟩ := hfg φ hφ
    simp only [Efc.F.plainList, Bool.and_eq_true]
    exact ⟨hp, plainList_ren hrest fun k hk => htr k (.tail _ hk)⟩

variable {rn : Bool → String → String}

mutual
theorem ren_sound : ∀ (f : Enf.TF) (pol : Bool) (φ : UFormula S.voc), f.plain = true → formula N f = some φ →
    RenR (S := S) N rn pol φ (Enf.mapPredicate rn pol f)
  | .mk g (), pol, φ, hp, h => renCore_sound g pol φ hp h

theorem renCore_sound : ∀ (g : Efc.Form Efc.TVar Unit) (pol : Bool) (φ : UFormula S.voc), g.plain = true →
    form N g = some φ → RenR (S := S) N rn pol φ (Enf.mapPredicate rn pol (.mk g ()))
  | .TT, pol, φ, _, h => by simp only [Enf.mapPredicate]; exact ⟨φ, h, rfl, rfl, Dir.refl _ _⟩
  | .FF, pol, φ, _, h => by simp only [Enf.mapPredicate]; exact ⟨φ, h, rfl, rfl, Dir.refl _ _⟩
  | .eqConst _ _, pol, φ, _, h => by simp only [Enf.mapPredicate]; exact ⟨φ, h, rfl, rfl, Dir.refl _ _⟩
  | .pred r ts, pol, φ, _, h => by
    simp only [form, Option.some.injEq] at h; subst h
    simp only [Enf.mapPredicate]
    refine ⟨_, rfl, rfl, rfl, fun σ hr => ?_⟩
    cases pol
    · exact fun w i => (hr r _ w i).1
    · exact fun w i => (hr r _ w i).2
  | .pred' .., _, _, hp, _ | .flet .., _, _, hp, _ | .flet' .., _, _, hp, _ | .agg .., _, _, hp, _ | .top .., _, _, hp, _ => by
    simp [Efc.Form.plain] at hp
  | .neg g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φg, hφg, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g (!pol) φg hp hφg
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, h'], by simp [Draft.Formula.fv, hfv], by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd.neg⟩
  | .and s gs, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    obtain ⟨ψ, h', hfv, hd⟩ := conj_ren (renList_sound gs pol hp) h
    simp only [Enf.mapPredicate]
    exact ⟨ψ, h', hfv, by simpa [Efc.F.plain, Efc.Form.plain] using plainList_ren (renList_sound gs pol hp) (conj_iff gs h).1, hd⟩
  | .or s gs, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    obtain ⟨ψ, h', hfv, hd⟩ := disj_ren (renList_sound gs pol hp) h
    simp only [Enf.mapPredicate]
    exact ⟨ψ, h', hfv, by simpa [Efc.F.plain, Efc.Form.plain] using plainList_ren (renList_sound gs pol hp) (disj_iff gs h).1, hd⟩
  | .imp s g k, pol, φ, hp, h => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φg, hφg, φk, hφk, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g (!pol) φg hp.1 hφg
    obtain ⟨χ, k', kfv, kp', kd⟩ := ren_sound k pol φk hp.2 hφk
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, h', k'], by simp [UFormula.imp, Draft.Formula.fv, hfv, kfv],
      by simp [Efc.F.plain, Efc.Form.plain] at hp' kp' ⊢; exact ⟨hp', kp'⟩, hd.imp kd⟩
  | .exists x g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φg, hφg, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp hφg
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, h'], by simp [Draft.Formula.fv, hfv], by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd.ex _⟩
  | .forall x g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φg, hφg, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp hφg
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, h'], by simp [UFormula.all, Draft.Formula.fv, hfv], by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd.all _⟩
  | .prev i g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φg, hφg, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp hφg
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, hI, h'], by simp [Draft.Formula.fv, hfv], by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd.prev I⟩
  | .next i g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φg, hφg, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp hφg
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, hI, h'], by simp [Draft.Formula.fv, hfv], by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd.next I⟩
  | .once i g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φg, hφg, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp hφg
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, hI, h'], by simp [UFormula.once, Draft.Formula.fv, hfv], by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd.once I⟩
  | .eventually i g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φg, hφg, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp hφg
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, hI, h'], by simp [UFormula.eventually, Draft.Formula.fv, hfv], by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd.eventually I⟩
  | .historically i g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φg, hφg, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp hφg
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, hI, h'], by simp [UFormula.historically, UFormula.once, Draft.Formula.fv, hfv], by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd.historically I⟩
  | .always i g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φg, hφg, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp hφg
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, hI, h'], by simp [UFormula.alwaysI, UFormula.eventually, Draft.Formula.fv, hfv], by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd.alwaysI I⟩
  | .since s i g k, pol, φ, hp, h => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φg, hφg, φk, hφk, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp.1 hφg
    obtain ⟨χ, k', kfv, kp', kd⟩ := ren_sound k pol φk hp.2 hφk
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, hI, h', k'], by simp [Draft.Formula.fv, hfv, kfv],
      by simp [Efc.F.plain, Efc.Form.plain] at hp' kp' ⊢; exact ⟨hp', kp'⟩, hd.since I kd⟩
  | .until s i g k, pol, φ, hp, h => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φg, hφg, φk, hφk, rfl⟩ := h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φg hp.1 hφg
    obtain ⟨χ, k', kfv, kp', kd⟩ := ren_sound k pol φk hp.2 hφk
    simp only [Enf.mapPredicate]
    exact ⟨_, by simp [formula, form, hI, h', k'], by simp [Draft.Formula.fv, hfv, kfv],
      by simp [Efc.F.plain, Efc.Form.plain] at hp' kp' ⊢; exact ⟨hp', kp'⟩, hd.«until» I kd⟩
  | .type g ty, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form] at h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φ hp h
    simp only [Enf.mapPredicate]
    exact ⟨ψ, by simpa [formula, form] using h', hfv, by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd⟩
  | .label l g, pol, φ, hp, h => by
    simp only [Efc.Form.plain] at hp
    simp only [form] at h
    obtain ⟨ψ, h', hfv, hp', hd⟩ := ren_sound g pol φ hp h
    simp only [Enf.mapPredicate]
    exact ⟨ψ, by simpa [formula, form] using h', hfv, by simpa [Efc.F.plain, Efc.Form.plain] using hp', hd⟩

theorem renList_sound : ∀ (gs : List Enf.TF) (pol : Bool), Efc.F.plainList gs = true →
    List.Forall₂ (fun f g => ∀ φ, formula N f = some φ → RenR (S := S) N rn pol φ g) gs
      (Enf.mapPredicateList rn pol gs)
  | [], _, _ => by simp only [Enf.mapPredicateList]; exact .nil
  | g :: gs, pol, hp => by
    simp only [Efc.F.plainList, Bool.and_eq_true] at hp
    simp only [Enf.mapPredicateList]
    exact .cons (fun φ h => ren_sound g pol φ hp.1 h) (renList_sound gs pol hp.2)
end


end EnfflashVerified
