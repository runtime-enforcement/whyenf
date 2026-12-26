/-
  **Renamed lets keep the meaning** (`ren_sem`).  `convertLets` gives a let whose name was already
  used a new one (`Known`, then `Known.1`); `passOk` compares names of lets literally and rejects
  that.  `renOk a b` is the weaker check: `b`, with its lets' names mapped back to those of `a`
  (in order), passes `passOk`'s test against `a`, and in `b` no let is in the scope of another of
  the same name, before or after.
-/
import Proof.Front.Pass
import Proof.Front.LetEnv
import Proof.Front.PullSem

namespace EnfflashVerified.Front
open Paper Logic Efc

/-! ### Formulas of the paper -/

section
variable {Voc : Vocabulary}

/-- `φ` with its events mapped by `h`. -/
def mapU (h : Voc.ℰ → Voc.ℰ) : UFormula Voc → UFormula Voc
  | .top => .top
  | .pred e ts => .pred (h e) ts
  | .neg φ => .neg (mapU h φ)
  | .and φ ψ => .and (mapU h φ) (mapU h ψ)
  | .ex x φ => .ex x (mapU h φ)
  | .next I φ => .next I (mapU h φ)
  | .prev I φ => .prev I (mapU h φ)
  | .since I φ ψ => .since I (mapU h φ) (mapU h ψ)
  | .«until» I φ ψ => .«until» I (mapU h φ) (mapU h ψ)
  | .letin e xs φ ψ => .letin (h e) xs (mapU h φ) (mapU h ψ)
  | .agg ys ω ss gs φ => .agg ys ω ss gs (mapU h φ)
  | .eq t c => .eq t c

theorem mapU_fv (h : Voc.ℰ → Voc.ℰ) (φ : UFormula Voc) : (mapU h φ).fv = φ.fv := by
  induction φ <;> simp_all [mapU, UFormula.fv]

/-- `scOk`, on the paper's formulas: `K` are the lets in scope. -/
def Sc (h : Voc.ℰ → Voc.ℰ) (L : Set Voc.ℰ) : Set Voc.ℰ → UFormula Voc → Prop
  | _, .top | _, .eq _ _ => True
  | K, .pred e _ => e ∈ K ∨ (h e = e ∧ ∀ k ∈ K, h k ≠ e)
  | K, .neg φ | K, .ex _ φ | K, .next _ φ | K, .prev _ φ | K, .agg _ _ _ _ φ => Sc h L K φ
  | K, .and φ ψ | K, .since _ φ ψ | K, .«until» _ φ ψ => Sc h L K φ ∧ Sc h L K ψ
  | K, .letin e _ φ ψ => e ∈ L ∧ e ∉ K ∧ (∀ k ∈ K, h k ≠ h e) ∧ Voc.ι (h e) = Voc.ι e ∧
      Sc h L K φ ∧ Sc h L (insert e K) ψ

/-- The event `e(args)` at `i`. -/
def HasE (σ : Str Voc.toSignature) (i : ℕ) (e : Voc.ℰ) (args : List Voc.𝔻) : Prop :=
  ∃ ev ∈ σ.D i, ev.e = e ∧ ev.args = args

/-- `σa` has the events of `σb`, the lets `K` in scope under their mapped names; the other lets
    have no events. -/
structure SInv (h : Voc.ℰ → Voc.ℰ) (L K : Set Voc.ℰ) (σa σb : Str Voc.toSignature) : Prop where
  τ : σa.τ = σb.τ
  scope : ∀ e ∈ K, ∀ i args, HasE σa i (h e) args ↔ HasE σb i e args
  other : ∀ e, e ∉ K → (∀ k ∈ K, h k ≠ e) → ∀ i args, HasE σa i e args ↔ HasE σb i e args
  newB : ∀ e ∈ L, e ∉ K → ∀ i args, ¬ HasE σb i e args
  newA : ∀ e ∈ L, (∀ k ∈ K, h k ≠ h e) → ∀ i args, ¬ HasE σa i (h e) args

theorem hasE_extend {σ : Str Voc.toSignature} {e : Voc.ℰ} {xs : List Voc.𝕍} {X : Set Voc.𝕍} {P : Val Voc → ℕ → Prop}
    {i : ℕ} {e' : Voc.ℰ} {args : List Voc.𝔻} : HasE (σ.extend e xs X P) i e' args ↔ HasE σ i e' args ∨
      (e' = e ∧ args.length = Voc.ι e ∧ ∃ v' : Val Voc, v'.Covers X ∧ xs.map v' = args.map some ∧ P v' i) := by
  constructor
  · rintro ⟨ev, hev | ⟨he, v', h1, h2, h3⟩, rfl, rfl⟩
    · exact .inl ⟨ev, hev, rfl, rfl⟩
    · exact .inr ⟨he, by rw [← he]; exact ev.arity, v', h1, h2, h3⟩
  · rintro (⟨ev, hev, he, ha⟩ | ⟨rfl, hl, v', h1, h2, h3⟩)
    · exact ⟨ev, .inl hev, he, ha⟩
    · exact ⟨⟨e', args, hl⟩, .inr ⟨rfl, v', h1, h2, h3⟩, rfl, rfl⟩

theorem SInv.extend {h : Voc.ℰ → Voc.ℰ} {L K : Set Voc.ℰ} {σa σb : Str Voc.toSignature} (H : SInv h L K σa σb)
    {e : Voc.ℰ} (heL : e ∈ L) (heK : e ∉ K) (hhe : ∀ k ∈ K, h k ≠ h e) (hι : Voc.ι (h e) = Voc.ι e)
    (xs : List Voc.𝕍) {X : Set Voc.𝕍} {P P' : Val Voc → ℕ → Prop} (hP : ∀ v i, P v i ↔ P' v i) :
    SInv h L (insert e K) (σa.extend (h e) xs X P) (σb.extend e xs X P') := by
  have hP' : P = P' := funext fun v => funext fun i => propext (hP v i)
  subst hP'
  refine ⟨H.τ, fun e' he' i args => ?_, fun e' he' hk i args => ?_, fun e' heL' he' i args => ?_,
    fun e' heL' hk i args => ?_⟩
  · rw [hasE_extend, hasE_extend]
    rcases he' with rfl | he'
    · rw [hι]
      exact or_congr (iff_of_false (H.newA _ heL hhe i args) (H.newB _ heL heK i args)) (by simp)
    · have h1 : h e' ≠ h e := hhe e' he'
      have h2 : e' ≠ e := fun hh => heK (hh ▸ he')
      simp only [h1, h2, false_and, or_false]; exact H.scope e' he' i args
  · have h1 : e' ≠ e := fun hh => he' (.inl hh)
    have h2 : e' ≠ h e := fun hh => hk e (.inl rfl) hh.symm
    rw [hasE_extend, hasE_extend]
    simp only [h1, h2, false_and, or_false]
    exact H.other e' (fun hh => he' (.inr hh)) (fun k hk' => hk k (.inr hk')) i args
  · have h1 : e' ≠ e := fun hh => he' (.inl hh)
    rw [hasE_extend]; simp only [h1, false_and, or_false]
    exact H.newB e' heL' (fun hh => he' (.inr hh)) i args
  · have h1 : h e' ≠ h e := fun hh => hk e (.inl rfl) hh.symm
    rw [hasE_extend]; simp only [h1, false_and, or_false]
    exact H.newA e' heL' (fun k hk' => hk k (.inr hk')) i args

/-- **Mapping the lets' names keeps the meaning.** -/
theorem mapU_sat {h : Voc.ℰ → Voc.ℰ} {L : Set Voc.ℰ} (φ : UFormula Voc) : ∀ {K : Set Voc.ℰ} {σa σb : Str Voc.toSignature},
    Sc h L K φ → SInv h L K σa σb → ∀ v i, (mapU h φ).sat σa v i ↔ φ.sat σb v i := by
  induction φ with
  | top => intros; exact Iff.rfl
  | eq t c => intros; exact Iff.rfl
  | pred e ts =>
    intro K σa σb hs H v i
    simp only [mapU, UFormula.sat]
    refine exists_congr fun ds => and_congr_right fun _ => ?_
    by_cases he : e ∈ K
    · exact H.scope e he i ds
    · rcases hs with hs | ⟨h1, h2⟩
      · exact absurd hs he
      · rw [h1]; exact H.other e he h2 i ds
  | neg φ ih => intro K σa σb hs H v i; exact not_congr (ih hs H v i)
  | and φ ψ i1 i2 => intro K σa σb hs H v i; exact and_congr (i1 hs.1 H v i) (i2 hs.2 H v i)
  | ex x φ ih => intro K σa σb hs H v i; exact exists_congr fun d => ih hs H _ i
  | next I φ ih => intro K σa σb hs H v i; simp only [mapU, UFormula.sat, H.τ, ih hs H]
  | prev I φ ih => intro K σa σb hs H v i; simp only [mapU, UFormula.sat, H.τ, ih hs H]
  | since I φ ψ i1 i2 => intro K σa σb hs H v i; simp only [mapU, UFormula.sat, H.τ, i1 hs.1 H, i2 hs.2 H]
  | «until» I φ ψ i1 i2 => intro K σa σb hs H v i; simp only [mapU, UFormula.sat, H.τ, i1 hs.1 H, i2 hs.2 H]
  | letin e xs φ ψ i1 i2 =>
    intro K σa σb hs H v i
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
    simp only [mapU, UFormula.sat, mapU_fv]
    exact i2 h6 (H.extend h1 h2 h3 h4 xs fun v i => i1 h5 H v i) v i
  | agg ys ω ss gs φ ih =>
    intro K σa σb hs H v i
    have he : (fun v' => (mapU h φ).sat σa v' i) = fun v' => φ.sat σb v' i := funext fun v' => propext (ih hs H v' i)
    have he' : ∀ v', (mapU h φ).sat σa v' i = φ.sat σb v' i := fun v' => congrFun he v'
    simp only [mapU, UFormula.sat, mapU_fv, he']

/-- Without events of the lets, a structure is related to itself. -/
theorem sinv_self {h : Voc.ℰ → Voc.ℰ} {L : Set Voc.ℰ} (hL : ∀ e ∈ L, h e ∈ L) {σ : Str Voc.toSignature}
    (hno : NoEv σ L) : SInv h L ∅ σ σ :=
  ⟨rfl, fun _ h => h.elim, fun _ _ _ _ _ => Iff.rfl, fun e he _ i _ ⟨ev, hev, h1, _⟩ => hno i ev hev (h1 ▸ he),
    fun e he _ i _ ⟨ev, hev, h1, _⟩ => hno i ev hev (h1 ▸ hL e he)⟩

end

/-! ### The compiler's formulas -/

section
variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} {N : Names ν V} {g : String → String}
  {h : S.voc.ℰ → S.voc.ℰ}

mutual
theorem formula_mapE : ∀ (f : F ν Unit), (∀ n ∈ fNames f, h (N.ev n) = N.ev (g n)) →
    formula (S := S) N (F.mapE g f) = (formula N f).map (mapU h)
  | .mk f _, hh => by
    simp only [F.mapE, formula]; exact form_mapE f (by simpa only [fNames] using hh)
theorem form_mapE : ∀ (f : Form ν Unit), (∀ n ∈ formNames f, h (N.ev n) = N.ev (g n)) →
    form (S := S) N (Form.mapE g f) = (form N f).map (mapU h)
  | .TT, _ => rfl
  | .FF, _ => rfl
  | .eqConst .., _ => rfl
  | .pred e ts, hh | .pred' e ts _, hh => by
    simp only [Form.mapE, form, Option.map_some, mapU, hh e (by simp [formNames])]
  | .flet e _ ps a b, hh | .flet' e _ ps a b, hh => by
    have h1 := formula_mapE a fun n hn => hh n (by simp [formNames, hn])
    have h2 := formula_mapE b fun n hn => hh n (by simp [formNames, hn])
    simp only [Form.mapE, form, h1, h2, ← hh e (by simp [formNames])]
    cases formula (S := S) N a <;> cases formula (S := S) N b <;> rfl
  | .agg _ _ _ _ a, hh | .top _ _ _ _ a, hh | .neg a, hh | .exists _ a, hh | .forall _ a, hh => by
    have h1 := formula_mapE a fun n hn => hh n (by simp [formNames, hn])
    simp only [Form.mapE, form, h1]
    cases formula (S := S) N a <;> rfl
  | .prev i a, hh | .next i a, hh | .once i a, hh | .eventually i a, hh | .historically i a, hh | .always i a, hh => by
    have h1 := formula_mapE a fun n hn => hh n (by simp [formNames, hn])
    simp only [Form.mapE, form, h1]
    cases interval i <;> cases formula (S := S) N a <;> rfl
  | .imp _ a b, hh => by
    have h1 := formula_mapE a fun n hn => hh n (by simp [formNames, hn])
    have h2 := formula_mapE b fun n hn => hh n (by simp [formNames, hn])
    simp only [Form.mapE, form, h1, h2]
    cases formula (S := S) N a <;> cases formula (S := S) N b <;> rfl
  | .since _ i a b, hh | .until _ i a b, hh => by
    have h1 := formula_mapE a fun n hn => hh n (by simp [formNames, hn])
    have h2 := formula_mapE b fun n hn => hh n (by simp [formNames, hn])
    simp only [Form.mapE, form, h1, h2]
    cases interval i <;> cases formula (S := S) N a <;> cases formula (S := S) N b <;> rfl
  | .type a _, hh | .label _ a, hh => by
    simp only [Form.mapE, form]; exact formula_mapE a fun n hn => hh n (by simp [formNames, hn])
  | .and _ fs, hh => by simp only [Form.mapE, form]; exact conj_mapE fs (by simpa only [formNames] using hh)
  | .or _ fs, hh => by simp only [Form.mapE, form]; exact disj_mapE fs (by simpa only [formNames] using hh)
theorem conj_mapE : ∀ (fs : List (F ν Unit)), (∀ n ∈ fNamesL fs, h (N.ev n) = N.ev (g n)) →
    conj (S := S) N (F.mapEL g fs) = (conj N fs).map (mapU h)
  | [], _ => rfl
  | [f], hh => by
    simp only [F.mapEL, conj]; exact formula_mapE f fun n hn => hh n (by simp [fNamesL, hn])
  | f :: f' :: fs, hh => by
    have h1 := formula_mapE f fun n hn => hh n (by simp only [fNamesL, List.mem_append]; exact .inl hn)
    have h2 := conj_mapE (f' :: fs) fun n hn => hh n (by rw [fNamesL]; exact List.mem_append_right _ hn)
    simp only [F.mapEL] at h2 ⊢
    simp only [conj, h1, h2]
    cases formula (S := S) N f <;> cases conj (S := S) N (f' :: fs) <;> rfl
theorem disj_mapE : ∀ (fs : List (F ν Unit)), (∀ n ∈ fNamesL fs, h (N.ev n) = N.ev (g n)) →
    disj (S := S) N (F.mapEL g fs) = (disj N fs).map (mapU h)
  | [], _ => rfl
  | [f], hh => by
    simp only [F.mapEL, disj]; exact formula_mapE f fun n hn => hh n (by simp [fNamesL, hn])
  | f :: f' :: fs, hh => by
    have h1 := formula_mapE f fun n hn => hh n (by simp only [fNamesL, List.mem_append]; exact .inl hn)
    have h2 := disj_mapE (f' :: fs) fun n hn => hh n (by rw [fNamesL]; exact List.mem_append_right _ hn)
    simp only [F.mapEL] at h2 ⊢
    simp only [disj, h1, h2]
    cases formula (S := S) N f <;> cases disj (S := S) N (f' :: fs) <;> rfl
end

mutual
theorem allVars_mapE : ∀ (f : F ν Unit), F.allVars (F.mapE g f) = F.allVars f
  | .mk f _ => by simp only [F.mapE, F.allVars]; exact allVarsF_mapE f
theorem allVarsF_mapE : ∀ (f : Form ν Unit), Form.allVars (Form.mapE g f) = Form.allVars f
  | .TT | .FF | .eqConst .. | .pred .. => rfl
  | .pred' _ _ a | .agg _ _ _ _ a | .top _ _ _ _ a | .neg a | .exists _ a | .forall _ a | .prev _ a | .next _ a
  | .once _ a | .eventually _ a | .historically _ a | .always _ a | .type a _ | .label _ a => by
    simp only [Form.mapE, Form.allVars, allVars_mapE a]
  | .flet _ _ _ a b | .flet' _ _ _ a b | .imp _ a b | .since _ _ a b | .until _ _ a b => by
    simp only [Form.mapE, Form.allVars, allVars_mapE a, allVars_mapE b]
  | .and _ fs | .or _ fs => by simp only [Form.mapE, Form.allVars]; exact allVarsL_mapE fs
theorem allVarsL_mapE : ∀ (fs : List (F ν Unit)), F.allVarsL (F.mapEL g fs) = F.allVarsL fs
  | [] => rfl
  | f :: fs => by simp only [F.mapEL, F.allVarsL, allVars_mapE f, allVarsL_mapE fs]
end

/-- What `form_sc` asks of the names `ns`, the lets `ls` and the lets in scope `K`. -/
structure ScCtx (N : Names ν V) (g : String → String) (h : S.voc.ℰ → S.voc.ℰ) (All : List String) (L : Set S.voc.ℰ)
    (K ns : List String) (ls : List (String × ℕ)) : Prop where
  inj : EvInj N {n | n ∈ All}
  h : ∀ n ∈ All, h (N.ev n) = N.ev (g n)
  gAll : ∀ p ∈ ls, g p.1 ∈ All
  KAll : ∀ k ∈ K, k ∈ All ∧ g k ∈ All
  ns : ∀ n ∈ ns, n ∈ All
  ls : ∀ p ∈ ls, p.1 ∈ All ∧ N.ev p.1 ∈ L ∧ S.voc.ι (N.ev (g p.1)) = S.voc.ι (N.ev p.1)

theorem ScCtx.sub {All : List String} {L : Set S.voc.ℰ} {K ns ns' : List String} {ls ls' : List (String × ℕ)}
    (c : ScCtx (S := S) N g h All L K ns ls) (h1 : ns' ⊆ ns) (h2 : ls' ⊆ ls) : ScCtx (S := S) N g h All L K ns' ls' :=
  ⟨c.inj, c.h, fun p hp => c.gAll p (h2 hp), c.KAll, fun n hn => c.ns n (h1 hn), fun p hp => c.ls p (h2 hp)⟩

def evK (N : Names ν V) (K : List String) : Set S.voc.ℰ := {e | ∃ k ∈ K, N.ev k = e}

theorem evK_cons (N : Names ν V) (e : String) (K : List String) :
    evK (S := S) N (e :: K) = insert (N.ev e) (evK (S := S) N K) := by
  ext x; simp [evK, eq_comm]

theorem sc_pred {All : List String} {L : Set S.voc.ℰ} {K ns : List String} {ls : List (String × ℕ)}
    (c : ScCtx (S := S) N g h All L K ns ls) {e : String} (he : e ∈ ns) (ts : List (Paper.Term S.voc))
    (hk : (K.contains e || (g e == e && K.all fun k => g k != e)) = true) :
    Sc h L (evK (S := S) N K) (.pred (N.ev e) ts) := by
  simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hk
  rcases hk with hk | ⟨h1, h2⟩
  · exact .inl ⟨e, hk, rfl⟩
  · refine .inr ⟨by rw [c.h e (c.ns e he), h1], ?_⟩
    rintro _ ⟨k, hk, rfl⟩ hh
    rw [c.h k (c.KAll k hk).1] at hh
    exact h2 k hk (c.inj _ (c.KAll k hk).2 _ (c.ns e he) hh)

theorem sc_let {All : List String} {L : Set S.voc.ℰ} {K ns : List String} {ls : List (String × ℕ)}
    (c : ScCtx (S := S) N g h All L K ns ls) {e : String} {n : ℕ} (he : (e, n) ∈ ls)
    (h1 : (!K.contains e) = true) (h2 : (K.all fun k => g k != g e) = true) :
    (N.ev e ∈ L ∧ N.ev e ∉ evK (S := S) N K ∧ (∀ k ∈ evK (S := S) N K, h k ≠ h (N.ev e)) ∧
      S.voc.ι (h (N.ev e)) = S.voc.ι (N.ev e)) ∧ ∀ {ns' ls'}, ns' ⊆ ns → ls' ⊆ ls →
      ScCtx (S := S) N g h All L (e :: K) ns' ls' := by
  obtain ⟨e1, e2, e3⟩ := c.ls _ he
  have e4 := c.gAll _ he
  simp only [Bool.not_eq_true', List.all_eq_true, bne_iff_ne] at h1 h2
  have h1' : e ∉ K := fun hh => by rw [List.contains_iff_mem.2 hh] at h1; cases h1
  refine ⟨⟨e2, ?_, ?_, by rw [c.h e e1]; exact e3⟩, fun hn hl => ⟨c.inj, c.h, fun p hp => c.gAll p (hl hp), ?_,
    fun n hn' => c.ns n (hn hn'), fun p hp => c.ls p (hl hp)⟩⟩
  · rintro ⟨k, hk, hh⟩
    have h5 : k = e := c.inj _ (c.KAll k hk).1 _ e1 hh
    exact h1' (h5 ▸ hk)
  · rintro _ ⟨k, hk, rfl⟩ hh
    rw [c.h k (c.KAll k hk).1, c.h e e1] at hh
    exact h2 k hk (c.inj _ (c.KAll k hk).2 _ e4 hh)
  · intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨e1, e4⟩
    · exact c.KAll k hk

mutual
theorem formula_sc {All : List String} {L : Set S.voc.ℰ} : ∀ (f : F ν Unit) {K : List String} {φ : UFormula S.voc},
    ScCtx (S := S) N g h All L K (fNames f) (F.letArs f) → F.scOk g K f = true → formula N f = some φ →
    Sc h L (evK (S := S) N K) φ
  | .mk f _, K, φ, c, hk, hf => form_sc f (by simpa only [fNames, F.letArs] using c) (by simpa only [F.scOk] using hk)
      (by simpa only [formula] using hf)
theorem form_sc {All : List String} {L : Set S.voc.ℰ} : ∀ (f : Form ν Unit) {K : List String} {φ : UFormula S.voc},
    ScCtx (S := S) N g h All L K (formNames f) (Form.letArs f) → Form.scOk g K f = true → form N f = some φ →
    Sc h L (evK (S := S) N K) φ
  | .TT, K, φ, _, _, hf => by simp only [form, Option.some.injEq] at hf; subst hf; trivial
  | .FF, K, φ, _, _, hf => by simp only [form, Option.some.injEq] at hf; subst hf; trivial
  | .eqConst .., K, φ, _, _, hf => by simp only [form, Option.some.injEq] at hf; subst hf; trivial
  | .pred e ts, K, φ, c, hk, hf | .pred' e ts _, K, φ, c, hk, hf => by
    simp only [form, Option.some.injEq] at hf; subst hf
    exact sc_pred c (by simp [formNames]) _ (by simpa only [Form.scOk] using hk)
  | .flet e _ ps a b, K, φ, c, hk, hf | .flet' e _ ps a b, K, φ, c, hk, hf => by
    simp only [Form.scOk, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨φa, ha, φb, hb, rfl⟩ := hf
    obtain ⟨⟨r1, r2, r3, r4⟩, c'⟩ := sc_let c (e := e) (n := ps.length) (by simp [Form.letArs]) h1 h2
    refine ⟨r1, r2, r3, r4, formula_sc a (c.sub (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx]) h3 ha, ?_⟩
    rw [← evK_cons]
    exact formula_sc b (c' (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx]) h4 hb
  | .agg _ _ _ _ a, K, φ, c, hk, hf | .top _ _ _ _ a, K, φ, c, hk, hf | .neg a, K, φ, c, hk, hf
  | .exists _ a, K, φ, c, hk, hf | .forall _ a, K, φ, c, hk, hf => by
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨φa, ha, rfl⟩ := hf
    exact (show Sc h L _ φa from formula_sc a (c.sub (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx])
      (by simpa only [Form.scOk] using hk) ha)
  | .prev i a, K, φ, c, hk, hf | .next i a, K, φ, c, hk, hf => by
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨I, hI, φa, ha, rfl⟩ := hf
    exact (show Sc h L _ φa from formula_sc a (c.sub (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx])
      (by simpa only [Form.scOk] using hk) ha)
  | .once i a, K, φ, c, hk, hf | .eventually i a, K, φ, c, hk, hf | .historically i a, K, φ, c, hk, hf
  | .always i a, K, φ, c, hk, hf => by
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨I, hI, φa, ha, rfl⟩ := hf
    exact ⟨trivial, (show Sc h L _ φa from formula_sc a (c.sub (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx])
      (by simpa only [Form.scOk] using hk) ha)⟩
  | .imp _ a b, K, φ, c, hk, hf => by
    simp only [Form.scOk, Bool.and_eq_true] at hk
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨φa, ha, φb, hb, rfl⟩ := hf
    exact ⟨(show Sc h L _ φa from formula_sc a (c.sub (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx]) hk.1 ha),
      (show Sc h L _ φb from formula_sc b (c.sub (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx]) hk.2 hb)⟩
  | .since _ i a b, K, φ, c, hk, hf | .until _ i a b, K, φ, c, hk, hf => by
    simp only [Form.scOk, Bool.and_eq_true] at hk
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨I, hI, φa, ha, φb, hb, rfl⟩ := hf
    exact ⟨(show Sc h L _ φa from formula_sc a (c.sub (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx]) hk.1 ha),
      (show Sc h L _ φb from formula_sc b (c.sub (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx]) hk.2 hb)⟩
  | .type a _, K, φ, c, hk, hf | .label _ a, K, φ, c, hk, hf => by
    simp only [form] at hf
    exact formula_sc a (c.sub (fun _ hx => by simp [formNames, hx]) fun _ hx => by simp [Form.letArs, hx])
      (by simpa only [Form.scOk] using hk) hf
  | .and _ fs, K, φ, c, hk, hf => conj_sc fs (by simpa only [formNames, Form.letArs] using c)
      (by simpa only [Form.scOk] using hk) (by simpa only [form] using hf)
  | .or _ fs, K, φ, c, hk, hf => disj_sc fs (by simpa only [formNames, Form.letArs] using c)
      (by simpa only [Form.scOk] using hk) (by simpa only [form] using hf)
theorem conj_sc {All : List String} {L : Set S.voc.ℰ} : ∀ (fs : List (F ν Unit)) {K : List String} {φ : UFormula S.voc},
    ScCtx (S := S) N g h All L K (fNamesL fs) (F.letArsL fs) → F.scOkL g K fs = true → conj N fs = some φ →
    Sc h L (evK (S := S) N K) φ
  | [], K, φ, _, _, hf => by simp only [conj, Option.some.injEq] at hf; subst hf; trivial
  | [f], K, φ, c, hk, hf => by
    simp only [F.scOkL, Bool.and_eq_true] at hk; simp only [conj] at hf
    exact formula_sc f (c.sub (fun _ hx => by simp [fNamesL, hx]) fun _ hx => by simp [F.letArsL, hx]) hk.1 hf
  | f :: f' :: fs, K, φ, c, hk, hf => by
    rw [F.scOkL, Bool.and_eq_true] at hk
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨φa, ha, φb, hb, rfl⟩ := hf
    exact ⟨formula_sc f (c.sub (fun _ hx => by rw [fNamesL]; exact List.mem_append_left _ hx)
        fun _ hx => by rw [F.letArsL]; exact List.mem_append_left _ hx) hk.1 ha,
      conj_sc (f' :: fs) (c.sub (fun _ hx => by rw [fNamesL]; exact List.mem_append_right _ hx)
        fun _ hx => by rw [F.letArsL]; exact List.mem_append_right _ hx) hk.2 hb⟩
theorem disj_sc {All : List String} {L : Set S.voc.ℰ} : ∀ (fs : List (F ν Unit)) {K : List String} {φ : UFormula S.voc},
    ScCtx (S := S) N g h All L K (fNamesL fs) (F.letArsL fs) → F.scOkL g K fs = true → disj N fs = some φ →
    Sc h L (evK (S := S) N K) φ
  | [], K, φ, _, _, hf => by simp only [disj, Option.some.injEq] at hf; subst hf; trivial
  | [f], K, φ, c, hk, hf => by
    simp only [F.scOkL, Bool.and_eq_true] at hk; simp only [disj] at hf
    exact formula_sc f (c.sub (fun _ hx => by simp [fNamesL, hx]) fun _ hx => by simp [F.letArsL, hx]) hk.1 hf
  | f :: f' :: fs, K, φ, c, hk, hf => by
    rw [F.scOkL, Bool.and_eq_true] at hk
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨φa, ha, φb, hb, rfl⟩ := hf
    exact ⟨show Sc h L _ φa from formula_sc f (c.sub (fun _ hx => by rw [fNamesL]; exact List.mem_append_left _ hx)
        fun _ hx => by rw [F.letArsL]; exact List.mem_append_left _ hx) hk.1 ha,
      show Sc h L _ φb from disj_sc (f' :: fs) (c.sub (fun _ hx => by rw [fNamesL]; exact List.mem_append_right _ hx)
        fun _ hx => by rw [F.letArsL]; exact List.mem_append_right _ hx) hk.2 hb⟩
end

mutual
theorem letArs_names : ∀ (f : F ν Unit), ∀ p ∈ F.letArs f, p.1 ∈ fNames f
  | .mk f _, p, hp => by simp only [fNames]; exact letArsF_names f p (by simpa only [F.letArs] using hp)
theorem letArsF_names : ∀ (f : Form ν Unit), ∀ p ∈ Form.letArs f, p.1 ∈ formNames f
  | .TT, p, hp | .FF, p, hp | .eqConst .., p, hp | .pred .., p, hp => by simp [Form.letArs] at hp
  | .pred' _ _ a, p, hp => by
    simp only [formNames]; exact List.mem_cons_of_mem _ (letArs_names a p (by simpa only [Form.letArs] using hp))
  | .flet e _ vs a b, p, hp | .flet' e _ vs a b, p, hp => by
    simp only [Form.letArs, List.mem_cons, List.mem_append] at hp
    simp only [formNames, List.mem_cons, List.mem_append]
    rcases hp with rfl | hp | hp
    · exact .inl rfl
    · exact .inr (.inl (letArs_names a p hp))
    · exact .inr (.inr (letArs_names b p hp))
  | .agg _ _ _ _ a, p, hp | .top _ _ _ _ a, p, hp | .neg a, p, hp | .exists _ a, p, hp | .forall _ a, p, hp
  | .prev _ a, p, hp | .next _ a, p, hp | .once _ a, p, hp | .eventually _ a, p, hp | .historically _ a, p, hp
  | .always _ a, p, hp | .type a _, p, hp | .label _ a, p, hp => by
    simp only [formNames]; exact letArs_names a p (by simpa only [Form.letArs] using hp)
  | .imp _ a b, p, hp | .since _ _ a b, p, hp | .until _ _ a b, p, hp => by
    simp only [Form.letArs, List.mem_append] at hp
    simp only [formNames, List.mem_append]
    exact hp.imp (letArs_names a p) (letArs_names b p)
  | .and _ fs, p, hp | .or _ fs, p, hp => by
    simp only [formNames]; exact letArsL_names fs p (by simpa only [Form.letArs] using hp)
theorem letArsL_names : ∀ (fs : List (F ν Unit)), ∀ p ∈ F.letArsL fs, p.1 ∈ fNamesL fs
  | [], p, hp => by simp [F.letArsL] at hp
  | f :: fs, p, hp => by
    simp only [F.letArsL, List.mem_append] at hp
    simp only [fNamesL, List.mem_append]
    exact hp.imp (letArs_names f p) (letArsL_names fs p)
end
end

/-- **Renamed lets keep the meaning** (`renOk`), on the structures without events of the lets'
    names. The hypotheses are those of `drop_sem`, on `b` only. -/
theorem ren_sem {V : Type} {S : EnfflashCore.Sem V} {N : Names String V} {X : Set String} (hvar : VarInj N X)
    (hfl : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b) {a b : Efc.TyFormula} (h : Efc.renOk a b = true)
    (haX : ∀ x ∈ F.allVars (F.spec (Efc.erase a)), x ∈ X) (hbX : ∀ x ∈ F.allVars (F.spec (Efc.erase b)), x ∈ X)
    (hinj : EvInj N {s | s ∈ fNames (F.spec (Efc.erase b))})
    (harb : ∀ p ∈ F.letArs (F.spec (Efc.erase b)), S.voc.ι (N.ev p.1) = p.2)
    {φ : UFormula S.voc} (ha : formula (liftN N) a = some φ) :
    ∃ ψ, formula (liftN N) b = some ψ ∧ ψ.fv = φ.fv ∧ ∀ σ0 : Str S.voc.toSignature,
      NoEv σ0 (evs N ((F.letArs (F.spec (Efc.erase b))).map (·.1))) → ∀ v i, (ψ.sat σ0 v i ↔ φ.sat σ0 v i) := by
  classical
  unfold Efc.renOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hal, hsc⟩, har⟩ := h
  rw [formula_erase, ← formula_spec] at ha
  have hb0 : formula (S := S) (liftN N) b = formula N (F.spec (Efc.erase b)) := by rw [formula_erase, ← formula_spec]; rfl
  rw [hb0]
  change formula N (F.spec (Efc.erase a)) = some φ at ha
  generalize F.spec (Efc.erase a) = a' at *
  generalize F.spec (Efc.erase b) = b' at *
  generalize renBack a' b' = g at *
  obtain ⟨ψ', hψ', heq⟩ := convert_equiv hvar hfl haX (fun x hx => hbX x (by rwa [allVars_mapE] at hx)) hal ha
  let hh : S.voc.ℰ → S.voc.ℰ := fun y => if q : ∃ n ∈ fNames b', N.ev n = y then N.ev (g q.choose) else y
  have hhe : ∀ n ∈ fNames b', hh (N.ev n) = N.ev (g n) := fun n hn => by
    have q : ∃ n' ∈ fNames b', N.ev n' = N.ev n := ⟨n, hn, rfl⟩
    show (if q : ∃ n' ∈ fNames b', N.ev n' = N.ev n then N.ev (g q.choose) else N.ev n) = _
    rw [dif_pos q, hinj _ q.choose_spec.1 _ hn q.choose_spec.2]
  rw [formula_mapE (h := hh) b' hhe] at hψ'
  obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.1 hψ'
  let L : Set S.voc.ℰ := evs N ((F.letArs b').map (·.1))
  have hg : ∀ p ∈ F.letArs b', g p.1 ∈ fNames b' := fun p hp => letArs_names b' _ (har p hp)
  have hS : Sc hh L (evK (S := S) N []) ψ := formula_sc b' (All := fNames b')
    ⟨hinj, hhe, hg, fun _ hk => (List.not_mem_nil hk).elim, fun _ hn => hn, fun p hp =>
      ⟨letArs_names b' p hp, ⟨p.1, List.mem_map_of_mem hp, rfl⟩, by rw [harb p hp]; exact harb _ (har p hp)⟩⟩ hsc hψ
  have he : evK (S := S) N [] = ∅ := by ext x; simp [evK]
  rw [he] at hS
  have hLL : ∀ e ∈ L, hh e ∈ L := by
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
    rw [hhe _ (letArs_names b' p hp)]
    exact ⟨g p.1, List.mem_map_of_mem (har p hp), rfl⟩
  refine ⟨ψ, hψ, ((mapU_fv hh ψ).symm.trans heq.1.symm), fun σ0 hno v i => ?_⟩
  exact ((mapU_sat ψ hS (sinv_self hLL hno) v i).symm).trans (heq.2 σ0 v i).symm

/-- **`letsOk` keeps the meaning**, on the structures without events of `b`'s lets. -/
theorem lets_sem {V : Type} {S : EnfflashCore.Sem V} {N : Names String V} {X : Set String} (hvar : VarInj N X)
    (hfl : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b) {a b : Efc.TyFormula} (h : Efc.letsOk a b = true)
    (haX : ∀ x ∈ F.allVars (F.spec (Efc.erase a)), x ∈ X) (hbX : ∀ x ∈ F.allVars (F.spec (Efc.erase b)), x ∈ X)
    (hinj : EvInj N {s | s ∈ fNames (F.spec (Efc.erase b))})
    (harb : ∀ p ∈ F.letArs (F.spec (Efc.erase b)), S.voc.ι (N.ev p.1) = p.2)
    {φ : UFormula S.voc} (ha : formula (liftN N) a = some φ) :
    ∃ ψ, formula (liftN N) b = some ψ ∧ ψ.fv = φ.fv ∧ ∀ σ0 : Str S.voc.toSignature,
      NoEv σ0 (evs N ((F.letArs (F.spec (Efc.erase b))).map (·.1))) → ∀ v i, (ψ.sat σ0 v i ↔ φ.sat σ0 v i) := by
  unfold Efc.letsOk at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · obtain ⟨ψ, e, q⟩ := pass_equiv hvar hfl haX hbX h ha
    exact ⟨ψ, e, q.1.symm, fun σ0 _ v i => (q.2 σ0 v i).symm⟩
  · exact ren_sem hvar hfl h haX hbX hinj harb ha

end EnfflashVerified.Front
