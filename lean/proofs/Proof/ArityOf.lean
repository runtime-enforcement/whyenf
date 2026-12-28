/-
  **The arities the end theorem gives the semantics** (`withArities`, `Spec/Final.lean`): from
  the compiler's check `Efc.Arity.ok`, the semantics with the arities `Efc.Arity.of` types every
  name of the program as the proofs ask (`VocFull`, the hypotheses the end theorem's proof was
  first stated with).
-/
import Proof.Compiler.MkNames
import Spec.Final

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

/-- The numbers the compiler gives the names of the program (`f0` compiled into `o`). -/
def fragNames (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : EFNames V :=
  mkNames (V := V) o.sf (StaticCheck.staticOff o.sf sg o.tnf' o.pg f0) (StaticCheck.staticYs o.sf sg o.tnf' o.lf f0)
    (fun f => o.sf.calls.size + (Efc.Arity.sigFuns sg).idxOf f)

/-- **The arities of the program's names**: `S` with each number given the arity the compiler
    gives it (`Efc.Arity.of`: the widths of the relations, the parameters of the lets, and for an
    obligation that of its let; `Fragment.inFragment` checks that they are one per number). The
    end theorem is about `S` with these arities: the names of the input and of the formula are
    the signature's events, whose arities are their widths in the program. -/
def withArities (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) (S : Sem V) : Sem V :=
  { S with ι := fun p => Efc.Arity.of sg f0 o.sf o.l o.pg o.tnf' o.lf p.val }

/-- **The functions of `S`**: they and the aggregations have the arities they are used with,
    equal operators mean the same, and the functions declared stable are. -/
structure VocOk (S : Sem V) (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : Prop where
  agg : AggArity S o.l
  fns : FunTyped S o.l
  /-- The functions applied in the arguments of the instances of the lets the front end inlines
      take as many arguments as they are applied to. -/
  funs : ∀ p ∈ Efc.frontFuns false f0 (sg.usedNames f0), S.voc.ιF ((strNames (fragNames (V := V) sg f0 o) o.l.operators).fn p.1) = p.2
  stable : ∃ O : Paper.StabOrder S.voc, ∀ f ∈ stabOf (Check.stableOf sg o.l), Paper.Stable O f
  /-- Equal operators of the program mean the same. -/
  ops : ∀ k k' : U32, o.l.operators[k.val]? = o.l.operators[k'.val]? → (o.l.operators[k.val]?).isSome →
    S.ι' k = S.ι' k' ∧ HEq (S.ωhat k) (S.ωhat k')

/-- **The comparisons `T`**: `==` is equality, each is the function of the formulas that stands
    for it and the engine's test of it, and `≥` on the values of time-points orders them. -/
structure CmpsOk (S : Sem V) (sg : Sig) (f0 : TyFormula) (o : Fragment.Out)
    (T : EF.Cmp → V → V → Prop) : Prop where
  eq : ∀ x y, T .eq x y ↔ x = y
  fn : ∀ op x y (v : U32 → V), T op x y ↔
    Draft.Term.eval S.voc v (.app ((fragNames (V := V) sg f0 o).fn (opFn op)) [.const x, .const y]) =
      (fragNames (V := V) sg f0 o).val (EF.domToEf (.int 1))
  test : ∀ (f' : U32) op, o.l.tests[f'.val]? = some op → ∀ ds, ds ∈ S.test f' ↔ ∃ x y, ds = [x, y] ∧ T op x y

/-- What the proofs ask of the semantics `S` (`VocOk` with the arities). -/
structure VocFull (S : Sem V) (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : Prop where
  typed : Typed S o.l
  agg : AggArity S o.l
  fns : FunTyped S o.l
  tests : ∀ (p : U32) args c, o.l.rels[p.val]? = some (.test args c) → S.voc.ι p = args.length
  checks : ∀ (p : U32) f, o.l.rels[p.val]? = some (.check f) → S.voc.ι p = 2
  lets : ∀ d ∈ o.lf.lets,
    S.voc.ι ((strNames (fragNames (V := V) sg f0 o) o.l.operators).ev d.name) = d.args.length
  inl : ∀ p ∈ Efc.frontLets false f0 (sg.usedNames f0), S.voc.ι ((strNames (fragNames (V := V) sg f0 o) o.l.operators).ev p.1) = p.2
  funs : ∀ p ∈ Efc.frontFuns false f0 (sg.usedNames f0), S.voc.ιF ((strNames (fragNames (V := V) sg f0 o) o.l.operators).fn p.1) = p.2
  obls : ∀ x ∈ o.tnf'.letNames, ∀ b : Bool,
    S.voc.ι ((strNames (fragNames (V := V) sg f0 o) o.l.operators).ev ((if b then "Cau_" else "Sup_") ++ x)) =
      S.voc.ι ((strNames (fragNames (V := V) sg f0 o) o.l.operators).ev x)
  dropped : ∀ items perClause known, EF.compileStages sg o.tnf' = .ok (items, perClause, known) →
    ∀ a, Dropped (o.pg.items.map EF.Item.defName) items a →
      S.voc.ι (toU32 (StaticCheck.staticOff o.sf sg o.tnf' o.pg f0 a.name)) = a.params.length
  stable : ∃ O : Paper.StabOrder S.voc, ∀ f ∈ stabOf (Check.stableOf sg o.l), Paper.Stable O f
  ops : ∀ k k' : U32, o.l.operators[k.val]? = o.l.operators[k'.val]? → (o.l.operators[k.val]?).isSome →
    S.ι' k = S.ι' k' ∧ HEq (S.ωhat k) (S.ωhat k')

theorem lookup_key : ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2 = y.2) → ∀ {p a : ℕ},
    (p, a) ∈ L → L.lookup p = some a
  | [], _, _, _, h => by cases h
  | (q, b) :: L, hk, p, a, h => by
    by_cases hpq : p = q
    · subst hpq
      have hb : b = a := hk (p, b) List.mem_cons_self (p, a) h rfl
      simp [List.lookup, hb]
    · have hm : (p, a) ∈ L := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd (Prod.ext_iff.1 h).1 hpq
        · exact h
      simp only [List.lookup, show (p == q) = false from by simpa using hpq]
      exact lookup_key (fun x hx y hy => hk x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hm

theorem lookup_functional {L : List (ℕ × ℕ)} (hf : Arity.functional L = true) {p a : ℕ} (h : (p, a) ∈ L) :
    L.lookup p = some a := by
  refine lookup_key (fun x hx y hy e => ?_) h
  simp only [Arity.functional, List.all_eq_true] at hf
  have := hf x hx y hy
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  exact this.resolve_left (not_not.2 e)

section
variable {sg : Sig} {f0 : TyFormula} {o : Fragment.Out}

theorem staticOff_eq (D : List String) (hD : D = StaticCheck.relD o.sf sg o.tnf' o.pg f0) (s : String) :
    StaticCheck.staticOff o.sf sg o.tnf' o.pg f0 s = o.sf.names.size + D.idxOf s := by
  subst hD; rfl

/-- The number `strNames` gives a name is `Arity.evNum`'s. -/
theorem ev_num (ops : List Core.Operator) (s : String) :
    ((strNames (fragNames (V := V) sg f0 o) ops).ev s).val =
      (toU32 (Arity.evNum sg f0 o.sf o.pg o.tnf' s)).val := rfl

variable (hok : Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf = true)
include hok

theorem ok_parts : Arity.functional (Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf) = true ∧
    (∀ q ∈ Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf, q.1 < 2 ^ 32) ∧
    ∀ x ∈ o.tnf'.letNames, ∀ b : Bool,
      (Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf).lookup (Arity.evNum sg f0 o.sf o.pg o.tnf' ((if b then "Cau_" else "Sup_") ++ x)) =
        (Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf).lookup (Arity.evNum sg f0 o.sf o.pg o.tnf' x) ∧
      Arity.evNum sg f0 o.sf o.pg o.tnf' ((if b then "Cau_" else "Sup_") ++ x) < 2 ^ 32 ∧
      Arity.evNum sg f0 o.sf o.pg o.tnf' x < 2 ^ 32 := by
  unfold Arity.ok Arity.okD at hok
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  refine ⟨h1, fun q hq => h2 q hq, fun x hx b => ?_⟩
  have := h3 x hx b (by cases b <;> simp)
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- A claim's arity is the number's. -/
theorem of_claim {p a : ℕ} (h : (p, a) ∈ Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf) :
    Arity.of sg f0 o.sf o.l o.pg o.tnf' o.lf p = a := by
  unfold Arity.of; rw [lookup_functional (ok_parts hok).1 h]; rfl

theorem claim_lt {p a : ℕ} (h : (p, a) ∈ Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf) : p < 2 ^ 32 :=
  (ok_parts hok).2.1 _ h

omit hok in
theorem base_claim {q : ℕ × ℕ}
    (h : q ∈ Arity.baseClaimsD sg f0 o.sf o.l o.pg o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0)) :
    q ∈ Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf := by
  unfold Arity.claims Arity.claimsD; exact List.mem_append_left _ h

theorem rel_claim {p : ℕ} {r : Core.Rel} {a : ℕ} (hr : o.l.rels[p]? = some r)
    (ha : Arity.relClaim r p = some (p, a)) :
    (p, a) ∈ Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf := by
  apply base_claim
  unfold Arity.baseClaimsD
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  unfold Arity.relClaims
  exact List.mem_filterMap.2 ⟨(r, p), List.mk_mem_zipIdx_iff_getElem?.2 hr, ha⟩

end

/-- **`VocOk` and the arity check give `VocFull`**. -/
theorem vocFull_of {S0 : Sem V} {sg : Sig} {f0 : TyFormula} {o : Fragment.Out}
    (hok : Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf = true) (hV : VocOk (withArities sg f0 o S0) sg f0 o) :
    VocFull (withArities sg f0 o S0) sg f0 o := by
  refine ⟨fun p w hw => ?_, hV.agg, hV.fns, fun p args c hp => ?_, fun p f hp => ?_, fun d hd => ?_,
    fun q hq => ?_, hV.funs, fun x hx b => ?_, fun items pc kn hst a ha => ?_, hV.stable, hV.ops⟩
  · unfold Check.width at hw
    cases hr : o.l.rels[p.val]? with
    | none => rw [hr] at hw; cases hw
    | some r =>
      rw [hr] at hw
      cases r with
      | rows w' s => cases hw; exact of_claim hok (rel_claim hok hr rfl)
      | test _ _ => cases hw
      | check _ => cases hw
  · exact of_claim hok (rel_claim hok hp rfl)
  · exact of_claim hok (rel_claim hok hp rfl)
  · have hm : (Arity.evNum sg f0 o.sf o.pg o.tnf' d.name, d.args.length) ∈ Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf := by
      apply base_claim
      unfold Arity.baseClaimsD
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨d, hd, rfl⟩)))
    show Arity.of _ _ _ _ _ _ _ _ = _
    rw [ev_num, toU32_val (claim_lt hok hm)]; exact of_claim hok hm
  · have hm : (Arity.evNum sg f0 o.sf o.pg o.tnf' q.1, q.2) ∈ Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf := by
      apply base_claim
      unfold Arity.baseClaimsD
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))
    show Arity.of _ _ _ _ _ _ _ _ = _
    rw [ev_num, toU32_val (claim_lt hok hm)]; exact of_claim hok hm
  · show Arity.of _ _ _ _ _ _ _ _ = Arity.of _ _ _ _ _ _ _ _
    obtain ⟨h3, hl1, hl2⟩ := (ok_parts hok).2.2 x hx b
    rw [ev_num, ev_num, toU32_val hl1, toU32_val hl2]
    unfold Arity.of; rw [h3]
  · obtain ⟨hai, hak⟩ := ha
    have hm : (o.sf.names.size + (StaticCheck.relD o.sf sg o.tnf' o.pg f0).idxOf a.name, a.params.length) ∈
        Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf := by
      apply base_claim
      unfold Arity.baseClaimsD
      refine List.mem_append_right _ ?_
      unfold Arity.droppedClaimsD
      rw [hst]
      refine List.mem_filterMap.2 ⟨.let_ a, hai, ?_⟩
      simp only
      rw [if_neg (by simpa using hak)]
    show Arity.of _ _ _ _ _ _ _ _ = _
    rw [staticOff_eq _ rfl, toU32_val (claim_lt hok hm)]; exact of_claim hok hm

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

/-! ### The input's names -/

/-- What the proofs ask of the admissible inputs (`AdmOk` with the check `Arity.ownOk`). -/
structure AdmFull (S : Sem V) (sg : Sig) (f0 : TyFormula) (o : Fragment.Out)
    (Adm : Trace S.voc.toSignature → Prop) : Prop where
  rels : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ev.e.val < o.l.rels.length
  lets : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ d ∈ o.lf.lets, ev.e ≠ (strNames (fragNames (V := V) sg f0 o) o.l.operators).ev d.name
  inl : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ p ∈ Efc.frontLets false f0 (sg.usedNames f0),
    ev.e ≠ (strNames (fragNames (V := V) sg f0 o) o.l.operators).ev p.1
  obls : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ x ∈ o.tnf'.letNames, ∀ b : Bool,
    ev.e ≠ (fragNames (V := V) sg f0 o).rel (Never.oblName x b)
  checks : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ f, o.l.rels[ev.e.val]? ≠ some (.check f)
  tp : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ev.e ≠ (fragNames (V := V) sg f0 o).rel "_tp"

section
variable {sg : Sig} {f0 : TyFormula} {o : Fragment.Out}
  (hown : Arity.ownOk sg f0 o.sf o.l o.pg o.tnf' o.lf = true)
include hown

/-- A number of the program's own names is no event of the signature. -/
theorem own_not_sig {k : ℕ}
    (hk : k ∈ Arity.ownNumsD sg f0 o.sf o.l o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0))
    {p : U32} (hp : p = toU32 k) (hs : SigEvent sg o p) : False := by
  unfold Arity.ownOk Arity.ownOkD at hown
  have h := List.all_eq_true.1 hown k hk
  rw [Bool.and_eq_true] at h
  obtain ⟨hlt, hn⟩ := h
  have hlt : k < 2 ^ 32 := by simpa using hlt
  obtain ⟨n, hnm, hev⟩ := hs
  subst hp
  rw [toU32_val hlt] at hnm
  rw [hnm] at hn
  simp only [hev, Bool.not_true, Bool.false_eq_true] at hn

omit hown in
theorem lets_own {d : LetDef TVar} (hd : d ∈ o.lf.lets) :
    Arity.evNum sg f0 o.sf o.pg o.tnf' d.name ∈ Arity.ownNumsD sg f0 o.sf o.l o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0) := by
  unfold Arity.ownNumsD
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (List.mem_map.2 ⟨d, hd, rfl⟩))))

omit hown in
theorem inl_own {q : String × ℕ} (hq : q ∈ Efc.frontLets false f0 (sg.usedNames f0)) :
    Arity.evNum sg f0 o.sf o.pg o.tnf' q.1 ∈ Arity.ownNumsD sg f0 o.sf o.l o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0) := by
  unfold Arity.ownNumsD
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_map.2 ⟨q, hq, rfl⟩))))

omit hown in
theorem obls_own {x : String} (hx : x ∈ o.tnf'.letNames) (b : Bool) :
    ((fragNames (V := V) sg f0 o).rel (Never.oblName x b)) =
      toU32 (Arity.evNum sg f0 o.sf o.pg o.tnf' ((if b then "Cau_" else "Sup_") ++ x)) ∧
    Arity.evNum sg f0 o.sf o.pg o.tnf' ((if b then "Cau_" else "Sup_") ++ x) ∈
      Arity.ownNumsD sg f0 o.sf o.l o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0) := by
  refine ⟨by cases b <;> rfl, ?_⟩
  unfold Arity.ownNumsD
  simp only [List.mem_append]
  refine .inl (.inl (.inr (List.mem_flatMap.2 ⟨x, hx, ?_⟩)))
  cases b <;> simp [Arity.evNum]

/-- **`AdmOk` and the check give `AdmFull`**, and the causable events are no lets. -/
theorem admFull_of {S : Sem V} {Adm : Trace S.voc.toSignature → Prop}
    (hnames : RunCheck.namesOk o.l = true) (hA : AdmOk S sg o Adm) : AdmFull S sg f0 o Adm := by
  refine ⟨fun ρ hρ k ev hev => ?_, fun ρ hρ k ev hev d hd e => ?_, fun ρ hρ k ev hev q hq e => ?_,
    fun ρ hρ k ev hev x hx b e => ?_, fun ρ hρ k ev hev f hc => ?_, fun ρ hρ k ev hev e => ?_⟩
  · obtain ⟨n, hn, -⟩ := hA.sig ρ hρ k ev hev
    have := (List.getElem?_eq_some_iff.1 hn).1
    unfold RunCheck.namesOk at hnames
    rw [← beq_iff_eq.1 hnames]; exact this
  · exact own_not_sig hown (lets_own hd) e (hA.sig ρ hρ k ev hev)
  · exact own_not_sig hown (inl_own hq) e (hA.sig ρ hρ k ev hev)
  · obtain ⟨h1, h2⟩ := obls_own (V := V) hx b
    exact own_not_sig hown h2 (e.trans h1) (hA.sig ρ hρ k ev hev)
  · have hm : ev.e.val ∈ Arity.ownNumsD sg f0 o.sf o.l o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0) := by
      unfold Arity.ownNumsD
      simp only [List.mem_append]
      refine .inl (.inr (List.mem_filterMap.2 ⟨(.check f, ev.e.val), List.mk_mem_zipIdx_iff_getElem?.2 hc, rfl⟩))
    have hs := hA.sig ρ hρ k ev hev
    obtain ⟨n, hn, hev'⟩ := hs
    unfold Arity.ownOk Arity.ownOkD at hown
    have h := List.all_eq_true.1 hown _ hm
    simp only [Bool.and_eq_true, hn] at h
    simp [hev'] at h
  · have hm : Arity.numOfF o.sf.numbers.find (fun n => o.sf.names.size + (StaticCheck.relD o.sf sg o.tnf' o.pg f0).idxOf n) "_tp" ∈
        Arity.ownNumsD sg f0 o.sf o.l o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0) := by
      unfold Arity.ownNumsD; simp
    exact own_not_sig hown hm e (hA.sig ρ hρ k ev hev)

theorem cau_lets (hint : Arity.internalOk sg f0 o.sf o.l o.pg o.tnf' o.lf = true) {Cau : Set U32}
    (hC : ∀ p ∈ Cau, SigEvent sg o p ∨ Internal o p) :
    (∀ d ∈ o.lf.lets, (strNames (fragNames (V := V) sg f0 o) o.l.operators).ev d.name ∉ Cau) ∧
    (∀ q ∈ Efc.frontLets false f0 (sg.usedNames f0), (strNames (fragNames (V := V) sg f0 o) o.l.operators).ev q.1 ∉ Cau) := by
  unfold Arity.internalOk Arity.internalOkD at hint
  rw [Bool.and_eq_true, List.all_eq_true] at hint
  have hnot : ∀ k ∈ o.lf.lets.map (fun d => Arity.evNum sg f0 o.sf o.pg o.tnf' d.name) ++
      (Efc.frontLets false f0 (sg.usedNames f0)).map (fun p => Arity.evNum sg f0 o.sf o.pg o.tnf' p.1),
      k ∈ Arity.ownNumsD sg f0 o.sf o.l o.tnf' o.lf (StaticCheck.relD o.sf sg o.tnf' o.pg f0) →
      ¬ Internal o (toU32 k) := by
    intro k hk hown' ⟨n, hn, hi⟩
    have h := hint.1 k hk
    have hlt : k < 2 ^ 32 := by
      unfold Arity.ownOk Arity.ownOkD at hown
      have := List.all_eq_true.1 hown k hown'
      rw [Bool.and_eq_true] at this; simpa using this.1
    rw [toU32_val hlt] at hn
    rw [hn] at h; simp [hi] at h
  refine ⟨fun d hd hc => ?_, fun q hq hc => ?_⟩
  · rcases hC _ hc with hs | hi
    · exact own_not_sig hown (lets_own hd) rfl hs
    · exact hnot _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)) (lets_own hd) hi
  · rcases hC _ hc with hs | hi
    · exact own_not_sig hown (inl_own hq) rfl hs
    · exact hnot _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)) (inl_own hq) hi

end

end EnfflashVerified
