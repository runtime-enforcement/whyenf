/-
  **The arities the end theorem gives the semantics** (`withArities`, `Spec/Final.lean`): from
  the compiler's check `Efc.Arity.ok`, the semantics with the arities `Efc.Arity.of` types every
  name of the program as the proofs ask (`VocFull`, the hypotheses the end theorem's proof was
  first stated with).
-/
import Proof.Compiler.NamesM
import Spec.Final

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

/-- What the proofs ask of the semantics `S` (`VocOk` with the arities). -/
structure VocFull (S : Sem V) (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : Prop where
  typed : Typed S o.l
  agg : AggArity S o.l
  fns : FunTyped S o.l
  tests : ∀ (p : U32) args c, o.l.rels[p.val]? = some (.test args c) → S.voc.ι p = args.length
  checks : ∀ (p : U32) f, o.l.rels[p.val]? = some (.check f) → S.voc.ι p = 2
  lets : ∀ d ∈ o.lf.lets,
    S.voc.ι ((strNames (fragNames sg f0 o) o.l.operators).ev d.name) = d.args.length
  inl : ∀ p ∈ Efc.frontLets false f0, S.voc.ι ((strNames (fragNames sg f0 o) o.l.operators).ev p.1) = p.2
  funs : ∀ p ∈ Efc.frontFuns false f0, S.voc.ιF ((strNames (fragNames sg f0 o) o.l.operators).fn p.1) = p.2
  obls : ∀ x ∈ o.tnf'.letNames, ∀ b : Bool,
    S.voc.ι ((strNames (fragNames sg f0 o) o.l.operators).ev ((if b then "Cau_" else "Sup_") ++ x)) =
      S.voc.ι ((strNames (fragNames sg f0 o) o.l.operators).ev x)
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
    ((strNames (fragNames sg f0 o) ops).ev s).val =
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
