/-
  C2, the converse direction: a clause that the engine runs implies its `.ef` clause
  (`clause_sem_rev`, `eholds_reord_rev`, `guardFilterVariables_stronger`). With an exact
  clause (`triggerToClause_exact`) it implies its trigger: this is what a remove clause needs.
-/
import Proof.Compiler.Order

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {sf : Load.St} (hA : Agree M sf)
include hA

theorem args_rev {v : Val S.voc} :
    ∀ {lo hi : Nat} {pas : List EF.PA} {cargs : List Core.Arg} {las : List (enfflash_core.eval.Arg V)}
      {ds : List V}, ArgsIs sf lo hi pas cargs → List.Forall₂ (fun a b => liftArg a = some b) cargs las →
      List.Forall₂ (fun la d => argVal v la = some d) las ds → List.Forall₂ (PAMatch M v) pas ds
  | _, _, [], [], [], [], _, _, _ => .nil
  | lo, hi, a :: pas, c :: cs, la :: las, d :: ds, ⟨mid, _, _, ha, has⟩, .cons hl hls, .cons hv hvs => by
    refine .cons ?_ (args_rev has hls hvs)
    cases a <;> cases c <;> simp only [ArgIs] at ha
    · rename_i x k
      obtain ⟨y, hy, rfl⟩ := liftArg_var hl
      rw [hA.var x k ha] at hy; cases hy
      exact hv
    · rename_i c w
      subst ha
      simp only [liftArg, Option.some.injEq] at hl; subst hl
      simp only [argVal, Option.some.injEq] at hv
      simp [PAMatch, hv, hA.val]
    · trivial

omit hA in
theorem argVal_of_mapM {v : Val S.voc} : ∀ {las : List (enfflash_core.eval.Arg V)} {ds : List V},
    (las.map (Arg.abs S)).mapM (GArg.eval v) = some ds →
      List.Forall₂ (fun la d => argVal v la = some d) las ds
  | [], ds, h => by simp at h; subst h; exact .nil
  | la :: las, ds, h => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', rfl⟩ := h
    refine .cons ?_ (argVal_of_mapM hds')
    cases la <;> simpa [Arg.abs, GArg.eval, argVal] using hd

theorem atom_rev {σ : Str S.voc.toSignature} {i : ℕ} {v : Val S.voc} {ord : AMap (List Nat)}
    {lo hi : Nat} {g : EF.GP} {ca : Core.Atom} (ha : AtomIs sf ord lo hi g ca)
    {la : enfflash_core.eval.Atom V} (hla : liftAtom ca = some la)
    (hs : (Mean.atomF (Atom.abs S la)).sat σ v i) : GPHoldsC (M := M) ord σ v i g := by
  cases g <;> cases ca <;> simp only [AtomIs] at ha
  · rename_i ep p cargs
    obtain ⟨hnum, out, ho, hargs⟩ := ha
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hla
    obtain ⟨q, hq, las, hlas, rfl⟩ := hla
    rw [hA.rel _ _ hnum] at hq; cases hq
    simp only [Atom.abs, Mean.atomF, UFormula.sat] at hs
    obtain ⟨ds, hds, ev, hev, he, hargs'⟩ := hs
    rw [Mean.evalList_garg] at hds
    refine ⟨ev, hev, he, ?_⟩
    rw [← OrdList.eq ho, hargs']
    exact args_rev hA hargs (liftList_some hlas) (argVal_of_mapM hds)
  · rename_i x c k c'
    obtain ⟨hx, rfl⟩ := ha
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hla
    obtain ⟨y, hy, rfl⟩ := hla
    rw [hA.var x k hx] at hy; cases hy
    simp only [Atom.abs, Mean.atomF, UFormula.sat, Term.eval] at hs
    simp only [GPHoldsC, hs, hA.val]

theorem conj_rev {σ : Str S.voc.toSignature} {i : ℕ} {v : Val S.voc} {ord : AMap (List Nat)} :
    ∀ {lo hi : Nat} {gs : List EF.GP} {cas : List Core.Atom} {las : List (enfflash_core.eval.Atom V)},
      ConjIs sf ord lo hi gs cas → List.Forall₂ (fun a b => liftAtom a = some b) cas las →
      (∀ la ∈ las, (Mean.atomF (Atom.abs S la)).sat σ v i) → ∀ g ∈ gs, GPHoldsC (M := M) ord σ v i g
  | _, _, [], [], [], _, _, _, g, hg => by cases hg
  | lo, hi, g :: gs, a :: cas, la :: las, ⟨mid, _, _, ha, hc⟩, .cons hl hls, hs, g', hg' => by
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact atom_rev hA ha hl (hs la (.head _))
    · exact conj_rev hc hls (fun x hx => hs x (.tail _ hx)) g' hg'

omit hA in
theorem conjsIs_mem_rev {ord : AMap (List Nat)} : ∀ {ks : List (List EF.GP)} {gs : List (List Core.Atom)},
    ConjsIs sf ord ks gs → ∀ cas ∈ gs, ∃ g ∈ ks, ∃ lo hi, ConjIs sf ord lo hi g cas
  | [], [], _, cas, h => by cases h
  | k :: ks, c :: gs, ⟨⟨lo, hi, h1, _⟩, h2⟩, cas, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨k, .head _, lo, hi, h1⟩
    · obtain ⟨g, hg, r⟩ := conjsIs_mem_rev h2 cas h; exact ⟨g, .tail _ hg, r⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- **A clause of the engine implies its `.ef` clause** (in the order of the columns). -/
theorem clause_sem_rev {σ : Str S.voc.toSignature} {i : ℕ} {v : Val S.voc}
    {ord : AMap (List Nat)} {c' : EF.EClause} {cc : Core.Clause} {ec : eval.Clause V}
    (hg : ConjsIs sf ord (c'.patterns.filter (!·.isEmpty)) cc.guards)
    (hf : FilterIs sf ord c'.filter cc.filter) (hl : liftClause cc = some ec)
    (hs : (Mean.clauseF (clauseBack S ec)).sat σ v i) : EHoldsC (M := M) ord σ v i c' := by
  simp only [liftClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨G, hG, ef, hef, rfl⟩ := hl
  have hfeq := lift_filter (S := S) hA c'.filter hf hef
  have hGv := liftList_some hG
  unfold clauseBack at hs
  split at hs
  · -- no guards
    rename_i heq
    simp only [List.map_eq_nil_iff] at heq
    simp only [Mean.clauseF] at hs
    rw [heq] at hGv
    have hcg : cc.guards = [] := List.forall₂_nil_right_iff.1 hGv
    rw [hcg] at hg
    refine ⟨?_, by rw [← hfeq]; exact hs⟩
    have hks : c'.patterns.filter (!·.isEmpty) = [] := by
      cases hks : c'.patterns.filter (!·.isEmpty) with
      | nil => rfl
      | cons _ _ => rw [hks] at hg; exact hg.elim
    cases hp : c'.patterns with
    | nil => exact .inl rfl
    | cons g gs =>
      right
      refine ⟨g, .head _, fun p hp' => ?_⟩
      have : g.isEmpty = true := by
        by_contra hne
        have : g ∈ c'.patterns.filter (!·.isEmpty) := List.mem_filter.2 ⟨by rw [hp]; exact .head _, by simpa using hne⟩
        rw [hks] at this; cases this
      rw [List.isEmpty_iff] at this; subst this; cases hp'
  · rename_i k ks heq
    simp only [Mean.clauseF, UFormula.sat, Mean.optF] at hs
    obtain ⟨hd, hfs⟩ := hs
    refine ⟨?_, by rw [← hfeq]; exact hfs⟩
    rw [Mean.disjF_sat] at hd
    obtain ⟨ψ, hψ, hψs⟩ := hd
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hψ
    have hκ' : κ ∈ k :: ks := hκ
    rw [← heq] at hκ'
    obtain ⟨G', hG'm, rfl⟩ := List.mem_map.1 hκ'
    obtain ⟨cas, hcas, hlift⟩ := f2_right hGv G' hG'm
    obtain ⟨g, hgk, lo, hi, hci⟩ := conjsIs_mem_rev hg cas hcas
    right
    refine ⟨g, (List.mem_filter.1 hgk).1, conj_rev hA hci (liftList_some hlift) (fun la hla => ?_)⟩
    rw [Mean.conjF_sat] at hψs
    apply hψs
    revert hla
    rcases hv : G'.val with _ | ⟨a, l⟩
    · intro h; cases h
    · intro hla
      simp only [List.map_cons, nlist, NList.toList]
      rcases List.mem_cons.1 hla with rfl | hla
      · exact .head _
      · exact .tail _ (List.mem_map.2 ⟨la, hla, rfl⟩)

section
omit hA
variable {α β : Type} [Inhabited α] [Inhabited β]

theorem ordFn_inv {order : List Nat} {a : List α} (hv : ValidOrd order a.length) :
    ordFn (some order) (order.map fun k => a[k]!) = a := by
  apply List.ext_getElem
  · simp [ordFn, hv.1]
  · intro j h1 h2
    simp only [ordFn, List.getElem_map, List.getElem_range, List.length_map]
    have hj : j < order.length := by rw [hv.1]; exact h2
    have hi := hv.idx_lt h2
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [hv.1]; exact hi)]
    simp only [Option.map_some, Option.getD_some]
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem (hv.2 j h2))]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

theorem forall2_ordFn_rev {R : α → β → Prop} {order : List Nat} {l : List α} {a : List β}
    (h : List.Forall₂ R (ordFn (some order) l) a) (hv : ValidOrd order l.length) :
    List.Forall₂ R l (order.map fun k => a[k]!) := by
  have hlen : a.length = l.length := by rw [← h.length_eq]; simp [ordFn]
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hv.1], fun k h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  have hk : k < order.length := by rw [hv.1]; exact h1
  have hok : order[k] < l.length := hv.mem_lt (List.getElem_mem hk)
  have := (List.forall₂_iff_get.1 h).2 order[k] (by simpa [ordFn] using hok) (by rw [hlen]; exact hok)
  simp only [List.get_eq_getElem] at this
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hok)]
  simp only [Option.getD_some]
  simp only [ordFn, List.getElem_map, List.getElem_range] at this
  rw [ValidOrd.idx_get hv hk, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
  exact this
end

omit hA in
/-- **A pattern in column order on `σC` holds in program order on `σP`.** -/
theorem gp_reord_rev {σP σC : Str S.voc.toSignature} {ord : AMap (List Nat)} (hR : Reord M ord σP σC)
    {v : Val S.voc} {i : ℕ} {lo hi : Nat} {p : EF.GP} {ca : Core.Atom} (ha : AtomIs sf ord lo hi p ca)
    (hp : GPHoldsC (M := M) ord σC v i p) : GPHolds M σP v i p := by
  cases p <;> cases ca <;> simp only [AtomIs] at ha
  · rename_i ep q cargs
    obtain ⟨_, out, ho, _⟩ := ha
    obtain ⟨ev, hev, he, hm⟩ := hp
    cases hn : ord.find ep.name with
    | none =>
      rw [hn] at hm
      have := (hR.ev i ep.name ev.args (fun o h => by rw [hn] at h; cases h)).2
        ⟨ev, hev, he, by rw [hn]; rfl⟩
      obtain ⟨ev', hev', he', ha'⟩ := this
      exact ⟨ev', hev', he', by rw [ha']; exact hm⟩
    | some order =>
      rw [hn] at hm
      simp only [OrdList, hn] at ho
      have hv : ValidOrd order ep.args.length := ⟨ho.1, ho.2.1⟩
      set ds := order.map fun k => ev.args[k]! with hds
      have hF := forall2_ordFn_rev hm hv
      have hlen : ds.length = ep.args.length := by rw [hds, List.length_map, hv.1]
      have hlenev : ev.args.length = ep.args.length := by rw [← hm.length_eq]; simp [ordFn]
      have := (hR.ev i ep.name ds (fun o h => by rw [hn] at h; cases h; rw [hlen]; exact hv)).2
        ⟨ev, hev, he, by rw [hn, hds, ordFn_inv (by rw [hlenev]; exact hv)]⟩
      obtain ⟨ev', hev', he', ha'⟩ := this
      exact ⟨ev', hev', he', by rw [ha']; exact hF⟩
  · exact hp

omit hA in
/-- **An `.ef` clause in column order on `σC` holds in program order on `σP`.** -/
theorem eholds_reord_rev {σP σC : Str S.voc.toSignature} {ord : AMap (List Nat)} (hR : Reord M ord σP σC)
    {v : Val S.voc} {i : ℕ} {c' : EF.EClause} {cc : Core.Clause}
    (hg : ConjsIs sf ord (c'.patterns.filter (!·.isEmpty)) cc.guards)
    (hf : FilterIs sf ord c'.filter cc.filter) (hs : EHoldsC (M := M) ord σC v i c') :
    EHolds M σP v i c' := by
  obtain ⟨hgs, hfs⟩ := hs
  refine ⟨?_, (feF_feC hR v i c'.filter hf).2 hfs⟩
  rcases hgs with hnil | ⟨g, hgm, hgh⟩
  · exact .inl hnil
  · right
    refine ⟨g, hgm, fun p hp => ?_⟩
    have hg' : g ∈ c'.patterns.filter (!·.isEmpty) := by
      refine List.mem_filter.2 ⟨hgm, ?_⟩
      cases g; cases hp; rfl
    obtain ⟨cas, _, lo, hi, hci, _⟩ := conjsIs_mem hg g hg'
    obtain ⟨lo', hi', ca, ha⟩ := conjIs_atoms hci p hp
    exact gp_reord_rev hR ha (hgh p hp)

end EnfflashVerified
