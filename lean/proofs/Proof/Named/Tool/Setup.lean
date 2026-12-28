/-
  **What an accepted policy gives for the tool** (`started`, `numLog`, `keep`): the enforcer starts in the initial state,
  the log has its events by numbers, and the engine's duties are those that the signature allows.
-/
import Proof.Named.Tool.Run
import Proof.Named.Events
import Proof.Named.Bytes.Tables
import Proof.NeverFails

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore Efc
open Classical

variable {V : Type} [Vals V]

/-! ### The events `tp`, `ts` and `tick` of the signature -/

section
variable {sg : Sig}

theorem builtin_facts (hb : Sizes.builtinEvents sg = true) :
    (∃ p, sg.find? "tp" = some (.pred p) ∧ p.arity = 1 ∧ p.enftype.isSuppressable = false) ∧
    (∃ p, sg.find? "ts" = some (.pred p) ∧ p.arity = 1 ∧ p.enftype.isSuppressable = false) ∧
    ∃ p, sg.find? "tick" = some (.pred p) ∧ p.arity = 0 := by
  unfold Sizes.builtinEvents at hb
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · split at h1
    · rename_i p hp
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
      exact ⟨p, hp, h1.1.1, h1.2⟩
    · cases h1
  · split at h2
    · rename_i p hp
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
      exact ⟨p, hp, h2.1.1, h2.2⟩
    · cases h2
  · split at h3
    · rename_i p hp
      exact ⟨p, hp, beq_iff_eq.1 h3⟩
    · cases h3

theorem isEvent_pred (hb : Sizes.builtinEvents sg = true) {n : String} {k : ℕ} (h : IsEvent sg n k) :
    ∃ q, sg.find? n = some (.pred q) ∧ (q.arity = k ∨ q.argTtts.length = k) := by
  obtain ⟨⟨p1, h1, h1', -⟩, ⟨p2, h2, h2', -⟩, p3, h3, h3'⟩ := builtin_facts hb
  rcases h with ⟨p, hp, -, hk, -⟩ | h
  · exact ⟨p, hp, .inr hk⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p1, h1, .inl h1'⟩
    · exact ⟨p2, h2, .inl h2'⟩
    · exact ⟨p3, h3, .inl h3'⟩

theorem isEvent_arity {l : Core.Loaded} (hb : Sizes.builtinEvents sg = true) (hsa : Sizes.sigArity sg l = true) {n : String} {k : ℕ}
    (h : IsEvent sg n k) (hn : n ∈ l.names) : ∃ p, sg.find? n = some (.pred p) ∧ p.arity = k := by
  obtain ⟨q, hq, h | h⟩ := isEvent_pred hb h
  · exact ⟨q, hq, h⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hn
    unfold Sizes.sigArity at hsa
    have hm : (n, i) ∈ l.names.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simpa using hi
    have h' := List.all_eq_true.1 hsa _ hm
    simp only [hq, Bool.and_eq_true, beq_iff_eq] at h'
    exact ⟨q, hq, h'.2.symm.trans h⟩

theorem rd_of {f0 : TyFormula} {l : Core.Loaded} (hb : Sizes.builtinsRead f0 l = true) {n : String} (hn : n ∈ fNames f0) : rd l n := by
  have h := List.all_eq_true.1 hb n hn
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨fun e => h.1.resolve_left (not_not.2 e), fun e => h.2.resolve_left (not_not.2 e)⟩

/-- The events of the log, of the signature and of the formula. -/
def evT (sg : Sig) (L : List Efc.Item) : Finset (String × ℕ) :=
  OnLoaded.evE sg L ∪ ((sg.filterMap fun x : String × SigEntry =>
      match x.2 with | .pred p => some (x.1, p.argTtts.length) | _ => none) ++ [("tp", 1), ("ts", 1), ("tick", 0)] :
    List (String × ℕ)).toFinset

theorem evT_event {L : List Efc.Item} {n : String} {k : ℕ} (h : IsEvent sg n k) : (n, k) ∈ evT sg L := by
  refine Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_append.2 ?_))
  rcases h with ⟨p, hp, -, rfl, -⟩ | h
  · left
    unfold Sig.find? at hp
    obtain ⟨⟨g', e⟩, hfd, he⟩ := Option.map_eq_some_iff.1 hp
    have hm := List.mem_of_find?_eq_some hfd
    have hg : g' = n := by simpa using List.find?_some hfd
    simp only at he; subst he; subst hg
    exact List.mem_filterMap.2 ⟨_, hm, rfl⟩
  · exact .inr h

end

/-! ### The log by numbers -/

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {sg : Sig} {l : Core.Loaded} {S : Sem V}
  {inp : ℕ → (Entry V)} {hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n}

theorem numLog (hnd : l.names.Nodup)
    (har : ∀ n, ∀ ev ∈ dbAt M E sg inp n, ∀ x, OnLoaded.Is M E l ev x → S.voc.ι x.1 = x.2.length) :
    ∃ ρN : Trace S.voc.toSignature,
      OnLoaded.Loop.IsNum (rd l) l (fun j => inSet M E sg l inp (place inp j)) (logTrace M E sg inp hinp) ρN := by
  have hinj : Function.Injective (raw (Voc := S.voc)) := by
    intro a b h
    exact Draft.Event.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hfin : ∀ n, (inSet M E sg l inp n).Finite := fun n => by
    refine ((dbAt_finite M E sg inp n).image fun ev => (toU32 (l.names.idxOf ev.e.1.1), ev.args)).subset ?_
    rintro x ⟨ev, hev, ⟨h1, h2⟩, -⟩
    refine ⟨ev, hev, Prod.ext ?_ h2⟩
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h1
    show toU32 (l.names.idxOf ev.e.1.1) = x.1
    rw [← he, hnd.idxOf_getElem _ hlt]; unfold toU32; rw [u32_val]; rfl
  refine ⟨⟨.inf fun j => (timeAt inp (place inp j), {ev | raw ev ∈ inSet M E sg l inp (place inp j)}), ?_, ?_, ?_⟩,
    rfl, rfl, fun i => ?_, fun i n p args hp hh hrd => ?_⟩
  · rintro i p hp
    simp only [Seq.get?, Option.some.injEq] at hp; subst hp
    exact Set.Finite.preimage hinj.injOn (hfin _)
  · intro i p q hp hq
    simp only [Seq.get?, Option.some.injEq] at hp hq; subst hp hq
    exact timeAt_mono inp (place_mono hinp (Nat.lt_succ_self i)).le
  · intro _ t
    obtain ⟨n, hn, hlt⟩ := hinp t
    exact ⟨cnt inp n, _, rfl, by dsimp only; rw [place_cnt hinp hn]; exact hlt⟩
  · ext x
    constructor
    · rintro ⟨ev, hev, rfl⟩; exact hev
    · intro hx
      obtain ⟨ev, hev, his, -⟩ := id hx
      exact ⟨⟨x.1, x.2, (har _ ev hev x his).symm⟩, hx, rfl⟩
  · constructor
    · rintro ⟨ev, hev, hn, ha⟩
      have his : OnLoaded.Is M E l ev (p, args) := ⟨by rw [hn]; exact hp, ha⟩
      exact ⟨⟨p, args, (har _ ev hev _ his).symm⟩, ⟨ev, hev, his, .inr (by rw [hn]; exact hrd)⟩, rfl, rfl⟩
    · rintro ⟨ev', ⟨ev, hev, ⟨h1, h2⟩, -⟩, rfl, rfl⟩
      refine ⟨ev, hev, ?_, h2⟩
      have h1' : l.names[ev'.e.val]? = some ev.e.1.1 := h1
      rw [hp] at h1'; exact (Option.some.inj h1').symm

end

/-! ### The duties -/

section
variable {S : Sem V} {l : Core.Loaded} {prog : engine.Program V} {kinds : List (eval.Relation V (Row V))}
  {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

variable (S l prog kinds ws tpv) in
/-- The duties are of the rules' names, and have their arities. -/
def DutiesOk (st : Ext.XState S.voc) : Prop :=
  (∀ o ∈ st.Ω, Keep.Due (readback S l prog kinds ws tpv) o.1.sign o.1.event) ∧
    ∀ o ∈ st.Ω, o.1.event.2.length = S.ι o.1.event.1

variable (hok : Check.ok l = true) (hp : liftProgram l.prog = some prog) (hι : Typed S l) {Cau Sup : Set U32}
  (hcs : CauSup l Cau Sup)
include hok hp hι hcs

theorem keep {last : Bool} {len τ : ℕ} {D : Set (REv S.voc)} {O : Set (Ext.Duty S.voc)} {st st' : Ext.XState S.voc}
    {C N : Set (REv S.voc)} (hO : O ⊆ {o | ∃ k, (o, k) ∈ st.Ω}) (hst : DutiesOk S l prog kinds ws tpv st)
    (h : Ext.Saturate (readback S l prog kinds ws tpv) last len st.T st.Ω τ D O = some (st', C, N)) :
    DutiesOk S l prog kinds ws tpv st' ∧ InDB (V := S.voc) ∅ Sup N := by
  have hc := Keep.saturate_consistent _ last len st.T st.Ω τ D O hO hst.1 h
  have hev := Keep.saturate_evOk (effOk_arity S hok hp hι) last len st.T st.Ω τ D O hO hst.2 h
  exact ⟨⟨hc.1, hev.1⟩, fun e he _ => ⟨(signed_cauSup S hp hcs (hc.2.2 e he)).2 rfl, hev.2.2 e he⟩⟩

theorem keep_mu {len τ : ℕ} {D : Set (REv S.voc)} {st st' : Ext.XState S.voc} {C N : Set (REv S.voc)}
    (hst : DutiesOk S l prog kinds ws tpv st) (h : Ext.mu (readback S l prog kinds ws tpv) st len τ D = some (st', C, N)) :
    DutiesOk S l prog kinds ws tpv st' :=
  (keep hok hp hι hcs (fun _ h => ⟨_, h.1⟩) hst h).1

theorem keep_nu {len τ : ℕ} {D : Set (REv S.voc)} {st st' : Ext.XState S.voc} {C N : Set (REv S.voc)}
    (hst : DutiesOk S l prog kinds ws tpv st) (h : Ext.nu (readback S l prog kinds ws tpv) st len τ D = some (st', some (C, N))) :
    DutiesOk S l prog kinds ws tpv st' ∧ InDB (V := S.voc) ∅ Sup N := by
  unfold Ext.nu at h
  split at h
  · simp at h
  · obtain ⟨⟨s1, C1, N1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq, Option.some.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    exact keep hok hp hι hcs (Set.union_subset (fun _ h => ⟨_, h.1⟩) (fun _ h => ⟨_, h.1⟩)) hst h1

end

/-! ### The start -/

section
variable {H : Host V} {c : Core.Compiled} {log : Bool} {l : Core.Loaded} {G : Setup (Row V) V}

theorem isBuiltin_ex {names : List String} (h32 : names.length ≤ U32.max) (b : Bool) (n : List U8) :
    ∃ o, IsBuiltin (names.map utf8) b n o := by
  cases b with
  | false => exact ⟨none, rfl⟩
  | true => exact isNumber_ex h32 n

theorem isBuiltin_unique {names : List (List U8)} {b : Bool} {n : List U8} {o o' : Option U32} (h : IsBuiltin names b n o)
    (h' : IsBuiltin names b n o') : o = o' := by
  cases b with
  | false => exact h.trans h'.symm
  | true => exact IsNumber.unique h h'

theorem started {v : alloc.vec.Vec U8} {t : load.Tables} (hv : vecOf (bytes c.tables) = .ok v)
    (ht : load.tables v.slice = .ok (some t)) (hsame : Same t c) (hnames : c.names = l.names) (hbs : c.builtins = l.builtins)
    (hlen : l.names.length = G.kinds.length) (h32 : l.names.length ≤ U32.max)
    (hc : Ret (create H c) fun r => r.1 = G.prog ∧ StateIs G 0 0 0 ⟨fun _ => ∅, ∅⟩ r.2) {tp ts otp : Option U32}
    (htp : IsBuiltin (l.names.map utf8) l.builtins.1 tpBytes tp) (hts : IsBuiltin (l.names.map utf8) l.builtins.2.1 tsBytes ts)
    (hotp : IsBuiltin (l.names.map utf8) l.builtins.2.2 outTpBytes otp) :
    Ret (start H c log) (Started l G (decls t.declared.val) tp ts otp) := by
  have hn : t.names.val.map (·.val) = l.names.map utf8 := hnames ▸ hsame.names
  have hnl : t.names.val.length = l.names.length := by
    have := congrArg List.length hn; simpa using this
  have hb := hsame.builtins.trans hbs
  unfold start
  refine hc.bind ?_
  rintro ⟨prog, e⟩ ⟨rfl, he⟩
  refine rgo hv (rgo ht (rgo rfl ?_))
  refine (new_enforcer (G := G) H.key H.const H.row e t log (hnl.trans hlen) (by rw [hnl]; exact h32)).mono ?_
  rintro s ⟨tp', ts', otp', h1, h2, h3, h4, ⟨ns, hns⟩, h5, h6, h7, h8, h9⟩
  rw [hn] at h1 h2 h3 h4
  have e1 : t.tp = l.builtins.1 := congrArg Prod.fst hb
  have e2 : t.ts = l.builtins.2.1 := congrArg (·.2.1) hb
  have e3 : t.out_tp = l.builtins.2.2 := congrArg (·.2.2) hb
  rw [e1] at h2; rw [e2] at h3; rw [e3] at h4
  cases isBuiltin_unique h2 htp; cases isBuiltin_unique h3 hts; cases isBuiltin_unique h4 hotp
  refine ⟨h1, ?_, h5, h6, h7, h8, h9⟩
  rw [hns]; exact he.noted ns

end

end EnfflashVerified.Gen
