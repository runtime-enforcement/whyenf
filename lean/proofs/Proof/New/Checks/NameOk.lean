import Proof.New.Bridge.Sig
import Proof.New.Checks.Built
import Proof.New.Checks.LetKept
import Proof.Compiler.Dropped

/-! **Check 6 of `Fragment.checks`**, `NameCheck.nameOk` (`check6`): after `front`, true of every program the compiler builds. -/

namespace EnfflashVerified.Checks
open Efc Efc.Load LoadProof
open Efc.Pol (renameLets resugar lets names builtins)
open EnfflashVerified.NoCircle EnfflashVerified.EnfNames EnfflashVerified.FrontNames EnfflashVerified.FreshNames
open EnfflashVerified.LetMapOrder (allRead frontMade types_main heldName)
open EnfflashVerified.FreeNames (Fr fr IsEv)
open Efc.EF (startAt san stems madeNum reservedName)

/-! ### What `front` says of the names -/

theorem let_noev {evs : List String} {φ φ' : MFOTL} (hr : renameLets evs φ = some φ') (hl : ∀ r ∈ lets φ, r ∉ evs) {r : String}
    (h : r ∈ lets φ') : r ∉ evs := by
  rcases lets_renamed hr h with ⟨k, hk, rfl⟩ | ⟨h1, -⟩
  · intro he
    exact startAt_fresh (stem := "Let") (e := "") (by simp [stems]) hk (by simp [ends]) (List.mem_append_left _ he) (by rw [san_let]; simp)
  · exact hl r h1

/-- **What `front` leaves of the names**: the events of the signature are those of a log, no let has the name of one, and the policy does
not name `tick`. -/
theorem front_facts {ps : Efc.Pol.PSig} {ψ : MFOTL} {s : Efc.Sig} {f : Formula} (h : Efc.Pol.front ps ψ = .ok (s, f)) :
    ∃ evs φ', renameLets evs ψ = some φ' ∧ resugar φ' = .ok f ∧
      (∀ n p, s.find? n = some (.pred p) → (p.kind = .Trace ∧ n ≠ "~tp") ∨ n ∈ builtins) ∧
      (∀ n, IsEv s n → n ∈ evs) ∧ (∀ r ∈ lets φ', r ∉ evs) ∧ "tick" ∉ names φ' ∧
      ∀ b ∈ builtins, b ∈ evs := by
  unfold Efc.Pol.front at h
  dsimp only at h
  obtain ⟨s0, -, h⟩ := Enf.except_bind_ok h
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = Efc.Pol.readable s0 := ⟨_, rfl⟩
  rw [← hs1] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i hev
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i nl
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i nt
  rw [pure_bind] at h
  split at h
  swap
  · cases h
  rename_i φ' hφ
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  obtain ⟨g, hg, h⟩ := Enf.except_bind_ok h
  cases h
  have nl := List.find?_eq_none.1 (Option.eq_none_iff_forall_not_mem.2 fun a ha => nl a ha)
  have a : ∀ n p, s.find? n = some (.pred p) → (p.kind = .Trace ∧ n ≠ "~tp") ∨ n ∈ builtins := by
    intro n p hp
    obtain ⟨⟨k, e⟩, hk, he⟩ := Option.map_eq_some_iff.1 hp
    have hn : k = n := by simpa using List.find?_some hk
    dsimp only at he
    subst hn he
    have hm := List.mem_of_find?_eq_some hk
    rw [hs1] at hm
    have := (List.mem_filter.1 hm).2
    simp only [Bool.or_eq_true, Bool.and_eq_true, kindT, bne_iff_ne, List.contains_iff_mem] at this
    exact this
  have hev : Efc.Pol.sigEvents s = ps.events := Bridge.decls_eq (by simpa [bne] using hev)
  refine ⟨_, φ', hφ, hg, a, fun n ⟨p, hp⟩ => ?_, fun r hr => let_noev hφ (fun r hr => by simpa using nl r hr) hr, fun hn => ?_,
    fun b hb => List.mem_append_left _ hb⟩
  · rcases a n p hp with ⟨h1, h2⟩ | h1
    · by_cases ht : n = "tick"
      · subst ht; exact List.mem_append_left _ (by simp [builtins])
      · refine List.mem_append_right _ ?_
        rw [← hev]
        exact List.mem_map.2 ⟨⟨n, p.arity, p.enftype.isCausable, p.enftype.isSuppressable⟩, Bridge.mem_sigEvents.2 ⟨p, hp, h1, h2, ht, rfl, rfl, rfl⟩, rfl⟩
    · exact List.mem_append_left _ h1
  · rcases names_renamed hφ hn with ⟨k, h⟩ | h
    · have := congrArg (fun s => s.toList.head?) h
      simp [String.toList_append] at this
    · exact nt (by simpa using h)

/-! ### The names in `letPols` -/

mutual
theorem occs_names (p : Bool) : ∀ (f : Enf.TF), ∀ q ∈ EF.F.occs p f, q.1 ∈ fNames f
  | .mk f _, q, h => by simp only [EF.F.occs] at h; simp only [fNames]; exact occsF_names p f q h
theorem occsF_names (p : Bool) : ∀ (f : Form TVar Unit), ∀ q ∈ EF.Form.occs p f, q.1 ∈ formNames f
  | .TT, q, h | .FF, q, h | .eqConst .., q, h | .flet .., q, h | .flet' .., q, h => by simp [EF.Form.occs] at h
  | .pred .., q, h | .pred' .., q, h => by
    simp only [EF.Form.occs, List.mem_singleton] at h; subst h; simp [formNames]
  | .agg _ _ _ _ g, q, h | .top _ _ _ _ g, q, h => by
    simp only [EF.Form.occs, List.mem_append] at h; simp only [formNames]
    exact h.elim (occs_names _ g q) (occs_names _ g q)
  | .neg g, q, h | .exists _ g, q, h | .forall _ g, q, h | .prev _ g, q, h | .next _ g, q, h | .once _ g, q, h | .eventually _ g, q, h
  | .historically _ g, q, h | .always _ g, q, h | .type g _, q, h | .label _ g, q, h => by
    simp only [EF.Form.occs] at h; simp only [formNames]; exact occs_names _ g q h
  | .and _ gs, q, h | .or _ gs, q, h => by simp only [EF.Form.occs] at h; simp only [formNames]; exact occsL_names p gs q h
  | .imp _ g k, q, h | .since _ _ g k, q, h | .until _ _ g k, q, h => by
    simp only [EF.Form.occs, List.mem_append] at h; simp only [formNames, List.mem_append]
    exact h.imp (occs_names _ g q) (occs_names _ k q)
theorem occsL_names (p : Bool) : ∀ (fs : List Enf.TF), ∀ q ∈ EF.F.occsList p fs, q.1 ∈ fNamesL fs
  | [], q, h => by simp [EF.F.occsList] at h
  | f :: fs, q, h => by
    simp only [EF.F.occsList, List.mem_append] at h; simp only [fNamesL, List.mem_append]
    exact h.imp (occs_names p f q) (occsL_names p fs q)
end

theorem oblPols_names {tnf : Enf.TNFormula} {q : String × Bool} (h : q ∈ EF.oblPols tnf) : q.1 ∈ tnf.letNames := by
  unfold EF.oblPols at h
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  obtain ⟨b, -, h⟩ := List.mem_filterMap.1 h
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h; exact hx

theorem letPols_names {tnf : Enf.TNFormula} {P : String → Prop} {c m f d} (hm : tnf.mainReplay = some (c, m, f, d))
    (h1 : ∀ x ∈ fNames f, P x) (h2 : ∀ e ∈ m, ∀ x ∈ fNames e.2.body, P x) (h3 : ∀ x ∈ tnf.letNames, P x) :
    ∀ q ∈ EF.letPols tnf, P q.1 := by
  unfold EF.letPols
  rw [hm]
  dsimp only
  have go : ∀ (L : List String) (acc : List (String × Bool)), (∀ q ∈ acc, P q.1) → ∀ q ∈ L.foldl (fun acc x =>
      match AMap.find m x with
      | some ld => acc ++ ([true, false].filter fun q => acc.contains (x, q)).flatMap fun q => EF.F.occs q ld.body
      | none => acc) acc, P q.1 := by
    intro L
    induction L with
    | nil => intro acc h; exact h
    | cons x L ih =>
      intro acc h
      rw [List.foldl_cons]
      refine ih _ ?_
      split
      · rename_i ld hld
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact h q hq
        · obtain ⟨b, -, hq⟩ := List.mem_flatMap.1 hq
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hld
          exact h2 _ (List.mem_of_find?_eq_some he) _ (occs_names b _ q hq)
      · exact h
  refine go _ _ fun q hq => ?_
  rcases List.mem_append.1 hq with hq | hq
  · exact h1 _ (occs_names _ _ q hq)
  · exact h3 _ (oblPols_names hq)

/-! ### The loader's rows of the events -/

/-- All relations so far are tables. -/
def AllRows (s : St) : Prop := ∀ (p : ℕ) (r : Core.Rel), s.rels[p]? = some r → ∃ w b, r = .rows w b
/-- `n` is numbered, and its relation is a table. -/
def Row (s : St) (n : String) : Prop := ∃ p w b, s.numbers.find n = some p ∧ s.rels[p]? = some (.rows w b)

theorem Row.le {s t : St} {n : String} (h : Row s n) (hl : Le s t) : Row t n :=
  let ⟨p, w, b, h1, h2⟩ := h; ⟨p, w, b, hl.numbers _ _ h1, hl.rels _ _ h2⟩

theorem relation_push {n : String} {r : Core.Rel} {s t : St} {p : ℕ} (h : Runs (Load.relation n r) s p t) : t.rels = s.rels.push r := by
  unfold Load.relation at h
  obtain ⟨s', t1, hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  dsimp only at h2
  split at h2
  · obtain ⟨_, _, h3, -⟩ := runs_bind h2; exact (runs_throw h3).elim
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨-, rfl⟩ := runs_pure h3
  simp only [Runs, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  rfl

theorem relation_all {n : String} {w : ℕ} {b : Bool} {s t : St} {p : ℕ} (h : Runs (Load.relation n (.rows w b)) s p t) (ha : AllRows s) :
    AllRows t := fun q r hq => by
  rw [relation_push h, Array.getElem?_push] at hq
  split at hq
  · cases hq; exact ⟨w, b, rfl⟩
  · exact ha q r hq

theorem declare_all : ∀ {L : List (String × Core.Rel)} {s t : St} {u : Unit}, Runs (declare L) s u t → LoadProof.Ok s → AllRows s →
    (∀ d ∈ L, ∃ w b, d.2 = .rows w b) → AllRows t ∧ ∀ d ∈ L, Row t d.1
  | [], s, t, u, h, _, ha, _ => by
    simp only [declare] at h; obtain ⟨-, rfl⟩ := runs_pure h; exact ⟨ha, fun _ h => by cases h⟩
  | (n, r) :: L, s, t, u, h, hs, ha, hr => by
    simp only [declare] at h
    obtain ⟨_, t1, h1, h2⟩ := runs_bind h
    obtain ⟨p, hp, -⟩ := runs_map h1
    obtain ⟨w, b, e⟩ := hr _ (.head _)
    dsimp only at e; subst e
    obtain ⟨-, e1, e2, hok, -⟩ := relation_le hp hs
    obtain ⟨k1, k2⟩ := declare_all h2 hok (relation_all hp ha) fun d hd => hr d (.tail _ hd)
    refine ⟨k1, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Row.le ⟨p, w, b, e1, e2⟩ (declare_step h2 hok).1
    · exact k2 d hd

theorem declareBuiltins_all : ∀ {L : List String} {s t : St} {u : Unit}, Runs (declareBuiltins L) s u t → LoadProof.Ok s → AllRows s →
    ∀ n ∈ L, Row t n
  | [], s, t, u, h, _, _ => fun _ h => by cases h
  | m :: L, s, t, u, h, hs, ha => by
    simp only [declareBuiltins] at h
    obtain ⟨s', t1, hg, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_get hg
    intro n hn
    split at h2
    · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, hp, -⟩ := runs_map h3
      obtain ⟨-, e1, e2, hok, -⟩ := relation_le hp hs
      rcases List.mem_cons.1 hn with rfl | hn
      · exact Row.le ⟨p, 1, false, e1, e2⟩ (declareBuiltins_step h4 hok).1
      · exact declareBuiltins_all h4 hok (relation_all hp ha) n hn
    · rename_i hsome
      obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨-, rfl⟩ := runs_pure h3
      rcases List.mem_cons.1 hn with rfl | hn
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (show t1.numbers.find _ ≠ none by simpa using hsome)
        obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.1 (hs.numName _ _ hp)
        rw [hs.names] at hlt
        obtain ⟨w, b, e⟩ := ha p _ (Array.getElem?_eq_getElem hlt)
        exact Row.le ⟨p, w, b, hp, by rw [Array.getElem?_eq_getElem hlt, e]⟩ (declareBuiltins_step h4 hs).1
      · exact declareBuiltins_all h4 hs ha n hn

/-- **The declared events, `tp`, `ts` and `_tp` are numbered tables.** -/
theorem events_rows {pg : EF.Program} {l : Core.Loaded} {sf : St} (hgo : (loadGo pg).run {} = .ok (l, sf)) {n : String}
    (hn : n ∈ pg.eventDecls.map (·.name) ∨ n ∈ ["tp", "ts", "_tp"]) : Row sf n := by
  have hR : Runs (loadGo pg) {} l sf := hgo
  unfold loadGo at hR
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  obtain ⟨-, rfl⟩ := runs_lift h1
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  have hok2 := setOrders_ok h3 ok_init
  have r2 : AllRows t2 := by
    have : t2.rels = #[] := by
      clear h1 h2 h4 hR
      have : ∀ (L : List (String × List ℕ)) (s t : St) (u : Unit), Runs (setOrders L) s u t → t.rels = s.rels := by
        intro L
        induction L with
        | nil => intro s t u h; simp only [setOrders] at h; obtain ⟨-, rfl⟩ := runs_pure h; rfl
        | cons e L ih =>
          obtain ⟨n, o⟩ := e
          intro s t u h
          simp only [setOrders] at h
          obtain ⟨s', t', hg, h2⟩ := runs_bind h
          obtain ⟨rfl, rfl⟩ := runs_get hg
          split at h2
          · obtain ⟨_, _, h3, -⟩ := runs_bind h2; exact (runs_throw h3).elim
          · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
            obtain ⟨-, rfl⟩ := runs_pure h3
            obtain ⟨_, t3, h5, h6⟩ := runs_bind h4
            obtain rfl := runs_modify h5
            rw [ih _ _ _ h6]
      exact this _ _ _ _ h3
    intro p r hp; rw [this] at hp; simp at hp
  obtain ⟨_, t3, h5, h6⟩ := runs_bind h4
  have hok3 := (declare_step h5 hok2).2.1
  obtain ⟨r3, d3⟩ := declare_all h5 hok2 r2 fun d hd => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd; exact ⟨_, _, rfl⟩
  obtain ⟨_, t4, h7, h8⟩ := runs_bind h6
  have hok4 := (declareBuiltins_step h7 hok3).2.1
  obtain ⟨_, t5, h9, h10⟩ := runs_bind h8
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  obtain ⟨⟨ex, secs⟩, t7, h13, h14⟩ := runs_bind h12
  obtain ⟨s, t8, h15, h16⟩ := runs_bind h14
  obtain ⟨rfl, rfl⟩ := runs_get h15
  obtain ⟨-, rfl⟩ := runs_pure h16
  have hle := (((declare_step h9).trans ((items_step h11).trans (sectionList_step h13))) hok4).1
  rcases hn with hn | hn
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
    exact ((d3 _ (List.mem_map_of_mem he)).le (declareBuiltins_step h7 hok3).1).le hle
  · exact (declareBuiltins_all h7 hok3 r3 n hn).le hle

/-! ### Names of the program -/

/-- A free name is a name. -/
theorem fr_names {ν : Type} (f : F ν Unit) (n : String) (h : n ∈ fr f) : n ∈ fNames f :=
  FreeNames.fr_sub f n h

theorem compileVariant_name {sg : Efc.Sig} {letMap : AMap Enf.TLet} {mh en : List String} {cl : Enf.TLet} {label : Option String} {v : String}
    {sw : Option Enf.Switch} {n n' : ℕ} {it : EF.Item} (h : EF.compileVariant sg letMap mh en cl label v sw n = .ok (it, n')) : it.defName = v := by
  obtain ⟨w, hw, e⟩ := compileVariants_names (sg := sg) (letMap := letMap) (mh := mh) (en := en) (cl := cl) (label := label)
      (vs := [(v, sw)]) (n := n) (its := [it]) (n' := n') (by
    simp only [EF.compileVariants, h, bind, Except.bind, pure, Except.pure]) it (.head _)
  rw [e, List.mem_singleton.1 hw]

/-- `front_lets`, with what the made names are apart from. -/
theorem front_lets' {fs : Bool} {sg : Efc.Sig} {f0 : TyFormula} {lf : LFormula TVar} (h : lformulaChecked fs false f0 (sg.usedNames f0) = .ok lf)
    {d : LetDef TVar} (hd : d ∈ lf.lets) : (∃ r ∈ lNames f0, Of r d.name) ∨
      ∃ a ∈ stems, ∃ k U, startAt U ≤ k ∧ (∀ x ∈ fNames f0, x ∈ U) ∧ (∀ x ∈ sg.eventNames, x ∈ U) ∧ d.name = a ++ toString k := by
  obtain ⟨hc, hl, -, -⟩ := Front.lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, -, -, -, -, -, h5, -, -, -, hp⟩ := Front.frontChecks_spec hc
  obtain ⟨-, hpr, -, -, hnd, ls, g, n', -, hrun, -, hd', -, -⟩ := Front.pullChecks_spec hp
  obtain ⟨e1, -⟩ := Front.lformula_spec hl h2 h5 hrun
  obtain ⟨-, n2⟩ := front_names (fs := fs) h2 h5
  obtain ⟨-, -, md⟩ := LetOrder.pullLetsRun_scoped (Front.pullLetsRun_of hrun) ⟨_, hrun⟩ hpr hnd hd'
  rw [e1] at hd
  obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd
  rcases md _ (List.mem_map_of_mem (f := (·.name)) h0) with h | ⟨n, a, ha, k, hk, -, h⟩
  · exact .inl (n2 _ (letNames_sub _ _ h))
  · exact .inr ⟨a, LetOrder.own_stems ha, k, _, hk, fun x hx => List.mem_append_left _ (List.mem_append_right _ hx),
      fun x hx => List.mem_append_left _ (List.mem_append_left _ hx), h⟩

/-- An event of the signature that a policy can name is a numbered table. -/
theorem free_row {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula} {pg : EF.Program} {l : Core.Loaded} {sf : St}
    (hcomp : EF.compile sg py tnf = .ok pg) (h4 : (loadGo pg).run {} = .ok (l, sf))
    (hkind : ∀ n p, sg.find? n = some (.pred p) → (p.kind = .Trace ∧ n ≠ "~tp") ∨ n ∈ builtins) {n : String} {q : Efc.Pred}
    (hq : sg.find? n = some (.pred q)) (hne : n ≠ "tick") : Row sf n := by
  refine events_rows h4 ?_
  rcases hkind n q hq with ⟨k1, k2⟩ | k
  · refine .inl ?_
    obtain ⟨_, _, _, _, -, -, e, -⟩ := compile_decls hcomp
    rw [e, List.map_append]
    refine List.mem_append_left _ ?_
    have := (Gen.mem_declared (sg := sg) (n := n)).2 ⟨q, hq, k1, rfl, k2, hne⟩
    obtain ⟨d, hd, e⟩ := List.mem_map.1 this
    exact List.mem_map.2 ⟨d, hd, congrArg Prod.fst e⟩
  · simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl
    · exact .inr (by simp)
    · exact .inr (by simp)
    · exact absurd rfl hne

/-! ### Check 6 -/

variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool}
  {t : Enf.TNFormula} {py : Option String} {o : Fragment.Out}

/-- A free name of `f0` is no let and no name the compiler makes for a let or a deadline table. -/
theorem free_no_let (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) {m : Bool} (h1 : typedCopy sg (firstPass m f) = .ok f0)
    (hsub : ∀ n, IsEv sg n → n ∈ evs) (hnl : ∀ r ∈ lets φ', r ∉ evs) {n : String} (hn : n ∈ fr f0) :
    (∀ r ∈ lNames f0, ∀ x, Of r x → ∀ e ∈ ends, n ≠ x ++ e) ∧
      ∀ i, startAt sg.eventNames ≤ i → ∀ e ∈ ends, n ≠ heldName i ++ e := by
  have hA := policy_apart hr hs h1
  have hf := FreeNames.front0_free hs h1
  have hN : n ∈ fNames f0 := fr_names f0 n hn
  refine ⟨fun r hr' x ho e he h => ?_, fun i hi e he h => hA.held i hi e he n hN h⟩
  have hrn : n ≠ r := fun h' => hnl r ((TypeNames.front0_names hs h1).2 r hr') (hsub r (h' ▸ hf.2 n hn))
  rcases of_ending ho e he with rfl | ⟨u, hu, hi⟩
  · rcases ended he with rfl | hi
    · exact hrn (by simpa using h)
    · exact hA.lets _ hr' _ hN e hi h
  · exact hA.lets _ hr' _ hN u hi (h ▸ hu)

/-- **Check 6.** -/
theorem check6 (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hkind : ∀ n p, sg.find? n = some (.pred p) → (p.kind = .Trace ∧ n ≠ "~tp") ∨ n ∈ builtins)
    (hsub : ∀ n, IsEv sg n → n ∈ evs) (hnl : ∀ r ∈ lets φ', r ∉ evs) (htick : "tick" ∉ names φ')
    (hev' : ∀ e ∈ sg.eventNames, e ≠ "~tp" → Efc.Pol.ownNames.contains e = false)
    (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) :
    NameCheck.nameOk o.sf o.l sg o.pg o.lf f0 t o.tnf' (frontNames false f0 (sg.usedNames f0)) fs = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := build_parts h
  obtain ⟨m, lf, c1, c3, c4⟩ := front_of hf
  rw [h1] at c3; cases c3
  obtain ⟨ctx, rfl, hty⟩ := types_of c4
  have hfree := FreeNames.front0_free hs c1
  have hA := policy_apart hr hs c1
  have hcomp := compile_of h2 h3
  -- the names of the solution
  obtain ⟨st, hst, hI, ⟨c, mp, hmain, hIm⟩, hln⟩ := types_main hty nf (.head _)
  have ht0 := ht
  obtain ⟨-, -, -, -, -, -, ⟨d, htm⟩, htl, -⟩ := ht
  rw [hmain] at htm
  have hln' : ∀ x ∈ t.letNames, (∃ d ∈ o.lf.lets, d.name = x) ∨ ∃ i, startAt ctx.sg.eventNames ≤ i ∧ x = heldName i := fun x hx => by
    have := htl x hx
    rw [hln] at this
    rcases List.mem_append.1 this with h | h
    · exact .inl (by simpa using h)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact .inr ⟨_, Nat.le_add_right _ i, hst.num i _ (List.getElem?_eq_getElem hi)⟩
  have rd : ∀ x, allRead o.lf x → x ∈ fr f0 ∨ ∃ d ∈ o.lf.lets, d.name = x := fun x hx =>
    FreeNames.front_free (B := (· ∈ fr f0)) ⟨hfree.1, fun _ h => h⟩ h1 hx
  have hP : ∀ q ∈ EF.letPols t, q.1 ∈ fr f0 ∨ (∃ d ∈ o.lf.lets, d.name = q.1) ∨ q.1 ∈ t.letNames := by
    refine letPols_names (P := fun x => x ∈ fr f0 ∨ (∃ d ∈ o.lf.lets, d.name = x) ∨ x ∈ t.letNames) htm
      (fun x hx => (rd x (.inl hx)).imp_right .inl) (fun e he x hx => ?_) fun x hx => .inr (.inr hx)
    obtain ⟨-, d0, hd0, -, hb⟩ := hIm.each e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd0
    exact (rd x (.inr ⟨a, ha, hb.body x hx⟩)).imp_right .inl
  have hfn : ∀ d ∈ o.lf.lets, d.name ∈ (frontNames false f0 (ctx.sg.usedNames f0)).2 := fun d hd =>
    Front.frontNamesAt_sub.2 _ ((Front.frontNames_lf h1).2.2 d hd)
  unfold NameCheck.nameOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨sanInj_true _, sanInj_true _⟩, ?_⟩, ?_⟩, ?_⟩
  · -- `evsNum`
    unfold NameCheck.evsNum
    refine List.all_eq_true.2 fun e he => ?_
    rw [show san e = e from rfl, Bool.or_eq_true]
    by_cases hnum : (o.sf.numbers.find e).isSome
    · exact .inl hnum
    refine .inr ?_
    rw [List.contains_iff_mem]
    unfold StaticCheck.relD
    refine List.mem_filter.2 ⟨?_, by simpa using hnum⟩
    have k1 : e ∈ (frontNames false f0 (ctx.sg.usedNames f0)).2 → e ∈ (frontNames false f0 (ctx.sg.usedNames f0)).2.map san := fun h =>
      List.mem_map.2 ⟨e, h, rfl⟩
    rcases List.mem_append.1 he with he | he
    · exact List.mem_append_right _ (k1 he)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
    rcases hP q hq with h | ⟨d, hd, h⟩ | h
    · refine List.mem_append_right _ (k1 ?_)
      unfold frontNames; simp only [Front.mem_nubSort, List.mem_append]
      exact .inr (fr_names f0 _ h)
    · exact List.mem_append_right _ (k1 (h ▸ hfn d hd))
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      obtain ⟨mh, en, lets, items, hitems, -, -, -, -, ⟨pc, known, hst'⟩, -⟩ := compile_items hcomp
      rw [hst']
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      have hln2 : o.tnf'.letNames = t.letNames := by
        obtain ⟨t1, e1, -, -, -, -, -, -, -, e2, -⟩ := checked_main (Front.compileFront_all h2).2.2.2.2.2.2.1
        rw [h3] at e1; cases e1; exact e2
      unfold EF.compileStages at hst'
      obtain ⟨ls, hls, hst'⟩ := Enf.except_bind_ok hst'
      obtain ⟨its, hits, hst'⟩ := Enf.except_bind_ok hst'
      obtain ⟨pc', -, hst'⟩ := Enf.except_bind_ok hst'
      cases hst'
      rw [← hln2] at h
      obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem h
      have hF := LetMapOrder.mapM_forall (R := fun x tl => EF.findLet o.tnf'.letMap x = .ok tl) (fun _ _ h => h) hls
      have e1 := (List.forall₂_iff_get.1 hF).2 j hj (hF.length_eq ▸ hj)
      obtain ⟨q', hq', e2, e3⟩ := findLet_mem e1
      have e4 := revalidate_named (result_named hty ht0) h3 q' hq'
      obtain ⟨c0, it, c1', h6, h7⟩ := compileLets_has hits _ (List.getElem_mem (hF.length_eq ▸ hj))
      have h8 := compileVariant_name h6
      refine List.mem_map.2 ⟨it, h7, ?_⟩
      rw [h8]
      simp only [List.get_eq_getElem] at e2 e3
      rw [← e3, ← e4, e2, hj']
  · -- `plainOk`
    unfold NameCheck.plainOk
    refine List.all_eq_true.2 fun n hn => ?_
    simp only [Bool.or_eq_true]
    rcases LetKept.split f0 n hn with hn' | hn'
    swap
    · obtain ⟨p, hp, e⟩ := LetKept.lets_listed (FreeNames.noprime hfree) h1 hn'
      exact .inl (.inr (List.any_eq_true.2 ⟨p, hp, by simpa using e⟩))
    refine .inr ?_
    obtain ⟨q, hq⟩ := hfree.2 n hn'
    have hne : n ≠ "tick" := fun e => htick (e ▸ ((TypeNames.front0_names hs c1).1 n hn).1)
    have hrow : Row o.sf n := free_row hcomp h4 hkind hq hne
    obtain ⟨p, w, b, hp, hr'⟩ := hrow
    rw [show san n = n from rfl, hp]
    dsimp only
    obtain ⟨s0, sf', -, -, hokf, hrels, hdefs, -, -, -, -, -, -, -, -, hgo⟩ := load_full h5
    rw [h4] at hgo; cases hgo
    have hnm := hokf.numName _ _ hp
    simp only [Bool.and_eq_true]
    refine ⟨⟨List.all_eq_true.2 fun df hdf => ?_, ?_⟩, ?_⟩
    · rw [bne_iff_ne]
      intro e
      obtain ⟨it, hit, hd⟩ := hdefs df hdf
      have h7 := Gen.Ef.EfProof.defOf_num hd
      rw [show Efc.Check.defName df = p by rw [← e]; cases df <;> rfl] at h7
      have h8 : it.defName = n := by
        have := hokf.numName _ _ h7; rw [hnm] at this; exact (Option.some.inj this).symm
      obtain ⟨mh, en, lets, items, k1, k2, -, -, k5⟩ := compile_decls hcomp
      obtain ⟨it', hit', e'⟩ := List.mem_map.1 (k5 _ (List.mem_map_of_mem hit))
      obtain ⟨cl, hcl, e0, he0, hn0⟩ := compileLets_names k2 it' hit'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
      have hF := LetMapOrder.mapM_forall (R := fun x tl => EF.findLet o.tnf'.letMap x = .ok tl) (fun _ _ h => h) k1
      obtain ⟨q', hq', -, e2⟩ := findLet_mem ((List.forall₂_iff_get.1 hF).2 j (hF.length_eq ▸ hj) hj)
      have e4 := revalidate_named (result_named hty ht0) h3 q' hq'
      obtain ⟨q2, hq2, e5⟩ := revalidate_keys h3 q' hq'
      have key : n = q2.1 ++ e0 := by rw [← h8, ← e', hn0, e5, e4, e2]; rfl
      obtain ⟨f1, f2⟩ := free_no_let hr hs c1 hsub hnl hn'
      rcases result_names hty ht0 hq2 with ⟨d, hd, e6⟩ | ⟨i, hi, e6⟩ <;> rw [e6] at key
      · rcases front_lets' h1 hd with ⟨r, hr', ho⟩ | ⟨a, ha, k, U, hk, hU, -, h⟩
        · exact f1 r hr' _ ho e0 he0 key
        · rw [h] at key
          exact startAt_fresh ha hk he0 (hU _ hn) key
      · exact f2 i hi e0 he0 key
    · rw [hrels, Array.getElem?_toList, hr']
    · rw [(Gen.Ef.EfProof.loadGo_out h4).1, Array.getElem?_toList, hnm, bne_iff_ne]
      intro e
      have h7 := hev' n (TypeNames.event_of (x := .pred q) (p := q) (by unfold Efc.Sig.findExn; rw [hq]) rfl) (by
        rintro rfl; exact absurd (Option.some.inj e) (by decide))
      rw [Option.some.inj e] at h7
      exact absurd h7 (by decide)
  · -- `inlPolsOk`
    unfold NameCheck.inlPolsOk
    refine List.all_eq_true.2 fun p hp => ?_
    rw [Bool.or_eq_true]
    by_cases hin : ∃ d ∈ o.lf.lets, d.name = p.1
    · obtain ⟨d, hd, e⟩ := hin
      exact .inl (List.any_eq_true.2 ⟨d, hd, by simpa using e⟩)
    refine .inr ?_
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    intro hq
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hq
    obtain ⟨r, hr', ho⟩ : ∃ r ∈ lNames f0, Of r p.1 := by
      unfold frontLets at hp
      exact (List.mem_append.1 hp).elim (frontLetsAt_of _) (frontLetsAt_of _)
    have hheld : ∀ i, startAt ctx.sg.eventNames ≤ i → p.1 ≠ heldName i := fun i hi e => by
      rcases of_last ho with h | h | ⟨h, -⟩
      · exact hA.held i hi "" (by simp [ends]) r (lNames_sub f0 r hr') (by rw [← h, e]; exact (String.append_empty).symm)
      · obtain ⟨c, h', hc⟩ := num_last i "Held"
        rw [e, show heldName i = "Held" ++ toString i from rfl, h'] at h; cases h; exact absurd hc (by decide)
      · rw [e, show heldName i = "Held" ++ toString i from rfl, String.toList_append] at h
        rcases List.mem_append.1 h with h | h
        · exact absurd h (by decide)
        · exact absurd (LetMapOrder.digits i _ h) (by decide)
    rcases hP q hq with h | h | h <;> rw [e] at h
    · exact (free_no_let hr hs c1 hsub hnl h).1 r hr' _ ho "" (by simp [ends]) (String.append_empty).symm
    · exact hin h
    · rcases hln' _ h with h | ⟨i, hi, h⟩
      · exact hin h
      · exact hheld i hi h

/-- **Check 6, for what `front` gives.** -/
theorem front_check6 {ps : Efc.Pol.PSig} {ψ : MFOTL} (h0 : Efc.Pol.front ps ψ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) :
    NameCheck.nameOk o.sf o.l sg o.pg o.lf f0 t o.tnf' (frontNames false f0 (sg.usedNames f0)) fs = true := by
  obtain ⟨-, hev', -⟩ := front_events h0
  obtain ⟨evs, φ1, hr, hs, a, b, c, d, -⟩ := front_facts h0
  exact check6 hr hs hf a b c d hev' ht h

#print axioms check6
#print axioms front_check6
end EnfflashVerified.Checks
