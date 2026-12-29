import Proof.Compiler.StagesLet
import Proof.Compiler.Dropped
import Proof.Named.Tool.Names
import Proof.Named.EfHost
import Proof.New.Checks.Loader
import Proof.New.Checks.NameLets

/-! **The names of the compiled program** (`compile_names`): its items and tables are named by lets, its events by the signature's
events, obligations and effects. So a loaded program has no relation `~tp`, and its `_tp` is unary (check 9). -/

namespace EnfflashVerified.Checks
open Efc LoadProof Gen.Ef.EfProof
open Efc.EF (reservedName isPrefix)
open Efc.Enf (except_bind_ok)

/-! ### The items -/

theorem compileVariants_names {sg : Efc.Sig} {letMap : AMap Enf.TLet} {mh en : List String} {cl : Enf.TLet} {label : Option String} :
    ∀ {vs : List (String × Option Enf.Switch)} {n : ℕ} {its : List EF.Item} {n' : ℕ},
      EF.compileVariants sg letMap mh en cl label vs n = .ok (its, n') → ∀ it ∈ its, ∃ v ∈ vs, it.defName = v.1
  | [], n, its, n', h, it, hit => by
    simp only [EF.compileVariants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; cases hit
  | (vname, sw) :: vs, n, its, n', h, it, hit => by
    simp only [EF.compileVariants] at h
    obtain ⟨⟨a, c⟩, h1, h⟩ := bind_ok' h
    obtain ⟨⟨rest, c2⟩, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rcases List.mem_cons.1 hit with rfl | hit
    · refine ⟨_, .head _, ?_⟩
      cases sw with
      | some sw =>
        obtain ⟨it0, n1, hrun, rfl⟩ := compileVariant_run h1
        have := compileLet_name hrun
        dsimp only
        cases it0 <;> first | exact this | (dsimp only; split <;> exact this)
      | none =>
        simp only [EF.compileVariant] at h1
        split at h1
        · obtain ⟨_, -, h1⟩ := bind_ok' h1
          obtain ⟨c, -, h1⟩ := bind_ok' h1
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, -⟩ := h1; rfl
        · obtain ⟨_, he, -⟩ := bind_ok' h1
          simp [throw, throwThe, MonadExceptOf.throw] at he
    · obtain ⟨v, hv, hf⟩ := compileVariants_names h2 it hit
      exact ⟨v, .tail _ hv, hf⟩

theorem compileLets_names {sg : Efc.Sig} {letMap : AMap Enf.TLet} {mh en : List String} :
    ∀ {lets : List Enf.TLet} {n : ℕ} {items : List EF.Item}, EF.compileLets sg letMap mh en lets n = .ok items →
      ∀ it ∈ items, ∃ cl ∈ lets, ∃ e ∈ FreshNames.ends, it.defName = cl.name ++ e
  | [], n, items, h, it, hit => by
    simp only [EF.compileLets, pure, Except.pure, Except.ok.injEq] at h
    subst h; cases hit
  | cl :: lets, n, items, h, it, hit => by
    simp only [EF.compileLets] at h
    obtain ⟨⟨its, c⟩, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_append.1 hit with hit | hit
    · obtain ⟨v, hv, hf⟩ := compileVariants_names h1 it hit
      refine ⟨cl, .head _, ?_⟩
      rw [hf]
      unfold EF.letVariants at hv
      split at hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      · rcases hv with rfl | rfl | rfl
        · exact ⟨"", by simp [FreshNames.ends], by simp⟩
        · exact ⟨"_pos", by simp [FreshNames.ends], rfl⟩
        · exact ⟨"_neg", by simp [FreshNames.ends], rfl⟩
      · subst hv; exact ⟨"", by simp [FreshNames.ends], by simp⟩
    · obtain ⟨cl', hcl', h'⟩ := compileLets_names h2 it hit
      exact ⟨cl', .tail _ hcl', h'⟩

/-! ### The events and tables, through compression -/

/-- `q` has the events of `p`, its tables' names, and items named as those of `p`. -/
def SameDecls (p q : EF.Program) : Prop :=
  q.eventDecls = p.eventDecls ∧ q.tables.map (·.name) = p.tables.map (·.name) ∧ ∀ n ∈ pnames q, n ∈ pnames p

theorem tables_names {ps ts : List EF.TableDef} (h : List.Forall₂ (fun a b : EF.TableDef => a.name = b.name) ps ts) :
    ts.map (·.name) = ps.map (·.name) := by
  induction h with
  | nil => rfl
  | cons hn _ ih => exact congrArg₂ List.cons hn.symm ih

theorem mapClauses_decls {p q : EF.Program} {f : EF.EClause → Except String EF.EClause} {drop : String}
    (h : EF.mapClauses p f drop = .ok q) : SameDecls p q := by
  have hi := (mapItems_names (mapClauses_items h)).1.subset
  simp only [EF.mapClauses] at h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨ts, ht, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨rfl, ?_, fun n hn => hi hn⟩
  clear hi
  dsimp only
  have : List.Forall₂ (fun a b : EF.TableDef => a.name = b.name) p.tables ts := LetMapOrder.mapM_forall (fun a b hab => by
    unfold EF.mapTable at hab
    obtain ⟨_, _, hab⟩ := bind_ok' hab
    obtain ⟨_, _, hab⟩ := bind_ok' hab
    simp only [pure, Except.pure, Except.ok.injEq] at hab
    subst hab; rfl) ht
  exact tables_names this

theorem compressed_decls : ∀ {p q : EF.Program}, Compressed p q → SameDecls p q
  | _, _, .refl _ => ⟨rfl, rfl, fun _ h => h⟩
  | _, _, .step _ _ _ h hq =>
    have h1 := mapClauses_decls h; have h2 := compressed_decls hq
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun n h => h1.2.2 n (h2.2.2 n h)⟩

theorem reorder_decls (p : EF.Program) : SameDecls p (EF.reorderProgram p) := by
  unfold EF.reorderProgram
  split
  · rename_i q hq; exact mapClauses_decls hq
  · exact ⟨rfl, rfl, fun _ h => h⟩

theorem compile_decls {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula} {pg : EF.Program} (h : EF.compile sg py tnf = .ok pg) :
    ∃ mh en lets items, tnf.letNames.mapM (EF.findLet tnf.letMap) = .ok lets ∧ EF.compileLets sg tnf.letMap mh en lets 0 = .ok items ∧
      pg.eventDecls = EF.eventDecls sg ++ EF.syntheticDecls (EF.eventDecls sg) tnf.clauses ∧
      pg.tables.map (·.name) = (items.filterMap EF.Item.table?).map (·.name) ∧ ∀ n ∈ pnames pg, n ∈ items.map EF.Item.defName := by
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, hlets, h⟩ := bind_ok' h
  obtain ⟨items, hitems, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨perClause, -, h⟩ := bind_ok' h
  obtain ⟨q, hq, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have d1 := compressed_decls (compress_chain hq)
  have d2 := reorder_decls q
  exact ⟨_, _, lets, items, hlets, hitems, d2.1.trans d1.1, d2.2.1.trans d1.2.1, fun n h => d1.2.2 n (d2.2.2 n h)⟩

/-! ### The synthetic declarations -/

/-- The event that an effect causes or suppresses. -/
def effName : Enf.Effect → Option String
  | .cau n _ | .sup n _ | .evCau _ n _ _ | .evSup _ n _ _ | .nextCau _ n _ | .nextSup _ n _ => some n
  | .nextTT _ => none

section
open EnfNames
variable {A : String → Occ → Prop} {I : List (String × List Ty) → Prop} {reg : List (String × List Ty) → String → List Enf.TT → List (String × List Ty)}

mutual
/-- `scanSynth` keeps what the registration of the reserved names in the formula keeps. -/
theorem scan_inv (hr : ∀ s n ts, reservedName n = true → A n (.use ts.length) → I s → I (reg s n ts)) :
    ∀ (f : Enf.TF) (s : List (String × List Ty)), HasA (fun _ => True) A f → I s → I (EF.scanSynth reg s f)
  | .mk form _, s, hf, h => by unfold EF.scanSynth; exact scanF_inv hr form s (unA hf) h
theorem scanF_inv (hr : ∀ s n ts, reservedName n = true → A n (.use ts.length) → I s → I (reg s n ts)) :
    ∀ (f : Form TVar Unit) (s : List (String × List Ty)), PartsA (fun _ => True) A f → I s → I (EF.scanSynthF reg s f)
  | .pred n args, s, hf, h => by
    unfold EF.scanSynthF
    dsimp only
    split
    · rename_i hn; exact hr s n args hn hf.2 h
    · exact h
  | .neg g, s, hf, h | .exists _ g, s, hf, h | .forall _ g, s, hf, h | .eventually _ g, s, hf, h | .always _ g, s, hf, h | .next _ g, s, hf, h => by
    unfold EF.scanSynthF; exact scan_inv hr g s hf h
  | .and _ gs, s, hf, h | .or _ gs, s, hf, h => by unfold EF.scanSynthF; exact scanL_inv hr gs s hf h
  | .imp _ g k, s, hf, h => by unfold EF.scanSynthF; exact scan_inv hr k _ hf.2 (scan_inv hr g s hf.1 h)
  | .TT, s, _, h | .FF, s, _, h | .eqConst .., s, _, h | .pred' .., s, _, h | .flet .., s, _, h | .flet' .., s, _, h | .agg .., s, _, h
  | .top .., s, _, h | .prev .., s, _, h | .once .., s, _, h | .historically .., s, _, h | .since .., s, _, h | .until .., s, _, h
  | .type .., s, _, h | .label .., s, _, h => by
    simpa only [EF.scanSynthF] using h
theorem scanL_inv (hr : ∀ s n ts, reservedName n = true → A n (.use ts.length) → I s → I (reg s n ts)) :
    ∀ (fs : List Enf.TF) (s : List (String × List Ty)), AllA (fun _ => True) A fs → I s → I (EF.scanSynthL reg s fs)
  | [], s, _, h => by unfold EF.scanSynthL; exact h
  | f :: fs, s, hf, h => by unfold EF.scanSynthL; exact scanL_inv hr fs _ (la_cons.1 hf).2 (scan_inv hr f s (la_cons.1 hf).1 h)
end
end

theorem forIn_id {α β : Type} {f : α → β → Id (ForInStep β)} {I : β → Prop} :
    ∀ {l : List α} {b : β}, (∀ x ∈ l, ∀ b, I b → I (f x b).run.value) → I b → I (forIn l b f : Id β).run
  | [], b, _, hb => by simpa using hb
  | x :: l, b, hf, hb => by
    have h1 := hf x (.head _) b hb
    rw [List.forIn_cons]
    cases hs : (f x b).run with
    | done b' => rw [hs] at h1; simpa [hs] using h1
    | yield b' => rw [hs] at h1; simpa [hs] using forIn_id (fun y hy => hf y (.tail _ hy)) h1

/-- **What holds of the synthetic declarations**, their names and numbers of arguments: what holds of the effects' events and of the reserved names in
    the triggers. -/
theorem synth_inv {P : String → ℕ → Prop} {ex : List EF.EventDecl} {cs : List Enf.Clause}
    (h1 : ∀ c ∈ cs, ∀ e ∈ c.effects, ∀ n, effName e = some n → P n (EF.effectTerms e).length)
    (h2 : ∀ c ∈ cs, ∀ f ∈ c.trigger.guards.flatten ++ [c.trigger.filter],
      EnfNames.HasA (fun _ => True) (fun n o => reservedName n = true → ∀ k, o = .use k → P n k) f) :
    ∀ d ∈ EF.syntheticDecls ex cs, ex.any (·.name == d.name) = false ∧ P d.name d.types.length := by
  let I : List (String × List Ty) → Prop := fun s => ∀ x ∈ s, ex.any (·.name == x.1) = false ∧ P x.1 x.2.length
  let reg : List (String × List Ty) → String → List Enf.TT → List (String × List Ty) := fun seen n ts =>
    if !(ex.any (·.name == EF.san n)) && !seen.any (·.1 == EF.san n) then seen ++ [(EF.san n, ts.map EF.termTy)] else seen
  have hreg : ∀ s n ts, P n ts.length → I s → I (reg s n ts) := by
    intro s n ts hn hs x hx
    dsimp only [reg] at hx
    split at hx
    · rename_i hc
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx
      · rw [List.mem_singleton.1 hx]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact ⟨hc.1, by dsimp only; rw [List.length_map]; exact hn⟩
    · exact hs x hx
  intro d hd
  unfold EF.syntheticDecls at hd
  simp only [Id.run_pure, Id.run_bind, List.mem_mergeSort, List.mem_map] at hd
  obtain ⟨x, hx, rfl⟩ := hd
  dsimp only
  refine forIn_id (I := I) (fun c hc s hs => ?_) (by simp [I]) x hx
  simp only [Id.run_bind, Id.run_pure, ForInStep.value]
  refine forIn_id (I := I) (fun f hf s hs => ?_) ?_
  · simp only [Id.run_pure, ForInStep.value]
    exact scan_inv (reg := reg) (fun s n ts hn hA hs => hreg s n ts (hA hn _ rfl) hs) f s (h2 c hc f hf) hs
  · refine forIn_id (I := I) (fun e he s hs => ?_) hs
    cases e <;> simp only [Id.run_pure, Id.run_bind, ForInStep.value] <;>
      first | exact hs | exact hreg _ _ _ (h1 c hc _ he _ rfl) hs

/-- A declared event that is not `existing` is an obligation or the event of an effect. -/
theorem synth_names {ex : List EF.EventDecl} {cs : List Enf.Clause} :
    ∀ d ∈ EF.syntheticDecls ex cs, ex.any (·.name == d.name) = false ∧
      (reservedName d.name = true ∨ ∃ c ∈ cs, ∃ e ∈ c.effects, effName e = some d.name) :=
  synth_inv (P := fun n _ => reservedName n = true ∨ ∃ c ∈ cs, ∃ e ∈ c.effects, effName e = some n)
    (fun c hc e he _ hn => .inr ⟨c, hc, e, he, hn⟩) fun _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ h _ _ => .inl h⟩

/-! ### All the names -/

theorem findLet_mem {m : AMap Enf.TLet} {x : String} {tl : Enf.TLet} (h : EF.findLet m x = .ok tl) : ∃ q ∈ m, q.1 = x ∧ q.2 = tl := by
  unfold EF.findLet at h
  split at h
  · rename_i l hl
    cases h
    simp only [AMap.find, Option.map_eq_some_iff] at hl
    obtain ⟨q, hq, rfl⟩ := hl
    exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq, rfl⟩
  · cases h

/-- **The names of the relations of a compiled and loaded program.** -/
theorem compile_names {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula} {pg : EF.Program} {l : Core.Loaded}
    (h : EF.compile sg py tnf = .ok pg) (hl : Load.load pg = .ok l) {n : String} (hn : n ∈ l.names) :
    (n ∈ pg.eventDecls.map (·.name) ∧ ((∃ d ∈ EF.eventDecls sg, d.name = n) ∨ reservedName n = true ∨
        ∃ c ∈ tnf.clauses, ∃ e ∈ c.effects, effName e = some n)) ∨
      n ∈ ["tp", "ts", "_tp"] ∨ (∃ q ∈ tnf.letMap, ∃ e ∈ FreshNames.ends, n = q.2.name ++ e) ∨ ∃ op, n = Load.cmpName op := by
  obtain ⟨mh, en, lets, items, h1, h2, h3, h4, h5⟩ := compile_decls h
  have lt : ∀ it ∈ items, ∃ q ∈ tnf.letMap, ∃ e ∈ FreshNames.ends, it.defName = q.2.name ++ e := fun it hit => by
    obtain ⟨cl, hcl, e, he, hn⟩ := compileLets_names h2 it hit
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
    have hF := LetMapOrder.mapM_forall (R := fun x tl => EF.findLet tnf.letMap x = .ok tl) (fun _ _ h => h) h1
    obtain ⟨q, hq, -, e2⟩ := findLet_mem ((List.forall₂_iff_get.1 hF).2 j (hF.length_eq ▸ hj) hj)
    exact ⟨q, hq, e, he, by rw [hn, e2]; rfl⟩
  rcases names_load hl n hn with hn | hn | hn | hn | hn
  · refine .inl ⟨hn, ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
    rw [h3] at hd
    rcases List.mem_append.1 hd with hd | hd
    · exact .inl ⟨d, hd, rfl⟩
    · exact .inr (synth_names d hd).2
  · exact .inr (.inl hn)
  · rw [h4] at hn
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
    obtain ⟨it, hit, hd⟩ := List.mem_filterMap.1 hd
    obtain ⟨q, hq, e, he, h'⟩ := lt it hit
    refine .inr (.inr (.inl ⟨q, hq, e, he, ?_⟩))
    rw [← h']
    cases it <;> simp only [EF.Item.table?, Option.some.injEq, reduceCtorEq] at hd
    subst hd; rfl
  · obtain ⟨it, hit, rfl⟩ := List.mem_map.1 (h5 n hn)
    exact .inr (.inr (.inl (lt it hit)))
  · exact .inr (.inr (.inr hn))

/-! ### Two names of the compiler: `~tp` and `_tp` -/

section
open EnfflashVerified.NoCircle EnfflashVerified.EnfNames EnfflashVerified.FrontNames EnfflashVerified.FreshNames EnfflashVerified.LetMapOrder
open EnfflashVerified.LetOrder (Made own_stems)
open Efc.EF (startAt)
open Efc.Pol (renameLets resugar lets names)

/-- A name that ends in `p` is a let's with an ending only if it is the let's of the policy. -/
theorem let_p {r x e s : String} (ho : Of r x) (he : e ∈ ends) (hs : s.toList.getLast? = some 'p') (h : s = x ++ e) : s = r := by
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | he
  · rw [String.append_empty] at h; subst h
    rcases of_last ho with h | h | ⟨-, c, h, hc⟩
    · exact h
    · rw [hs] at h; cases h
    · rw [hs] at h; cases h; exact absurd hc (by decide)
  · rcases part_last (a := x) he with h' | h' <;> · rw [← h, hs] at h'; cases h'

theorem num_p {a e s : String} {k : ℕ} (he : e ∈ ends) (hs : s.toList.getLast? = some 'p') : s ≠ a ++ toString k ++ e := fun h => by
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | he
  · obtain ⟨c, hc, hd⟩ := num_last k a
    rw [String.append_empty] at h
    rw [← h, hs] at hc; cases hc; exact absurd hd (by decide)
  · rcases part_last (a := a ++ toString k) he with h' | h' <;> · rw [← h, hs] at h'; cases h'

/-- The lets of the front end are the policy's, with an ending, or made. -/
theorem front_lets {fs : Bool} {evs : List String} {f0 : TyFormula} {lf : LFormula TVar} (h : lformulaChecked fs false f0 evs = .ok lf)
    {d : LetDef TVar} (hd : d ∈ lf.lets) : (∃ r ∈ lNames f0, Of r d.name) ∨ ∃ (a : String) (k : ℕ), d.name = a ++ toString k := by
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
  · exact .inr ⟨a, k, h⟩

theorem revalidate_named {sg : Efc.Sig} {t t' : Enf.TNFormula} {b : Bool} (hk : ∀ q ∈ t.letMap, q.1 = q.2.name)
    (h : EF.revalidate sg t b = .ok t') : ∀ q ∈ t'.letMap, q.1 = q.2.name := by
  unfold EF.revalidate at h
  dsimp only at h
  obtain ⟨lm, h1, h2⟩ := except_bind_ok h
  have hs : List.Forall₂ (fun a b : String × Enf.TLet => b.1 = a.1 ∧ b.2.name = a.2.name) t.letMap lm := by
    refine mapM_forall (fun a b hab => ?_) h1
    obtain ⟨t1, e1, hab⟩ := except_bind_ok hab
    obtain ⟨t2, e2, hab⟩ := except_bind_ok hab
    obtain ⟨t3, e3, hab⟩ := except_bind_ok hab
    cases hab
    exact ⟨rfl, (((agg_same e1).trans (table_same e2)).trans (now_same e3)).1⟩
  have hs' : ∀ q ∈ lm, q.1 = q.2.name := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨e1, e2⟩ := (List.forall₂_iff_get.1 hs).2 j (hs.length_eq ▸ hj) hj
    exact e1.trans ((hk _ (List.getElem_mem _)).trans e2.symm)
  have hc : ∀ {t t' : Enf.TNFormula}, EF.revalidateClauses sg t = .ok t' → t'.letMap = t.letMap := by
    intro t t' h
    unfold EF.revalidateClauses at h
    repeat' split at h
    all_goals cases h
    rfl
  rw [hc h2]
  dsimp only
  split
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    dsimp only
    unfold EF.heldFix
    split
    · rfl
    · exact hs' p hp
  · exact hs'

theorem result_named {ctx : Enf.Ctx} {lf : LFormula TVar} {nf : Enf.NFormula} {t : Enf.TNFormula} (ht : Enf.types ctx lf = .ok (.possible [nf]))
    (hr : Result nf t) : ∀ q ∈ t.letMap, q.1 = q.2.name := by
  obtain ⟨sol, lm, keep, cs, hc, e, -⟩ := hr
  rw [e]
  intro q hq
  simp only [Enf.downgradeFilterLets, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨st, -, hI⟩ := types_inv ht nf (.head _)
  have hk := compileLets_kept hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_filter hp)
  have hj' : j < nf.letMap.length := hk.length_eq ▸ hj
  obtain ⟨h1, d, hd, h2, h3⟩ := hI.each _ (List.getElem_mem hj')
  obtain ⟨e1, e2, -⟩ := (List.forall₂_iff_get.1 hk).2 j hj' hj d.2 h1 h3
  exact e1.trans e2.symm

variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs b : Bool}
  {t t' : Enf.TNFormula} {py : Option String} {pg : EF.Program} {l : Core.Loaded}

/-- After `renameLets`, no let has a name of the program's own. -/
theorem let_own (hr : renameLets evs φ = some φ') {r : String} (h : r ∈ lets φ') : r ∉ Efc.Pol.ownNames := by
  rcases lets_renamed hr h with ⟨k, -, rfl⟩ | ⟨-, h1⟩
  · intro hm
    have h2 : ("Let" ++ toString k).toList.head? = some 'L' := by simp [String.toList_append]
    simp only [Efc.Pol.ownNames, EF.cmpNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h <;> rw [h] at h2 <;> simp at h2
  · unfold Efc.Pol.rename at h1
    simp only [Bool.or_eq_false_iff] at h1
    simpa using h1.1.1.1.1

/-- No let of the program is called `_tp` or `~tp`. -/
theorem prog_lets (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (hv : EF.revalidate sg t b = .ok t') {q : String × Enf.TLet} (hq : q ∈ t'.letMap) {e s : String} (he : e ∈ ends)
    (hs' : s = "_tp" ∨ s = "~tp") : s ≠ q.2.name ++ e := by
  obtain ⟨m, lf, h1, h3, h4⟩ := front_of hf
  obtain ⟨ctx, rfl, hty⟩ := types_of h4
  have hp : s.toList.getLast? = some 'p' := by rcases hs' with rfl | rfl <;> decide
  rw [← revalidate_named (result_named hty ht) hv q hq]
  obtain ⟨p, hp', hpq⟩ := revalidate_keys hv q hq
  rw [← hpq]
  rcases result_names hty ht hp' with ⟨d, hd, e'⟩ | ⟨i, -, e'⟩ <;> rw [e']
  · rcases front_lets h3 hd with ⟨r, hr', ho⟩ | ⟨a, k, h⟩
    · intro h
      have := let_p ho he hp h
      refine let_own hr ((TypeNames.front0_names hs h1).2 r hr') (this ▸ ?_)
      rcases hs' with rfl | rfl <;> simp [Efc.Pol.ownNames]
    · rw [h]; exact num_p he hp
  · exact num_p (a := "Held") he hp

/-- What the program's effects name: events of the signature or obligations (the names in check 18). -/
def EffectsNamed (sg : Efc.Sig) (t : Enf.TNFormula) : Prop :=
  ∀ c ∈ t.clauses, ∀ e ∈ c.effects, ∀ n, effName e = some n → (∃ d ∈ EF.eventDecls sg, d.name = n) ∨ reservedName n = true

theorem decl_event {d : EF.EventDecl} (hd : d ∈ EF.eventDecls sg) : d.name ∈ sg.eventNames ∧ d.name ≠ "~tp" := by
  obtain ⟨p, hp, -, -, h1, -⟩ := Gen.mem_declared.1 (List.mem_map_of_mem (f := fun e : EF.EventDecl => (e.name, e.types.length)) hd)
  exact ⟨TypeNames.event_of (x := .pred p) (p := p) (by unfold Efc.Sig.findExn; rw [hp]) rfl, h1⟩

/-- **No relation of the program is called `~tp`**, and `_tp` is no declared event. -/
theorem tp_names (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hev : ∀ e ∈ sg.eventNames, e ≠ "~tp" → Efc.Pol.ownNames.contains e = false)
    (ht : Result nf t) (hv : EF.revalidate sg t b = .ok t') (hE : EffectsNamed sg t') (hc : EF.compile sg py t' = .ok pg)
    (hl : Load.load pg = .ok l) : "~tp" ∉ l.names ∧ "_tp" ∉ pg.eventDecls.map (·.name) := by
  have ev : ∀ s, s = "_tp" ∨ s = "~tp" → ¬((∃ d ∈ EF.eventDecls sg, d.name = s) ∨ reservedName s = true ∨
      ∃ c ∈ t'.clauses, ∃ e ∈ c.effects, effName e = some s) := by
    intro s hs' h
    have h1 : ¬∃ d ∈ EF.eventDecls sg, d.name = s := by
      rintro ⟨d, hd, rfl⟩
      obtain ⟨a, b⟩ := decl_event hd
      have := hev _ a b
      rcases hs' with h | h
      · rw [h] at this; exact absurd this (by decide)
      · exact b h
    have h2 : reservedName s ≠ true := by rcases hs' with rfl | rfl <;> decide
    rcases h with h | h | ⟨c, hc, e, he, h⟩
    · exact h1 h
    · exact h2 h
    · exact (hE c hc e he s h).elim h1 h2
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · rcases compile_names hc hl hn with ⟨-, h⟩ | h | ⟨q, hq, e, he, h⟩ | ⟨op, h⟩
    · exact ev _ (.inr rfl) h
    · simp at h
    · exact prog_lets hr hs hf ht hv hq he (.inr rfl) h
    · cases op <;> exact absurd h (by decide)
  · obtain ⟨mh, en, lets, items, -, -, h3, -⟩ := compile_decls hc
    obtain ⟨d, hd, hd'⟩ := List.mem_map.1 hn
    rw [h3] at hd
    refine ev _ (.inl rfl) ?_
    rcases List.mem_append.1 hd with hd | hd
    · exact .inl ⟨d, hd, hd'⟩
    · exact .inr (hd' ▸ (synth_names d hd).2)
end

/-! ### Check 9 -/

/-- **`_tp` is unary**, if it is no declared event. -/
theorem tpArOk_load {pg : EF.Program} {l : Core.Loaded} (hld : Load.load pg = .ok l) (hev : "_tp" ∉ pg.eventDecls.map (·.name)) :
    RunCheck.tpArOk l = true := by
  obtain ⟨s0, sf, -, -, hokf, hrels, -, -, -, -, -, -, -, -, -, hgo⟩ := load_full hld
  obtain ⟨hn, -, -⟩ := loadGo_out hgo
  have hpl : Placed sf := (keep_load hgo).2.2 (fun p n h => by simp at h)
  have hR : LoadProof.Runs (Efc.Load.loadGo pg) {} l sf := hgo
  unfold Efc.Load.loadGo at hR
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  obtain ⟨hos, rfl⟩ := runs_lift h1
  obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
  have hok2 := setOrders_ok h3 ok_init
  obtain ⟨u2, t3, h5, h6⟩ := runs_bind h4
  have hok3 := (declare_step h5 hok2).2.1
  obtain ⟨u3, t4, h7, h8⟩ := runs_bind h6
  have hok4 := (declareBuiltins_step h7 hok3).2.1
  obtain ⟨u4, t5, h9, h10⟩ := runs_bind h8
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  obtain ⟨⟨exl, secs⟩, t7, h13, h14⟩ := runs_bind h12
  obtain ⟨sg, t8, hg, h15⟩ := runs_bind h14
  obtain ⟨hsg, ht8⟩ := runs_get hg
  subst sg; subst t8
  obtain ⟨-, rfl⟩ := runs_pure h15
  have hst : Step t4 t7 := (declare_step h9).trans ((items_step h11).trans (sectionList_step h13))
  have h0 : t3.numbers.find "_tp" = none := by
    rw [declare_find h5, setOrders_numbers h3]
    · rfl
    · intro hm
      rw [List.map_map] at hm
      exact hev hm
  obtain ⟨s1, _, k1, k2, k3⟩ := Gen.Ef.EfProof.builtins_other hok3 h7 (by decide) h0
  obtain ⟨s2, _, k4, k5, k6⟩ := Gen.Ef.EfProof.builtins_other k1 k2 (by decide) k3
  obtain ⟨p, h16, h17⟩ := Gen.Ef.EfProof.builtins_outTp k4 k5 k6
  obtain ⟨hle, -, -⟩ := hst hok4
  have h18 := hle.numbers _ _ h16
  have h19 := hle.rels _ _ h17
  unfold RunCheck.tpArOk
  refine List.all_eq_true.2 fun q _ => ?_
  by_cases hq : l.names[q]? = some "_tp"
  · have hqp : q = p := by
      have a := hpl q "_tp" (by rw [← Array.getElem?_toList, ← hn]; exact hq)
      rw [h18] at a; exact (Option.some.inj a).symm
    subst hqp
    have : Check.width l.rels q = some 1 := by
      unfold Check.width
      rw [hrels, Array.getElem?_toList, h19]
    simp [this]
  · simp [hq]

#print axioms compile_names
#print axioms tp_names
#print axioms tpArOk_load
end EnfflashVerified.Checks
