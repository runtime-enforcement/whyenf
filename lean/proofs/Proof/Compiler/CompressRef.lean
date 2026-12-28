/-
  Compression refines (`compress_ref`): each item of the compressed program is an item of the
  program whose clauses refine its own (`CRef`): where the old clause holds, the new one holds
  for values that keep the item's columns (all values, for aggregations). Assumes that the
  rows of each let come from its clause (`RowsOut`) and that the names are distinct.
-/
import Proof.Compiler.InlineVars
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc
namespace EnfflashVerified

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {σ : Draft.Str S.voc}

/-- `c'` refines `c` on `Y`: where `c` holds, `c'` holds for values that keep those of `Y`. -/
def CRef (M : EFNames V) (σ : Draft.Str S.voc) (Y : Set S.voc.𝕍) (c c' : EF.EClause) : Prop :=
  ∀ v i, EHolds M σ v i c → ∃ w, (∀ y ∈ Y, w y = v y) ∧ EHolds M σ w i c'

theorem CRef.refl (Y : Set S.voc.𝕍) (c : EF.EClause) : CRef M σ Y c c :=
  fun v _ h => ⟨v, fun _ _ => rfl, h⟩

theorem CRef.trans {Y : Set S.voc.𝕍} {c c' c'' : EF.EClause} (h1 : CRef M σ Y c c')
    (h2 : CRef M σ Y c' c'') : CRef M σ Y c c'' := fun v i h => by
  obtain ⟨w1, hw1, h'⟩ := h1 v i h
  obtain ⟨w2, hw2, h''⟩ := h2 w1 i h'
  exact ⟨w2, fun y hy => (hw2 y hy).trans (hw1 y hy), h''⟩

theorem CRef.mono {Y Y' : Set S.voc.𝕍} {c c' : EF.EClause} (h : CRef M σ Y c c') (hY : Y' ⊆ Y) :
    CRef M σ Y' c c' := fun v i hv => by
  obtain ⟨w, hw, h'⟩ := h v i hv
  exact ⟨w, fun y hy => hw y (hY hy), h'⟩

/-- `c'` refines `c` both ways: forward on `Y` (`CRef`), and where `c'` holds, `c` holds at the
    same values. -/
def Ref (M : EFNames V) (σ : Draft.Str S.voc) (Y : Set S.voc.𝕍) (c c' : EF.EClause) : Prop :=
  CRef M σ Y c c' ∧ ∀ v i, EHolds M σ v i c' → EHolds M σ v i c

theorem Ref.refl (Y : Set S.voc.𝕍) (c : EF.EClause) : Ref M σ Y c c :=
  ⟨CRef.refl Y c, fun _ _ h => h⟩

theorem Ref.trans {Y : Set S.voc.𝕍} {c c' c'' : EF.EClause} (h1 : Ref M σ Y c c')
    (h2 : Ref M σ Y c' c'') : Ref M σ Y c c'' :=
  ⟨h1.1.trans h2.1, fun v i h => h1.2 v i (h2.2 v i h)⟩

/-- **One inlining refines**, on the variables that are not the alias's existential ones. -/
theorem inline_cref {a : EF.LetDef} {cl cl' : EF.EClause} (h : EF.inlineInClause a cl = .ok cl')
    (hinj : ∀ x ∈ hostVars cl ++ letVars a, ∀ y ∈ hostVars cl ++ letVars a,
      M.var x = M.var y → x = y)
    (hrows : ∀ i, RowsOut M σ i a) {Y : Set S.voc.𝕍}
    (hY : ∀ y ∈ Y, ∀ x ∈ EF.innerVars a, M.var x ≠ y) : CRef M σ Y cl cl' := fun v i hv => by
  obtain ⟨w, -, hoff, hw⟩ := inline_fwd h hinj (hrows i) hv
  exact ⟨w, fun y hy => hoff y (fun x hx => hY y hy x hx), hw⟩

/-- A clause that does not mention the alias is kept. -/
theorem inline_keep {a : EF.LetDef} {cl cl' : EF.EClause} (h : EF.inlineInClause a cl = .ok cl')
    (hm : EF.mentionsIn a.name cl = false) : cl' = cl := by
  simp only [EF.inlineInClause] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; exact h.symm
  · rename_i hment
    exfalso; apply hment
    simpa [EF.mentionsIn] using hm

theorem forall₂_imp_mem {α β : Type} {R R' : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a ∈ l, ∀ b, R a b → R' a b) →
      List.Forall₂ R' l l'
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hs, hi => .cons (hi _ (.head _) _ h)
      (forall₂_imp_mem hs fun a ha b => hi a (.tail _ ha) b)

/-! Items. -/

/-- The names of the variables of an item that its meaning reads. -/
def itemNames : EF.Item → List String
  | .let_ d => d.params.map (·.1) ++ hostVars d.clause
  | .table d => d.columns.map (·.1) ++ hostVars d.add ++ (d.remove.map hostVars).getD []
  | .agg d => hostVars d.clause
  | .top d => hostVars d.clause

/-- The variables whose values a refinement of an item's clauses must keep: the columns of
    lets and tables, all of them for aggregations (which count valuations). -/
def itemY (M : EFNames V) : EF.Item → Set S.voc.𝕍
  | .let_ d => {y | ∃ p ∈ d.params.map (·.1), y = M.var p}
  | .table d => {y | ∃ p ∈ d.columns.map (·.1), y = M.var p}
  | .agg _ | .top _ => Set.univ

def OptRef (M : EFNames V) (σ : Draft.Str S.voc) (Y : Set S.voc.𝕍) :
    Option EF.EClause → Option EF.EClause → Prop
  | none, none => True
  | some c, some c' => Ref M σ Y c c'
  | _, _ => False

/-- `it'` is `it` with refined clauses. -/
def ItemRef (M : EFNames V) (σ : Draft.Str S.voc) : EF.Item → EF.Item → Prop
  | .let_ d, .let_ d' => (∀ c, { d' with clause := c } = { d with clause := c }) ∧
      Ref M σ (itemY (S := S) M (.let_ d)) d.clause d'.clause
  | .table d, .table d' => (∀ c r, { d' with add := c, remove := r } = { d with add := c, remove := r }) ∧
      Ref M σ (itemY (S := S) M (.table d)) d.add d'.add ∧
      OptRef M σ (itemY (S := S) M (.table d)) d.remove d'.remove
  | .agg d, .agg d' => (∀ c, { d' with clause := c } = { d with clause := c }) ∧
      Ref M σ Set.univ d.clause d'.clause
  | .top d, .top d' => (∀ c, { d' with clause := c } = { d with clause := c }) ∧
      Ref M σ Set.univ d.clause d'.clause
  | _, _ => False

theorem letVars_host (a : EF.LetDef) : ∀ x ∈ letVars a, x ∈ hostVars a.clause := by
  intro x hx
  simp only [letVars, List.mem_append] at hx
  simp only [hostVars, List.mem_append]
  rcases hx with hx | hx
  · left
    obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hx
    refine List.mem_flatMap.2 ⟨g, ?_, hy⟩
    unfold EF.letGuards at hg
    split at hg
    · cases hg
    · rename_i g0 rest hp
      rw [hp]; exact List.mem_flatten.2 ⟨g0, .head _, hg⟩
  · exact .inr hx

/-- The rows of an alias that refines a let come from its clause. -/
theorem rowsOut_ref {a0 a : EF.LetDef} (h : ItemRef M σ (.let_ a0) (.let_ a)) {i : ℕ}
    (hr : RowsOut M σ i a0) : RowsOut M σ i a := by
  obtain ⟨he, hc, -⟩ := h
  have hname : a.name = a0.name := by simpa using congrArg EF.LetDef.name (he a.clause)
  have hpar : a.params = a0.params := by simpa using congrArg EF.LetDef.params (he a.clause)
  intro ev hev hn
  have hn0 : ev.1 = M.rel a0.name := by rw [hn, hname]
  obtain ⟨v', hE, hps⟩ := hr ev hev hn0
  obtain ⟨w, hw, hE'⟩ := hc v' i hE
  refine ⟨w, hE', ?_⟩
  have hag : ∀ p ∈ a0.params.map (·.1), w (M.var p) = v' (M.var p) := fun p hp => hw _ ⟨p, hp, rfl⟩
  rw [hpar]
  exact forall₂_imp_mem hps fun p hp d h => (hag p hp).trans h

/-- The rows of a let's clause are rows of an alias that refines it. -/
theorem rowsIn_ref {a0 a : EF.LetDef} (h : ItemRef M σ (.let_ a0) (.let_ a)) {i : ℕ}
    (hr : RowsIn M σ i a0) : RowsIn M σ i a := by
  obtain ⟨he, -, hb⟩ := h
  have hname : a.name = a0.name := by simpa using congrArg EF.LetDef.name (he a.clause)
  have hpar : a.params = a0.params := by simpa using congrArg EF.LetDef.params (he a.clause)
  intro ds ⟨v', hE, hps⟩
  rw [hname]
  exact hr ds ⟨v', hb v' i hE, by rw [← hpar]; exact hps⟩

/-- `M` gives distinct numbers to the names of `N0`. -/
def NamesInj (M : EFNames V) (N0 : List String) : Prop :=
  ∀ x ∈ N0, ∀ y ∈ N0, M.var x = M.var y → x = y

theorem clause_step {a : EF.LetDef} {cl cl' : EF.EClause} (h : EF.inlineInClause a cl = .ok cl')
    {N0 : List String} (hinj : NamesInj M N0) (hcl : ∀ x ∈ hostVars cl, x ∈ N0)
    (ha : ∀ x ∈ letVars a, x ∈ N0) (hrows : ∀ i, RowsOut M σ i a) (hrowsIn : ∀ i, RowsIn M σ i a)
    {Y : Set S.voc.𝕍}
    (hY : EF.mentionsIn a.name cl = true → ∀ y ∈ Y, ∀ x ∈ EF.innerVars a, M.var x ≠ y) :
    Ref M σ Y cl cl' ∧ ∀ x ∈ hostVars cl', x ∈ N0 := by
  refine ⟨⟨?_, fun v i hv => inline_back h (fun x hx y hy => hinj x (ha x hx) y (ha y hy))
    (hrowsIn i) hv⟩, fun x hx => (inline_vars h hx).elim (hcl x) (ha x)⟩
  cases hm : EF.mentionsIn a.name cl
  · rw [inline_keep h hm]; exact CRef.refl _ _
  · refine inline_cref h (fun x hx y hy => hinj x ?_ y ?_) hrows (hY hm)
    · exact (List.mem_append.1 hx).elim (hcl x) (ha x)
    · exact (List.mem_append.1 hy).elim (hcl y) (ha y)

theorem aliasSafe_out {p : EF.Program} {a : EF.LetDef} (h : EF.aliasSafe p a = true) :
    (∀ it ∈ p.items, EF.aggSafe a it = true) ∧ ∀ x ∈ EF.innerVars a, x ∉ p.namesAt a.name := by
  simp only [EF.aliasSafe, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun x hx hn => ?_⟩
  have := h.2 x hx
  simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at this
  exact this x hn rfl

theorem namesAt_let {p : EF.Program} {n : String} {d : EF.LetDef} (hd : EF.Item.let_ d ∈ p.items)
    (hne : d.name ≠ n) (hm : EF.mentionsIn n d.clause = true) :
    ∀ q ∈ d.params.map (·.1), q ∈ p.namesAt n := by
  intro q hq
  unfold EF.Program.namesAt
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hd, ?_⟩)
  have : (d.name == n) = false := by simpa using hne
  simp only [this, hm, Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false]
  exact List.mem_append_left _ hq

theorem namesAt_table {p : EF.Program} {n : String} {d : EF.TableDef} (hd : EF.Item.table d ∈ p.items)
    (hm : EF.mentionsIn n d.add = true ∨ d.remove.any (EF.mentionsIn n) = true) :
    ∀ q ∈ d.columns.map (·.1), q ∈ p.namesAt n := by
  intro q hq
  unfold EF.Program.namesAt
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hd, ?_⟩)
  have : (!EF.mentionsIn n d.add && !(d.remove.any (EF.mentionsIn n))) = false := by
    rcases hm with hm | hm <;> simp [hm]
  simp only [this, Bool.false_eq_true, if_false]
  exact List.mem_append_left _ (List.mem_append_left _ hq)

/-- The invariant of compression: each item refines an item of `p0`, with names in `N0`. -/
def Inv (M : EFNames V) (σ : Draft.Str S.voc) (N0 : List String) (p0 pk : EF.Program) : Prop :=
  ∀ it' ∈ pk.items, (∃ it ∈ p0.items, ItemRef M σ it it') ∧ ∀ x ∈ itemNames it', x ∈ N0

theorem inv_step {N0 : List String} (hinj : NamesInj M N0) {p0 pk pk' : EF.Program} {a : EF.LetDef}
    (hinv : Inv M σ N0 p0 pk) (ha : EF.Item.let_ a ∈ pk.items) (hs : EF.aliasSafe pk a = true)
    (hm : EF.mapClauses pk (EF.inlineInClause a) a.name = .ok pk')
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → a0.name = a.name → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → a0.name = a.name → ∀ i, RowsIn M σ i a0) :
    Inv M σ N0 p0 pk' := by
  obtain ⟨hagg, hfresh⟩ := aliasSafe_out hs
  obtain ⟨⟨ia, hia, hrefa⟩, hnames_a⟩ := hinv _ ha
  have hrows : ∀ i, RowsOut M σ i a := by
    cases ia with
    | let_ a0 => exact fun i => rowsOut_ref hrefa (hrows0 a0 hia
        (by simpa using (congrArg EF.LetDef.name (hrefa.1 a.clause)).symm) i)
    | _ => exact absurd hrefa (by simp [ItemRef])
  have hrowsIn : ∀ i, RowsIn M σ i a := by
    cases ia with
    | let_ a0 => exact fun i => rowsIn_ref hrefa (hrowsIn0 a0 hia
        (by simpa using (congrArg EF.LetDef.name (hrefa.1 a.clause)).symm) i)
    | _ => exact absurd hrefa (by simp [ItemRef])
  have haN : ∀ x ∈ letVars a, x ∈ N0 := fun x hx =>
    hnames_a x (List.mem_append_right _ (letVars_host a x hx))
  have hinner : ∀ x ∈ EF.innerVars a, x ∈ N0 := fun x hx => haN x (innerVars_mem.1 hx).1
  intro it' hit'
  obtain ⟨itk, hitk, hmi⟩ := (mapClauses_out hm).1 it' hit'
  obtain ⟨⟨it0, hit0, href⟩, hnk⟩ := hinv itk hitk
  cases itk with
  | let_ dk =>
    simp only [EF.mapItem] at hmi
    split at hmi
    · simp [pure, Except.pure] at hmi
    rename_i hne
    obtain ⟨c', hc', hmi⟩ := bind_ok' hmi
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmi; subst hmi
    cases it0 with
    | let_ d0 =>
      obtain ⟨he, hc⟩ := href
      have hpar : dk.params = d0.params := by simpa using congrArg EF.LetDef.params (he dk.clause)
      have hY : EF.mentionsIn a.name dk.clause = true →
          ∀ y ∈ itemY (S := S) M (.let_ d0), ∀ x ∈ EF.innerVars a, M.var x ≠ y := by
        rintro hm' y ⟨q, hq, rfl⟩ x hx hxq
        have hq' : q ∈ dk.params.map (·.1) := by rw [hpar]; exact hq
        have hqN : q ∈ N0 := hnk q (List.mem_append_left _ hq')
        have := hinj x (hinner x hx) q hqN hxq; subst this
        exact hfresh x hx (namesAt_let hitk (by simpa using hne) hm' x hq')
      obtain ⟨hcr, hcn⟩ := clause_step hc' hinj (fun x hx => hnk x (List.mem_append_right _ hx))
        haN hrows hrowsIn hY
      refine ⟨⟨_, hit0, fun c => he c, hc.trans hcr⟩, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hnk x (List.mem_append_left _ hx)
      · exact hcn x hx
    | _ => exact absurd href (by simp [ItemRef])
  | table dk =>
    simp only [EF.mapItem] at hmi
    obtain ⟨td', h1, hmi⟩ := bind_ok' hmi
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmi; subst hmi
    simp only [EF.mapTable] at h1
    obtain ⟨ad, hadd, h1⟩ := bind_ok' h1
    obtain ⟨rm, hrm, h1⟩ := bind_ok' h1
    simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1
    cases it0 with
    | table d0 =>
      obtain ⟨he, hc, hr⟩ := href
      have hcol : dk.columns = d0.columns := by
        simpa using congrArg EF.TableDef.columns (he dk.add dk.remove)
      have hY : (EF.mentionsIn a.name dk.add = true ∨ dk.remove.any (EF.mentionsIn a.name) = true) →
          ∀ y ∈ itemY (S := S) M (.table d0), ∀ x ∈ EF.innerVars a, M.var x ≠ y := by
        rintro hm' y ⟨q, hq, rfl⟩ x hx hxq
        have hq' : q ∈ dk.columns.map (·.1) := by rw [hcol]; exact hq
        have hqN : q ∈ N0 := hnk q (List.mem_append_left _ (List.mem_append_left _ hq'))
        have := hinj x (hinner x hx) q hqN hxq; subst this
        exact hfresh x hx (namesAt_table hitk hm' x hq')
      obtain ⟨hcr, hcn⟩ := clause_step hadd hinj
        (fun x hx => hnk x (List.mem_append_left _ (List.mem_append_right _ hx))) haN hrows hrowsIn
        (fun hm' => hY (.inl hm'))
      cases hrem : dk.remove with
      | none =>
        rw [hrem] at hrm
        simp only [Option.mapM, pure, Except.pure, Except.ok.injEq] at hrm; subst hrm
        refine ⟨⟨_, hit0, fun c r => he c r, hc.trans hcr, ?_⟩, fun x hx => ?_⟩
        · rw [hrem] at hr; exact hr
        · simp only [itemNames, List.mem_append, Option.map_none, Option.getD_none,
            List.not_mem_nil, or_false] at hx
          rcases hx with hx | hx
          · exact hnk x (List.mem_append_left _ (List.mem_append_left _ hx))
          · exact hcn x hx
      | some r =>
        rw [hrem] at hrm
        simp only [Option.mapM] at hrm
        obtain ⟨r', hr', hrm⟩ := bind_ok' hrm
        simp only [pure, Except.pure, Except.ok.injEq] at hrm; subst hrm
        obtain ⟨hcr2, hcn2⟩ := clause_step hr' hinj
          (fun x hx => hnk x (List.mem_append_right _ (by simp [hrem, hx]))) haN hrows hrowsIn
          (fun hm' => hY (.inr (by rw [hrem]; simp [hm'])))
        refine ⟨⟨_, hit0, fun c r => he c r, hc.trans hcr, ?_⟩, fun x hx => ?_⟩
        · rw [hrem] at hr
          cases hd0 : d0.remove with
          | none => rw [hd0] at hr; exact hr.elim
          | some r0 => rw [hd0] at hr; exact Ref.trans hr hcr2
        · simp only [itemNames, List.mem_append, Option.map_some, Option.getD_some] at hx
          rcases hx with (hx | hx) | hx
          · exact hnk x (List.mem_append_left _ (List.mem_append_left _ hx))
          · exact hcn x hx
          · exact hcn2 x hx
    | _ => exact absurd href (by simp [ItemRef])
  | agg dk =>
    simp only [EF.mapItem] at hmi
    obtain ⟨c', hc', hmi⟩ := bind_ok' hmi
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmi; subst hmi
    cases it0 with
    | agg d0 =>
      obtain ⟨he, hc⟩ := href
      have hY : EF.mentionsIn a.name dk.clause = true →
          ∀ y ∈ (Set.univ : Set S.voc.𝕍), ∀ x ∈ EF.innerVars a, M.var x ≠ y := by
        intro hm' y _ x hx
        have := hagg _ hitk
        simp only [EF.aggSafe, hm', Bool.not_true, Bool.false_or, List.isEmpty_iff] at this
        rw [this] at hx; cases hx
      obtain ⟨hcr, hcn⟩ := clause_step hc' hinj hnk haN hrows hrowsIn hY
      exact ⟨⟨_, hit0, fun c => he c, hc.trans hcr⟩, hcn⟩
    | _ => exact absurd href (by simp [ItemRef])
  | top dk =>
    simp only [EF.mapItem] at hmi
    obtain ⟨c', hc', hmi⟩ := bind_ok' hmi
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmi; subst hmi
    cases it0 with
    | top d0 =>
      obtain ⟨he, hc⟩ := href
      have hY : EF.mentionsIn a.name dk.clause = true →
          ∀ y ∈ (Set.univ : Set S.voc.𝕍), ∀ x ∈ EF.innerVars a, M.var x ≠ y := by
        intro hm' y _ x hx
        have := hagg _ hitk
        simp only [EF.aggSafe, hm', Bool.not_true, Bool.false_or, List.isEmpty_iff] at this
        rw [this] at hx; cases hx
      obtain ⟨hcr, hcn⟩ := clause_step hc' hinj hnk haN hrows hrowsIn hY
      exact ⟨⟨_, hit0, fun c => he c, hc.trans hcr⟩, hcn⟩
    | _ => exact absurd href (by simp [ItemRef])

theorem itemRef_refl (it : EF.Item) : ItemRef M σ it it := by
  cases it with
  | let_ d => exact ⟨fun _ => rfl, Ref.refl _ _⟩
  | table d =>
    refine ⟨fun _ _ => rfl, Ref.refl _ _, ?_⟩
    cases d.remove
    · trivial
    · exact Ref.refl _ _
  | agg d => exact ⟨fun _ => rfl, Ref.refl _ _⟩
  | top d => exact ⟨fun _ => rfl, Ref.refl _ _⟩

theorem inv_chain {N0 : List String} (hinj : NamesInj M N0) {p0 : EF.Program}
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → ∀ i, RowsIn M σ i a0) :
    ∀ {pk q : EF.Program}, Compressed pk q → Inv M σ N0 p0 pk → Inv M σ N0 p0 q
  | _, _, .refl _, h => h
  | _, _, .step a ha hs hm hq, h =>
    inv_chain hinj hrows0 hrowsIn0 hq
      (inv_step hinj h ha hs hm (fun a0 h0 _ => hrows0 a0 h0) (fun a0 h0 _ => hrowsIn0 a0 h0))

/-- **Compression refines**: each item of the compressed program is an item of the program
    with clauses that refine its own, if every row of a let comes from its clause. -/
theorem compress_ref {p q : EF.Program} (h : EF.compressAliasLets p = .ok q) {N0 : List String}
    (hN : ∀ it ∈ p.items, ∀ x ∈ itemNames it, x ∈ N0) (hinj : NamesInj M N0)
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p.items → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p.items → ∀ i, RowsIn M σ i a0) :
    ∀ it' ∈ q.items, ∃ it ∈ p.items, ItemRef M σ it it' := fun it' hit' =>
  (inv_chain hinj hrows0 hrowsIn0 (compress_chain h) (fun it hit => ⟨⟨it, hit, itemRef_refl it⟩, hN it hit⟩)
    it' hit').1

end EnfflashVerified
