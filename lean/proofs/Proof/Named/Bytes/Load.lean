/-
  **Loading what the compiler wrote gives the engine that the former `create` gave** (`load_encode`), and loading
  succeeds whenever the former `create` does (`load_succeeds`).
-/
import Proof.Named.Bytes.Program
import Proof.Named.Create

namespace EnfflashVerified.Gen.Bytes
open Named Aeneas Aeneas.Std Efc.Bytes enfflash_core Efc LiftExists

variable {V : Type} [Vals V]

theorem bind_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β} (h : (do let x ← m; f x) = .ok b) :
    ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | _ => simp at h

theorem mapM_res {α β : Type} {f : α → Result β} : ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' →
    List.Forall₂ (fun a b => f a = .ok b) l l'
  | [], l', h => by
    have : [] = l' := by simpa [pure] using h
    subst this; exact .nil
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_inv h
    obtain ⟨l'', h2, h⟩ := bind_inv h
    have : b :: l'' = l' := by simpa [pure] using h
    subst this
    exact .cons hb (mapM_res h2)

/-- The bytes in a slice, from its beginning to its end. -/
theorem At.all {s : Slice U8} {xs : List UInt8} (h : s.val = xs.map u8) : At s (0#usize).val xs := ⟨[], by simp [h]⟩

theorem rels_reads (H : Host V) (hf : ConstOk H.const) {l : List Core.Rel} {tables : List (table.Table V (Row V))}
    {t0 : table.Table V (Row V)} {rels : alloc.vec.Vec (eval.Relation V (Row V))}
    (ht : l.mapM (OnLoaded.newTable H) = .ok tables) (hk : (liftRels (fun p => tables.getD p t0) l >>= vec) = some rels)
    (hv : l.all Fits.rel = true) :
    Reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read (eval.Relation.Insts.Enfflash_coreLoadCode H.key H.const H.row))
      (list Encode.rel l) rels := by
  opts at hk
  obtain ⟨kinds, h1, h2⟩ := hk
  refine vec_reads _ _ _ ?_
  rw [vec_eq h2]
  have hT := List.forall₂_iff_get.1 (mapM_res ht)
  have hK := List.forall₂_iff_get.1 (mapM_some h1)
  have hlen : l.length = kinds.length := by have := hK.1; simpa using this
  refine List.forall₂_iff_get.2 ⟨hlen, fun i h h' => ?_⟩
  have a := hT.2 i h (hT.1 ▸ h)
  have b := (hK.2 i (by simpa using h) h').2
  simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_range] at a b ⊢
  refine rel_reads (C := H.const) hf H (fun p => tables.getD p t0) i _ _ b ?_ (List.all_eq_true.1 hv _ (List.getElem_mem h))
  rw [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hT.1 ▸ h), Option.getD_some]

/-- **The program block**: from the bytes of the encoder, the reader makes the engine from the program, the relations
    and the windows that today's copy gives. -/
theorem load_program (H : Host V) (hf : ConstOk H.const) {l : Core.Loaded} (hv : Fits.loaded l = true)
    {s : Slice U8} (hs : s.val = (Encode.program l).map u8)
    {tables : List (table.Table V (Row V))} {t0 : table.Table V (Row V)} {prog : engine.Program V}
    {rels : alloc.vec.Vec (eval.Relation V (Row V))} {ws : alloc.vec.Vec (U32 × U64 × Option U64)}
    (ht : l.rels.mapM (OnLoaded.newTable H) = .ok tables) (hp : liftProgram l.prog = some prog)
    (hk : (liftRels (fun p => tables.getD p t0) l.rels >>= vec) = some rels)
    (hw : (l.windows.mapM liftWindow >>= vec) = some ws) :
    load.program H.key H.const H.row s =
      (do let e ← engine.Engine.new H.key H.row prog rels ws; .ok (some (prog, e))) := by
  simp only [Fits.loaded, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨v1, v2⟩, v3⟩, v4⟩ := hv
  have E : Encode.program l = progBytes l.prog ++ (list Encode.rel l.rels ++ list Encode.window l.windows) := by
    simp only [Encode.program, progBytes, List.append_assoc]
  rw [E] at hs
  obtain ⟨k, hk', e⟩ := trip_reads (engine.Program.Insts.Enfflash_coreLoadCode H.const)
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode (eval.Relation.Insts.Enfflash_coreLoadCode H.key H.const H.row))
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode
      (TupleABC.Insts.Enfflash_coreLoadCode U32.Insts.Enfflash_coreLoadCode U64.Insts.Enfflash_coreLoadCode
        (core.option.Option.Insts.Enfflash_coreLoadCode U64.Insts.Enfflash_coreLoadCode)))
    (prog_reads hf l.prog prog hp v1 v2 v3) (rels_reads H hf ht hk v4)
    (list_reads (f := liftWindow) _ Encode.window hw fun w _ b hb => window_reads w b hb) s 0#usize (At.all hs)
  unfold load.program
  refine go e ?_
  have : k = Slice.len s := by
    apply UScalar.eq_of_val_eq
    rw [hk']; simp [Slice.len, hs]
  exact if_pos this

/-- What the compiler checks before it writes: integer constants of 64 bits, and blocks shorter than `2³²`. -/
def small (bs : List UInt8) : Bool := decide (bs.length < 2 ^ 32)

theorem vecOf_small {bs : List UInt8} (h : small bs = true) : ∃ v, vecOf (bytes bs) = .ok v ∧ v.slice.val = bs.map u8 := by
  have hl : (bytes bs).length ≤ Usize.max := by
    have h1 : bs.length < 2 ^ 32 := of_decide_eq_true h
    have : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits]
    have := pow32_le_usize
    simp only [bytes, List.length_map]; omega
  exact ⟨_, dif_pos hl, alloc.vec.Vec.from_val _ hl⟩

/-- **Loading from the bytes is today's `create`**, whenever today's copy exists. -/
theorem create_eq (H : Host V) (hf : ConstOk H.const) {l : Core.Loaded} {c : Core.Compiled} (hc : c.program = Encode.program l) (hv : Fits.loaded l = true)
    (hb : small (Encode.program l) = true)
    {tables : List (table.Table V (Row V))} {t0 : table.Table V (Row V)} {prog : engine.Program V}
    {rels : alloc.vec.Vec (eval.Relation V (Row V))} {ws : alloc.vec.Vec (U32 × U64 × Option U64)}
    (ht : l.rels.mapM (OnLoaded.newTable H) = .ok tables) (h0 : OnLoaded.newTable H (.check 0) = .ok t0)
    (hp : liftProgram l.prog = some prog) (hk : (liftRels (fun p => tables.getD p t0) l.rels >>= vec) = some rels)
    (hw : (l.windows.mapM liftWindow >>= vec) = some ws) :
    create H c = OnLoaded.create H l := by
  obtain ⟨v, e, hs⟩ := vecOf_small hb
  have R : OnLoaded.create H l = (do let e ← engine.Engine.new H.key H.row prog rels ws; .ok (prog, e)) := by
    unfold OnLoaded.create
    exact go ht (go h0 (go (a := prog) (by rw [hp]; rfl) (go (a := rels) (by rw [hk]; rfl) (go (a := ws) (by rw [hw]; rfl) rfl))))
  rw [R]
  unfold create
  rw [hc]
  refine go e ?_
  rw [load_program H hf hv hs ht hp hk hw]
  cases engine.Engine.new H.key H.row prog rels ws <;> simp [Result.ofOption]

/-- **If today's `create` gives an engine, loading the bytes gives the same one.** -/
theorem load_succeeds (H : Host V) (hf : ConstOk H.const) {l : Core.Loaded} {c : Core.Compiled} (hc : c.program = Encode.program l) (hv : Fits.loaded l = true)
    (hb : small (Encode.program l) = true) {r : engine.Program V × engine.Engine V (Row V)}
    (h : OnLoaded.create H l = .ok r) : create H c = .ok r := by
  have opt {α : Type} {o : Option α} {e : Error} {a : α} (h : Result.ofOption o e = .ok a) : o = some a := by
    cases o <;> simp_all [Result.ofOption]
  have h' := h
  unfold OnLoaded.create at h
  obtain ⟨tables, h1, h⟩ := bind_inv h
  obtain ⟨t0, h2, h⟩ := bind_inv h
  obtain ⟨prog, h3, h⟩ := bind_inv h
  obtain ⟨rels, h4, h⟩ := bind_inv h
  obtain ⟨ws, h5, h⟩ := bind_inv h
  rw [create_eq H hf hc hv hb h1 h2 (opt h3) (opt h4) (opt h5), h']
/-- **Loading the bytes of a program that the compiler accepts is today's `create`.** -/
theorem load_encode (H : Host V) (hf : ConstOk H.const) {l : Core.Loaded} {c : Core.Compiled} (hc : c.program = Encode.program l) (hok : Check.ok l = true) (hs : sizesOk l = true)
    (hv : Fits.loaded l = true) (hb : small (Encode.program l) = true) :
    create H c = OnLoaded.create H l := by
  obtain ⟨table0, prog, kinds0, ws, ⟨hp, hk0, hw⟩, -, vk0, windows, hvk, hwin⟩ :=
    engineOf_exists H.key H.row OnLoaded.cellsOf hok hs
  have hrel : ∀ r ∈ l.rels, relSizes r = true := by
    simp only [sizesOk, Bool.and_eq_true, List.all_eq_true] at hs
    exact hs.1.1.1.1.2
  obtain ⟨tables, ht, -⟩ := OnLoaded.mapM_ok (f := OnLoaded.newTable H) fun r hr => OnLoaded.newTable_ok H (hrel r hr)
  obtain ⟨t0, ht0, -⟩ := OnLoaded.newTable_ok H (r := .check 0) rfl
  obtain ⟨kinds, hk⟩ := OnLoaded.liftRels_ex (fun p => tables.getD p t0) hk0
  have len : kinds.length = kinds0.length := by
    have h1 := (mapM_some hk).length_eq
    have h2 := (mapM_some hk0).length_eq
    omega
  have hkl : kinds.length ≤ Usize.max := by rw [len, ← hvk]; exact vk0.property
  have hwl : ws.length ≤ Usize.max := by rw [← hwin]; exact windows.property
  exact create_eq H hf hc hv hb ht ht0 hp (rels := .from kinds hkl) (ws := .from ws hwl)
    (by rw [hk]; exact dif_pos hkl) (by rw [hw]; exact dif_pos hwl)
end EnfflashVerified.Gen.Bytes
