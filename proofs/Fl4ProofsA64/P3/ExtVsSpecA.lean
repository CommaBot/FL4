/-
P3 (aarch64, A64-P3 ExtVsSpec gen 1): **the spec-side toolkit for FL4's Stage-2 and `ArmHighVSpace` unmaps** — pure
reasoning about `Fl4SpecA64/Ext/Stage2` (`ExtGeom`, `extWalkN`, `extLookupSlot`, `extFindTableSlot`,
`storeExtSlot`, `findExtRoot`, `extUnmapPage`, `extUnmapTable`, `extMappedEntry`), for the later `P3/ExtVsA`
refinement of FL4's `ept::unmap` / `ept::unmap_table` and the `ROOT_HIGH` branches of `vspace::unmap_page` /
`unmap_page_table` (the Ext twin of the VS line's Stage-1 `VsWalkA` / `VsLeafA` / `VsUnmapA` spec steps; x86
counterparts: the spec halves of `P3/EptUnmapRel`, `P3/EptUnmapCore` and `P3/EptFinUnmap`).

This module imports only `Fl4SpecA64` and `Fl4ProofsA64.P3.DelSpecA` (for its monad steps `nd_bind_oneD`,
`run_bind_okD`, … and its `fl4FinaliseCap` dispatch lemmas); it has no `StateRelA` / `JAtZA` / `specPtr` /
`VsRelA` / `Fl4CoreA64` coupling. All statements are at `Z = Unit`. Generic helpers carry the suffix `X`.

* **Geometry** (`ptTB9X`, `highGeom_eqX`, `s2Geom_casesX`, `geom_casesX`, `extTopPos_rootX`,
  `geom_mask_le_sizeX`): the high window's walk is `⟨30, 511, 3⟩`; the Stage-2 walk (`s2Geom`, of the opaque
  platform's IPA size) is one of `⟨30, 1023, 3⟩`, `⟨39, 31, 4⟩`, `⟨39, 511, 4⟩`; the top index is within the root
  object's table.
* **Walk steps** (`extWalkN_zeroX` / `_succX`, `extFindTableN_zeroX` / `_succX`, `extLookupSlot_highX` — the
  high window's two-step walk written out): the one-step unfoldings (the Ext analogue of VS gen 3's
  `ptLookupFromLevelN_succA`); `extWalkN_casesX` / `extLookupSlot_casesX` (the walk stops at the top slot, or at a
  `PageTable` slot of a smaller shift), `extWalkN_shiftX` / `extLookupSlot_shiftX` (the shift drops by 9 a level);
  `extFindTableN_someX` / `extFindTableSlot_someX` (the slot found holds a table descriptor naming the table).
* **The store** (`extSlotKhX`, `extSlotWriteX`: the state `storeExtSlot` leaves; `ExtSlotOkX`: the slot is a real
  slot — an FL4 root, or an aligned slot of a normal `PageTable`): `storeExtSlot_runX` (single outcome, no
  failure), `okOfReadX` (a slot holding a valid entry is a real slot), `kheap_writeX` (only the one table object
  changes; every other state field is unchanged by `extSlotWriteX`'s definition), the read-after-write lemmas
  `read_write_rootX`, `read_write_ptX`, `read_write_invalidX`, `read_write_otherX`, and the entry lemmas
  `entry_setEntry_selfX` / `_neX` / `_invX`.
* **`find_ext_root`** (`findAnyRoot_runX`, `findExtRoot_runX`, `extRootResX`): deterministic, no failure.
* **The unmaps** (the Ext analogue of `UnmapRelA`'s two cases): **`extUnmapPage_runX`** /
  **`extUnmapTable_runX`** — never fail, a single outcome `extUnmapPageStX` / `extUnmapTableStX`, which is the
  state unchanged (`_missX`: no such root, or no matching entry / table) or the one entry cleared
  (`_hitX`: `extSlotWriteX σ sl .invalidPTE` at the slot `extMappedEntry` / `extFindTableSlot` finds).
  `Ext/Stage2` models no TLB or cache operation for these unmaps (its module docstring: machine effects, not
  modelled), so the only change is the one table write (`extUnmapPageStX_kheapX`).
* **`extMappedEntry`** (the Ext `lookup_frame` / `mapped_entry`): `extMappedEntry_someX` / `_of_condX` /
  `_noneX`.
* **Dispatch** (`fl4FinaliseCap`): `fl4FinaliseCap_frame_runX` / `fl4FinaliseCap_pt_runX` (a mapped frame /
  final mapped table cap whose ASID names an FL4 root: the single outcome `(nullCap, nullCap)` at the unmap's
  state), and `fl4FinaliseCap_frame_splitX` / `fl4FinaliseCap_pt_splitX` (the three-way split: FL4 root → the
  Ext unmap; l4v root or none → l4v's `unmap_page` / `unmap_page_table`). ExtVsA gen 3 (the spec's
  `stage2FrameCap`): a plain frame cap goes to the Ext unmap only in a high window (`fl4FinaliseCap_frame_runX`),
  to nothing at a Stage-2 root (`fl4FinaliseCap_frame_s2X`); a Stage-2 frame cap to `extUnmapPage .stage2`
  (`fl4FinaliseCap_s2frame_runX`); `extPageSlotX` / `extUnmapPage_runX` carry the high-window guard `extVaOk`.

No named premise ([J] / [P] / [W]): every statement is about the spec alone. New module.
-/
import Fl4SpecA64
import Fl4ProofsA64.P3.DelSpecA

namespace Fl4ProofsA64.P3
open Classical Fl4Spec Fl4SpecA64

noncomputable section

/-! ## Generic monad helpers -/

section
variable {σ ε α β : Type}

theorem assert_runX {P : Prop} (h : P) (s : σ) : NonDet.assert P s = ({((), s)}, False) := by
  show ({x | P ∧ x = ((), s)}, ¬P) = _
  refine Prod.ext ?_ (propext ⟨fun hn => absurd h hn, False.elim⟩)
  ext x
  simp [h]

theorem getsThe_runX {f : σ → Option α} {s : σ} {a : α} (h : f s = some a) :
    NonDet.getsThe f s = ({(a, s)}, False) := by
  show NonDet.assertOpt (f s) s = _
  rw [h]
  rfl

theorem run_bind_getsX (f : σ → α) (g : α → NonDetE σ ε β) (s : σ) :
    (NonDetE.liftE (NonDet.gets f) >>= g).run s = (g (f s)).run s :=
  run_bind_okD (run_liftE_stD (m := NonDet.gets f) (s' := s) (a := f s) rfl) g

theorem unlessE_pos_bindX {P : Prop} [Decidable P] (h : P) (m : NonDetE σ ε Unit) (g : Unit → NonDetE σ ε β) :
    (NonDetE.unlessE P m >>= g) = g () := by
  unfold NonDetE.unlessE
  rw [if_pos h, ndE_pure_bindD]

theorem unlessE_neg_runX {P : Prop} [Decidable P] (h : ¬ P) (e : ε) (g : Unit → NonDetE σ ε β) (s : σ) :
    (NonDetE.unlessE P (NonDetE.throwError e) >>= g).run s = ({(.error e, s)}, False) := by
  unfold NonDetE.unlessE
  rw [if_neg h]
  exact run_bind_errorD (run_throwErrorD e s) g

theorem catch_okX {m : NonDetE σ ε α} {h : ε → NonDet σ α} {s s' : σ} {a : α}
    (hm : m.run s = ({(.ok a, s')}, False)) : NonDetE.catch m h s = ({(a, s')}, False) := by
  have e : NonDetE.catch m h s = (ExceptT.run m >>= fun
      | .ok a => NonDet.pure a
      | .error e => h e) s := rfl
  rw [e, nd_bind_oneD hm]
  rfl

theorem catch_errX {m : NonDetE σ ε α} {h : ε → NonDet σ α} {s s' : σ} {e : ε}
    (hm : m.run s = ({(.error e, s')}, False)) : NonDetE.catch m h s = h e s' := by
  have e' : NonDetE.catch m h s = (ExceptT.run m >>= fun
      | .ok a => NonDet.pure a
      | .error e => h e) s := rfl
  rw [e', nd_bind_oneD hm]

theorem rbindX {ρ α β : Type} (x : Lookup ρ α) (f : α → Lookup ρ β) (r : ρ) :
    (x >>= f) r = Option.bind (x r) (fun a => f a r) := rfl

end

/-! ## Geometry -/

theorem ptTB9X : ptTranslationBits .normalPtT = 9 := by
  first
  | rfl
  | simp [ptTranslationBits]

/-- The high window's walk (`Ext/ArmHighVSpace` `highGeom`): shifts 30, 21, 12 from a 512-entry level-1 table. -/
theorem highGeom_eqX : ExtRootKind.high.geom = ⟨30, 511, 3⟩ := rfl

theorem highGeom_eq'X : highGeom = ⟨30, 511, 3⟩ := rfl

/-- FL4's Stage-2 walk on the (opaque) platform: a 3-level walk from a 1024-entry concatenated root (40-bit IPA),
or a 4-level walk from the first 32 or all 512 entries (44 / 48 bits). -/
theorem s2Geom_casesX : s2Geom = ⟨30, 1023, 3⟩ ∨ s2Geom = ⟨39, 31, 4⟩ ∨ s2Geom = ⟨39, 511, 4⟩ := by
  unfold s2Geom s2GeomOf
  by_cases h1 : fl4A64Platform.s2IpaBits ≤ 42
  · rw [if_pos h1]; exact Or.inl rfl
  · rw [if_neg h1]
    by_cases h2 : fl4A64Platform.s2IpaBits = 44
    · rw [if_pos h2]; exact Or.inr (Or.inl rfl)
    · rw [if_neg h2]; exact Or.inr (Or.inr rfl)

theorem stage2Geom_eqX : ExtRootKind.stage2.geom = s2Geom := rfl

/-- Every FL4 root kind's geometry. -/
theorem geom_casesX (k : ExtRootKind) :
    k.geom = ⟨30, 511, 3⟩ ∨ k.geom = ⟨30, 1023, 3⟩ ∨ k.geom = ⟨39, 31, 4⟩ ∨ k.geom = ⟨39, 511, 4⟩ := by
  cases k with
  | high => exact Or.inl rfl
  | stage1 => exact Or.inr (s2Geom_casesX)
  | stage2 => exact Or.inr (s2Geom_casesX)

/-- The top position of a walk: entry `(va >> topShift) mod (topMask + 1)` of the root, at the top shift. -/
theorem extTopPos_rootX (g : ExtGeom) (r : ObjRef) (va : Word) :
    (extTopPos g r va).slot = .root r ((va.toNat >>> g.topShift) % (g.topMask + 1)) ∧
      (va.toNat >>> g.topShift) % (g.topMask + 1) < g.topMask + 1 ∧ (extTopPos g r va).shift = g.topShift :=
  ⟨rfl, Nat.mod_lt _ (Nat.succ_pos _), rfl⟩

/-- The number of entries of an FL4 root's top table (`ExtArchObj.entry`'s bound). -/
def extObjSizeX : ExtArchObj PTE → Nat
  | .stage2Root _ => 1024
  | .highVSpace _ => 512

/-- The FL4 object at `r` as a heap fact. -/
theorem extObjAt_someX {σ : State Unit} {r : ObjRef} {o : ExtArchObj PTE} :
    extObjAt σ r = some o ↔ σ.kheap r = some (.archObj (.ext o)) := by
  unfold extObjAt
  cases h : σ.kheap r with
  | none => simp
  | some ko =>
    cases ko with
    | archObj ao =>
      cases ao with
      | ext o' => simp
      | _ => simp
    | _ => simp

theorem extObjAt_congrX {σ σ' : State Unit} {r : ObjRef} (h : σ'.kheap r = σ.kheap r) :
    extObjAt σ' r = extObjAt σ r := by
  unfold extObjAt
  rw [h]

/-- A Stage-2 root names a `stage2Root` object, a high root a `highVSpace` one. -/
theorem rootKindAt_objX {σ : State Unit} {r : ObjRef} {k : ExtRootKind} (hk : rootKindAt σ r = k)
    (hk1 : k ≠ .stage1) :
    ∃ o, extObjAt σ r = some o ∧ (k = .stage2 → ∃ e, o = .stage2Root e) ∧ (k = .high → ∃ e, o = .highVSpace e) := by
  unfold rootKindAt at hk
  cases ho : extObjAt σ r with
  | none => rw [ho] at hk; exact absurd hk.symm hk1
  | some o =>
    rw [ho] at hk
    cases o with
    | stage2Root e =>
      refine ⟨_, rfl, fun _ => ⟨e, rfl⟩, fun h => ?_⟩
      rw [← hk] at h; cases h
    | highVSpace e =>
      refine ⟨_, rfl, fun h => ?_, fun _ => ⟨e, rfl⟩⟩
      rw [← hk] at h; cases h

/-- **The top index lies in the root object's table**: the root `r` of kind `k` names an FL4 object `o`, and the
walk geometry's top mask fits `o`'s entries. -/
theorem geom_mask_le_sizeX {σ : State Unit} {r : ObjRef} {k : ExtRootKind} {o : ExtArchObj PTE}
    (hk : rootKindAt σ r = k) (ho : extObjAt σ r = some o) : k.geom.topMask + 1 ≤ extObjSizeX o := by
  unfold rootKindAt at hk
  rw [ho] at hk
  cases o with
  | stage2Root e =>
    have e2 : k = .stage2 := hk.symm
    subst e2
    show s2Geom.topMask + 1 ≤ 1024
    rcases s2Geom_casesX with h | h | h <;> rw [h] <;> decide
  | highVSpace e =>
    have e2 : k = .high := hk.symm
    subst e2
    show 511 + 1 ≤ 512
    omega

/-! ## Walk steps -/

theorem extWalkN_zeroX (s : State Unit) (va : Word) (p : ExtPos) : extWalkN s va 0 p = p := rfl

/-- **One step of FL4's walk** (`lookup_slot` / `lookup_pt_slot`). -/
theorem extWalkN_succX (s : State Unit) (va : Word) (n : Nat) (p : ExtPos) :
    extWalkN s va (n + 1) p =
      if extIsTable (ExtSlot.read s p.slot) p.shift then
        extWalkN s va n ⟨extNextSlot va (ExtSlot.read s p.slot) p.shift, p.shift - 9⟩
      else p := by
  first
  | rfl
  | simp only [extWalkN, ptTB9X]

theorem extFindTableN_zeroX (s : State Unit) (va pt : Word) (p : ExtPos) : extFindTableN s va pt 0 p = none := rfl

/-- **One step of FL4's table search** (`unmap_table` / `unmap_page_table`). -/
theorem extFindTableN_succX (s : State Unit) (va pt : Word) (n : Nat) (p : ExtPos) :
    extFindTableN s va pt (n + 1) p =
      if ¬ extIsTable (ExtSlot.read s p.slot) p.shift then none
      else if pptrFromPte (ExtSlot.read s p.slot) = pt then some p.slot
      else extFindTableN s va pt n ⟨extNextSlot va (ExtSlot.read s p.slot) p.shift, p.shift - 9⟩ := by
  first
  | rfl
  | simp only [extFindTableN, ptTB9X]

/-- A table descriptor is one above the page level. -/
theorem extIsTable_iffX {e : PTE} {sh : Nat} : extIsTable e sh = true ↔ 12 < sh ∧ e.isPageTablePTE = true := by
  unfold extIsTable
  rw [Bool.and_eq_true, decide_eq_true_iff]
  rfl

/-- **The walk of the high window, written out** (`highGeom`: two steps below the level-1 table). -/
theorem extLookupSlot_highX (s : State Unit) (r : ObjRef) (va : Word) :
    extLookupSlot s ExtRootKind.high.geom r va =
      if extIsTable (ExtSlot.read s (extTopPos ExtRootKind.high.geom r va).slot) 30 then
        (if extIsTable (ExtSlot.read s (extNextSlot va (ExtSlot.read s (extTopPos ExtRootKind.high.geom r va).slot) 30)) 21
         then ⟨extNextSlot va (ExtSlot.read s (extNextSlot va
                (ExtSlot.read s (extTopPos ExtRootKind.high.geom r va).slot) 30)) 21, 12⟩
         else ⟨extNextSlot va (ExtSlot.read s (extTopPos ExtRootKind.high.geom r va).slot) 30, 21⟩)
      else extTopPos ExtRootKind.high.geom r va := by
  show extWalkN s va (1 + 1) (extTopPos ExtRootKind.high.geom r va) = _
  rw [extWalkN_succX]
  show (if extIsTable _ 30 then extWalkN s va (0 + 1) _ else _) = _
  rw [extWalkN_succX]
  rfl

/-- The walk stops where it starts, or at a `PageTable` slot of a smaller shift. -/
theorem extWalkN_casesX (s : State Unit) (va : Word) (n : Nat) (p : ExtPos) :
    extWalkN s va n p = p ∨ ((∃ q, (extWalkN s va n p).slot = .pt q) ∧ (extWalkN s va n p).shift < p.shift) := by
  induction n generalizing p with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [extWalkN_succX]
    by_cases h : extIsTable (ExtSlot.read s p.slot) p.shift = true
    · rw [if_pos h]
      have h12 : 12 < p.shift := (extIsTable_iffX.1 h).1
      right
      rcases ih ⟨extNextSlot va (ExtSlot.read s p.slot) p.shift, p.shift - 9⟩ with e | ⟨hq, hlt⟩
      · rw [e]
        exact ⟨⟨_, rfl⟩, show p.shift - 9 < p.shift by omega⟩
      · exact ⟨hq, by simp only at hlt; omega⟩
    · rw [if_neg h]
      exact Or.inl rfl

/-- The shift drops by 9 a level. -/
theorem extWalkN_shiftX (s : State Unit) (va : Word) (n : Nat) (p : ExtPos) :
    ∃ j, j ≤ n ∧ (extWalkN s va n p).shift = p.shift - 9 * j := by
  induction n generalizing p with
  | zero => exact ⟨0, le_refl _, by rw [extWalkN_zeroX]; omega⟩
  | succ n ih =>
    rw [extWalkN_succX]
    by_cases h : extIsTable (ExtSlot.read s p.slot) p.shift = true
    · rw [if_pos h]
      obtain ⟨j, hj, he⟩ := ih ⟨extNextSlot va (ExtSlot.read s p.slot) p.shift, p.shift - 9⟩
      refine ⟨j + 1, by omega, ?_⟩
      rw [he]
      show p.shift - 9 - 9 * j = p.shift - 9 * (j + 1)
      omega
    · rw [if_neg h]
      exact ⟨0, Nat.zero_le _, by omega⟩

/-- **FL4's lookup stops at the root's top slot, or at a `PageTable` slot below it.** -/
theorem extLookupSlot_casesX (s : State Unit) (g : ExtGeom) (r : ObjRef) (va : Word) :
    extLookupSlot s g r va = extTopPos g r va ∨
      ((∃ q, (extLookupSlot s g r va).slot = .pt q) ∧ (extLookupSlot s g r va).shift < g.topShift) :=
  extWalkN_casesX s va (g.levels - 1) (extTopPos g r va)

theorem extLookupSlot_shiftX (s : State Unit) (g : ExtGeom) (r : ObjRef) (va : Word) :
    ∃ j, j ≤ g.levels - 1 ∧ (extLookupSlot s g r va).shift = g.topShift - 9 * j :=
  extWalkN_shiftX s va (g.levels - 1) (extTopPos g r va)

/-- **The slot the table search finds holds a table descriptor naming the table.** -/
theorem extFindTableN_someX {s : State Unit} {va pt : Word} {n : Nat} {p : ExtPos} {sl : ExtSlot}
    (h : extFindTableN s va pt n p = some sl) :
    (ExtSlot.read s sl).isPageTablePTE = true ∧ pptrFromPte (ExtSlot.read s sl) = pt := by
  induction n generalizing p with
  | zero => rw [extFindTableN_zeroX] at h; cases h
  | succ n ih =>
    rw [extFindTableN_succX] at h
    by_cases h1 : extIsTable (ExtSlot.read s p.slot) p.shift = true
    · rw [if_neg (not_not.2 h1)] at h
      by_cases h2 : pptrFromPte (ExtSlot.read s p.slot) = pt
      · rw [if_pos h2] at h
        cases h
        exact ⟨(extIsTable_iffX.1 h1).2, h2⟩
      · rw [if_neg h2] at h
        exact ih h
    · rw [if_pos h1] at h
      cases h

theorem extFindTableSlot_someX {s : State Unit} {g : ExtGeom} {r : ObjRef} {va pt : Word} {sl : ExtSlot}
    (h : extFindTableSlot s g r va pt = some sl) :
    (ExtSlot.read s sl).isPageTablePTE = true ∧ pptrFromPte (ExtSlot.read s sl) = pt :=
  extFindTableN_someX h

/-! ## The store -/

/-- The heap `storeExtSlot sl pte` leaves (when it succeeds): the root's entry, or the `PageTable`'s slot,
replaced. -/
def extSlotKhX (σ : State Unit) (sl : ExtSlot) (pte : PTE) : KHeap :=
  match sl with
  | .root r i =>
    match extObjAt σ r with
    | some o => Function.update σ.kheap r (some (.archObj (.ext (o.setEntry i pte))))
    | none => σ.kheap
  | .pt p =>
    match σ.kheap (tableBase .normalPtT p) with
    | some (.archObj (.pageTable t)) =>
      Function.update σ.kheap (tableBase .normalPtT p)
        (some (.archObj (.pageTable (ptUpd t (tableIndex .normalPtT p) pte))))
    | _ => σ.kheap

/-- **The state after writing `pte` to the slot `sl`**: only the heap changes. -/
def extSlotWriteX (σ : State Unit) (sl : ExtSlot) (pte : PTE) : State Unit :=
  { σ with kheap := extSlotKhX σ sl pte }

/-- The object a slot lives in. -/
def extSlotObjX : ExtSlot → ObjRef
  | .root r _ => r
  | .pt p => tableBase .normalPtT p

/-- A real slot: an FL4 root's entry, or an aligned slot of a normal `PageTable`. -/
def ExtSlotOkX (σ : State Unit) : ExtSlot → Prop
  | .root r _ => ∃ o, extObjAt σ r = some o
  | .pt p => isAligned p pteBits ∧
      ∃ f, σ.kheap (tableBase .normalPtT p) = some (.archObj (.pageTable (.normalPT f)))

theorem getObject_runX {σ : State Unit} {q : ObjRef} {o : KernelObject} (hk : σ.kheap q = some o) :
    getObject (Z := Unit) q σ = ({(o, σ)}, False) := by
  show NonDet.assertOpt (σ.kheap q) σ = _
  rw [hk]
  rfl

theorem ptsOf_eqX {σ : State Unit} {b : ObjRef} {t : PT} (hk : σ.kheap b = some (.archObj (.pageTable t))) :
    ptsOf σ b = some t := by
  unfold ptsOf aobjsOf optMap
  rw [hk] <;> rfl

theorem ptsOf_someX {σ : State Unit} {b : ObjRef} {t : PT} (h : ptsOf σ b = some t) :
    σ.kheap b = some (.archObj (.pageTable t)) := by
  unfold ptsOf aobjsOf optMap at h
  cases hk : σ.kheap b with
  | none => rw [hk] at h; cases h
  | some ko =>
    rw [hk] at h
    cases ko with
    | archObj ao =>
      cases ao with
      | pageTable t' => cases h; rfl
      | _ => cases h
    | _ => cases h

theorem getPt_runX {σ : State Unit} {q : ObjRef} {t : PT} (hk : σ.kheap q = some (.archObj (.pageTable t))) :
    getPt (Z := Unit) q σ = ({(t, σ)}, False) := by
  show (NonDet.gets (ptsOf (Z := Unit)) >>= fun m => NonDet.assertOpt (m q)) σ = _
  rw [nd_bind_oneD (s' := σ) (a := ptsOf σ) rfl]
  show NonDet.assertOpt (ptsOf σ q) σ = _
  rw [ptsOf_eqX hk]
  rfl

/-- `ptes_of` at a normal `PageTable` slot defines a real slot. -/
theorem ptesOf_okX {σ : State Unit} {p : ObjRef} {x : PTE} (h : ptesOf σ .normalPtT p = some x) :
    isAligned p pteBits ∧ ∃ f, σ.kheap (tableBase .normalPtT p) = some (.archObj (.pageTable (.normalPT f))) := by
  have h' : levelPteOf .normalPtT p (ptsOf σ) = some x := h
  unfold levelPteOf Lookup.oassert at h'
  by_cases ha : isAligned p pteBits
  · refine ⟨ha, ?_⟩
    cases hb : ptsOf σ (tableBase .normalPtT p) with
    | none => simp [rbindX, ha, oapply, hb, Lookup.oreturn] at h'
    | some t =>
      cases t with
      | normalPT f => exact ⟨f, ptsOf_someX hb⟩
      | vsRootPT f => simp [rbindX, ha, oapply, hb, Lookup.oreturn, Lookup.ofail, ptType] at h'
  · simp [rbindX, ha, Lookup.ofail] at h'

theorem read_root_eqX (σ : State Unit) (r : ObjRef) (j : Nat) :
    ExtSlot.read σ (.root r j) = ((extObjAt σ r).map fun o => o.entry j).getD .invalidPTE := rfl

/-- The entry at a normal `PageTable` slot. -/
theorem read_pt_eqX {σ : State Unit} {q : ObjRef} {f : PtIndex → PTE}
    (hk : σ.kheap (tableBase .normalPtT q) = some (.archObj (.pageTable (.normalPT f)))) :
    ExtSlot.read σ (.pt q) =
      if isAligned q pteBits then f (ucast ptIndexLen (tableIndex .normalPtT q)) else .invalidPTE := by
  have hpt : ptsOf σ (tableBase .normalPtT q) = some (.normalPT f) := ptsOf_eqX hk
  show (levelPteOf .normalPtT q (ptsOf σ)).getD .invalidPTE = _
  unfold levelPteOf Lookup.oassert
  by_cases ha : isAligned q pteBits <;>
    simp [rbindX, ha, oapply, hpt, Lookup.oreturn, Lookup.ofail, ptType, ptApply]

theorem read_pt_invX {σ : State Unit} {q : ObjRef}
    (h : ¬ ∃ f, σ.kheap (tableBase .normalPtT q) = some (.archObj (.pageTable (.normalPT f)))) :
    ExtSlot.read σ (.pt q) = .invalidPTE := by
  cases hp : ptesOf σ .normalPtT q with
  | none =>
    show (ptesOf σ .normalPtT q).getD .invalidPTE = _
    rw [hp]
    rfl
  | some x => exact absurd (ptesOf_okX hp).2 h

/-- **A slot holding a valid entry is a real slot.** -/
theorem okOfReadX {σ : State Unit} {sl : ExtSlot} (h : ExtSlot.read σ sl ≠ .invalidPTE) : ExtSlotOkX σ sl := by
  cases sl with
  | root r i =>
    cases ho : extObjAt σ r with
    | none => exact (h (by rw [read_root_eqX, ho]; rfl)).elim
    | some o => exact ⟨o, ho⟩
  | pt p =>
    by_cases hq : ∃ f, σ.kheap (tableBase .normalPtT p) = some (.archObj (.pageTable (.normalPT f)))
    · cases hp : ptesOf σ .normalPtT p with
      | none =>
        refine (h ?_).elim
        show (ptesOf σ .normalPtT p).getD .invalidPTE = _
        rw [hp]
        rfl
      | some x => exact ptesOf_okX hp
    · exact (h (read_pt_invX hq)).elim

theorem storeExtSlot_rootX {σ : State Unit} {r : ObjRef} {i : Nat} {o : ExtArchObj PTE}
    (ho : extObjAt σ r = some o) (pte : PTE) :
    storeExtSlot (Z := Unit) (.root r i) pte σ = ({((), extSlotWriteX σ (.root r i) pte)}, False) := by
  have hk := extObjAt_someX.1 ho
  have hty : aType (.archObj (.ext o)) = aType (.archObj (.ext (o.setEntry i pte))) := by
    cases o <;> rfl
  have hw : extSlotWriteX σ (.root r i) pte =
      { σ with kheap := Function.update σ.kheap r (some (.archObj (.ext (o.setEntry i pte)))) } := by
    simp only [extSlotWriteX, extSlotKhX, ho]
  rw [hw]
  show (NonDet.getsThe (fun s : State Unit => extObjAt s r) >>= fun o =>
    setObject (Z := Unit) r (.archObj (.ext (o.setEntry i pte)))) σ = _
  rw [nd_bind_oneD (getsThe_runX (f := fun s : State Unit => extObjAt s r) (s := σ) ho)]
  unfold setObject
  rw [nd_bind_oneD (getObject_runX hk), nd_bind_oneD (assert_runX hty σ),
    nd_bind_oneD (show (NonDet.get : NonDet (State Unit) _) σ = ({(σ, σ)}, False) from rfl)]
  rfl

theorem storePte_normalX {σ : State Unit} {p : ObjRef} {f : PtIndex → PTE} (hal : isAligned p pteBits)
    (hk : σ.kheap (tableBase .normalPtT p) = some (.archObj (.pageTable (.normalPT f)))) (pte : PTE) :
    storeExtSlot (Z := Unit) (.pt p) pte σ = ({((), extSlotWriteX σ (.pt p) pte)}, False) := by
  have hty : aType (.archObj (.pageTable (.normalPT f))) =
      aType (.archObj (.pageTable (ptUpd (.normalPT f) (tableIndex .normalPtT p) pte))) := rfl
  have hw : extSlotWriteX σ (.pt p) pte =
      { σ with kheap := (Function.update σ.kheap (tableBase .normalPtT p)
          (some (.archObj (.pageTable (ptUpd (.normalPT f) (tableIndex .normalPtT p) pte))))) } := by
    simp only [extSlotWriteX, extSlotKhX, hk]
  rw [hw]
  show storePte (Z := Unit) .normalPtT p pte σ = _
  unfold storePte
  rw [nd_bind_oneD (assert_runX hal σ), nd_pure_bindD, nd_bind_oneD (getPt_runX hk),
    nd_bind_oneD (assert_runX (P := ptType (.normalPT f) = PtType.normalPtT) rfl σ)]
  unfold setPt
  rw [nd_bind_oneD (getPt_runX hk)]
  unfold setObject
  rw [nd_bind_oneD (getObject_runX hk), nd_bind_oneD (assert_runX hty σ),
    nd_bind_oneD (show (NonDet.get : NonDet (State Unit) _) σ = ({(σ, σ)}, False) from rfl)]
  rfl

/-- **`storeExtSlot` at a real slot**: no failure, the single outcome `extSlotWriteX`. -/
theorem storeExtSlot_runX {σ : State Unit} {sl : ExtSlot} (h : ExtSlotOkX σ sl) (pte : PTE) :
    storeExtSlot (Z := Unit) sl pte σ = ({((), extSlotWriteX σ sl pte)}, False) := by
  cases sl with
  | root r i => obtain ⟨o, ho⟩ := h; exact storeExtSlot_rootX ho pte
  | pt p => obtain ⟨ha, f, hk⟩ := h; exact storePte_normalX ha hk pte

/-- **The store touches only its own object** (and, by `extSlotWriteX`'s definition, no other state field). -/
theorem kheap_writeX {σ : State Unit} {sl : ExtSlot} {pte : PTE} {x : ObjRef} (hx : x ≠ extSlotObjX sl) :
    (extSlotWriteX σ sl pte).kheap x = σ.kheap x := by
  show extSlotKhX σ sl pte x = σ.kheap x
  cases sl with
  | root r i =>
    simp only [extSlotKhX]
    cases ho : extObjAt σ r with
    | none => rfl
    | some o => exact Function.update_of_ne hx _ _
  | pt p =>
    simp only [extSlotKhX]
    cases hk : σ.kheap (tableBase .normalPtT p) with
    | none => rfl
    | some ko =>
      cases ko with
      | archObj ao =>
        cases ao with
        | pageTable t => exact Function.update_of_ne hx _ _
        | _ => rfl
      | _ => rfl

theorem extSlotWriteX_fieldsX (σ : State Unit) (sl : ExtSlot) (pte : PTE) :
    extSlotWriteX σ sl pte = { σ with kheap := extSlotKhX σ sl pte } := rfl

/-! ### Entries of an FL4 root -/

theorem entry_setEntry_selfX (o : ExtArchObj PTE) {i : Nat} (h : i < extObjSizeX o) (pte : PTE) :
    (o.setEntry i pte).entry i = pte := by
  cases o with
  | stage2Root e =>
    have h' : i < 1024 := h
    simp [ExtArchObj.setEntry, ExtArchObj.entry, h']
  | highVSpace e =>
    have h' : i < 512 := h
    simp [ExtArchObj.setEntry, ExtArchObj.entry, h']

theorem entry_setEntry_neX (o : ExtArchObj PTE) {i j : Nat} (h : j ≠ i) (pte : PTE) :
    (o.setEntry i pte).entry j = o.entry j := by
  cases o <;> simp [ExtArchObj.setEntry, ExtArchObj.entry, h]

theorem entry_setEntry_invX (o : ExtArchObj PTE) (i : Nat) : (o.setEntry i .invalidPTE).entry i = .invalidPTE := by
  cases o <;> simp [ExtArchObj.setEntry, ExtArchObj.entry]

/-! ### Reading after the store -/

theorem read_write_rootX {σ : State Unit} {r : ObjRef} {i j : Nat} {o : ExtArchObj PTE}
    (ho : extObjAt σ r = some o) (pte : PTE) :
    ExtSlot.read (extSlotWriteX σ (.root r i) pte) (.root r j) = (o.setEntry i pte).entry j := by
  have hk : (extSlotWriteX σ (.root r i) pte).kheap r = some (.archObj (.ext (o.setEntry i pte))) := by
    show extSlotKhX σ (.root r i) pte r = _
    simp [extSlotKhX, ho]
  rw [read_root_eqX, extObjAt_someX.2 hk]
  rfl

theorem kheap_write_ptX {σ : State Unit} {p : ObjRef} {f : PtIndex → PTE}
    (hk : σ.kheap (tableBase .normalPtT p) = some (.archObj (.pageTable (.normalPT f)))) (pte : PTE) :
    (extSlotWriteX σ (.pt p) pte).kheap (tableBase .normalPtT p) =
      some (.archObj (.pageTable (.normalPT (Function.update f (ucast ptIndexLen (tableIndex .normalPtT p)) pte)))) := by
  show extSlotKhX σ (.pt p) pte (tableBase .normalPtT p) = _
  simp [extSlotKhX, hk, ptUpd]

/-- A slot `q` of the same table after the store at `p`. -/
theorem read_write_ptX {σ : State Unit} {p q : ObjRef} {f : PtIndex → PTE}
    (hk : σ.kheap (tableBase .normalPtT p) = some (.archObj (.pageTable (.normalPT f))))
    (hb : tableBase .normalPtT q = tableBase .normalPtT p) (pte : PTE) :
    ExtSlot.read (extSlotWriteX σ (.pt p) pte) (.pt q) =
      if isAligned q pteBits then
        Function.update f (ucast ptIndexLen (tableIndex .normalPtT p)) pte (ucast ptIndexLen (tableIndex .normalPtT q))
      else .invalidPTE := by
  have h2 := kheap_write_ptX hk pte
  rw [← hb] at h2
  exact read_pt_eqX h2

/-- **The written slot reads the written entry** (a real `PageTable` slot). -/
theorem read_write_pt_selfX {σ : State Unit} {p : ObjRef} {f : PtIndex → PTE} (hal : isAligned p pteBits)
    (hk : σ.kheap (tableBase .normalPtT p) = some (.archObj (.pageTable (.normalPT f)))) (pte : PTE) :
    ExtSlot.read (extSlotWriteX σ (.pt p) pte) (.pt p) = pte := by
  rw [read_write_ptX hk rfl, if_pos hal]
  simp

/-- **Clearing a real slot leaves it invalid.** -/
theorem read_write_invalidX {σ : State Unit} {sl : ExtSlot} (h : ExtSlotOkX σ sl) :
    ExtSlot.read (extSlotWriteX σ sl .invalidPTE) sl = .invalidPTE := by
  cases sl with
  | root r i =>
    obtain ⟨o, ho⟩ := h
    rw [read_write_rootX ho, entry_setEntry_invX]
  | pt p =>
    obtain ⟨ha, f, hk⟩ := h
    exact read_write_pt_selfX ha hk _

/-- **Slots of other objects are unchanged by the store.** -/
theorem read_write_otherX {σ : State Unit} {sl sl' : ExtSlot} {pte : PTE} (h : extSlotObjX sl' ≠ extSlotObjX sl) :
    ExtSlot.read (extSlotWriteX σ sl pte) sl' = ExtSlot.read σ sl' := by
  have hk : (extSlotWriteX σ sl pte).kheap (extSlotObjX sl') = σ.kheap (extSlotObjX sl') := kheap_writeX h
  cases sl' with
  | root r j =>
    rw [read_root_eqX, read_root_eqX, extObjAt_congrX (r := r) hk]
  | pt q =>
    by_cases hq : ∃ f, σ.kheap (tableBase .normalPtT q) = some (.archObj (.pageTable (.normalPT f)))
    · obtain ⟨f, hf⟩ := hq
      rw [read_pt_eqX hf, read_pt_eqX (hk.trans hf)]
    · rw [read_pt_invX hq, read_pt_invX (fun ⟨f, hf⟩ => hq ⟨f, hk.symm.trans hf⟩)]

/-- Other entries of the same FL4 root are unchanged by the store. -/
theorem read_write_root_neX {σ : State Unit} {r : ObjRef} {i j : Nat} {o : ExtArchObj PTE}
    (ho : extObjAt σ r = some o) (h : j ≠ i) (pte : PTE) :
    ExtSlot.read (extSlotWriteX σ (.root r i) pte) (.root r j) = ExtSlot.read σ (.root r j) := by
  rw [read_write_rootX ho, entry_setEntry_neX o h, read_root_eqX, ho]
  rfl

/-! ## `find_ext_root` -/

/-- The result of `findExtRoot k asid` (`ept::find` / `find_high_asid`). -/
def extRootResX (σ : State Unit) (k : ExtRootKind) (asid : Asid) : Except LookupFailure ObjRef :=
  match vspaceForAsid asid σ with
  | some r => if rootKindAt σ r = k then .ok r else .error .invalidRoot
  | none => .error .invalidRoot

theorem extRootResX_okX {σ : State Unit} {k : ExtRootKind} {asid : Asid} {r : ObjRef}
    (hr : vspaceForAsid asid σ = some r) (hk : rootKindAt σ r = k) : extRootResX σ k asid = .ok r := by
  simp [extRootResX, hr, hk]

theorem extRootResX_errX {σ : State Unit} {k : ExtRootKind} {asid : Asid} {r : ObjRef}
    (hr : vspaceForAsid asid σ = some r) (hk : ¬ rootKindAt σ r = k) :
    extRootResX σ k asid = .error .invalidRoot := by
  simp [extRootResX, hr, hk]

/-- (S3 gen 18: `findAnyRootForAsid`, the unhooked lookup `findExtRoot` now uses) -/
theorem findAnyRoot_runX (asid : Asid) (σ : State Unit) :
    (findAnyRootForAsid (Z := Unit) asid).run σ =
      ({((match vspaceForAsid asid σ with
          | some r => .ok r
          | none => .error .invalidRoot : Except LookupFailure ObjRef), σ)}, False) := by
  unfold findAnyRootForAsid
  rw [run_bind_getsX]
  cases vspaceForAsid asid σ <;> rfl

/-- **`findExtRoot` is deterministic and never fails.** -/
theorem findExtRoot_runX (k : ExtRootKind) (asid : Asid) (σ : State Unit) :
    (findExtRoot (Z := Unit) k asid).run σ = ({(extRootResX σ k asid, σ)}, False) := by
  unfold findExtRoot
  cases hv : vspaceForAsid asid σ with
  | none =>
    have h0 : (findAnyRootForAsid (Z := Unit) asid).run σ = ({(.error .invalidRoot, σ)}, False) := by
      rw [findAnyRoot_runX, hv]
    rw [run_bind_errorD h0]
    simp only [extRootResX, hv]
  | some r =>
    have h0 : (findAnyRootForAsid (Z := Unit) asid).run σ = ({(.ok r, σ)}, False) := by
      rw [findAnyRoot_runX, hv]
    rw [run_bind_okD h0, run_bind_getsX]
    by_cases hk : rootKindAt σ r = k
    · rw [unlessE_pos_bindX hk, extRootResX_okX hv hk]
      rfl
    · rw [unlessE_neg_runX hk, extRootResX_errX hv hk]

theorem extRootResX_okE {σ : State Unit} {k : ExtRootKind} {asid : Asid} {r : ObjRef}
    (h : extRootResX σ k asid = .ok r) : vspaceForAsid asid σ = some r ∧ rootKindAt σ r = k := by
  unfold extRootResX at h
  cases hv : vspaceForAsid asid σ with
  | none => rw [hv] at h; cases h
  | some r' =>
    rw [hv] at h
    by_cases hk : rootKindAt σ r' = k
    · have e : (if rootKindAt σ r' = k then (Except.ok r' : Except LookupFailure ObjRef)
          else .error .invalidRoot) = .ok r' := if_pos hk
      have h' := e.symm.trans h
      cases h'
      exact ⟨rfl, hk⟩
    · have e : (if rootKindAt σ r' = k then (Except.ok r' : Except LookupFailure ObjRef)
          else .error .invalidRoot) = .error .invalidRoot := if_neg hk
      have h' := e.symm.trans h
      cases h'

/-! ## `extMappedEntry` (FL4 `mapped_entry`) -/

theorem extMappedEntry_of_condX {σ : State Unit} {k : ExtRootKind} {r p : ObjRef} {sz : VMPageSize} {va : Word}
    (h : (extLookupSlot σ k.geom r va).shift = pageBitsForSize sz ∧
      (ExtSlot.read σ (extLookupSlot σ k.geom r va).slot).isPagePTE = true ∧
      pptrFromPte (ExtSlot.read σ (extLookupSlot σ k.geom r va).slot) = p) :
    extMappedEntry σ k r p sz va =
      some (extLookupSlot σ k.geom r va, ExtSlot.read σ (extLookupSlot σ k.geom r va).slot) := by
  unfold extMappedEntry
  exact if_pos h

theorem extMappedEntry_noneX {σ : State Unit} {k : ExtRootKind} {r p : ObjRef} {sz : VMPageSize} {va : Word}
    (h : ¬ ((extLookupSlot σ k.geom r va).shift = pageBitsForSize sz ∧
      (ExtSlot.read σ (extLookupSlot σ k.geom r va).slot).isPagePTE = true ∧
      pptrFromPte (ExtSlot.read σ (extLookupSlot σ k.geom r va).slot) = p)) :
    extMappedEntry σ k r p sz va = none := by
  unfold extMappedEntry
  exact if_neg h

/-- **What `mapped_entry` returns**: the slot FL4's lookup stops at and its entry, a page or block descriptor of
the frame at the frame's size. -/
theorem extMappedEntry_someX {σ : State Unit} {k : ExtRootKind} {r p : ObjRef} {sz : VMPageSize} {va : Word}
    {pos : ExtPos} {pte : PTE} (h : extMappedEntry σ k r p sz va = some (pos, pte)) :
    pos = extLookupSlot σ k.geom r va ∧ pte = ExtSlot.read σ pos.slot ∧ pos.shift = pageBitsForSize sz ∧
      pte.isPagePTE = true ∧ pptrFromPte pte = p := by
  by_cases hc : (extLookupSlot σ k.geom r va).shift = pageBitsForSize sz ∧
      (ExtSlot.read σ (extLookupSlot σ k.geom r va).slot).isPagePTE = true ∧
      pptrFromPte (ExtSlot.read σ (extLookupSlot σ k.geom r va).slot) = p
  · rw [extMappedEntry_of_condX hc] at h
    cases h
    exact ⟨rfl, rfl, hc⟩
  · rw [extMappedEntry_noneX hc] at h
    cases h

/-! ## The unmaps -/

/-- The slot `ept::unmap` / `unmap_page` clears, if any (ExtVsA gen 3: none at a high-window address outside
`HIGH_L0_INDEX`, `extVaOk`). -/
def extPageSlotX (σ : State Unit) (k : ExtRootKind) (sz : VMPageSize) (asid : Asid) (va : VSpaceRef) (p : ObjRef) :
    Option ExtSlot :=
  if extVaOk k va then
    match extRootResX σ k asid with
    | .ok r => (extMappedEntry σ k r p sz va).map fun x => x.1.slot
    | .error _ => none
  else none

/-- **The state `extUnmapPage` leaves.** -/
def extUnmapPageStX (σ : State Unit) (k : ExtRootKind) (sz : VMPageSize) (asid : Asid) (va : VSpaceRef)
    (p : ObjRef) : State Unit :=
  match extPageSlotX σ k sz asid va p with
  | some sl => extSlotWriteX σ sl .invalidPTE
  | none => σ

/-- The slot `ept::unmap_table` / `unmap_page_table` clears, if any. -/
def extTableSlotX (σ : State Unit) (k : ExtRootKind) (asid : Asid) (va : VSpaceRef) (pt : ObjRef) :
    Option ExtSlot :=
  match extRootResX σ k asid with
  | .ok r => extFindTableSlot σ k.geom r va pt
  | .error _ => none

/-- **The state `extUnmapTable` leaves.** -/
def extUnmapTableStX (σ : State Unit) (k : ExtRootKind) (asid : Asid) (va : VSpaceRef) (pt : ObjRef) :
    State Unit :=
  match extTableSlotX σ k asid va pt with
  | some sl => extSlotWriteX σ sl .invalidPTE
  | none => σ

section unmap
variable {σ : State Unit} {k : ExtRootKind} {sz : VMPageSize} {asid : Asid} {va : VSpaceRef} {p : ObjRef}

theorem extUnmapPageStX_someX {sl : ExtSlot} (h : extPageSlotX σ k sz asid va p = some sl) :
    extUnmapPageStX σ k sz asid va p = extSlotWriteX σ sl .invalidPTE := by
  simp only [extUnmapPageStX, h]

theorem extUnmapPageStX_noneX (h : extPageSlotX σ k sz asid va p = none) : extUnmapPageStX σ k sz asid va p = σ := by
  simp only [extUnmapPageStX, h]

theorem extUnmapTableStX_someX {sl : ExtSlot} (h : extTableSlotX σ k asid va p = some sl) :
    extUnmapTableStX σ k asid va p = extSlotWriteX σ sl .invalidPTE := by
  simp only [extUnmapTableStX, h]

theorem extUnmapTableStX_noneX (h : extTableSlotX σ k asid va p = none) : extUnmapTableStX σ k asid va p = σ := by
  simp only [extUnmapTableStX, h]

/-- **The hit**: the ASID names a root of kind `k` and `mapped_entry` finds the frame: its slot is cleared. -/
theorem extUnmapPageStX_hitX {r : ObjRef} {pos : ExtPos} {pte : PTE} (hg : extVaOk k va)
    (hr : vspaceForAsid asid σ = some r)
    (hk : rootKindAt σ r = k) (hm : extMappedEntry σ k r p sz va = some (pos, pte)) :
    extUnmapPageStX σ k sz asid va p = extSlotWriteX σ pos.slot .invalidPTE := by
  apply extUnmapPageStX_someX
  simp only [extPageSlotX, if_pos hg, extRootResX_okX hr hk, hm]
  rfl

/-- **The miss**: a high-window address outside `HIGH_L0_INDEX`, no root of kind `k`, or the frame is not mapped
there: nothing changes. -/
theorem extUnmapPageStX_missX
    (h : extVaOk k va → ∀ r, vspaceForAsid asid σ = some r → rootKindAt σ r = k → extMappedEntry σ k r p sz va = none) :
    extUnmapPageStX σ k sz asid va p = σ := by
  apply extUnmapPageStX_noneX
  unfold extPageSlotX
  by_cases hg : extVaOk k va
  · rw [if_pos hg]
    cases hr : extRootResX σ k asid with
    | error e => rfl
    | ok r =>
      obtain ⟨h1, h2⟩ := extRootResX_okE hr
      simp only [h hg r h1 h2]
      rfl
  · rw [if_neg hg]

theorem extUnmapTableStX_hitX {r : ObjRef} {sl : ExtSlot} (hr : vspaceForAsid asid σ = some r)
    (hk : rootKindAt σ r = k) (hs : extFindTableSlot σ k.geom r va p = some sl) :
    extUnmapTableStX σ k asid va p = extSlotWriteX σ sl .invalidPTE := by
  apply extUnmapTableStX_someX
  simp only [extTableSlotX, extRootResX_okX hr hk, hs]

theorem extUnmapTableStX_missX
    (h : ∀ r, vspaceForAsid asid σ = some r → rootKindAt σ r = k → extFindTableSlot σ k.geom r va p = none) :
    extUnmapTableStX σ k asid va p = σ := by
  apply extUnmapTableStX_noneX
  unfold extTableSlotX
  cases hr : extRootResX σ k asid with
  | error e => rfl
  | ok r =>
    obtain ⟨h1, h2⟩ := extRootResX_okE hr
    simp only [h r h1 h2]

/-- Only the heap changes (`Ext/Stage2` has no TLB / cache effect for these unmaps). -/
theorem extUnmapPageStX_kheapX :
    extUnmapPageStX σ k sz asid va p = { σ with kheap := (extUnmapPageStX σ k sz asid va p).kheap } := by
  unfold extUnmapPageStX
  cases extPageSlotX σ k sz asid va p <;> rfl

theorem extUnmapTableStX_kheapX :
    extUnmapTableStX σ k asid va p = { σ with kheap := (extUnmapTableStX σ k asid va p).kheap } := by
  unfold extUnmapTableStX
  cases extTableSlotX σ k asid va p <;> rfl

end unmap

/-- **`ept::unmap` / `unmap_page` in a high window never fails and has a single outcome** (no-op, or the one
entry cleared: `extUnmapPageStX_hitX` / `_missX`). -/
theorem extUnmapPage_runX (k : ExtRootKind) (sz : VMPageSize) (asid : Asid) (va : VSpaceRef) (p : ObjRef)
    (σ : State Unit) :
    extUnmapPage (Z := Unit) k sz asid va p σ = ({((), extUnmapPageStX σ k sz asid va p)}, False) := by
  unfold extUnmapPage
  by_cases hg : extVaOk k va
  swap
  · rw [extUnmapPageStX_noneX (by simp only [extPageSlotX, if_neg hg])]
    exact (catch_errX (e := LookupFailure.invalidRoot) (s' := σ) (unlessE_neg_runX hg _ _ _)).trans rfl
  rw [unlessE_pos_bindX hg]
  cases hr : extRootResX σ k asid with
  | error e =>
    have hst : extUnmapPageStX σ k sz asid va p = σ := by
      apply extUnmapPageStX_noneX
      simp only [extPageSlotX, if_pos hg, hr]
    rw [hst]
    refine (catch_errX (e := e) (s' := σ) ?_).trans rfl
    exact run_bind_errorD (by rw [findExtRoot_runX, hr]) _
  | ok r =>
    have hf : (findExtRoot (Z := Unit) k asid).run σ = ({(.ok r, σ)}, False) := by rw [findExtRoot_runX, hr]
    obtain ⟨hv, hk⟩ := extRootResX_okE hr
    by_cases hm : (extLookupSlot σ k.geom r va).shift = pageBitsForSize sz ∧
        (ExtSlot.read σ (extLookupSlot σ k.geom r va).slot).isPagePTE = true ∧
        pptrFromPte (ExtSlot.read σ (extLookupSlot σ k.geom r va).slot) = p
    · rw [extUnmapPageStX_hitX hg hv hk (extMappedEntry_of_condX hm)]
      have hok : ExtSlotOkX σ (extLookupSlot σ k.geom r va).slot := by
        apply okOfReadX
        intro e
        have h2 := hm.2.1
        rw [e] at h2
        cases h2
      refine catch_okX ?_
      rw [run_bind_okD hf, run_bind_getsX, unlessE_pos_bindX hm.1, run_bind_getsX, unlessE_pos_bindX hm.2]
      exact run_liftE_stD (storeExtSlot_runX hok .invalidPTE)
    · rw [extUnmapPageStX_missX (fun _ r' hv' hk' => by
        rw [hv] at hv'
        cases hv'
        exact extMappedEntry_noneX hm)]
      refine (catch_errX (e := .invalidRoot) (s' := σ) ?_).trans rfl
      rw [run_bind_okD hf, run_bind_getsX]
      by_cases h1 : (extLookupSlot σ k.geom r va).shift = pageBitsForSize sz
      · rw [unlessE_pos_bindX h1, run_bind_getsX]
        exact unlessE_neg_runX (fun h2 => hm ⟨h1, h2⟩) _ _ _
      · exact unlessE_neg_runX h1 _ _ _

/-- **`ept::unmap_table` / `unmap_page_table` in a high window never fails and has a single outcome.** -/
theorem extUnmapTable_runX (k : ExtRootKind) (asid : Asid) (va : VSpaceRef) (pt : ObjRef) (σ : State Unit) :
    extUnmapTable (Z := Unit) k asid va pt σ = ({((), extUnmapTableStX σ k asid va pt)}, False) := by
  unfold extUnmapTable
  cases hr : extRootResX σ k asid with
  | error e =>
    have hst : extUnmapTableStX σ k asid va pt = σ := by
      apply extUnmapTableStX_noneX
      simp only [extTableSlotX, hr]
    rw [hst]
    refine (catch_errX (e := e) (s' := σ) ?_).trans rfl
    exact run_bind_errorD (by rw [findExtRoot_runX, hr]) _
  | ok r =>
    have hf : (findExtRoot (Z := Unit) k asid).run σ = ({(.ok r, σ)}, False) := by rw [findExtRoot_runX, hr]
    obtain ⟨hv, hk⟩ := extRootResX_okE hr
    cases hs : extFindTableSlot σ k.geom r va pt with
    | none =>
      rw [extUnmapTableStX_missX (fun r' hv' hk' => by rw [hv] at hv'; cases hv'; exact hs)]
      refine catch_okX ?_
      rw [run_bind_okD hf, run_bind_getsX, hs]
      rfl
    | some sl =>
      rw [extUnmapTableStX_hitX hv hk hs]
      have hok : ExtSlotOkX σ sl := by
        apply okOfReadX
        intro e
        have h2 := (extFindTableSlot_someX hs).1
        rw [e] at h2
        cases h2
      refine catch_okX ?_
      rw [run_bind_okD hf, run_bind_getsX, hs]
      exact run_liftE_stD (storeExtSlot_runX hok .invalidPTE)

theorem extUnmapPage_noFailX (k : ExtRootKind) (sz : VMPageSize) (asid : Asid) (va : VSpaceRef) (p : ObjRef)
    (σ : State Unit) : NonDet.NoFail (extUnmapPage (Z := Unit) k sz asid va p) σ := by
  show ¬ (extUnmapPage (Z := Unit) k sz asid va p σ).2
  rw [extUnmapPage_runX]
  exact fun h => h

theorem extUnmapTable_noFailX (k : ExtRootKind) (asid : Asid) (va : VSpaceRef) (pt : ObjRef) (σ : State Unit) :
    NonDet.NoFail (extUnmapTable (Z := Unit) k asid va pt) σ := by
  show ¬ (extUnmapTable (Z := Unit) k asid va pt σ).2
  rw [extUnmapTable_runX]
  exact fun h => h

/-! ## Dispatch from `fl4FinaliseCap` -/

theorem asidRootKind_someX {σ : State Unit} {asid : Asid} {k : ExtRootKind} (h : asidRootKind σ asid = some k) :
    ∃ r, vspaceForAsid asid σ = some r ∧ rootKindAt σ r = k := by
  unfold asidRootKind at h
  cases hv : vspaceForAsid asid σ with
  | none => rw [hv] at h; cases h
  | some r =>
    rw [hv] at h
    exact ⟨r, rfl, Option.some.inj h⟩

section dispatch
variable {σ : State Unit} {asid : Asid} {va : VSpaceRef} {p : ObjRef}

/-- **A mapped plain frame whose ASID names a high window** (ExtVsA gen 3): `fl4FinaliseCap`'s single outcome is
`(nullCap, nullCap)` at the state `unmap_page`'s `ROOT_HIGH` walk leaves, final or not. -/
theorem fl4FinaliseCap_frame_runX {R : CapRights} {sz : VMPageSize} {dev final : Bool}
    (hk : asidRootKind σ asid = some .high) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap p R sz dev (some (asid, va)))) final σ =
      ({((Cap.nullCap, Cap.nullCap), extUnmapPageStX σ .high sz asid va p)}, False) := by
  rw [fl4FinaliseCap_frame_hiA (extKindOfAsid_someA hk (by decide)),
    nd_bind_oneD (extUnmapPage_runX .high sz asid va p σ)]
  all_goals rfl

/-- **A mapped plain frame whose ASID names a Stage-2 root** (ExtVsA gen 3): nothing (FL4 `unmap_page`'s
`unmap_root` finds no Stage-1 or high root). -/
theorem fl4FinaliseCap_frame_s2X {R : CapRights} {sz : VMPageSize} {dev final : Bool}
    (hk : asidRootKind σ asid = some .stage2) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap p R sz dev (some (asid, va)))) final σ =
      ({((Cap.nullCap, Cap.nullCap), σ)}, False) :=
  fl4FinaliseCap_frame_s2A (extKindOfAsid_someA hk (by decide))

/-- **A mapped Stage-2 frame cap** (ExtVsA gen 3, `stage2FrameCap`): the single outcome `(nullCap, nullCap)` at the
state `ept::unmap` leaves, whatever its ASID names. -/
theorem fl4FinaliseCap_s2frame_runX {R : CapRights} {sz : VMPageSize} {dev final : Bool} :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.ext (.stage2FrameCap p R sz dev (some (asid, va))))) final σ =
      ({((Cap.nullCap, Cap.nullCap), extUnmapPageStX σ .stage2 sz asid va p)}, False) := by
  rw [fl4FinaliseCap_s2frameA, nd_bind_oneD (extUnmapPage_runX .stage2 sz asid va p σ)]
  all_goals rfl

/-- **The final cap of a mapped page table in an FL4 root**: the single outcome `(nullCap, nullCap)` at the
state `unmap_table` / `unmap_page_table` leaves. -/
theorem fl4FinaliseCap_pt_runX {k : ExtRootKind} (hk : asidRootKind σ asid = some k) (hk1 : k ≠ .stage1) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) true σ =
      ({((Cap.nullCap, Cap.nullCap), extUnmapTableStX σ k asid va p)}, False) := by
  rw [fl4FinaliseCap_pt_extA (extKindOfAsid_someA hk hk1), nd_bind_oneD (extUnmapTable_runX k asid va p σ)]
  all_goals rfl

/-- **The three-way split of a mapped plain frame's finalisation** (ExtVsA gen 3): a high window goes to the Ext
unmap, a Stage-2 root to nothing, an l4v root or no root to l4v's `unmap_page`. -/
theorem fl4FinaliseCap_frame_splitX {R : CapRights} {sz : VMPageSize} {dev final : Bool} :
    (∃ r, vspaceForAsid asid σ = some r ∧ rootKindAt σ r = .high ∧
        fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap p R sz dev (some (asid, va)))) final σ =
          ({((Cap.nullCap, Cap.nullCap), extUnmapPageStX σ .high sz asid va p)}, False)) ∨
      (∃ r, vspaceForAsid asid σ = some r ∧ rootKindAt σ r = .stage2 ∧
        fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap p R sz dev (some (asid, va)))) final σ =
          ({((Cap.nullCap, Cap.nullCap), σ)}, False)) ∨
      (asidRootKind σ asid = none ∨ asidRootKind σ asid = some .stage1) ∧
        fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap p R sz dev (some (asid, va)))) final σ = (do
          unmapPage sz asid va p
          return (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ := by
  cases h : asidRootKind σ asid with
  | none => exact Or.inr (Or.inr ⟨Or.inl rfl, fl4FinaliseCap_frame_l4vA (extKindOfAsid_noneA (Or.inl h))⟩)
  | some k =>
    obtain ⟨r, hv, hk⟩ := asidRootKind_someX h
    cases k with
    | stage1 => exact Or.inr (Or.inr ⟨Or.inr rfl, fl4FinaliseCap_frame_l4vA (extKindOfAsid_noneA (Or.inr h))⟩)
    | stage2 => exact Or.inr (Or.inl ⟨r, hv, hk, fl4FinaliseCap_frame_s2X h⟩)
    | high => exact Or.inl ⟨r, hv, hk, fl4FinaliseCap_frame_runX h⟩

/-- **The three-way split of a final mapped page table's finalisation.** -/
theorem fl4FinaliseCap_pt_splitX :
    (∃ k r, vspaceForAsid asid σ = some r ∧ rootKindAt σ r = k ∧ k ≠ .stage1 ∧
        fl4FinaliseCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) true σ =
          ({((Cap.nullCap, Cap.nullCap), extUnmapTableStX σ k asid va p)}, False)) ∨
      (asidRootKind σ asid = none ∨ asidRootKind σ asid = some .stage1) ∧
        fl4FinaliseCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) true σ = (do
          unmapPageTable asid va p
          return (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ := by
  cases h : asidRootKind σ asid with
  | none => exact Or.inr ⟨Or.inl rfl, fl4FinaliseCap_pt_l4vA (extKindOfAsid_noneA (Or.inl h))⟩
  | some k =>
    by_cases hk1 : k = .stage1
    · subst hk1
      exact Or.inr ⟨Or.inr rfl, fl4FinaliseCap_pt_l4vA (extKindOfAsid_noneA (Or.inr h))⟩
    · obtain ⟨r, hv, hk⟩ := asidRootKind_someX h
      exact Or.inl ⟨k, r, hv, hk, hk1, fl4FinaliseCap_pt_runX h hk1⟩

end dispatch

end

end Fl4ProofsA64.P3
