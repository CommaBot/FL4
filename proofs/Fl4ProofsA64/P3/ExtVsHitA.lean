/-
P3 (aarch64, A64-P3 ExtVsA gen 2): **after an Ext unmap's hit the frame is no longer mapped** — `extMappedEntry`
(FL4's `mapped_entry` in a Stage-2 VSpace or an `ArmHighVSpace`) is `none` in the state `extUnmapPage` leaves.
Spec-only (`Fl4SpecA64/Ext/Stage2`), at `Z = Unit`; the plug-in of the handoff's "after the hit
`extMappedEntry` is `none`" step (ExtVsSpec gen 1 next step 4, ExtVsA gen 1 next step 4).

* `slot_injX`: two aligned slots of the same normal `PageTable` with the same `pt_index` are the same slot
  (l4v `table_base` / `table_index` determine an aligned PTE pointer).
* **`read_write_neX`**: storing at a real slot (`ExtSlotOkX`) leaves every *other* slot's entry unchanged — the
  slot-level frame of `extSlotWriteX` (ExtVsSpec gen 1 had only the object-level `read_write_otherX` and the
  same-root `read_write_root_neX`).
* **`extWalkN_clearX`**: FL4's walk (`extWalkN`) is unchanged by a state that changes only the slot the walk stops at,
  if that slot held no table descriptor and holds none afterwards. No acyclicity invariant is needed: a slot the
  walk passes through holds a table descriptor, so it is not the stopping slot, which holds a page descriptor.
* **`extMappedEntry_clearX`**: clearing the slot `extMappedEntry` found leaves `extMappedEntry` `none` (same root,
  frame, size, address); **`extUnmapPage_unmappedX`**: in the state `extUnmapPage` leaves (`extUnmapPageStX`, hit or
  miss), the frame is not mapped at the address in the ASID's root of that kind.

No named premise ([J] / [P] / [W]: none). New module; no `Fl4SpecA64` edit, no `VsRelA` / `JAtZA` / `JEntA` edit.
-/
import Fl4ProofsA64.P3.ExtVsRelA

namespace Fl4ProofsA64.P3

noncomputable section
open Classical

/-- **Aligned slots of one normal table are determined by their index** (module docstring). -/
theorem slot_injX {p q : Fl4SpecA64.ObjRef} (hp : Fl4SpecA64.isAligned p Fl4SpecA64.pteBits)
    (hq : Fl4SpecA64.isAligned q Fl4SpecA64.pteBits)
    (hb : Fl4SpecA64.tableBase .normalPtT q = Fl4SpecA64.tableBase .normalPtT p)
    (hi : (Fl4SpecA64.ucast Fl4SpecA64.ptIndexLen (Fl4SpecA64.tableIndex .normalPtT q) : Fl4SpecA64.PtIndex) =
      Fl4SpecA64.ucast Fl4SpecA64.ptIndexLen (Fl4SpecA64.tableIndex .normalPtT p)) : q = p := by
  have e1 : (q &&& ~~~(Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT) : BitVec 64)) =
      p &&& ~~~(Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT) : BitVec 64) := hb
  rw [ptBits12] at e1
  have e1' := congrArg BitVec.toNat e1
  rw [BitVec.toNat_and, BitVec.toNat_and, notMask12_toNatA,
    show (18446744073709547520 : Nat) = 2 ^ 64 - 1 - (2 ^ 12 - 1) from rfl,
    nat_and_hiA _ 12 q.isLt (by omega), nat_and_hiA _ 12 p.isLt (by omega)] at e1'
  have e2 : (BitVec.setWidth 9 ((q &&& (Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT) : BitVec 64)) >>>
      Fl4SpecA64.pteBits)).toNat = (BitVec.setWidth 9 ((p &&& (Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT) :
      BitVec 64)) >>> Fl4SpecA64.pteBits)).toNat := congrArg BitVec.toNat hi
  rw [ptBits12, pteBits3, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_and, mask12_toNatA,
    show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at e2
  unfold Fl4SpecA64.isAligned at hp hq
  rw [pteBits3] at hp hq
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb2⟩ := hq
  apply BitVec.eq_of_toNat_eq
  simp only [Nat.reducePow] at e1' e2 ha hb2
  omega

/-- **Storing at a real slot leaves every other slot's entry unchanged** (module docstring). -/
theorem read_write_neX {σ : Fl4SpecA64.State Unit} {sl sl' : Fl4SpecA64.ExtSlot} (h : ExtSlotOkX σ sl)
    (hne : sl' ≠ sl) (pte : Fl4SpecA64.PTE) :
    Fl4SpecA64.ExtSlot.read (extSlotWriteX σ sl pte) sl' = Fl4SpecA64.ExtSlot.read σ sl' := by
  by_cases ho : extSlotObjX sl' = extSlotObjX sl
  swap
  · exact read_write_otherX ho
  cases sl with
  | root r i =>
    obtain ⟨o, hro⟩ := h
    cases sl' with
    | root r' j =>
      have e : r' = r := ho
      subst e
      exact read_write_root_neX hro (fun e => hne (by rw [e])) pte
    | pt q =>
      have e : Fl4SpecA64.tableBase .normalPtT q = r := ho
      have hk := extObjAt_someX.1 hro
      have hk' : (extSlotWriteX σ (.root r i) pte).kheap r = some (.archObj (.ext (o.setEntry i pte))) := by
        show extSlotKhX σ (.root r i) pte r = _
        simp [extSlotKhX, hro]
      rw [read_pt_invX (fun ⟨f, hf⟩ => by rw [e, hk'] at hf; cases hf),
        read_pt_invX (fun ⟨f, hf⟩ => by rw [e, hk] at hf; cases hf)]
  | pt p =>
    obtain ⟨ha, f, hk⟩ := h
    cases sl' with
    | root r' j =>
      have e : r' = Fl4SpecA64.tableBase .normalPtT p := ho
      subst e
      have n1 : Fl4SpecA64.extObjAt σ (Fl4SpecA64.tableBase .normalPtT p) = none := by
        unfold Fl4SpecA64.extObjAt; rw [hk] <;> rfl
      have n2 : Fl4SpecA64.extObjAt (extSlotWriteX σ (.pt p) pte) (Fl4SpecA64.tableBase .normalPtT p) = none := by
        unfold Fl4SpecA64.extObjAt; rw [kheap_write_ptX hk pte] <;> rfl
      rw [read_root_eqX, read_root_eqX, n1, n2]
    | pt q =>
      have hb : Fl4SpecA64.tableBase .normalPtT q = Fl4SpecA64.tableBase .normalPtT p := ho
      rw [read_write_ptX hk hb, read_pt_eqX (by rw [hb]; exact hk)]
      by_cases hq : Fl4SpecA64.isAligned q Fl4SpecA64.pteBits
      · rw [if_pos hq, if_pos hq]
        exact Function.update_of_ne (fun e => hne (by rw [slot_injX ha hq hb e])) _ _
      · rw [if_neg hq, if_neg hq]

/-- A page descriptor is no table descriptor. -/
theorem pg_notTabX {e : Fl4SpecA64.PTE} (h : e.isPagePTE = true) : e.isPageTablePTE = false := by
  cases e <;> simp_all [Fl4SpecA64.PTE.isPagePTE, Fl4SpecA64.PTE.isPageTablePTE]

/-- **The walk survives a change at its stopping slot** (module docstring). -/
theorem extWalkN_clearX {σ σ' : Fl4SpecA64.State Unit} (va : Fl4SpecA64.Word) (n : Nat) (p : Fl4SpecA64.ExtPos)
    (hW : (Fl4SpecA64.ExtSlot.read σ (Fl4SpecA64.extWalkN σ va n p).slot).isPageTablePTE = false)
    (hr : ∀ sl, sl ≠ (Fl4SpecA64.extWalkN σ va n p).slot →
      Fl4SpecA64.ExtSlot.read σ' sl = Fl4SpecA64.ExtSlot.read σ sl)
    (hc : Fl4SpecA64.extIsTable (Fl4SpecA64.ExtSlot.read σ' (Fl4SpecA64.extWalkN σ va n p).slot)
      (Fl4SpecA64.extWalkN σ va n p).shift = false) :
    Fl4SpecA64.extWalkN σ' va n p = Fl4SpecA64.extWalkN σ va n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases h : Fl4SpecA64.extIsTable (Fl4SpecA64.ExtSlot.read σ p.slot) p.shift = true
    · have hW' : Fl4SpecA64.extWalkN σ va (n + 1) p = Fl4SpecA64.extWalkN σ va n
          ⟨Fl4SpecA64.extNextSlot va (Fl4SpecA64.ExtSlot.read σ p.slot) p.shift, p.shift - 9⟩ := by
        rw [extWalkN_succX, if_pos h]
      rw [hW'] at hW hr hc
      have hne : p.slot ≠ (Fl4SpecA64.extWalkN σ va n
          ⟨Fl4SpecA64.extNextSlot va (Fl4SpecA64.ExtSlot.read σ p.slot) p.shift, p.shift - 9⟩).slot := fun e => by
        rw [← e, (extIsTable_iffX.1 h).2] at hW
        cases hW
      rw [extWalkN_succX σ' va n p, hr p.slot hne, if_pos h, hW']
      exact ih _ hW hr hc
    · have hW' : Fl4SpecA64.extWalkN σ va (n + 1) p = p := by rw [extWalkN_succX, if_neg h]
      rw [hW'] at hc
      rw [extWalkN_succX σ' va n p, if_neg (by rw [hc]; exact Bool.false_ne_true), hW']

/-- **Clearing the slot `mapped_entry` found unmaps the frame there** (module docstring). -/
theorem extMappedEntry_clearX {σ : Fl4SpecA64.State Unit} {k : Fl4SpecA64.ExtRootKind}
    {r p : Fl4SpecA64.ObjRef} {sz : Fl4SpecA64.VMPageSize} {va : Fl4SpecA64.Word} {pos : Fl4SpecA64.ExtPos}
    {pte : Fl4SpecA64.PTE} (h : Fl4SpecA64.extMappedEntry σ k r p sz va = some (pos, pte)) :
    Fl4SpecA64.extMappedEntry (extSlotWriteX σ pos.slot .invalidPTE) k r p sz va = none := by
  obtain ⟨hpos, hpte, -, hpg, -⟩ := extMappedEntry_someX h
  subst hpos hpte
  have hok : ExtSlotOkX σ (Fl4SpecA64.extLookupSlot σ k.geom r va).slot :=
    okOfReadX fun e => by rw [e] at hpg; cases hpg
  have hinv := read_write_invalidX hok
  have hwalk : Fl4SpecA64.extLookupSlot (extSlotWriteX σ (Fl4SpecA64.extLookupSlot σ k.geom r va).slot .invalidPTE)
      k.geom r va = Fl4SpecA64.extLookupSlot σ k.geom r va :=
    extWalkN_clearX va _ _ (pg_notTabX hpg) (fun sl hsl => read_write_neX hok hsl _)
      (by
        show Fl4SpecA64.extIsTable (Fl4SpecA64.ExtSlot.read _ (Fl4SpecA64.extLookupSlot σ k.geom r va).slot) _ = false
        rw [hinv]
        simp [Fl4SpecA64.extIsTable, Fl4SpecA64.PTE.isPageTablePTE])
  apply extMappedEntry_noneX
  rw [hwalk, hinv]
  simp [Fl4SpecA64.PTE.isPagePTE]

/-- **After `extUnmapPage` the frame is not mapped at the address** in the ASID's root of that kind (hit: the
cleared slot, `extMappedEntry_clearX`; miss: nothing changed and nothing was mapped), at an address the unmap
looks at (`extVaOk`: in a high window, `HIGH_L0_INDEX`; ExtVsA gen 3). -/
theorem extUnmapPage_unmappedX {σ : Fl4SpecA64.State Unit} {k : Fl4SpecA64.ExtRootKind} {sz : Fl4SpecA64.VMPageSize}
    {asid : Fl4SpecA64.Asid} {va : Fl4SpecA64.VSpaceRef} {p r : Fl4SpecA64.ObjRef} (hg : Fl4SpecA64.extVaOk k va)
    (hr : Fl4SpecA64.vspaceForAsid asid σ = some r) (hk : Fl4SpecA64.rootKindAt σ r = k) :
    Fl4SpecA64.extMappedEntry (extUnmapPageStX σ k sz asid va p) k r p sz va = none := by
  cases hm : Fl4SpecA64.extMappedEntry σ k r p sz va with
  | none =>
    rw [extUnmapPageStX_missX (fun _ r' hr' _ => by rw [hr] at hr'; cases hr'; exact hm)]
    exact hm
  | some x =>
    obtain ⟨pos, pte⟩ := x
    rw [extUnmapPageStX_hitX hg hr hk hm]
    exact extMappedEntry_clearX hm

end

end Fl4ProofsA64.P3
