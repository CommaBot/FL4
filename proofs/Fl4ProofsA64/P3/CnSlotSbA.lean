/-
P3 (AArch64, merge line, D8 step 5 (iii)): **a CNode slot is not a TCB slot**, in particular not any TCB's IPC-buffer
cap slot (`sbWordA t`).

* `cnSlot_ne_tcbSlotA`: the address of a CNode slot of the typed heap (`sl.1 = specPtr p`, `th p` a CNode of
  `sl.2.length` bits, what `cspace` lookups return, `P3/LookupA`) differs from the address of every TCB slot of `th`
  (`PlaceA` disjointness via `cslotAddrA_inj`).
* `cnSlot_ne_sbA`: the IPC-buffer slot case (`bufSlot_eqA`), the shape the slot-writing arms need
  (`∀ t ∈ Z.T, sbWordA t ≠ cslotAddrA cte`, with `JAtZA.thT`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.EmptyA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.Stage3Rec5A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64

/-- **A CNode slot of `th` is at no TCB slot's address** (module docstring). -/
theorem cnSlot_ne_tcbSlotA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {sl : CslotPtr} {p : U64}
    (e1 : sl.1 = specPtr p) (hc : th p = some (.cnode sl.2.length)) {t : U64} (ht : th t = some .tcb)
    {i : Nat} (hi : i < tcbSlotsA) : cslotAddrA (specPtr t, tcbCnodeIndex i) ≠ cslotAddrA sl := by
  intro e
  have hA : AbsSlotA th (specPtr t, tcbCnodeIndex i) := ⟨t, rfl, Or.inr ⟨ht, i, hi, rfl⟩⟩
  have hB : AbsSlotA th sl := ⟨p, e1, Or.inl hc⟩
  have e2 := cslotAddrA_inj hP hA hB e
  have e3 : specPtr t = specPtr p := by rw [← e1, ← e2]
  rw [specPtr_inj e3, hc] at ht
  cases ht

/-- **A CNode slot of `th` is no TCB's IPC-buffer cap slot** (module docstring). -/
theorem cnSlot_ne_sbA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {sl : CslotPtr} {p : U64}
    (e1 : sl.1 = specPtr p) (hc : th p = some (.cnode sl.2.length)) {t : U64} (ht : th t = some .tcb) :
    sbWordA t ≠ cslotAddrA sl := by
  have ea : cslotAddrA (specPtr t, tcbCnodeIndex 2) = sbWordA t := by
    unfold cslotAddrA
    rw [ofBl_tcbIdx 2 (by omega)]
    exact Endp.bufSlot_eqA t
  rw [← ea]
  exact cnSlot_ne_tcbSlotA hP e1 hc ht (i := 2) (by unfold tcbSlotsA; omega)

/-- **A CNode slot of `th` is no TCB's fault-handler slot.** -/
theorem cnSlot_ne_fhA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {sl : CslotPtr} {p : U64}
    (e1 : sl.1 = specPtr p) (hc : th p = some (.cnode sl.2.length)) {t : U64} (ht : th t = some .tcb) :
    slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ cslotAddrA sl := by
  have ea : cslotAddrA (specPtr t, tcbCnodeIndex 3) =
      slotIdx t layout.tcb.SLOT_FAULT_HANDLER := by
    unfold cslotAddrA
    rw [ofBl_tcbIdx 3 (by omega)]
    exact (slotIdx_fhA t).symm
  rw [← ea]
  exact cnSlot_ne_tcbSlotA hP e1 hc ht (i := 3) (by unfold tcbSlotsA; omega)

/-- **A CNode slot of `th` is no TCB's timeout-handler slot.** -/
theorem cnSlot_ne_tmoA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {sl : CslotPtr} {p : U64}
    (e1 : sl.1 = specPtr p) (hc : th p = some (.cnode sl.2.length)) {t : U64} (ht : th t = some .tcb) :
    slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER ≠ cslotAddrA sl := by
  have ea : cslotAddrA (specPtr t, tcbCnodeIndex 4) =
      slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER := by
    unfold cslotAddrA
    rw [ofBl_tcbIdx 4 (by omega)]
    exact (slotIdx_tmoA t).symm
  rw [← ea]
  exact cnSlot_ne_tcbSlotA hP e1 hc ht (i := 4) (by unfold tcbSlotsA; omega)

end Fl4ProofsA64.P3
