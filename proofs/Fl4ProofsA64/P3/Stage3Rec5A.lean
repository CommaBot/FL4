/-
P3 (aarch64, record edit #5): **keeping the record's slot-cap fields** (`zwf`, `fhOK`) across a step that keeps the
caps of every typed slot.
-/
import Fl4ProofsA64.P3.CnodeDelInvA
import Fl4ProofsA64.P3.FinKeepA
import Fl4ProofsA64.P1.MdbEptS
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A TCB's fault-handler slot, as `slotIdx` and as the spec names it. -/
theorem slotIdx_fhA (t : U64) :
    slotIdx t layout.tcb.SLOT_FAULT_HANDLER = slotAddrA (specPtr t) (BitVec.ofNat 64 3) := by
  rw [slotAddrA_sp]
  apply UScalar.eq_of_val_eq
  have e : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  rw [slotIdx_valm t _ (by rw [e]; omega), e]
  show _ = (t.bv + BitVec.ofNat 64 3 * 32#64).toNat
  rw [BitVec.toNat_add, show (BitVec.ofNat 64 3 * 32#64).toNat = 96 by decide]
  rfl

theorem isSlot_fhA {th : TypedHeapA} {t : U64} (h : th t = some .tcb) :
    IsSlotA th (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) :=
  ⟨t, Or.inr ⟨h, 3, by unfold tcbSlotsA; omega, slotIdx_fhA t⟩⟩

theorem DelInvA.keepW {th : TypedHeapA} {s s' : S} (h : DelInvA st th s)
    (e : ∀ y, IsSlotA th y → capA st s' y = capA st s y) : DelInvA st th s' :=
  fun y hy p zt n hc => h y hy p zt n (by rw [← e y hy]; exact hc)

end

end Fl4ProofsA64.P3
