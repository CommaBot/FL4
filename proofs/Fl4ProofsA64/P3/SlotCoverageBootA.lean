/-
P3 (AArch64): boot producers for converse CSpace coverage.
The proof uses only the slot-bearing objects of the two boot heaps.
-/
import Fl4ProofsA64.P3.SlotCoverageA
import Fl4ProofsA64.P3.JBootW1SA

open Aeneas Aeneas.Std

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST.BootWit

private theorem bootSlotHeapCovA_at {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc)
    (hK : BootKsA kb ib nc) {p : ObjRef} {o : KernelObject}
    (h : bootKA kb ib nc now mt p = some o) :
    (∀ r cs, o = .cnode r cs → bootThA kb ib nc (fl4Ptr p) = some (.cnode r)) ∧
      (∀ x, o = .tcb x → bootThA kb ib nc (fl4Ptr p) = some .tcb) := by
  classical
  unfold bootKA at h
  split_ifs at h with h0 ht hsc hirq
  · cases h
    exact ⟨by intros; contradiction, by intros; contradiction⟩
  · obtain ⟨c, hc, rfl⟩ := ht
    cases h
    refine ⟨by intros; contradiction, fun _ _ => ?_⟩
    rw [fl4Ptr_specPtr, bootThA, if_pos ⟨c, hc, rfl⟩]
  · cases h
    exact ⟨by intros; contradiction, by intros; contradiction⟩
  · obtain ⟨q, hq, rfl⟩ := hirq
    cases h
    refine ⟨fun _ _ he => ?_, by intros; contradiction⟩
    cases he
    rw [fl4Ptr_specPtr, bootThA, if_neg (irqN_notT hL hK hq), if_pos hq]

theorem boot_slotHeapCovA {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) :
    SlotHeapCovA (bootThA kb ib nc) (bootSA kb ib nc now mt) where
  cnode _ r cs hk _ := (bootSlotHeapCovA_at hL hK hk).1 r cs rfl
  tcb _ x hk := (bootSlotHeapCovA_at hL hK hk).2 x rfl

private theorem w1SlotHeapCovA_at {kb ib now mt sl : U64} {nc : Nat} (hL : BootLayA ib nc)
    (hK : BootKsA kb ib nc) {p : ObjRef} {o : KernelObject}
    (h : w1KA kb ib nc now mt sl p = some o) :
    (∀ r cs, o = .cnode r cs → w1ThA kb ib nc (fl4Ptr p) = some (.cnode r)) ∧
      (∀ x, o = .tcb x → w1ThA kb ib nc (fl4Ptr p) = some .tcb) := by
  classical
  unfold w1KA at h
  split_ifs at h with hrr hrt hsc hpool htable hframe
  · cases h
    refine ⟨fun _ _ he => ?_, by intros; contradiction⟩
    cases he
    have hp : fl4Ptr p = bwv RRb := UScalar.eq_of_val_eq (hrr.trans vRR.symm)
    rw [hp]
    exact w1ThA_rr
  · cases h
    refine ⟨by intros; contradiction, fun _ _ => ?_⟩
    have hp : fl4Ptr p = bwv RTb := UScalar.eq_of_val_eq (hrt.trans vRT.symm)
    rw [hp]
    exact w1ThA_rt
  · cases h
    exact ⟨by intros; contradiction, by intros; contradiction⟩
  · cases h
    exact ⟨by intros; contradiction, by intros; contradiction⟩
  · cases h
    exact ⟨by intros; contradiction, by intros; contradiction⟩
  · cases h
    exact ⟨by intros; contradiction, by intros; contradiction⟩
  · rw [w1ThA, if_neg (fun e => hrr (congrArg UScalar.val e |>.trans vRR)),
      if_neg (fun e => hrt (congrArg UScalar.val e |>.trans vRT)),
      if_neg (fun e => hframe (Or.inr (Or.inl ((congrArg UScalar.val e).trans vIP))))]
    exact bootSlotHeapCovA_at hL hK h

theorem w1_slotHeapCovA {kb ib now mt sl : U64} {nc : Nat} (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) :
    SlotHeapCovA (w1ThA kb ib nc) (w1SA kb ib nc now mt sl) where
  cnode _ r cs hk _ := (w1SlotHeapCovA_at hL hK hk).1 r cs rfl
  tcb _ x hk := (w1SlotHeapCovA_at hL hK hk).2 x rfl

end Fl4ProofsA64.P3
