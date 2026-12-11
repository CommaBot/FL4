import Fl4ProofsA64.P1.QueueSignal
import Fl4ProofsA64.P3.S1aCfgSys

/-!
P3 (aarch64, W36 slot 2): **the queue bundle `BlkOK` passes the entry prefix** (seam 6→7 of the four-entry main-line run).

* **`blk_rcPre`**: `BlkOK` at a state holds after the prefix writes the current thread's `FAULT_IP`. Unlike
  `obj.Tcb.set_reg.blkF` it needs no notification (`n ∈ Nt`), since it drops the `DonCore` conjunct.
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

theorem blk_rcPre {T Cs Ω : Set U64} {H : Heap} {Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {y : BS}
    (h : BlkOK bst T Cs Ω H Sg Rp Scs Nt Z Ac y) {c : U64} (ht : c ∈ T) (hT : TcbAddr c) :
    BlkOK bst T Cs Ω H Sg Rp Scs Nt Z Ac (rcPre y c) := by
  have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
  have e : Endp.regA c layout.reg.FAULT_IP = core.num.U64.wrapping_add c 528#u64 := by
    apply UScalar.eq_of_val_eq
    have := hT.fits
    have h528 : (528#u64 : U64).val = 528 := rfl
    have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
    rw [Endp.regA_val hT (by omega), core.num.U64.wrapping_add_val_eq, h34, h528, hs, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have h528 : (528#u64 : U64).val = 528 := rfl
  unfold rcPre
  rw [e]
  exact (reg_all h0 hB hX hS hSg ht (K := 528#u64) (by omega) (by omega)).1

end Fl4ProofsA64.P3
