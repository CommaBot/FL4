/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c2 part 1): **`BufAt` from the deletion inputs** (contract §5: no new
premise).

* **`BufAt.ofS1a`**: QueueSignal's `BufAt` at `U := Ub` (the deletion inputs' user frame words): the user words by
  `DelIn.vty`'s `usr`; every thread's IPC buffer by MdbXferQ's `lookup_bufKC` (its 1024 bytes are words of an `OS`
  slot's non-device frame, `BufCw`) and `DelIn.fu` (`FrUb`: those words are in `Ub`).

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aCBudget

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

/-- **`BufAt` from the deletion inputs** (module docstring). -/
theorem BufAt.ofS1a {K : capability.Cap → Prop} {Ty : S → Prop} {s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (B : SysL st H Cs OS ia ie s) : BufAt st H.tcbs Cs H H.frame H.scs H.scBits Ub s := by
  refine ⟨I.vty.usr, fun y hy => WP.spec_mono (lookup_bufKC B I.del.heap
    (by rw [sbA_slotIdx]; exact I.ts y hy 2#u64 (by simp)) (B.ipc y hy)) fun b hb hb0 i hi => ?_⟩
  obtain ⟨⟨h1024, ptr0, z, hp0, hl0, hu0, -⟩, -, hcw⟩ := hb hb0
  have hfit := I.del.heap.fits ptr0 _ hp0
  simp only [HKind.bits] at hfit
  have hm : (core.num.U64.wrapping_mul i 8#u64).val = i.val * 8 := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  have hv : (wa b (core.num.U64.wrapping_mul i 8#u64)).val = b.val + i.val * 8 := by
    rw [wadd_val (by rw [hm]; omega), hm]
  obtain ⟨y', hy', ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := hcw _ (by rw [hv]; omega)
    (by rw [hv]; omega)
  exact I.fu y' hy' ptr size rights x1 x2 x3 x4 hc bits hbits _ (by unfold Aligned; rw [hv]; omega) h1 h2

end Fl4ProofsA64.P1.W7.R.ST
