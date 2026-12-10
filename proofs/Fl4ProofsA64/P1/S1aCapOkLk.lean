/-
P1 (aarch64, W23 S5): **`CapOK` of a cap read from an `OS` slot, with no residual premise** (`DecRest.cap`).

`CapOK` (QueueInvAll) = `CapTyped ∧ (Thread p → p ∈ T) ∧ (SC p → p ∈ Scs ∧ p ≠ 0 ∧ scTcbA p ≠ idleW)`. Its first two clauses are `SlotTy`'s
`CapTy` (`DelCapOK`); the SC clause's first two conjuncts are `SysL.sc` (`ScCapP`), and **`scTcbA p ≠ idleW` follows from `BlkOK`'s `TSc`
and `SysL.ci`**: if `scTcbA p = idleW` then (`idleW ≠ 0`, `idleT` and `A64Layout.h0`) `TSc` gives `scA idleW = p`, so `p` is the idle thread's SC `Is`,
and `IdP idleW Is` forbids a cap `.SchedContext Is _`.
* **`CapOK.ofSlot`**: `x ∈ OS`, `SlotTy`, `SysL`, `BlkOK`, `obj.Slot.cap st x s = ok c` ⇒ `CapOK … s c`.
Named premises: none. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryChain
import Fl4ProofsA64.P1.MdbDfM

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS Ac : Set U64} {ia ie : Nat}

/-- **`CapOK` of a cap read from an `OS` slot** (module docstring). -/
theorem CapOK.ofSlot {s : S} {x : U64} (hx : x ∈ OS)
    (hT : SlotTy st H.tcbs H.omega H.frame H H.replies H.ntfns OS s) (B : SysL st H Cs OS ia ie s)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c) :
    CapOK st H.tcbs H.replies H.scs H.ntfns H s c := by
  have hd : capability.Cap.decode (L.mem s x) (L.mem s (wa x 8#u64)) = ok c := by
    rw [← DPF.slot_cap_dec]; exact hc
  have hcA : capA st s x = c := by
    have h := capA_eq (st := st) s x
    rw [hc] at h; exact (okinj h).symm
  obtain ⟨⟨hty, -, -, -, -, hth⟩, -⟩ := (hT x hx).1 c hd
  refine ⟨hty, hth, fun p b e => ?_⟩
  have hsc := B.sc x hx
  rw [hcA] at hsc
  obtain ⟨hp, hp0⟩ := hsc p b e
  refine ⟨hp, hp0, fun hi => ?_⟩
  have hI0 : L.idleW s ≠ 0#u64 :=
    ne0_of_heap B.ly.h0 (hB.1.choose_spec.choose_spec.idleT)
  have h0' : L.mem s (scTcbA p) ≠ 0#u64 := by rw [hi]; exact hI0
  have ht : L.mem s (scA (L.mem s (scTcbA p))) = p := hB.2.2.1.2.2.tsc p hp hp0 h0'
  rw [hi] at ht
  have hid := B.ci x hx
  rw [hcA, e] at hid
  exact hid.2.1 b (by rw [ht])

end Fl4ProofsA64.P1.W7.R.ST
