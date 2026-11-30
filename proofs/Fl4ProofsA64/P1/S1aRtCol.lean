/-
P1 (aarch64, A64-S1A gen 8): **S1a column facts at a creation's end over the grown slot set `OS1 ∪ NewSl …`**
(Architect ruling for gen 8, item 4, the end-level part; MdbGrowN's R2 slot set, which MdbRtBlk's
`untyped.decode.blkI` and a64's `ArmQIV` tops return).

S1aRetype's `UtEnd.slotPlaced`, S1aKsGlob's `untyped.decode.slotKs` and S1aEpoch's `UtEnd.vcCapH` are stated at the
kept slots `OS1`. Here they are extended by the new slots `NewSl dev nt us aligned win` (the seven slots of a new
TCB, the `2^us` slots of a new CNode, MdbGrowN):

* **`newSl_in`**: a new slot lies inside its new object's window `[b_j, b_j + 2^z)` (`bj_facts`; for a TCB
  `z = 12`, `zA_1`; for a CNode `z = us + 5`).
* **`UtEnd.slotPlacedN`**: `SlotPlaced H' (OS1 ∪ NewSl …)`. A kept slot by `UtEnd.slotPlaced`. A new slot is
  32-aligned because the base is aligned to `2^z` (**`hza`**, MdbUtV's `UtArgs.zalA` at the decode), and it lies in
  the new object `H' b_j = newKind …` (`UtEnd.hn`), which is a `tcb` (slots below 224) or an `other (us + 5)`.
* **`UtEnd.slotKsN`**: `SlotKs (OS1 ∪ NewSl …) kb`. A new slot lies in the source's region (`CrtA.pa` / `aw`),
  which is off the block (`hks`, as for S1aRetype's `UtEnd.heapKsOff`).
* **`UtEnd.vcCapHN`**: S1aEpoch's `UtEnd.vcCapH` with `VcCap` grown by the null new slots (MdbGrowN's
  `CapInv.growN`, `UtEnd.freshN`), over the one set `VcKeptR H Vc lo hi ∪ NewVc …`.

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aEpoch
import Fl4ProofsA64.P1.S1aRetype
import Fl4ProofsA64.P1.S1aKsGlob
import Fl4ProofsA64.P1.MdbGrowN
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
  {lo hi : Nat}

/-- **A new slot lies inside its new object** (module docstring). -/
theorem newSl_in (X : UtX H H1 lo hi us) (hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64) {y : U64}
    (hy : y ∈ NewSl dev nt us aligned win) :
    dev = false ∧ ∃ j, j < win.val ∧ ∃ i : Nat, ((nt.val = 1 ∧ i < 7) ∨ (nt.val = 4 ∧ i < 2 ^ us.val)) ∧
      y.val = aligned.val + j * 2 ^ (zA nt.val us).val + 32 * i ∧
      (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤
        aligned.val + win.val * 2 ^ (zA nt.val us).val ∧
      y.val + 32 ≤ aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val := by
  obtain ⟨hd, j, hj, i, hi, hyv⟩ := hy
  obtain ⟨hv, hle⟩ := bj_facts hj hfit
  refine ⟨hd, j, hj, i, hi, by rw [hyv, hv], hv, by rw [← hv]; exact hle, ?_⟩
  rw [hyv, hv]
  rcases hi with ⟨h1, hi⟩ | ⟨h4, hi⟩
  · have hz : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
    rw [hz, show (2 : Nat) ^ 12 = 4096 by norm_num]; omega
  · have hz : (zA nt.val us).val = us.val + 5 := by
      rw [h4]; simp [zA, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; have := X.us64; omega
    have hP : 2 ^ (us.val + 5) = 2 ^ us.val * 32 := by rw [pow_add]; norm_num
    rw [hz, hP]
    have : (i + 1) * 32 ≤ 2 ^ us.val * 32 := Nat.mul_le_mul_right _ hi
    omega

/-- **`SlotPlaced` over the grown slot set** (module docstring). -/
theorem UtEnd.slotPlacedN (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (X : UtX H H1 lo hi us) (hza : dev = false → aligned.val % 2 ^ (zA nt.val us).val = 0) (h : SlotPlaced H OS) :
    SlotPlaced H' (OS1 ∪ NewSl dev nt us aligned win) := by
  rintro y (hy | hy)
  · exact U.slotPlaced X h y hy
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  obtain ⟨hd, j, hj, i, hi, hyv, hv, -, h32⟩ := newSl_in X hfit hy
  have ha := hza hd
  rcases hi with ⟨h1, hi⟩ | ⟨h4, hi⟩
  · have hz : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
    have hq := U.hn hd j hj .tcb (by rw [h1]; simp [newKind])
    rw [hz, show (2 : Nat) ^ 12 = 4096 by norm_num] at hyv hv h32 ha
    refine ⟨by omega, _, _, hq, ?_, ?_, fun _ => ?_, Or.inl rfl⟩ <;> (try simp only [HKind.bits, Nat.reducePow]) <;>
      omega
  · have hz : (zA nt.val us).val = us.val + 5 := by
      rw [h4]; simp [zA, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; have := X.us64; omega
    have hq := U.hn hd j hj (.other (us.val + 5)) (by rw [h4]; simp [newKind])
    have hP : 2 ^ (us.val + 5) = 2 ^ us.val * 32 := by rw [pow_add]; norm_num
    rw [hz, hP] at hyv hv h32 ha
    have d1 : 32 ∣ aligned.val := Nat.dvd_trans (Dvd.intro_left (2 ^ us.val) rfl) (Nat.dvd_of_mod_eq_zero ha)
    have d2 : 32 ∣ j * (2 ^ us.val * 32) := Dvd.intro_left (j * 2 ^ us.val) (by ring)
    have d3 : 32 ∣ y.val := by
      rw [hyv]; exact Nat.dvd_add (Nat.dvd_add d1 d2) (Dvd.intro i rfl)
    refine ⟨Nat.mod_eq_zero_of_dvd d3, _, _, hq, ?_, ?_, ?_, ?_⟩
    · rw [hv, hyv]; omega
    · simp only [HKind.bits]; rw [hv, hP]; omega
    · intro e; exact absurd e (by simp)
    · exact Or.inr ⟨_, rfl⟩

/-- **`SlotKs` over the grown slot set** (module docstring). -/
theorem UtEnd.slotKsN {kb : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hks : dev = false → kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ kb.val) (h : SlotKs OS kb) :
    SlotKs (OS1 ∪ NewSl dev nt us aligned win) kb := by
  rintro y (hy | hy)
  · exact h y (U.os y hy)
  have hpa := U.A.pa
  have haw := U.A.aw
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans haw U.A.pf
  obtain ⟨hd, j, hj, i, -, hyv, -, hle, h32⟩ := newSl_in X hfit hy
  have hk := hks hd
  constructor <;> omega

/-- **`VcCap ∧ VcH` over one set and the grown slot set** (module docstring). -/
theorem UtEnd.vcCapHN {U0 Ac Vc : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {fi : U64} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    (C : VcCap st Vc OS s0) (hV : VcH H Vc) :
    VcCap st (VcKeptR H Vc lo hi ∪ NewVc nt aligned us win) (OS1 ∪ NewSl dev nt us aligned win) s' ∧
      VcH H' (VcKeptR H Vc lo hi ∪ NewVc nt aligned us win) := by
  have hk : (L.ksb s').val + 788736 ≤ 2 ^ 64 := by rw [U.E.fr.1.trans U.w1.1]; exact B.ly.ksw
  obtain ⟨c, v⟩ := UtEnd.vcCapH D P B hcap U X hW hR C hV
  exact ⟨CapInv.growN (P := VcCapP _) c (VcCapP.null _) (U.freshN X hk), v⟩

end ends

end ST
end R
end W7

end

end Fl4ProofsA64.P1
