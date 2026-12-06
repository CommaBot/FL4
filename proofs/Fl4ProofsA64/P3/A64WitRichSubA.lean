/-
P3 (aarch64, A64 P7, line `rich`, E7): **non-vacuity witness of `ARMPageDeriveSubframe` at the rich entry**
(`JSyscallA.frameDeriveSubA` instantiated at `rich_syscallA`).

The entry state is `richWS subMsg 1 …` (E10's `A64WitRichPostA`): the root thread, `TS_RUNNING`, with registers
`x2 = 0`, `x3 = 0`, `x4 = firstS 1`, `x5 = 0` (message words 0..3) and the user words (IPC buffer) `uw`, of which words
5 and 6 are the count and the mask. The source is root CNode slot `57 + 1` (`newC 4`, the `Large` frame cap on `FRn`),
the destination the root CNode, the window `[61, 63)`.

Part 1 (this file so far): the cap and message readings at the entry state, re-lifted from `A64WitSubA`'s `w1vR` ones.
No named premise beyond the platform `[P]` ones of `rich_syscallA`. New module.
-/
import Fl4ProofsA64.P3.A64WitRichPostA
import Fl4ProofsA64.P3.A64WitSubA
import Fl4ProofsA64.P3.Stage3T3ArmSubA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- **The message of the E7 witness**: `x0` the source cptr, `x2..x5` the message words 0..3 (`index = 0`, `x3 = 0`,
`first = 61`, `offset = 0`). -/
abbrev subMsg : WitMsg := ⟨58#u64, 0#u64, 0#u64, 0#u64, firstS 1, 0#u64, 0#u64⟩

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => richS KB IB 1 r now mt sl uw
local notation "S2" => richWS subMsg 1 r now mt sl uw
local notation "SW" => w1S KB IB 1 r now mt sl uw

/-- A root CNode slot word-pair reads the same after the witness's nine words. -/
theorem subS2_rr {j : Nat} (hj : j < 8192) : capA bst S2 (rsR j) = capA bst S1 (rsR j) := by
  have v := rsR_val hj
  rw [capA_w, capA_w]
  have h8 : (wa (rsR j) 8#u64).val = RRn + 32 * j + 8 := by rw [wa8 (by omega), v]
  show CapRt.decodeF (bL.mem S2 (rsR j)).bv (bL.mem S2 (wa (rsR j) 8#u64)).bv =
    CapRt.decodeF (bL.mem S1 (rsR j)).bv (bL.mem S1 (wa (rsR j) 8#u64)).bv
  rw [mem2 (b := rsR j) (by unfold WitW; omega), mem2 (b := wa (rsR j) 8#u64) (by unfold WitW; omega)]

/-- **A root slot off the new caps reads `w1`'s cap** (`capOf`). -/
theorem subS2_old {j : Nat} (hj : j < 8192) (h : j < 54 ∨ (61 ≤ j ∧ j < 63) ∨ 65 ≤ j) :
    capA bst S2 (rsR j) = capOf 1 j := by
  have v := rsR_val hj
  rw [subS2_rr hj]
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 (Or.inl (rsR_os hj)) with
    ⟨hx, e⟩ | ⟨k, hk, hv, -⟩ | ⟨hv, -⟩ | ⟨i, -, hv, -⟩ | ⟨hv, -⟩
  · rw [e]
    rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hx with
      e' | ⟨k, hk, hv, -, -⟩
    · rw [e']; exact cap_root lay1 hj v
    · rw [v] at hv; omega
  · rw [v] at hv; omega
  · rw [v] at hv; omega
  · rw [v] at hv; omega
  · rw [v] at hv; omega

theorem subS2_x0 : capA bst S2 (rsR 2) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
  rw [subS2_old (by omega) (by omega)]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

/-- The source slot: the `Large` frame cap on `FRn`. -/
theorem subS2_src :
    capA bst S2 (rsR (57 + 1)) = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 := by
  rw [subS2_rr (by omega)]
  have h4 := capR_newR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 (k := 4) (by omega)
  rw [show 53 + 1 + 4 = 57 + 1 from rfl] at h4
  rw [h4]
  simp [newC]

/-- The window's slots are `Null`. -/
theorem subS2_win {j : U64} (hj : j.val < 2) :
    capA bst S2 (slotIdx (bwv RRb) (wa (firstS 1) j)) = .Null := by
  have hf := firstS_val (nc := 1) (by omega)
  have hw : (wa (firstS 1) j).val = 61 + j.val := by
    rw [wa_val]; rw [hf]; exact Nat.mod_eq_of_lt (by omega)
  have vR : (bwv RRb : U64).val = RRb := bwv_val (by norm_num)
  have e : slotIdx (bwv RRb) (wa (firstS 1) j) = rsR (61 + j.val) := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_valS (by rw [hw, vR]; omega), hw, vR, rsR_val (by omega)]
  rw [e, subS2_old (by omega) (by omega)]
  unfold capOf
  rw [slotC_hi (by omega), tailC_big (by omega)]

end

end Fl4ProofsA64.P3.Wit.RP
