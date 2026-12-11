import Fl4ProofsA64.P3.S1aMainRun3Closed
import Fl4ProofsA64.P3.S1aMainStep3Y2

/-!
P3 (aarch64, W36 slot 4): **the slot facts of `Main8` at the exit of step 3** (`main_y3_slots`): root slot 53 is the Untyped after the TCB retype,
root slot 1002 is free, slot 2 of the new TCB is empty. Slot 1002 is the boot's null cap: no earlier step names it, and step 3's write set `W3`
holds, of the words of that slot, none (`W3Geo.num_of_W3`; the old CDT successor of slot 53 is a slot of `w1OS`, so its `PREV` word is at `16 mod 32`).
Premises: those of `main_run_3`. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "wa" => core.num.U64.wrapping_add
local notation "SL53" => (bwv (RRb + 32 * 53))
local notation "SL1000" => (bwv (RRb + 32 * 1000))

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

/-- **Slots 53, 1002 and the new TCB's slot 2 at the exit of step 3** (module docstring). -/
theorem main_y3_slots (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) {Re bits : U64 → Nat} {n : U64} {a : WA}
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState)
    {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS} {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS}
    {a' a1 a2 : WA} {y2 : BS} {a4 : WA} {g3 : S1aG BS} {y3 : BS} {a5 : WA} {q3 : BS} {H3 : Heap} {a6 a7 : WA}
    (M : MainRun3Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7) :
    capA bst y3 (mainSlot (bwv RRb) 53#u64) = .Untyped (bwv UTb) 20#u64 8192#u64 false ∧
    capA bst y3 (mainSlot (bwv RRb) 1002#u64) = .Null ∧
    capA bst y3 (slotIdx TT 2#u64) = .Null := by
  obtain ⟨P, post, -, -, inv, -⟩ := M
  obtain ⟨⟨-, -, hwr, -, hp3⟩, -, -, -⟩ := post
  have vT := vTT
  have vUT : (bwv UTb).val = UTb := bwv_val (by norm_num)
  have slot53 : capA bst y3 (mainSlot (bwv RRb) 53#u64) = .Untyped (bwv UTb) 20#u64 8192#u64 false := by
    have e : core.num.U64.wrapping_sub (wa TT 4096#u64) (bwv UTb) = 8192#u64 := by
      apply UScalar.eq_of_val_eq
      have e4 : (4096#u64 : U64).val = 4096 := by simp
      rw [core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_add_val_eq, vT, vUT, e4]
      simp [U64.size_def, U64.numBits]
    have h := hp3.src
    rw [e] at h
    exact h
  have slot2 : capA bst y3 (slotIdx TT 2#u64) = .Null := capA_null_mem inv.tSlot2.1
  refine ⟨slot53, ?_, slot2⟩
  have v1002 : (1002#u64 : U64).val = 1002 := by simp
  have vs : (mainSlot (bwv RRb) 1002#u64).val = RRb + 32 * 1002 := by
    rw [mainSlot_val (by rw [vRR, v1002]; norm_num) (by rw [v1002]; omega), vRR, v1002]
  have mS : mainSlot (bwv RRb) 1002#u64 ∈ w1OS KB IB 1 := Or.inr ⟨1002, by norm_num, vs⟩
  have v8 : (wa (mainSlot (bwv RRb) 1002#u64) 8#u64).val = RRb + 32 * 1002 + 8 := by
    have e8 : (8#u64 : U64).val = 8 := by simp
    rw [waV (by rw [vs, e8]; norm_num), vs, e8]
  -- the boot's null cap, at `y2`
  have c2 : capA bst y2 (mainSlot (bwv RRb) 1002#u64) = .Null := by
    obtain ⟨-, -, -, keep⟩ := main_step3_y2_all O OU U hsl hr ha P
    have n53 : mainSlot (bwv RRb) 1002#u64 ≠ SL53 := fun h => by
      have := congrArg UScalar.val h
      rw [vs, bwv_val (n := RRb + 32 * 53) (by norm_num)] at this
      omega
    have n1000 : mainSlot (bwv RRb) 1002#u64 ≠ SL1000 := fun h => by
      have := congrArg UScalar.val h
      rw [vs, bwv_val (n := RRb + 32 * 1000) (by norm_num)] at this
      omega
    rw [keep _ mS n1000 n53,
      capS2_rs (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (i := 1002) (by norm_num) vs]
    exact (capOf_null 1 1002).2 (capOf_big (by norm_num))
  have hSPos := (main_step3_y2_all O OU U hsl hr ha P).2.2.1.os
  -- the user step before the Retype
  obtain ⟨P1, -, hk2, hc2, htcbs⟩ := P
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hOS, -, -, -, -, -⟩ := P1
  have hT : TcbAddr RT := tcbAddr_lit vRT (by norm_num) (by norm_num) (by norm_num)
  have wU : WritesIn bst y2 (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (UsrAW tcbBl tcbRl RT) := usr_writes hT tcb_bl_al tcb_rl_lt y2
  have kA : OSKeep bst g'.OS y2 (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) :=
    OSKeep.ofApart hSPos wU (fun b hb z hz => by
      rw [hOS] at hz
      exact usrAW_osApart tcb_bl_page tcb_rl_lt hb hz)
  have hk4 : bL.ksb (usrS4 RT y2 tcbBl tcbRl) = KB := by
    have : bL.ksb (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) = bL.ksb (usrS4 RT y2 tcbBl tcbRl) := LawfulStore.ksb_wr ..
    exact this.symm.trans (wU.1.trans hk2)
  have hc4 : bL.cpu (usrS4 RT y2 tcbBl tcbRl) = 0#u64 := by
    have : bL.cpu (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) = bL.cpu (usrS4 RT y2 tcbBl tcbRl) := LawfulStore.cpu_wr ..
    exact this.symm.trans (wU.2.1.trans hc2)
  have G := W3Geo.of_post3 (t := TT) (sl := sl) rfl rfl rfl hp3 (by simp) hk4 hc4
  -- a word at `0` or `8 mod 32` of slot 1002 is not written by the Retype
  have off : ∀ b : U64, (b.val = RRb + 32 * 1002 ∨ b.val = RRb + 32 * 1002 + 8) →
      ¬ W3 (usrS4 RT y2 tcbBl tcbRl) RT (bwv RRb) TT mainCf g'.H b := by
    intro b hb h
    by_cases hx : ∃ nx : U64, nx ≠ 0#u64 ∧
        nx = nxA bst (bL.wr (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (stA RT) sched.TS_RESTART) (tcbSrc (bwv RRb) mainCf) ∧
        b = wa nx 16#u64
    · obtain ⟨nx, h0, he, e⟩ := hx
      have hm : nx ∈ w1OS KB IB 1 := by
        rw [← hOS, he]
        exact hp3.nxOS (he ▸ h0)
      have e16 : (16#u64 : U64).val = 16 := by simp
      have hib := ibv
      have hkb := kbv
      have ev := congrArg UScalar.val e
      rcases w1OS_val lay1 hm with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩
      all_goals
        rw [waL nx _ 16 e16 (by omega)] at ev
        omega
    · have n := G.num_of_W3 (H := g'.H) (fun u hu => htcbs u hu) h hx
      change W3Num TT b at n
      unfold W3Num at n
      omega
  have mw : ∀ b : U64, Aligned b → (b.val = RRb + 32 * 1002 ∨ b.val = RRb + 32 * 1002 + 8) →
      bL.mem y3 b = bL.mem (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) b := fun b ab hb => hwr.mem_eq ab (off b hb)
  have c3 : capA bst y3 (mainSlot (bwv RRb) 1002#u64) = capA bst (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (mainSlot (bwv RRb) 1002#u64) := by
    unfold capA
    rw [mw _ (by unfold Aligned; rw [vs]) (Or.inl vs), mw _ (by unfold Aligned; rw [v8]) (Or.inr v8)]
  rw [c3, kA.capA (by rw [hOS]; exact mS), c2]

end

end Fl4ProofsA64.P3.Wit
