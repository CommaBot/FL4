import Fl4ProofsA64.P3.S1aMainOldY2Run
import Fl4ProofsA64.P3.S1aActUtPostSc
import Fl4ProofsA64.P3.S1aMainOsApart
import Fl4ProofsA64.P3.S1aMainRun3

/-!
P3 (aarch64, Wave 36 slot 1): **the slot facts at `y2`** (the exit of step 2) that the assembly of step 3 (`main_run_3`) takes: root slot `53` is still the RAM Untyped with free index `128`, root slot `1001` is still empty, and `SysPlace` holds over `g'` at `y2` for step 3's extra cap and source slot.

`main_step3_y2`: from `MainOldY2Post` (the post of `mainOld_y2`). The facts of the first entry come from `ut_postSc` (same entry, so the same exit state `s'`); the two write sets after it (the user step with the `FAULT_IP` word, then `SchedControl_ConfigureFlags`) miss every slot of `g'.OS`.

Premises: those of `mainOld_y2` ([P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`) and `MainOldY2Post`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "SL53" => (bwv (RRb + 32 * 53))
local notation "SL1000" => (bwv (RRb + 32 * 1000))
local notation "SL1001" => (bwv (RRb + 32 * 1001))
local notation "wa" => core.num.U64.wrapping_add

variable {r mt sl : U64} {uw : U64 → U64}

set_option maxHeartbeats 16000000 in
/-- **The slot facts at `y2`** (module docstring). -/
theorem main_step3_y2 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) {Re bits : U64 → Nat} {n : U64} {a : WA}
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState)
    {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS} {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS}
    {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    (P : MainOldY2Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4) :
    capA bst y2 SL53 = .Untyped (bwv UTb) 20#u64 128#u64 false ∧
    capA bst y2 SL1001 = .Null ∧
    SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS y2 (rcExtra (tcbExt (bwv RRb) mainCf)) SL53 := by
  obtain ⟨P1, -, hk2, -, -⟩ := P
  obtain ⟨-, -, -, -, absent, hker, -, -, hframe, -, -, -, -, -, -, e, -, -, hPl, hOS, hres, -, -, -, ⟨Ac, Ub, D, -⟩,
    -, -, -, -, -, -, -, -, -, -, -, W1, W2⟩ := P1
  -- the first entry is the one `ut_postSc` describes
  obtain ⟨a'', y, esys, R, -, -, -, -, -, -, other, -, -, ky, cy, -, hcap⟩ := ut_postSc (r := r) (mt := mt) (sl := sl) (uw := uw)
    O OU U hsl hr a ha
  have same := okinj (esys.symm.trans e)
  simp only [Prod.mk.injEq] at same
  obtain ⟨-, rfl, -⟩ := same
  have hPl' := hPl rfl
  have hOk : OSOK g'.H.tcbs g'.H.omega g'.H.frame (w1OS KB IB 1) := by rw [← hOS]; exact hPl'.os
  have hT : TcbAddr RT := R.taddr
  have hrt : g'.H RT = some .tcb := by
    rw [hframe _ (fun h => by
      have := congrArg UScalar.val h
      rw [bwv_val (n := RTb) (by decide), vUT] at this
      revert this; decide)]
    exact R.inT
  have m53 : SL53 ∈ w1OS KB IB 1 := Or.inr ⟨53, by norm_num, bwv_val (n := RRb + 32 * 53) (by omega)⟩
  have m1001 : SL1001 ∈ w1OS KB IB 1 := Or.inr ⟨1001, by norm_num, bwv_val (n := RRb + 32 * 1001) (by omega)⟩
  -- the second write set is off every slot
  have cw := cfg_writes (bud := 20#u64) (y := y) hT
  have kx : bL.ksb (rcPre (cfgS4 20#u64 y) RT) = KB := cw.1.symm.trans ky
  have cx : bL.cpu (rcPre (cfgS4 20#u64 y) RT) = 0#u64 := cw.2.1.symm.trans cy
  have k1 : OSKeep bst (w1OS KB IB 1) y (rcPre (cfgS4 20#u64 y) RT) := cfg_osKeep (bud := 20#u64) (y := y) hT hOk
  have hsp : SlotPlaced g'.H (w1OS KB IB 1) := by rw [← hOS]; exact D.ch.col.«case».slot
  have hks : HeapKsOff g'.H KB := by rw [← hk2]; exact D.ch.hks
  have k2 : OSKeep bst (w1OS KB IB 1) (rcPre (cfgS4 20#u64 y) RT) y2 := by
    refine OSKeep.ofApart hOk W2 (fun b hb z hz => ?_)
    rcases hb with (h | h) | h
    · have hv : (bwv UTb).val ≤ b.val ∧ b.val < (bwv UTb).val + 2 ^ 7 := by
        unfold Outside at h
        rw [vUT] at h ⊢
        norm_num at h ⊢
        omega
      exact os_apart_sc D.ch.del.heap hsp hker hv.1 hv.2 z hz
    · have v : b.val = (RT).val + 3328 := by rw [h, vStA hT]
      exact os_apart_tcb D.ch.del.heap hsp hrt (by omega) (by omega) z hz
    · have kw : (KB : U64).val + 788736 ≤ 2 ^ 64 := by rw [← hk2]; exact D.ch.sys.ly.ksw
      have hf : (bL.ksb (rcPre (cfgS4 20#u64 y) RT)).val + ksSizeA ≤ 2 ^ 64 := by rw [kx]; unfold ksSizeA; omega
      have hc : (bL.cpu (rcPre (cfgS4 20#u64 y) RT)).val < 128 := by rw [cx]; decide
      have nv : ∀ o : U64, o.val < 4288 → b = bL.nodeA (rcPre (cfgS4 20#u64 y) RT) o →
          (KB : U64).val + 223488 ≤ b.val ∧ b.val < (KB : U64).val + 772352 := fun o ho eb => by
        have hh := Fl4ProofsA64.P3.Sched.nodeAt_valSc hf hc ho
        rw [kx] at hh
        have hv : b.val = (KB : U64).val + 223488 + (bL.cpu (rcPre (cfgS4 20#u64 y) RT)).val * 4288 + o.val := by rw [eb]; exact hh
        omega
      unfold SchedResW at h
      rcases h with h | h | h | h | h <;>
        exact os_apart_node hks hsp (nv _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
          layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) h).1 (nv _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED,
          layout.node.REPROGRAM, layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) h).2 z hz
  have keep : ∀ x ∈ w1OS KB IB 1, capA bst y2 x = capA bst y x := fun x hx => (k2.capA hx).trans (k1.capA hx)
  refine ⟨(keep _ m53).trans hcap, ?_, ?_⟩
  · have n53 : SL1001 ≠ SL53 := fun h => by
      have := congrArg UScalar.val h
      rw [bwv_val (n := RRb + 32 * 1001) (by omega), bwv_val (n := RRb + 32 * 53) (by omega)] at this
      omega
    have n1000 : SL1001 ≠ SL1000 := fun h => by
      have := congrArg UScalar.val h
      rw [bwv_val (n := RRb + 32 * 1001) (by omega), bwv_val (n := RRb + 32 * 1000) (by omega)] at this
      omega
    rw [keep _ m1001, other _ m1001 n1000 n53,
      capS2_rs (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (i := 1001) (by norm_num)
        (by rw [bwv_val (n := RRb + 32 * 1001) (by omega)])]
    exact (capOf_null 1 1001).2 (capOf_big (by norm_num))
  · have P0 : SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS y witExtra SL53 := hPl'
    have k1' : OSKeep bst g'.OS y (rcPre (cfgS4 20#u64 y) RT) := by rw [hOS]; exact k1
    have k2' : OSKeep bst g'.OS (rcPre (cfgS4 20#u64 y) RT) y2 := by rw [hOS]; exact k2
    have P1' := SysPlace.keepO P0 k1' cw.1.symm
    have P2' := SysPlace.keepO P1' k2' W2.1
    have ex : rcExtra (tcbExt (bwv RRb) mainCf) = witExtra := by
      have e64 : tcbExt (bwv RRb) mainCf = bwv (RRb + 64) := by
        apply UScalar.eq_of_val_eq
        rw [bwv_val (n := RRb + 64) (by omega)]
        simp [tcbExt, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, vRR, U64.size_def, U64.numBits]
      unfold rcExtra witExtra
      rw [e64]
    rw [ex]
    exact P2'

end

end Fl4ProofsA64.P3.Wit
