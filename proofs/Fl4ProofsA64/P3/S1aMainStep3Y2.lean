import Fl4ProofsA64.P3.S1aMainOldY2Run
import Fl4ProofsA64.P3.S1aActUtPostSc
import Fl4ProofsA64.P3.S1aMainOsApart
import Fl4ProofsA64.P3.S1aMainRun3

/-!
P3 (aarch64, Wave 36 slot 1): **the slot facts at `y2`** (the exit of step 2) that the assembly of step 3 (`main_run_3`) takes: root slot `53` is still the RAM Untyped with free index `128`, root slot `1001` is still empty, and `SysPlace` holds over `g'` at `y2` for step 3's extra cap and source slot.

`main_step3_nx`: the CDT successor of slot `53` at `y2` (`TcbGeom.nxOk`'s shape). `main_step3_y2_all` carries both proofs' common facts.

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

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

set_option maxHeartbeats 16000000 in
/-- The facts of `main_step3_y2` and the caps of the other `w1OS` slots at `y2`. -/
theorem main_step3_y2_all (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) {Re bits : U64 → Nat} {n : U64} {a : WA}
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState)
    {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS} {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS}
    {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    (P : MainOldY2Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4) :
    capA bst y2 SL53 = .Untyped (bwv UTb) 20#u64 128#u64 false ∧
    capA bst y2 SL1001 = .Null ∧
    SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS y2 (rcExtra (tcbExt (bwv RRb) mainCf)) SL53 ∧
    ∀ x ∈ w1OS KB IB 1, x ≠ SL1000 → x ≠ SL53 → capA bst y2 x = capA bst SU x := by
  obtain ⟨P1, -, hk2, -, -⟩ := P
  obtain ⟨-, -, -, -, absent, hker, -, -, hframe, -, -, -, -, -, -, e, -, -, hPl, hOS, hres, -, -, -, ⟨Ac, Ub, D, -⟩,
    -, -, -, -, -, -, -, -, -, -, -, W1, W2, -⟩ := P1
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
  refine ⟨(keep _ m53).trans hcap, ?_, ?_, fun x hx h1 h2 => (keep x hx).trans (other x hx h1 h2)⟩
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
  obtain ⟨h1, h2, h3, -⟩ := main_step3_y2_all O OU U hsl hr ha P
  exact ⟨h1, h2, h3⟩

/-- A `BS` slot whose first word reads `0` holds the null cap. -/
theorem capA_null_mem {s : BS} {x : U64} (h : bL.mem s x = 0#u64) : capA bst s x = .Null := by
  have e := (CapRt.decode_eq 0#u64 (bL.mem s (wa x 8#u64))).symm.trans (decode_zero _)
  show CapRt.decodeF (bL.mem s x).bv (bL.mem s (wa x 8#u64)).bv = _
  rw [h]; exact okinj e

set_option maxHeartbeats 4000000 in
/-- **The CDT successor of slot `53` at `y2`** is `0`, a root CNode slot or a slot of a TCB of `g'.H` (`TcbGeom.nxOk` at `y2`), and if nonzero a slot of `g'.OS`: it is a slot of `g'.OS` with a non-null cap, and the IRQ node's slots are null. -/
theorem main_step3_nx (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) {Re bits : U64 → Nat} {n : U64} {a : WA}
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState)
    {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS} {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS}
    {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    (P : MainOldY2Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4) :
    (nxA bst y2 SL53 = 0#u64 ∨
      ((bwv RRb).val ≤ (nxA bst y2 SL53).val ∧ (nxA bst y2 SL53).val + 32 ≤ (bwv RRb).val + 2 ^ 18) ∨
      ∃ (u : U64) (i : Nat), g'.H u = some .tcb ∧ i < 7 ∧ (nxA bst y2 SL53).val = u.val + 32 * i) ∧
    (nxA bst y2 SL53 ≠ 0#u64 → nxA bst y2 SL53 ∈ g'.OS) := by
  obtain ⟨h53, -, -, hkeep⟩ := main_step3_y2_all O OU U hsl hr ha P
  obtain ⟨P1, -, -, -, -⟩ := P
  obtain ⟨-, -, -, -, absent, -, -, -, hframe, -, -, -, -, -, -, -, -, -, hPl, hOS, -, -, -, exit2, -⟩ := P1
  have absent' : (HK) (bwv UTb) = none := absent
  have inH : ∀ t : U64, (HK) t = some .tcb → g'.H t = some .tcb := fun t ht => by
    rw [hframe t (fun e => by rw [e, absent'] at ht; cases ht)]; exact ht
  have hOk : OSOK g'.H.tcbs g'.H.omega g'.H.frame (w1OS KB IB 1) := by rw [← hOS]; exact (hPl rfl).os
  have m53 : SL53 ∈ w1OS KB IB 1 := Or.inr ⟨53, by norm_num, bwv_val (n := RRb + 32 * 53) (by omega)⟩
  obtain ⟨-, hSE, -⟩ := exit2
  have A : StA bst g'.H g'.OS y2 := hSE.1.sys.stz.1
  rw [hOS] at A
  obtain ⟨G, -, hM, -, -, -, -, -⟩ := A.1
  have h53G : SL53 ∈ G.flatten := (hM.members _).2 ⟨m53, by rw [h53]; simp⟩
  have mem : nxA bst y2 SL53 ≠ 0#u64 → nxA bst y2 SL53 ∈ w1OS KB IB 1 ∧ capA bst y2 (nxA bst y2 SL53) ≠ .Null :=
    fun h0 => (hM.members _).1 ((hM.lkF hOk.nz).nxm _ h53G h0)
  refine ⟨?_, fun h0 => by rw [hOS]; exact (mem h0).1⟩
  by_cases h0 : nxA bst y2 SL53 = 0#u64
  · exact Or.inl h0
  refine Or.inr ?_
  have hn := mem h0
  generalize nxA bst y2 SL53 = z at hn ⊢
  obtain ⟨hz, hnn⟩ := hn
  rcases w1OS_val lay1 hz with ⟨t, c, i, hid, -, -, hi, -, ev⟩ | ⟨i, hi, -, ev⟩ | ⟨i, hi, ev⟩ | ⟨j, hj, ej, ev⟩
  · refine Or.inr ⟨t, i.val, inH t ?_, hi, by omega⟩
    have h1 : w1H KB IB 1 t = some .tcb := w1_idleT lay1 hid
    have h2 : t ∉ ({bwv KTb} : Set U64) := fun e => by
      rw [Set.mem_singleton_iff] at e
      obtain ⟨c, hc, ec⟩ := hid
      have c0 : c = 0 := by omega
      rw [c0, e, bwv_val (n := KTb) (by decide)] at ec
      revert ec
      first | decide | (simp; done) | (norm_num; done)
    exact (Heap.add_of_not (H := w1H KB IB 1) (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12) h2).trans h1
  · have hr : (HK) (bwv RTb) = some .tcb := by
      obtain ⟨a'', y'', -, R, -⟩ := ut_postSc (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr a ha
      exact R.inT
    exact Or.inr ⟨bwv RTb, i.val, inH _ hr, hi, by rw [bwv_val (n := RTb) (by decide)]; omega⟩
  · refine Or.inl ?_
    rw [vRR]
    omega
  · exfalso
    have kw := lay1.w0.kbw
    have n1 : z ≠ SL1000 := fun e => by
      rw [e, bwv_val (n := RRb + 32 * 1000) (by omega), kbv] at ev
      omega
    have n2 : z ≠ SL53 := fun e => by
      rw [e, bwv_val (n := RRb + 32 * 53) (by omega), kbv] at ev
      omega
    refine hnn ((hkeep z hz n1 n2).trans (capA_null_mem ?_))
    have e1 : bL.mem SU z = bL.mem (w1S KB IB 1 r wNow mt sl uw) z := by
      refine ks_keep (Or.inl ?_)
      rw [ev, kbv]; omega
    have e2 : bL.mem (w1S KB IB 1 r wNow mt sl uw) z = bL.mem (bootS KB IB 1 r wNow mt) z := by
      refine BS.of_m_congr _ (fun _ => ?_)
      exact w1M_ksOld lay1 (o := 43232 + 32 * j.val) (by omega) (ev.trans (Nat.add_assoc _ _ _)) (by omega) (by omega) (by omega)
    rw [e1, e2, bootS_mem lay1.w0]
    exact bootM_irqZ lay1.w0 (o := 43232 + 32 * j.val) (by omega) (by omega) (ev.trans (Nat.add_assoc _ _ _))

end

end Fl4ProofsA64.P3.Wit
