import Fl4ProofsA64.P1.S1aActClose
import Fl4ProofsA64.P1.S1aActRecvS2W31
import Fl4ProofsA64.P1.S1aEntryW20S2Top

/-!
P1 (aarch64, Wave 32 slot 4): **the `CnCpArm` send / call entries are instantiated at `S2`** (clears `[V?]` for `CnCpArm`).

* **`s2_cnCpArm`**: `CnCpArm` holds at `S2` for `cptr = 2` (the root CNode cap, the Copy message with its extra cap; the lookups are those of `s2_snDecC`).
* **`s2_sendC_pre`**: the per-run premise of `S1aEntryOK.sendC` / `callC` (`S1aPre` over `S1aCapArm (NtfnArm ∨ CnCpArm)`): the prefix `s2_prefix` and the `CAP` register `2`.
* **`s2_sendC_closed`**: at the entry state `S2` the `NBSend`, `Send` and `Call` syscalls each end in `S1aExitState` (via `S1aEntryState.entry`), using `S1aEntryOK.sendC` / `callC`
  with the `CnCpArm` disjunct. The `NtfnArm` disjunct is not witnessed (`S2` has no Notification).

Premises: [P] `Wit2.OpaqueWA`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt sl uw
local notation "RT" => (bwv RTb)
local notation "SL2" => (bwv (RRb + 64))

/-- **`CnCpArm` at `S2`** (module docstring). -/
theorem s2_cnCpArm (U : WitUw uw) : CnCpArm bst S2 2#u64 := by
  refine ⟨{ slot := SL2, bits_left := 0#u64 }, bwv RRb, 13#u64, 51#u64, 0#u64, bwv IPb,
    { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 }, witExtra,
    ?_, ?_, ?_, ?_, ?_, Or.inl (by simp [fl4_abi.label.CNodeCopy])⟩
  · rw [curW2, wit_lookupSlot (cptr := 2#u64) (by simp) (slot := SL2) (by rw [sl2v]; simp)]
  · change obj.Slot.cap bst SL2 S2 = _
    rw [capA_eq, sl2_cap]
  · rw [curW2]; exact wit_msgInfo
  · rw [curW2]; exact wit_ipcBuffer
  · rw [curW2]; exact wit_extraCaps U

/-- **The per-run premise of `S1aEntryOK.sendC` / `callC` at `S2`** (module docstring). -/
theorem s2_sendC_pre (O : Wit2.OpaqueWA) (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    S1aPre bst AR1 S2 a (S1aCapArm bst fun s c => NtfnArm bst s c ∨ CnCpArm bst s c) := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.copy) (r := r) (mt := mt) (sl := sl) (uw := uw)
    O hsl hr a ha
  refine hp (fun s2 a2 => S1aCapArm bst (fun s c => NtfnArm bst s c ∨ CnCpArm bst s c) s2 a2) ?_
  intro cptr h
  rw [s2_cap_two (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at h
  have e := ok_inj_ff h
  subst e
  exact Or.inr (s2_cnCpArm U)

set_option maxHeartbeats 16000000 in
/-- **`NBSend`, `Send` and `Call` of the CNode Copy from `S2` end in an exit state** (module docstring). -/
theorem s2_sendC_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      (∀ number : Std.I64, (number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨
          number = fl4_abi.syscall.SysCall) →
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a number false ⦃ _ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) := by
  obtain ⟨sl, uw, hsl, U⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, 0#u64, sl, uw, a, E, ?_⟩
  have nvm : bL.mem (witS r wNow 0#u64 sl uw) (stA (bL.curW (witS r wNow 0#u64 sl uw))) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, s2_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre := s2_sendC_pre (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O U hsl hr a ha
  intro number hn
  rcases hn with rfl | rfl | rfl
  · exact S1aEntryState.entry Wit2.ar1_total E
      (S1aEntryOK.sendC (blk := false) (Or.inr ⟨rfl, rfl⟩) nvm hpre)
  · exact S1aEntryState.entry Wit2.ar1_total E
      (S1aEntryOK.sendC (blk := true) (Or.inl ⟨rfl, rfl⟩) nvm hpre)
  · exact S1aEntryState.entry Wit2.ar1_total E (S1aEntryOK.callC nvm hpre)

end

end Fl4ProofsA64.P3.Wit
