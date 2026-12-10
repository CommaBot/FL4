/-
P4 (DESIGN.md §9), A2, AArch64: **`kernelEntryUnknown_integrityA` is not vacuous** (`wit_unknown_integrityA`): at `w1`, the boot
state with the root thread running, an out-of-range, non-special system-call number (`-21`) with the thread's `TRAP_SYSCALLS`
flag clear (its flags word is zero): `unknown_syscall_fault` with the bit-cast number. Every binder holds, for the two-label
policy `wsAag` (the subject owns the root thread's class and does not control the bystander).

**Coverage.** The `FAULT_IP` write is the identity at `w1` (`wit_faultIP_id`), so the existing witness records apply
(`wit_entryIn`, `wit_hCharge`, `wit_budget_id`). The root thread's fault handler is `Null`, so this exercises **only the
no-handler path** (as `AcWitFaultE1`); the trapped-thread branch (`X8` number) is not witnessed (the root thread does not trap
system calls).

Named premises: [P] `OpaqueWA`; the witness parameters (`sl`, `r`, the clock). No [W], no hooks. New module.
-/
import Fl4ProofsA64.P4.AcEntryUnknownS3b
import Fl4ProofsA64.P4.AcWitFaultE1

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock witTm)

noncomputable section

variable {r mt sl : U64} {uw : U64 → U64}
local notation "S1" => witS r wNow mt sl uw
local notation "σ1" => witSA wNow mt sl uw
set_option quotPrecheck false in
local notation "pol" => wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread

/-- The witness's unknown syscall number: below the API range and none of the debug / `SetTLSBase` / `VMEnter` numbers. -/
abbrev witUnkNum : I64 := (-21)#i64

/-- **`kRuns` of the unknown-syscall event at `w1`**. -/
theorem wit_unk_kRuns : kRuns bst S1 (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum)) := by
  have ct : sched.cur_thread bst S1 = ok (bwv RTb) := by rw [cur_thread_ok, curW2]
  have hset : obj.Tcb.set_reg bst (bwv RTb) S1 layout.reg.FAULT_IP
      (core.num.U64.wrapping_sub (bL.mem S1 (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64) =
      ok (bL.wr S1 (Endp.regA (bwv RTb) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (bL.mem S1 (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64)) := by
    obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := bst) S1 (bwv RTb)
      layout.reg.FAULT_IP (core.num.U64.wrapping_sub (bL.mem S1 (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64))
    rw [hq, e]
  have fid : bL.wr S1 (Endp.regA (bwv RTb) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem S1 (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64) = S1 := by
    have := wit_faultIP_id (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rwa [curW2] at this
  have hf : bL.mem S1 (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 := by
    have v : (core.num.U64.wrapping_add (bwv RTb) 3456#u64).val = (bwv RTb).val + 3456 := by
      rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
    have := wit_rtWords (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 3456 (by norm_num)
      (by norm_num) v
    rw [this]; simp [witRtW, rtW]
  refine ⟨bwv RTb, _, S1, 0#u64, ct, tcb_reg_eqA _ _ _, hset.trans (by rw [fid]), ?_, Or.inr ⟨?_, ct, ?_, rfl, ?_⟩⟩
  · rw [flags_ok, hf]
  · first | simp | (apply UScalar.eq_of_val_eq; simp)
  · left; simp [witUnkNum, fl4_abi.syscall.SYSCALL_MIN]
  · simp [witUnkNum, fl4_abi.syscall.SysDebugPutChar, fl4_abi.syscall.SysDebugDumpScheduler,
      fl4_abi.syscall.SysDebugHalt, fl4_abi.syscall.SysDebugSnapshot, fl4_abi.syscall.SysDebugCapIdentify,
      fl4_abi.syscall.SysDebugNameThread, fl4_abi.syscall.SysDebugGetThreadAffinity,
      fl4_abi.syscall.SysDebugSendIPI, fl4_abi.syscall.SysSetTLSBase, fl4_abi.syscall.SysVMEnter]

/-- **`kernelEntryUnknown_integrityA` at `w1`** (module docstring: the no-handler path only). -/
theorem wit_unknown_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (σ1).machineState) :
    (pol).PolicyWf ∧ PasRefined pol σ1 ∧ ((pol).subject, Auth.control, true) ∉ (pol).policy ∧
    kCodeA bst AR1 S1 a (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum)) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity pol σ1 τ ∧ PasRefined pol τ)
        (kOpA (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum)) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 S1 a (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum))))) σ1 out ⦄ := by
  have fid : faultIpWrA bst S1 = S1 := by
    have := wit_faultIP_id (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [curW2] at this
    show bL.wr S1 (Endp.regA (bL.curW S1) layout.reg.FAULT_IP) _ = S1
    rw [curW2]; exact this
  have hz : bL.mem S1 (tTflA (bwv RTb)) = 0#u64 := by
    have v : (core.num.U64.wrapping_add (bwv RTb) 3456#u64).val = (bwv RTb).val + 3456 := by
      rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
    have := wit_rtWords (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 3456 (by norm_num)
      (by norm_num) v
    unfold tTflA
    rw [this]; simp [witRtW, rtW]
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  refine kernelEntryUnknown_integrityA Wit2.ar1_plat (Wit2.ar1_faultEnv O witZA (wit_hCs O)) witUnkNum _
    wit_unk_kRuns (wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha) (wit_hCharge (c0 := .copy) O hsl a)
    (fun Q Rl sb ab τ τPC pc eb bs J => ?_)
    Wit2.witArchSwOf (Wit2.ar1_finPlat O) (tm := witTm)
    (fun _ _ _ hb _ B => Wit.RE.finishAt_ofBody O Wit2.witArchSwOf (wit_hCs O) hb B)
    trivial trivial trivial O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _) (show (20 : Nat) ≤ 64 by decide)
  have eτ : τPC = σ1 := by
    have := pc.symm.trans wit_pc
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst this))).2
  subst eτ
  rw [fid] at eb
  obtain ⟨a1, eb1, -⟩ := wit_budget_id (c0 := .copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  have ee := ok_inj_ff (eb.symm.trans eb1)
  have hsb : sb = S1 := congrArg (fun p => p.2.1) ee
  subst hsb
  have hcap := wit_faultCap (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  refine JSyscallA.deliverFaultA Wit2.ar1_plat (Wit2.ar1_faultEnv O { witZA with Q := Q, R := Rl } (wit_hCs O)) J
    (usrFault_unkA (bL.curW S1) _) (fun rbo x => Or.inr ?_) (Or.inl ⟨hcap, faultNull_spec J rfl hcap⟩)
  rw [faultWords_tflA J.sr.core.tcbs J.sr.curT, curW2, hz]
  first | simp | (apply UScalar.eq_of_val_eq; simp)

end

end Fl4ProofsA64.P4
