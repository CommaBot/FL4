/-
P3 (aarch64, A64-P4 `tcbcfg`, CP3): **the actual Configure program after its decode**.

* **`tcbConfigure_selectedA`**: an accepted Configure (three extra slots, the buffer derived, both roots derived) is
  `tcb::thread_control_caps` with flags `SPACE | IPC_BUFFER` at the restarted state.
* **`tcbCaps_cfg_{pre0,pre1,bufOk,bufErr}A`**: that call's outcomes from the results of its installs (slot 0 CSpace
  root, slot 1 VSpace root) and of `install_buffer`.

New module; no premise.
-/
import Fl4ProofsA64.P3.Stage3TcbSetSpaceSelA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s sR : S} {a : A} {t cs vs bs cdata vdata baddr : U64} {ctx : tcb.Ctx} {ccap vcap : capability.Cap}
  {sel : capability.Cap × obj.Slot}

theorem tcbConfigure_selectedA
    (hSt : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he0 : tcb.extra_with_length ctx 0#usize 3#u64 = ok (.Ok cs))
    (he1 : tcb.extra_with_length ctx 1#usize 3#u64 = ok (.Ok vs))
    (he2 : tcb.extra_with_length ctx 2#usize 3#u64 = ok (.Ok bs))
    (hcd : tcb.arg st s ctx 0#u64 = ok cdata) (hvd : tcb.arg st s ctx 1#u64 = ok vdata)
    (hba : tcb.arg st s ctx 2#u64 = ok baddr)
    (hbuf : tcb.derive_for_buffer st s baddr bs = ok (.Ok sel))
    (hRoots : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (ccap, vcap)))
    (hRestart : tcb.restart_caller st s = ok sR) :
    tcb.decode st ar s a fl4_abi.label.TCBConfigure t ctx =
      tcb.thread_control_caps st ar sR a t ctx.slot (capability.Cap.Null, 0#u64) (capability.Cap.Null, 0#u64)
        (ccap, cs) (vcap, vs) baddr sel (tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) := by
  rw [tcbConfigure_programA hSt]
  simp only [tcb.decode_configure, he0, he1, he2, hcd, hvd, hba, hbuf, hRoots, hRestart, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ite_true, lift]
  rfl

theorem tcbFlagsCfgA :
    (((tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) &&& tcb.UPDATE_FAULT) != 0#u64) = false ∧
    (((tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) &&& tcb.UPDATE_TIMEOUT) != 0#u64) = false ∧
    (((tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) &&& tcb.UPDATE_SPACE) != 0#u64) = true ∧
    (((tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) &&& tcb.UPDATE_IPC_BUFFER) != 0#u64) = true := by
  rw [tcb.UPDATE_SPACE, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_IPC_BUFFER]
  decide

variable {slot : obj.Slot} {c0 c1 : capability.Cap} {src0 src1 : obj.Slot} {target : obj.Tcb}
  {s4 s6 s9 : S} {a2 a3 a5 : A} {bufCap : capability.Cap × obj.Slot}

/-- The slot-0 install is preempted. -/
theorem tcbCaps_cfg_pre0A
    (h0 : tcb.install_tcb_cap st ar sR a target slot layout.tcb.SLOT_CTABLE c0 src0 = ok (.Err .Preempted, s4, a2)) :
    tcb.thread_control_caps st ar sR a target slot (capability.Cap.Null, 0#u64) (capability.Cap.Null, 0#u64)
      (c0, src0) (c1, src1) baddr bufCap (tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) = ok (.Err .Preempted, s4, a2) := by
  obtain ⟨f3, f4, f0, f5⟩ := tcbFlagsCfgA
  simp [tcb.thread_control_caps, lift, f3, f4, f0, f5, h0,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- The slot-1 install is preempted. -/
theorem tcbCaps_cfg_pre1A
    (h0 : tcb.install_tcb_cap st ar sR a target slot layout.tcb.SLOT_CTABLE c0 src0 = ok (.Ok (), s4, a2))
    (h1 : tcb.install_tcb_cap st ar s4 a2 target slot layout.tcb.SLOT_VTABLE c1 src1 = ok (.Err .Preempted, s6, a3)) :
    tcb.thread_control_caps st ar sR a target slot (capability.Cap.Null, 0#u64) (capability.Cap.Null, 0#u64)
      (c0, src0) (c1, src1) baddr bufCap (tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) = ok (.Err .Preempted, s6, a3) := by
  obtain ⟨f3, f4, f0, f5⟩ := tcbFlagsCfgA
  simp [tcb.thread_control_caps, lift, f3, f4, f0, f5, h0, h1,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- Both root installs succeed and `install_buffer` returns `r` (`Ok` or `Preempted`). -/
theorem tcbCaps_cfg_bufA {r : core.result.Result Unit error.Exc}
    (h0 : tcb.install_tcb_cap st ar sR a target slot layout.tcb.SLOT_CTABLE c0 src0 = ok (.Ok (), s4, a2))
    (h1 : tcb.install_tcb_cap st ar s4 a2 target slot layout.tcb.SLOT_VTABLE c1 src1 = ok (.Ok (), s6, a3))
    (hb : tcb.install_buffer st ar s6 a3 target slot baddr bufCap = ok (r, s9, a5)) :
    tcb.thread_control_caps st ar sR a target slot (capability.Cap.Null, 0#u64) (capability.Cap.Null, 0#u64)
      (c0, src0) (c1, src1) baddr bufCap (tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) = ok (r, s9, a5) := by
  obtain ⟨f3, f4, f0, f5⟩ := tcbFlagsCfgA
  rcases r with u | e
  · cases u
    simp [tcb.thread_control_caps, lift, f3, f4, f0, f5, h0, h1, hb,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · simp [tcb.thread_control_caps, lift, f3, f4, f0, f5, h0, h1, hb,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

end

end

end Fl4ProofsA64.P3
