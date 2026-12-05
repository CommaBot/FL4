/-
P3 (aarch64, A64-P4 `tcbcfg`, CP2): **the actual SetSpace program after its decode**.

* **`tcbSetSpace_selectedA`**: an accepted SetSpace (three extra slots, both roots derived, a valid fault handler) is
  `tcb::thread_control_caps` with flags `SPACE | FAULT` at the restarted state.
* **`tcbCaps_space_{ok,pre3,pre0,pre1}A`**: that call's four outcomes from the results of its three installs (slot 3 fault
  handler, slot 0 CSpace root, slot 1 VSpace root): all `Ok`, or the first preempted one.

New module; no premise.
-/
import Fl4ProofsA64.P3.Stage3TcbChainStartA
import Fl4ProofsA64.P3.TcbInvokeTimeoutA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

theorem let_pair_eqA {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) :
    (let (a, b) := (x, y); f a b) = f x y := rfl

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s sR : S} {a : A} {t fs cs vs cdata vdata : U64} {ctx : tcb.Ctx} {fh ccap vcap : capability.Cap}

theorem tcbSetSpace_selectedA
    (hSt : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he0 : tcb.extra_with_length ctx 0#usize 2#u64 = ok (.Ok fs))
    (he1 : tcb.extra_with_length ctx 1#usize 2#u64 = ok (.Ok cs))
    (he2 : tcb.extra_with_length ctx 2#usize 2#u64 = ok (.Ok vs))
    (hcd : tcb.arg st s ctx 0#u64 = ok cdata) (hvd : tcb.arg st s ctx 1#u64 = ok vdata)
    (hRoots : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (ccap, vcap)))
    (hCap : obj.Slot.cap st fs s = ok fh) (hValid : faults.valid_fault_handler fh = ok true)
    (hRestart : tcb.restart_caller st s = ok sR) :
    tcb.decode st ar s a fl4_abi.label.TCBSetSpace t ctx =
      tcb.thread_control_caps st ar sR a t ctx.slot (fh, fs) (capability.Cap.Null, 0#u64) (ccap, cs) (vcap, vs) 0#u64
        (capability.Cap.Null, 0#u64) (tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) := by
  rw [tcbSetSpace_programA hSt]
  simp only [tcb.decode_set_space, he0, he1, he2, hcd, hvd, hRoots, hCap, hValid, hRestart, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ite_true, lift]
  rfl

theorem tcbFlagsSpaceA :
    (((tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) &&& tcb.UPDATE_FAULT) != 0#u64) = true ∧
    (((tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) &&& tcb.UPDATE_TIMEOUT) != 0#u64) = false ∧
    (((tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) &&& tcb.UPDATE_SPACE) != 0#u64) = true ∧
    (((tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) &&& tcb.UPDATE_IPC_BUFFER) != 0#u64) = false := by
  rw [tcb.UPDATE_SPACE, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_IPC_BUFFER]
  decide

variable {slot : obj.Slot} {c3 c0 c1 : capability.Cap} {src3 src0 src1 : obj.Slot} {target : obj.Tcb}
  {s2 s4 s6 : S} {a1 a2 a3 : A}

/-- All three installs succeed. -/
theorem tcbCaps_space_okA
    (h3 : tcb.install_tcb_cap st ar sR a target slot layout.tcb.SLOT_FAULT_HANDLER c3 src3 = ok (.Ok (), s2, a1))
    (h0 : tcb.install_tcb_cap st ar s2 a1 target slot layout.tcb.SLOT_CTABLE c0 src0 = ok (.Ok (), s4, a2))
    (h1 : tcb.install_tcb_cap st ar s4 a2 target slot layout.tcb.SLOT_VTABLE c1 src1 = ok (.Ok (), s6, a3)) :
    tcb.thread_control_caps st ar sR a target slot (c3, src3) (capability.Cap.Null, 0#u64) (c0, src0) (c1, src1) 0#u64
      (capability.Cap.Null, 0#u64) (tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) = ok (.Ok (), s6, a3) := by
  obtain ⟨f3, f4, f0, f5⟩ := tcbFlagsSpaceA
  simp [tcb.thread_control_caps, lift, f3, f4, f0, f5, h3, h0, h1,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- The slot-3 install is preempted. -/
theorem tcbCaps_space_pre3A
    (h3 : tcb.install_tcb_cap st ar sR a target slot layout.tcb.SLOT_FAULT_HANDLER c3 src3 = ok (.Err .Preempted, s2, a1)) :
    tcb.thread_control_caps st ar sR a target slot (c3, src3) (capability.Cap.Null, 0#u64) (c0, src0) (c1, src1) 0#u64
      (capability.Cap.Null, 0#u64) (tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) = ok (.Err .Preempted, s2, a1) := by
  obtain ⟨f3, f4, f0, f5⟩ := tcbFlagsSpaceA
  simp [tcb.thread_control_caps, lift, f3, f4, f0, f5, h3,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- The slot-0 install is preempted. -/
theorem tcbCaps_space_pre0A
    (h3 : tcb.install_tcb_cap st ar sR a target slot layout.tcb.SLOT_FAULT_HANDLER c3 src3 = ok (.Ok (), s2, a1))
    (h0 : tcb.install_tcb_cap st ar s2 a1 target slot layout.tcb.SLOT_CTABLE c0 src0 = ok (.Err .Preempted, s4, a2)) :
    tcb.thread_control_caps st ar sR a target slot (c3, src3) (capability.Cap.Null, 0#u64) (c0, src0) (c1, src1) 0#u64
      (capability.Cap.Null, 0#u64) (tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) = ok (.Err .Preempted, s4, a2) := by
  obtain ⟨f3, f4, f0, f5⟩ := tcbFlagsSpaceA
  simp [tcb.thread_control_caps, lift, f3, f4, f0, f5, h3, h0,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- The slot-1 install is preempted. -/
theorem tcbCaps_space_pre1A
    (h3 : tcb.install_tcb_cap st ar sR a target slot layout.tcb.SLOT_FAULT_HANDLER c3 src3 = ok (.Ok (), s2, a1))
    (h0 : tcb.install_tcb_cap st ar s2 a1 target slot layout.tcb.SLOT_CTABLE c0 src0 = ok (.Ok (), s4, a2))
    (h1 : tcb.install_tcb_cap st ar s4 a2 target slot layout.tcb.SLOT_VTABLE c1 src1 = ok (.Err .Preempted, s6, a3)) :
    tcb.thread_control_caps st ar sR a target slot (c3, src3) (capability.Cap.Null, 0#u64) (c0, src0) (c1, src1) 0#u64
      (capability.Cap.Null, 0#u64) (tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) = ok (.Err .Preempted, s6, a3) := by
  obtain ⟨f3, f4, f0, f5⟩ := tcbFlagsSpaceA
  simp [tcb.thread_control_caps, lift, f3, f4, f0, f5, h3, h0, h1,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

end

end

end Fl4ProofsA64.P3
