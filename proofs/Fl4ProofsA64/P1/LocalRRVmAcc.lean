/-
# P1 (AArch64): the VM-fault ReplyRecv fast path, inverted (line a64lr)

The ReplyRecv half of x86_64 `P1/FastVm.lean` over `Fl4CoreA64`, single-function ports each naming its
source: `vm_ne_us`, **`reply_recv_vm_found_acc`** (the inversion of an accepted
`fastpath_vm.reply_recv_vm_found`: `RRChecksG … VMFault` at the entry state and the run is `rrTail`; AArch64's
one more check `RRChecksG.vcpu`), **`hfr_vm`** / `hfrRestart_vm` (a VM fault's reply restarts the receiver and
returns the state and Arch value), `reply_recv_vm_found_decline` (a `false` return writes nothing). The meeting
point (`RRChecksG`, `rrTail`, `HfrRestart`) is the generated `P1/FastRR.lean`. No premises.
-/
import Fl4ProofsA64.P1.FastRRSame
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

/-- x86_64 `vm_ne_us` (`P1/FastVmDecline.lean`). -/
theorem vm_ne_us : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.UnknownSyscall := by
  unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.UnknownSyscall; decide

section
variable {S : Type _} {A : Type _} (st : machine.Store S) (ar : machine.Arch A)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **Inversion of an accepted `fastpath_vm.reply_recv_vm_found`** (x86_64 `P1/FastVm.lean`
`reply_recv_vm_found_acc`; AArch64: one more check, `RRChecksG.vcpu`): its checks held at the entry state and
the run is `rrTail` from there. -/
theorem reply_recv_vm_found_acc {s : S} {a : A} {t : obj.Tcb} {rptr ep_ptr : Std.U64} {s' : S} {a' : A}
    (h : fastpath_vm.reply_recv_vm_found st ar s a t rptr ep_ptr = ok (true, s', a')) :
    ∃ u usc, RRChecksG st ar fl4_abi.consts.fault.VMFault s a t rptr ep_ptr u usc ∧
      rrTail st ar s a t rptr ep_ptr u usc = ok (true, s', a') := by
  unfold fastpath_vm.reply_recv_vm_found at h
  revert h
  repeat' (first
    | (rr_at_tail; intro h; refine ⟨_, _, ?_, h⟩; clear h)
    | (with_reducible_and_instances refine eq_bind_imp (fun _ _ => ?_))
    | (with_reducible_and_instances refine eq_bind_imp' (fun _ _ => ?_))
    | (with_reducible refine eq_ite_imp (fun _ => ?_) (fun _ => ?_))
    | (intro h; simp at h; done))
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | assumption
    | exact ⟨_, ‹_›, ‹_›⟩
    | exact ⟨_, ‹_›, ‹_›, ‹_›⟩
    | exact Or.inl ⟨_, ‹_›, ‹_›⟩
    | exact Or.inr ⟨_, ‹_›, ‹_›, _, ‹_›, ‹_›⟩
    | exact Or.inr ⟨_, ‹_›, ‹_›, _, ‹_›, ‹_›, _, ‹_›, Or.inl ‹_›⟩
    | exact Or.inr ⟨_, ‹_›, ‹_›, _, ‹_›, ‹_›, _, ‹_›, Or.inr ⟨‹_›, _, ‹_›, ‹_›⟩⟩
    | exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, Or.inl ‹_›⟩
    | exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, Or.inr ⟨‹_›, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩⟩

/-- **R3 / R7 for a VM fault's reply** (x86_64 `P1/FastVm.lean` `hfr_vm`; AArch64's `handle_fault_reply`
has x86_64's arms for a VM fault): it restarts the receiver and returns the state and the Arch value
unchanged, whatever the label. -/
theorem hfr_vm {s : S} {a : A} {rcv snd : obj.Tcb} {restart : Bool} {s4 : S} {a4 : A}
    (hty : obj.Tcb.fault_type st rcv s = ok fl4_abi.consts.fault.VMFault)
    (h : faults.handle_fault_reply st ar s a rcv snd = ok (restart, s4, a4)) :
    restart = true ∧ s4 = s ∧ a4 = a := by
  unfold faults.handle_fault_reply at h
  obtain ⟨tag, -, h⟩ := bind_eq_ok h
  try dsimp only at h
  rw [hty] at h
  simp only [bind_ok] at h
  have c1 : ¬ fl4_abi.consts.fault.VMFault = fl4_abi.consts.fault.CapFault := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.CapFault; decide
  have c3 : ¬ fl4_abi.consts.fault.VMFault = fl4_abi.consts.fault.UserException := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.UserException; decide
  have c4 : ¬ fl4_abi.consts.fault.VMFault = fl4_abi.consts.fault.Timeout := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.Timeout; decide
  have c5 : ¬ fl4_abi.consts.fault.VMFault = fl4_abi.consts.fault.DebugException := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.DebugException; decide
  rw [if_neg c1, if_neg vm_ne_us, if_neg c3, if_neg c4, if_neg c5] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  exact ⟨e1.symm, e2.symm, e3.symm⟩

instance hfrRestart_vm : HfrRestart st ar fl4_abi.consts.fault.VMFault :=
  ⟨fun hty _ h => ⟨(hfr_vm st ar hty h).1, (hfr_vm st ar hty h).2.2⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`fastpath_vm.reply_recv_vm_found` declines without a trace** (x86_64 `P1/FastVm.lean`
`reply_recv_vm_found_decline`, the walk of `P1/FastDecline.lean`'s `reply_recv_found_decline`). -/
theorem reply_recv_vm_found_decline {s : S} {a : A} {t : obj.Tcb} {rp ep : Std.U64} {s' : S} {a' : A}
    (h : fastpath_vm.reply_recv_vm_found st ar s a t rp ep = ok (false, s', a')) : s' = s ∧ a' = a := by
  have h' := spec_of_eq_fd h
  clear h
  unfold fastpath_vm.reply_recv_vm_found at h'
  revert h'
  repeat' (first
    | (with_reducible_and_instances refine spec_bind_imp (fun _ => ?_)
       try simp only [uncurry_eta_fd])
    | (with_reducible_and_instances refine spec_bind_imp' (fun _ => ?_)
       try simp only [uncurry_eta_fd])
    | (with_reducible refine spec_ite_imp (fun _ => ?_) (fun _ => ?_))
    | split
    | (refine spec_bind_imp (fun _ => ?_)
       try simp only [uncurry_eta_fd]))
  all_goals intro h'
  all_goals rw [WP.spec_ok] at h'
  all_goals first
    | exact ⟨(congrArg (fun r => r.2.1) h').symm, (congrArg (fun r => r.2.2) h').symm⟩
    | simp at h'

end

end Fl4ProofsA64.P1
