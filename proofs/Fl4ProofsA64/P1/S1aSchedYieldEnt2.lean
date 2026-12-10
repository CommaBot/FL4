import Fl4ProofsA64.P1.S1aSchedYieldEnt
import Fl4ProofsA64.P1.S1aSchedChooseSw
import Fl4ProofsA64.P1.S1aSchedActivate

/-!
P1 (aarch64, Wave 36 slot 5): **the `Yield` entry that switches to another thread** (`syscall.yield.switchV`, mainline step 8, second half).

`syscall.handle_yield.rrV` (`S1aSchedYieldEnt`) leaves the root thread `r` at the tail of its queue behind `t`; `finish` = `schedule` (`sched.schedule.chooseSwitchV`, S3) → `activate_thread` (`restartV`, S3) → `vcpu.check`.

* **`RB`**: the write set of `rrV`; **`rb_omega` / `rb_node` / `rb_tcb`**: a word among `Ω` (other than the three SC words written), a node word of the current core below offset `120` other than `ACTION`, `CONSUMED`, `REPROGRAM`,
  and a TCB field (not a scheduler link, not the current thread's `IN_QUEUES`) is not in it.
* **`syscall.dispatch_syscall.yield_via`**: `dispatch_syscall` on `SysYield` is `handle_yield`.

Premises: those of `rrV`, `chooseSwitchV` and `restartV`, as word values at the entry state. No [S].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Cs Ω : Set U64} {H : Heap}

/-- The write set of `handle_yield.rrV` at `x`. -/
def RB (st : machine.Store S) [L : LawfulStore st] (x : S) (Q : U64 → U64 → List U64) (osc : obj.Sc) (hi ti : U64)
    (b : U64) : Prop :=
  L.QFoot x (L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))))
    (L.mem x (affA (L.curW x))) (136 ≤ ·) (L.curW x) b ∨ b = L.nodeA x layout.node.SCHED_ACTION ∨
    b = L.nodeA x layout.node.REPROGRAM ∨ YChgW st x osc hi ti b

theorem rb_omega {x : S} {Q : U64 → U64 → List U64} {R : U64 → List U64} {osc : obj.Sc} {hi ti w : U64}
    (h : SchedQueuesInv st T Cs Ω H x Q R) (homega : ∀ y ∈ Ω, OutsideObjs st T Cs x y) (hw : w ∈ Ω)
    (hn : ¬ YChgW st x osc hi ti w) : ¬ RB st x Q osc hi ti w := by
  have hO := homega _ hw
  have hct : L.curW x ∈ T := h.curT
  have hcx := h.aff _ hct
  have hWl : ∀ z ∈ L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))), z ∈ T := by
    intro z hz; rcases List.mem_cons.1 hz with rfl | hz
    · exact hct
    · exact h.memT hcx (h.prio _ hct) hz
  rintro (hq | e | e | hY)
  · exact outs_notQFoot h.tcbs hWl hO hcx (h.nodes _ hcx) h.cur (h.nodes _ h.cur) hct hq
  · exact out_ne_node hO h.cur (h.nodes _ h.cur) (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
      (congrArg UScalar.val e.symm)
  · exact out_ne_node hO h.cur (h.nodes _ h.cur) (o := layout.node.REPROGRAM) (by simp [layout.node.REPROGRAM])
      (congrArg UScalar.val e.symm)
  · exact hn hY

theorem rb_node {x : S} {Q : U64 → U64 → List U64} {R : U64 → List U64} {osc : obj.Sc} {hi ti o : U64}
    (h : SchedQueuesInvX st T Cs Ω H ∅ x Q R) (homega : ∀ y ∈ Ω, OutsideObjs st T Cs x y)
    (hcw : core.num.U64.wrapping_add osc layout.sc.CONSUMED ∈ Ω) (ha : raA osc hi ∈ Ω) (hb : raA osc ti ∈ Ω)
    (ho : o.val < 120) (h16 : o.val ≠ 16) (h40 : o.val ≠ 40) (h56 : o.val ≠ 56) :
    ¬ RB st x Q osc hi ti (L.nodeAt x (L.cpu x) o) := by
  have hct : L.curW x ∈ T := h.curT
  have hcx := h.aff _ hct
  have hN := h.nodes _ h.cur
  have hWl : ∀ z ∈ L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))), z ∈ T := by
    intro z hz; rcases List.mem_cons.1 hz with rfl | hz
    · exact hct
    · exact h.memT hcx (h.prio _ hct) hz
  rintro (hq | e | e | e | e | e | e)
  · exact lowNode_notQFoot h.tcbs hWl hcx (h.nodes _ hcx) hN hct ho hq
  · exact nodeAt_ne hN (by omega) (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]; omega) e
  · exact nodeAt_ne hN (by omega) (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]; omega) e
  · exact nodeAt_ne hN (by omega) (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]; omega) e
  · exact out_ne_node (homega _ hcw) h.cur hN (by omega) (congrArg UScalar.val e)
  · exact out_ne_node (homega _ ha) h.cur hN (by omega) (congrArg UScalar.val e)
  · exact out_ne_node (homega _ hb) h.cur hN (by omega) (congrArg UScalar.val e)

theorem rb_tcb {x : S} {Q : U64 → U64 → List U64} {R : U64 → List U64} {osc : obj.Sc} {hi ti y K : U64}
    (h : SchedQueuesInvX st T Cs Ω H ∅ x Q R) (homega : ∀ y ∈ Ω, OutsideObjs st T Cs x y)
    (hcw : core.num.U64.wrapping_add osc layout.sc.CONSUMED ∈ Ω) (ha : raA osc hi ∈ Ω) (hb : raA osc ti ∈ Ω)
    (hy : y ∈ T) (hK : K.val < 4096) (hK8 : K.val % 8 = 0)
    (hKl : K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) (hKt : y = L.curW x → K.val ≠ 3592) :
    ¬ RB st x Q osc hi ti (core.num.U64.wrapping_add y K) := by
  have hct : L.curW x ∈ T := h.curT
  have hcx := h.aff _ hct
  have hN := h.nodes _ h.cur
  have hWl : ∀ z ∈ L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))), z ∈ T := by
    intro z hz; rcases List.mem_cons.1 hz with rfl | hz
    · exact hct
    · exact h.memT hcx (h.prio _ hct) hz
  have hya := h.tcbs y hy
  rintro (hq | e | e | e | e | e | e)
  · exact qfoot_field (s := x) (c := L.mem x (affA (L.curW x))) (P := (136 ≤ ·)) h.tcbs hWl (h.nodes _ hcx) hN hct hy hK hK8 hKl hKt hq
  · exact node_ne_field hN (by simp [layout.node.SCHED_ACTION]) hy hya hK e.symm
  · exact node_ne_field hN (by simp [layout.node.REPROGRAM]) hy hya hK e.symm
  · exact node_ne_field hN (by simp [layout.node.CONSUMED]) hy hya hK e.symm
  · exact out_ne_field (homega _ hcw) hy hya hK (congrArg UScalar.val e)
  · exact out_ne_field (homega _ ha) hy hya hK (congrArg UScalar.val e)
  · exact out_ne_field (homega _ hb) hy hya hK (congrArg UScalar.val e)

theorem syscall.dispatch_syscall.yield_via {A : Type _} {ar : machine.Arch A} (x : S) (a : A) {P : S × A → Prop}
    (h : syscall.handle_yield st ar x a ⦃ r => P r ⦄) :
    syscall.dispatch_syscall st ar x a fl4_abi.syscall.SysYield ⦃ r => P r ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  step with obj.Tcb.reg.spec as ⟨reply⟩
  have n1 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysSend := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysSend]
  have n2 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysNBSend := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysNBSend]
  have n3 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysCall := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysCall]
  have n4 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysRecv := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysRecv]
  have n5 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysNBRecv := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysNBRecv]
  have n6 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysWait := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysWait]
  have n7 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysNBWait := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysNBWait]
  have n8 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysReplyRecv := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysReplyRecv]
  have n9 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysNBSendRecv := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysNBSendRecv]
  have n10 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysNBSendWait := by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysNBSendWait]
  rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9, if_neg n10,
    if_pos trivial]
  exact h

/-- `vcpu.check` of a running thread returns its arguments. -/
theorem vcpu.check.running' {A : Type _} {ar : machine.Arch A} (s : S) (a : A) (t : U64)
    (hs : L.mem s (stA t) = sched.TS_RUNNING) : vcpu.check st ar s a t = ok (s, a) := by
  have rn : (sched.TS_RUNNING != sched.TS_RUNNING_VM) = true := by unfold sched.TS_RUNNING sched.TS_RUNNING_VM; decide
  unfold vcpu.check
  rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s t), hs]
  simp only [bind_ok, bind_tc_ok, rn, ↓reduceIte]

/-- `Q` with the current thread of `x` appended at the tail of its (core, priority) queue. -/
def QApp (st : machine.Store S) [L : LawfulStore st] (x : S) (Q : U64 → U64 → List U64) : U64 → U64 → List U64 :=
  Function.update Q (L.mem x (affA (L.curW x))) (Function.update (Q (L.mem x (affA (L.curW x))))
    (L.mem x (prioA (L.curW x))) (Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))) ++ [L.curW x]))

end

end Fl4ProofsA64.P1
