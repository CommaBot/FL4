import Fl4ProofsA64.P1.S1aSchedYieldEnt
import Fl4ProofsA64.P1.S1aSchedChooseSw
import Fl4ProofsA64.P1.S1aSchedActivate
import Fl4ProofsA64.P1.S1aActUtFin2

/-!
P1 (aarch64, Wave 36 slot 5): **the root `Yield` that switches to another thread: `dispatch_syscall` and `finish`, as values** (`syscall.yield.switchV`, mainline step 8).

The root thread `r` (current, on the round-robin SC `osc`) yields; `t` (`Restart`, the only entry of the priority-255 queue, on another round-robin SC `tsc`) takes over.
`dispatch_syscall` on `SysYield` is `handle_yield` (`syscall.dispatch_syscall.yield_via`); `syscall.handle_yield.rrV` (`S1aSchedYieldEnt`) appends `r` behind `t`; `finish` is `schedule` (`sched.schedule.chooseSwitchV`, S3: `t` current, `CUR_SC = tsc`,
queue `[r]`, `ACTION = RESUME_CURRENT`, `REPROGRAM = CONSUMED = 0`), `activate_thread` (`restartV`, S3: `NEXT_IP := FAULT_IP`, `STATE := RUNNING`) and `vcpu.check` (the identity on a running thread: `vcpu.check.running'`).

* **Exit**: `t` is current and `Running`, `t`'s `NEXT_IP` word is the entry value of its `FAULT_IP` word; the queue invariant holds with `Q` after `QApp` (append `r`) and then `[r]` at `(cpu, 255)`; `CUR_SC = tsc`, `CONSUMED = REPROGRAM = 0`, `ACTION = RESUME_CURRENT`;
  `t`'s `IN_QUEUES = 0`, `r`'s `Q_QUEUED`; `osc`'s `consumed` word `old + c`, its head amount `old_head + old_tail`, its tail amount `0`. The arch state is not described (`set_next_interrupt` arms the timer).
* **`RB`** (the write set of `rrV`) and **`rb_omega` / `rb_node` / `rb_tcb`**: a word among `Ω`, a node word of the current core below offset `120` other than `ACTION`, `CONSUMED`, `REPROGRAM`, and a TCB field that is no scheduler link (nor the current thread's `IN_QUEUES`) is not written by `rrV`.

Premises: those of `rrV`, `chooseSwitchV` and `restartV`, as word values and queue contents at the entry state `x` (after the entry prefix). Two are address facts that a witness computes from the layout: `hdtY` (the kernel-state `DOMAIN_TIME` word is none of the four words `handle_yield` writes: the node's `CONSUMED`, `osc`'s `consumed`, its head and tail amount words)
and `htY` (no word of `tsc` is one of them, i.e. `tsc` and `osc` are disjoint objects). No [S]. Not covered: a non-round-robin SC, `head = tail`, `ACTION` other than `RESUME_CURRENT`, a pending timer, release or interrupt. New file only.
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

/-- `ChooseSwitchW` at a state with the same kernel base and core is `ChooseSwitchW` at the other (`nodeAt` is the same). -/
theorem ChooseSwitchW.ofKsb {s s' : S} {r t b : U64} (hk : L.ksb s' = L.ksb s) (hc : L.cpu s' = L.cpu s)
    (h : ChooseSwitchW st s' r t b) : ChooseSwitchW st s r t b := by
  rcases h with h | h | ⟨o, ho, hlt, h8, e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨o, ho, hlt, h8, by rw [e, hc, nodeAt_of_ksb hk]⟩)

/-- **The write set of the whole root `Yield` that switches** (`dispatch_syscall` + `finish`), a function of the entry state `x`, the queue contents `Q`
(a universally quantified parameter, constrained by `SchedQueuesInv x Q R`; no existential), the old SC `osc` (head `hi`, tail `ti`) and the new thread `t`:
`RB` (the append to the ready queue, `SCHED_ACTION`, `REPROGRAM`, the old SC's chg words), `schedule`'s words (`ChooseSwitchW`: the two threads' queue links, `t`'s `IN_QUEUES`, the core's node words),
`activate_thread`'s two (`t`'s `NEXT_IP`, `STATE`). -/
def YieldW (st : machine.Store S) [L : LawfulStore st] (x : S) (Q : U64 → U64 → List U64) (osc : obj.Sc) (hi ti t : U64) (b : U64) : Prop :=
  (RB st x Q osc hi ti b ∨ ChooseSwitchW st x (L.curW x) t b) ∨ (b = core.num.U64.wrapping_add t 512#u64 ∨ b = stA t)

end

section sw
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Cs Ω Sg Ac : Set U64} {H : Heap} {A : Type _}
  {ar : machine.Arch A}

/-- **`activate_thread` of a schedulable current thread that is either `Restart` (its `NEXT_IP` is loaded from `FAULT_IP`: `K = 528`) or already `Running` (the identity: `K = 512`)**:
the same post-condition for both (the word `t + 512` becomes the word `t + K` of the entry state). -/
theorem sched.activate_thread.either (s : S) (a : A) {t sc ts K : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hcur : L.curW s = t) (hy : L.mem s (yieldA t) = 0#u64)
    (hst : L.mem s (stA t) = ts) (hK : (ts = sched.TS_RESTART ∧ K = 528#u64) ∨ (ts = sched.TS_RUNNING ∧ K = 512#u64))
    (hsc : L.mem s (scA t) = sc) (hsc0 : sc ≠ 0#u64)
    (hrel : L.mem s (inqA t) &&& sched.Q_RELEASE = 0#u64) (hactive : L.mem s (maxA sc) ≠ 0#u64) (hΩ : maxA sc ∈ Ω)
    (hres : L.actionW s = 0#u64) :
    sched.activate_thread st ar s a ⦃ s' a' => a' = a ∧
      L.mem s' (core.num.U64.wrapping_add t 512#u64) = L.mem s (core.num.U64.wrapping_add t K) ∧
      SchedQueuesInv st T Cs Ω H s' Q R ∧ L.curW s' = t ∧ L.mem s' (stA t) = sched.TS_RUNNING ∧
      WritesIn st s s' (fun b => b = core.num.U64.wrapping_add t 512#u64 ∨ b = stA t) ⦄ := by
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine WP.spec_mono (sched.activate_thread.restartV (ar := ar) s a h hcur hy hst hsc hsc0 hrel hactive hΩ hres) ?_
    rintro ⟨s', a'⟩ ⟨ha, fe, finv, fcur, fst, fw⟩
    refine ⟨ha, ?_, finv, fcur, fst, fw⟩
    have hta := h.tcbs t (hcur ▸ h.curT)
    rw [fe]; unfold activateWr
    have hne : (stA t).val ≠ (core.num.U64.wrapping_add t 512#u64).val := by
      rw [stA_eq, field_val hta (by simp), field_val hta (by simp)]; simp
    rw [L.mem_wr_ne (by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)) (field_aligned hta (by simp) (by simp)) hne,
      L.mem_wr_same (field_aligned hta (by simp) (by simp))]
  · subst hcur
    rw [Fl4ProofsA64.P1.W7.R.ST.sched.activate_thread.id_running a hy hst]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, h, rfl, hst, WritesIn.refl _ _⟩

set_option maxHeartbeats 16000000 in
/-- **`switchV` with the new thread `Restart` or `Running`** (`K` = 528 resp. 512 picks the word that becomes `t + 512`). -/
theorem syscall.yield.switchG (hA : P0.ArchTotal ar) (x : S) (a : A) {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {zo zt : Nat} {osc tsc hi ti c m t ts K : U64} (h : SchedQueuesInv st T Cs Ω H x Q R) (hB : BoundInv st T Ac x)
    (hS : SgOK st Ω Sg x) (homega : ∀ y ∈ Ω, OutsideObjs st T Cs x y)
    (hosc : L.mem x (L.nodeA x layout.node.CUR_SC) = osc) (hq : SCq st x Ω osc zo) (hact : L.rmax x osc ≠ 0#u64)
    (hidle : L.mem x (L.nodeA x layout.node.IDLE_SC) ≠ osc) (hrr : L.rperiod x osc = 0#u64)
    (hhi : L.rhead x osc = hi) (hti : L.rtail x osc = ti) (hdist : hi ≠ ti)
    (hc : L.mem x (L.nodeA x layout.node.CONSUMED) = c) (hsc : L.mem x (scA (L.curW x)) = osc) (hosc0 : osc ≠ 0#u64)
    (hrinq0 : L.mem x (inqA (L.curW x)) = 0#u64) (hrun : Runnable (L.mem x (stA (L.curW x))))
    (hact0 : L.actionW x = 0#u64) (hmin : sporadic.min_budget ar a = ok m)
    (hge : m.val ≤ (core.num.U64.wrapping_add (L.mem x (raA osc hi)) (L.mem x (raA osc ti))).val) (hba : osc ∈ Ac)
    (hready : (L.mem x (rtA osc hi)).val ≤ (L.curTime x).val)
    (hQt : Q (L.cpu x) 255#u64 = [t]) (htst : L.mem x (stA t) = ts)
    (hK : (ts = sched.TS_RESTART ∧ K = 528#u64) ∨ (ts = sched.TS_RUNNING ∧ K = 512#u64))
    (htinq : L.mem x (inqA t) = sched.Q_QUEUED) (hty : L.mem x (yieldA t) = 0#u64) (htsc : L.mem x (scA t) = tsc)
    (htsc0 : tsc ≠ 0#u64) (hne : tsc ≠ osc) (hpt : L.mem x (prioA t) = 255#u64) (hat : L.mem x (affA t) = L.cpu x)
    (hrp : L.mem x (prioA (L.curW x)) = 255#u64) (hra : L.mem x (affA (L.curW x)) = L.cpu x)
    (htin : SCin st x Ω tsc zt) (htr : L.rperiod x tsc = 0#u64) (htact : L.rmax x tsc ≠ 0#u64)
    (htY : ∀ w, Aligned w → InSC tsc zt w → ¬ YChgW st x osc hi ti w)
    (htm : L.mem x (L.nodeAt x (L.cpu x) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem x (L.nodeAt x (L.cpu x) layout.node.RELEASE_HEAD) = 0#u64)
    (hdt : L.mem x (core.num.U64.wrapping_add (L.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hdtY : ¬ YChgW st x osc hi ti (core.num.U64.wrapping_add (L.ksb x) layout.ks.DOMAIN_TIME)) :
    (do let (s1, a1) ← syscall.dispatch_syscall st ar x a fl4_abi.syscall.SysYield
        syscall.finish st ar s1 a1) ⦃ s' _ =>
      WritesIn st x s' (YieldW st x Q osc hi ti t) ∧
      L.curW s' = t ∧ L.mem s' (stA t) = sched.TS_RUNNING ∧
      L.mem s' (core.num.U64.wrapping_add t 512#u64) = L.mem x (core.num.U64.wrapping_add t K) ∧
      SchedQueuesInv st T Cs Ω H s' (Function.update (QApp st x Q) (L.cpu x)
        (Function.update (QApp st x Q (L.cpu x)) 255#u64 [L.curW x])) R ∧
      L.mem s' (L.nodeA x layout.node.CUR_SC) = tsc ∧ L.mem s' (L.nodeA x layout.node.CONSUMED) = 0#u64 ∧
      L.actionW s' = 0#u64 ∧ L.mem s' (L.nodeA x layout.node.REPROGRAM) = 0#u64 ∧
      L.mem s' (inqA t) = 0#u64 ∧ L.mem s' (inqA (L.curW x)) = sched.Q_QUEUED ∧
      L.mem s' (core.num.U64.wrapping_add osc layout.sc.CONSUMED) =
        core.num.U64.wrapping_add (L.mem x (core.num.U64.wrapping_add osc layout.sc.CONSUMED)) c ∧
      L.mem s' (raA osc hi) = core.num.U64.wrapping_add (L.mem x (raA osc hi)) (L.mem x (raA osc ti)) ∧
      L.mem s' (raA osc ti) = 0#u64 ∧ L.idleW s' = L.idleW x ∧
      L.ksb s' = L.ksb x ∧ L.cpu s' = L.cpu x ∧
      (∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 512 → K.val ≠ 3328 → K.val ≠ 3480 → K.val ≠ 3488 →
        K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3592 →
        L.mem s' (core.num.U64.wrapping_add t K) = L.mem x (core.num.U64.wrapping_add t K)) ∧
      L.mem s' (L.nodeA x layout.node.TIMER_MIN) = 0#u64 ∧ L.mem s' (L.nodeA x layout.node.RELEASE_HEAD) = 0#u64 ⦄ := by
  have rrv := syscall.handle_yield.rrV hA x a h hB hS homega hosc hq hact hidle hrr hhi hti hdist hc hsc hosc0
    (by simp [hrinq0]) (by simp [hrinq0]) hrun hact0 hmin hge hba hready
  refine WP.spec_bind (syscall.dispatch_syscall.yield_via x a rrv) ?_
  rintro ⟨s1, a1⟩ ⟨ha1, hk1, hc1, hact1, hrep1, hcons1, hcw1, hh1, ht1, hinv1, hcur1, hinq1, hw1⟩
  unfold syscall.finish
  try dsimp only
  have hN := h.nodes _ h.cur
  have hT := h.tcbs
  have hct : L.curW x ∈ T := h.curT
  have h255 : (255#u64 : U64).val = 255 := by decide
  have htT : t ∈ T := ((h.ready _ h.cur).1.rel 255#u64 (by rw [h255]; omega)).mem t (by rw [hQt]; simp)
  have hW := hq.1 hact
  have hqS := hq.2.1
  have oCN : Outside (L.nodeA x layout.node.CONSUMED) osc zo :=
    node_out_place hqS homega h.cur hN (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  have cwΩ : core.num.U64.wrapping_add osc layout.sc.CONSUMED ∈ Ω := hqS _ hq.2.2.1.2 hq.2.2.1.1
  obtain ⟨hsz, hpv, hmv, hhv, htv, hin⟩ := hW.inside
  obtain ⟨h8o, hbd, hfit⟩ := hW.bounds
  have raΩ : ∀ i : U64, i.val < (L.rmax x osc).val → raA osc i ∈ Ω := by
    intro i hi'
    obtain ⟨-, e2, e3⟩ := hin i hi'
    exact hqS _ (by unfold Aligned; rw [e2]; omega) ⟨by omega, by omega⟩
  have hiΩ : raA osc hi ∈ Ω := raΩ hi (hhi ▸ hW.head_lt)
  have tiΩ : raA osc ti ∈ Ω := raΩ ti (hti ▸ hW.tail_lt)
  have hdrΩ : ∀ w : U64, Aligned w → osc.val ≤ w.val → w.val < osc.val + 96 → w ∈ Ω :=
    fun w hal h1 h2 => hqS w hal ⟨h1, by omega⟩
  have hnd := chgW_hdrs hW hhi hti hdist oCN
  have kpΩ : ∀ w, w ∈ Ω → ¬ YChgW st x osc hi ti w → L.mem s1 w = L.mem x w :=
    fun w hw hn => hw1.mem_eq (homega w hw).1 (rb_omega h homega hw hn)
  have kpN : ∀ o : U64, (o.val = 112 ∨ o.val = 64 ∨ o.val = 24 ∨ o.val = 32 ∨ o.val = 8) →
      L.mem s1 (L.nodeAt x (L.cpu x) o) = L.mem x (L.nodeAt x (L.cpu x) o) := fun o ho =>
    hw1.mem_eq (nodeAt_aligned hN (by omega) (by omega)) (rb_node h homega cwΩ hiΩ tiΩ (by omega) (by omega) (by omega) (by omega))
  have kpT : ∀ y ∈ T, ∀ K : U64, (K.val = 3328 ∨ K.val = 3448 ∨ K.val = 3464 ∨ K.val = 3472 ∨ K.val = 3520 ∨
      K.val = 528 ∨ (K.val = 3592 ∧ y ≠ L.curW x)) →
      L.mem s1 (core.num.U64.wrapping_add y K) = L.mem x (core.num.U64.wrapping_add y K) := fun y hy K hK =>
    hw1.mem_eq (field_aligned (hT y hy) (by omega) (by omega))
      (rb_tcb h homega cwΩ hiΩ tiΩ hy (by omega) (by omega) ⟨by omega, by omega, by omega, by omega⟩
        (fun e => by rcases hK with h | h | h | h | h | h | ⟨h, hne⟩ <;> first | omega | exact absurd e hne))
  have k1 : L.ksb s1 = L.ksb x := hk1
  have c1 : L.cpu s1 = L.cpu x := hc1
  have n1' : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt x (L.cpu x) o := fun o => by rw [c1, nodeAt_of_ksb k1]
  have tne : t ≠ L.curW x := fun e => by rw [e, hrinq0] at htinq; revert htinq; simp [sched.Q_QUEUED]
  have kpT2 : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3480 → K.val ≠ 3488 → K.val ≠ 3496 → K.val ≠ 3504 →
      L.mem s1 (core.num.U64.wrapping_add t K) = L.mem x (core.num.U64.wrapping_add t K) := fun K h1 h2 h3 h4 h5 h6 =>
    hw1.mem_eq (field_aligned (hT t htT) h1 h2) (rb_tcb h homega cwΩ hiΩ tiΩ htT h1 h2 ⟨h3, h4, h5, h6⟩ (fun e => absurd e tne))
  have hdtΩ : core.num.U64.wrapping_add (L.ksb x) layout.ks.DOMAIN_TIME ∈ Ω :=
    hS.ksΩ _ (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])
  have e_cs : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_SC) = osc := by
    rw [n1', kpN _ (by simp [layout.node.CUR_SC])]; exact hosc
  have e_id : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.IDLE_SC) ≠ osc := by
    rw [n1', kpN _ (by simp [layout.node.IDLE_SC])]; exact hidle
  have e_tm : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.TIMER_MIN) = 0#u64 := by
    rw [n1', kpN _ (by simp [layout.node.TIMER_MIN])]; exact htm
  have e_rh : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.RELEASE_HEAD) = 0#u64 := by
    rw [n1', kpN _ (by simp [layout.node.RELEASE_HEAD])]; exact hrh
  have e_cons : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CONSUMED) = 0#u64 := by rw [n1']; exact hcons1
  have e_dt : L.mem s1 (core.num.U64.wrapping_add (L.ksb s1) layout.ks.DOMAIN_TIME) ≠ 0#u64 := by
    rw [k1, kpΩ _ hdtΩ hdtY]; exact hdt
  have e_act : L.actionW s1 = sched.ACTION_CHOOSE_NEW := by rw [choose_val]; exact hact1
  have e_rrun : Runnable (L.mem s1 (stA (L.curW x))) := by
    rw [stA_eq, kpT _ hct 3328#u64 (by simp), ← stA_eq]; exact hrun
  have e_rsc : L.mem s1 (scA (L.curW x)) = osc := by
    rw [scA_eq, kpT _ hct 3464#u64 (by simp), ← scA_eq]; exact hsc
  have e_rinq : L.mem s1 (inqA (L.curW x)) = sched.Q_QUEUED := by
    rw [hinq1, hrinq0]; simp [sched.Q_QUEUED]
  have e_tinq : L.mem s1 (inqA t) = sched.Q_QUEUED := by
    rw [inqA_eq, kpT _ htT 3592#u64 (by simp [tne]), ← inqA_eq]; exact htinq
  have e_tsc : L.mem s1 (scA t) = tsc := by
    rw [scA_eq, kpT _ htT 3464#u64 (by simp), ← scA_eq]; exact htsc
  have e_tpt : L.mem s1 (prioA t) = 255#u64 := by
    rw [prioA_eq, kpT _ htT 3448#u64 (by simp), ← prioA_eq]; exact hpt
  have e_tat : L.mem s1 (affA t) = L.cpu s1 := by
    rw [affA_eq, kpT _ htT 3520#u64 (by simp), ← affA_eq, hat, c1]
  have hq1 : (QApp st x Q) (L.cpu s1) 255#u64 = [t, L.curW x] := by
    unfold QApp; rw [c1, hra, hrp]; simp [Function.update, hQt]
  have hmaxΩ : maxA osc ∈ Ω := hqS _ hq.2.2.2.2 hq.2.2.2.1
  have hheadΩ : headA osc ∈ Ω := hdrΩ _ (by addr) (by rw [hhv]; omega) (by rw [hhv]; omega)
  have htailΩ : tailA osc ∈ Ω := hdrΩ _ (by addr) (by rw [htv]; omega) (by rw [htv]; omega)
  have hperΩ : periodA osc ∈ Ω := hdrΩ _ (by addr) (le_of_eq hpv.symm) (by rw [hpv]; omega)
  have em1 : L.rmax s1 osc = L.rmax x osc := kpΩ _ hmaxΩ hnd.1
  have eh1 : L.rhead s1 osc = hi := (kpΩ _ hheadΩ hnd.2.1).trans hhi
  have et1 : L.rtail s1 osc = ti := (kpΩ _ htailΩ hnd.2.2.2.1).trans hti
  have er1 : L.rperiod s1 osc = 0#u64 := (kpΩ _ hperΩ hnd.2.2.2.2).trans hrr
  have hscq1 : SCq st s1 Ω osc zo :=
    ⟨fun _ => hW.of_hdr em1 (by rw [eh1]; exact hhi ▸ hW.head_lt) (by rw [et1]; exact hti ▸ hW.tail_lt),
      hq.2.1, hq.2.2.1, hq.2.2.2⟩
  have hA' : ∀ b, Aligned b → RB st x Q osc hi ti b → Outside b tsc zt := by
    intro b hb hR
    by_contra hn
    have hin' : InSC tsc zt b := by unfold InSC; unfold Outside at hn; omega
    exact rb_omega h homega (htin.2 b hb hin') (htY b hb hin') hR
  have htin1 : SCin st s1 Ω tsc zt := ⟨htin.1.writesIn hw1 hA', htin.2⟩
  have htp : InSC tsc zt (periodA tsc) ∧ Aligned (periodA tsc) := by
    obtain ⟨h8t, hmt, hfitt⟩ := htin.1.bounds
    obtain ⟨hs1, hp1, -, -, -, -⟩ := htin.1.inside
    have := htin.1.min_le; simp at this
    exact ⟨⟨by omega, by omega⟩, by unfold Aligned; rw [hp1]; omega⟩
  have htr1 : L.rperiod s1 tsc = 0#u64 := (kpΩ _ (htin.2 _ htp.2 htp.1) (htY _ htp.2 htp.1)).trans htr
  have sw := sched.schedule.chooseSwitchV hA s1 a1 (Q := QApp st x Q) (r := L.curW x) (t := t) (osc := osc)
    (tsc := tsc) (hi := hi) (ti := ti) (zo := zo) (zt := zt) hinv1 hq1 e_tm e_rh e_dt e_act hcur1 e_cs e_cons e_id
    e_rrun e_rsc hosc0 e_rinq e_tinq e_tsc hne e_tpt e_tat hscq1 (by rw [em1]; exact hact) er1 eh1 et1 hdist htin1 htr1
  refine WP.spec_bind sw ?_
  rintro ⟨s2, a2⟩ ⟨ec, ea, einv, eit, eir, ecs, erp, eco, ecw, erh, ert, eΩ, ew⟩
  have hta := hT t htT
  have hN1 : NodePlaced st T s1 (L.cpu s1) := hinv1.nodes _ hinv1.cur
  have n12 : ∀ o, L.nodeAt s2 (L.cpu s2) o = L.nodeAt s1 (L.cpu s1) o := fun o => by
    rw [ew.2.1, nodeAt_of_ksb ew.1]
  have k2 : L.ksb s2 = L.ksb x := ew.1.trans k1
  have ky : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3480 → K.val ≠ 3488 → K.val ≠ 3496 → K.val ≠ 3504 →
      K.val ≠ 3592 → L.mem s2 (core.num.U64.wrapping_add t K) = L.mem s1 (core.num.U64.wrapping_add t K) :=
    fun K hK hK8 h1 h2 h3 h4 h5 => ChooseSwitchW.keep_field ew hT hct htT hN1 htT hK hK8 ⟨h1, h2, h3, h4⟩ h5
  have hmaxp : InSC tsc zt (maxA tsc) ∧ Aligned (maxA tsc) := by
    obtain ⟨h8t, hmt, hfitt⟩ := htin.1.bounds
    obtain ⟨hs1, hp1, hm1, -, -, -⟩ := htin.1.inside
    have := htin.1.min_le; simp at this
    exact ⟨⟨by omega, by omega⟩, by unfold Aligned; rw [hm1]; omega⟩
  have hty2 : L.mem s2 (yieldA t) = 0#u64 := by
    show L.mem s2 (core.num.U64.wrapping_add t 3472#u64) = 0#u64
    rw [ky _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), kpT t htT 3472#u64 (by simp)]
    exact hty
  have hst2 : L.mem s2 (stA t) = ts := by
    rw [stA_eq, ky _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      kpT t htT 3328#u64 (by simp), ← stA_eq]; exact htst
  have hsc2 : L.mem s2 (scA t) = tsc := by
    rw [scA_eq, ky _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      kpT t htT 3464#u64 (by simp), ← scA_eq]; exact htsc
  have hact2 : L.mem s2 (maxA tsc) ≠ 0#u64 := by
    rw [eΩ _ (htin.2 _ hmaxp.2 hmaxp.1), kpΩ _ (htin.2 _ hmaxp.2 hmaxp.1) (htY _ hmaxp.2 hmaxp.1)]; exact htact
  have rs := sched.activate_thread.either (ar := ar) s2 a2 (sc := tsc) einv ec hty2 hst2 hK hsc2 htsc0
    (by rw [eit]; simp) hact2 (htin.2 _ hmaxp.2 hmaxp.1) ea
  refine WP.spec_bind rs ?_
  rintro ⟨s3, a3⟩ ⟨fa, f512, finv, fcur, fst, fw⟩
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have ect : ct = t := (show ct = L.curW s3 from ct_post).trans fcur
  rw [ect, vcpu.check.running' s3 a3 t fst]
  have hN2 : NodePlaced st T s2 (L.cpu s2) := einv.nodes _ einv.cur
  have k23 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s3 (L.nodeAt s2 (L.cpu s2) o) = L.mem s2 (L.nodeAt s2 (L.cpu s2) o) := fun o ho h8 =>
    fw.mem_eq (nodeAt_aligned hN2 ho h8) (by
      rintro (e | e)
      · exact node_ne_field hN2 ho htT hta (K := 512#u64) (by simp) e
      · rw [stA_eq] at e; exact node_ne_field hN2 ho htT hta (K := 3328#u64) (by simp) e)
  have kt23 : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 512 → K.val ≠ 3328 →
      L.mem s3 (core.num.U64.wrapping_add t K) = L.mem s2 (core.num.U64.wrapping_add t K) := fun K hK hK8 h5 h6 =>
    fw.mem_eq (field_aligned hta hK hK8) (by
      rintro (e | e)
      · have ev := congrArg UScalar.val e; rw [field_val hta hK, field_val hta (by simp)] at ev; simp at ev; omega
      · have ev := congrArg UScalar.val e; rw [stA_eq, field_val hta hK, field_val hta (by simp)] at ev; simp at ev; omega)
  have kΩ : ∀ w ∈ Ω, L.mem s3 w = L.mem s2 w := fun w hw =>
    fw.mem_eq ((homega w hw).1) (by
      rintro (e | e)
      · exact out_ne_field ((homega w hw).ksb k2) htT hta (K := 512#u64) (by simp) (congrArg UScalar.val e.symm)
      · rw [stA_eq] at e; exact out_ne_field ((homega w hw).ksb k2) htT hta (K := 3328#u64) (by simp) (congrArg UScalar.val e.symm))
  have s3k : L.ksb s3 = L.ksb s2 := fw.1
  have s3c : L.cpu s3 = L.cpu s2 := fw.2.1
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → L.mem s3 (L.nodeA x o) = L.mem s2 (L.nodeAt s1 (L.cpu s1) o) :=
    fun o ho h8 => by unfold LawfulStore.nodeA; rw [← n1' o, ← n12 o]; exact k23 o ho h8
  have keepN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → ¬ ChooseSwitchOff o.val →
      L.mem s2 (L.nodeAt s1 (L.cpu s1) o) = L.mem s1 (L.nodeAt s1 (L.cpu s1) o) := by
    intro o ho h8 hn
    have hmem : ∀ z ∈ [t, L.curW x], z ∈ T := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have n := qfoot_node (L := L) (s := s1) (W := [t, L.curW x]) (c := L.cpu s1) (P := ChooseSwitchOff) (t := t)
      hT hmem hN1 hN1 htT hN1 ho h8 (fun _ => hn) (fun _ => by unfold ChooseSwitchOff at hn; omega)
    refine ew.mem_eq (nodeAt_aligned hN1 ho h8) ?_
    rintro (hb | hb | hb)
    · exact n (Or.inl hb)
    · exact n (Or.inr (Or.inr (Or.inl hb)))
    · exact n (Or.inr (Or.inl hb))
  refine (WP.spec_ok _).2 ⟨?_, fcur, fst, ?_, by rw [c1] at finv; exact finv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hw1.trans (ew.mono fun b hb => ChooseSwitchW.ofKsb k1 c1 hb)).trans fw
  · have hK' : K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3592 ∧ K.val < 4096 ∧ K.val % 8 = 0 := by
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    rw [f512, ky K hK'.2.2.2.2.2.1 hK'.2.2.2.2.2.2 hK'.1 hK'.2.1 hK'.2.2.1 hK'.2.2.2.1 hK'.2.2.2.2.1]
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact kpT t htT 528#u64 (by simp)
    · exact kpT2 512#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [nd layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]; exact ecs
  · rw [nd layout.node.CONSUMED (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])]; exact eco
  · unfold LawfulStore.actionW; rw [s3c, nodeAt_of_ksb s3k, k23 _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])]
    exact ea
  · rw [nd layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])]; exact erp
  · rw [inqA_eq, kt23 _ (by simp) (by simp) (by simp) (by simp), ← inqA_eq]; exact eit
  · have hr3 : L.mem s3 (inqA (L.curW x)) = L.mem s2 (inqA (L.curW x)) :=
      fw.mem_eq (by rw [inqA_eq]; exact field_aligned (hT _ hct) (by simp) (by simp)) (by
        rintro (e | e)
        · rw [inqA_eq] at e
          exact field_ne (hT _ hct) hta (K1 := 3592#u64) (K2 := 512#u64) (by simp) (by simp) (fun e' => absurd e'.symm tne) e
        · rw [inqA_eq, stA_eq] at e
          exact field_ne (hT _ hct) hta (K1 := 3592#u64) (K2 := 3328#u64) (by simp) (by simp) (fun e' => absurd e'.symm tne) e)
    rw [hr3]; exact eir
  · rw [kΩ _ cwΩ, ecw]; exact hcw1
  · rw [kΩ _ hiΩ, erh]; exact hh1
  · rw [kΩ _ tiΩ, ert]; exact ht1
  · unfold LawfulStore.idleW
    rw [s3c, nodeAt_of_ksb s3k, k23 _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]), n12,
      keepN _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
        (by simp [layout.node.IDLE_THREAD, ChooseSwitchOff]),
      n1', kpN _ (by simp [layout.node.IDLE_THREAD])]
  · exact s3k.trans k2
  · exact s3c.trans (ew.2.1.trans c1)
  · intro K h1 h2 h512 h3328 h3480 h3488 h3496 h3504 h3592
    rw [kt23 K h1 h2 h512 h3328, ky K h1 h2 h3480 h3488 h3496 h3504 h3592, kpT2 K h1 h2 h3480 h3488 h3496 h3504]
  · rw [nd layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]),
      keepN _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN, ChooseSwitchOff]),
      n1']
    rw [kpN _ (by simp [layout.node.TIMER_MIN])]; exact htm
  · rw [nd layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD]),
      keepN _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD, ChooseSwitchOff]),
      n1']
    rw [kpN _ (by simp [layout.node.RELEASE_HEAD])]; exact hrh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **A `Yield` of the root thread that switches to another thread** (module docstring). -/
theorem syscall.yield.switchV (hA : P0.ArchTotal ar) (x : S) (a : A) {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {zo zt : Nat} {osc tsc hi ti c m t : U64} (h : SchedQueuesInv st T Cs Ω H x Q R) (hB : BoundInv st T Ac x)
    (hS : SgOK st Ω Sg x) (homega : ∀ y ∈ Ω, OutsideObjs st T Cs x y)
    (hosc : L.mem x (L.nodeA x layout.node.CUR_SC) = osc) (hq : SCq st x Ω osc zo) (hact : L.rmax x osc ≠ 0#u64)
    (hidle : L.mem x (L.nodeA x layout.node.IDLE_SC) ≠ osc) (hrr : L.rperiod x osc = 0#u64)
    (hhi : L.rhead x osc = hi) (hti : L.rtail x osc = ti) (hdist : hi ≠ ti)
    (hc : L.mem x (L.nodeA x layout.node.CONSUMED) = c) (hsc : L.mem x (scA (L.curW x)) = osc) (hosc0 : osc ≠ 0#u64)
    (hrinq0 : L.mem x (inqA (L.curW x)) = 0#u64) (hrun : Runnable (L.mem x (stA (L.curW x))))
    (hact0 : L.actionW x = 0#u64) (hmin : sporadic.min_budget ar a = ok m)
    (hge : m.val ≤ (core.num.U64.wrapping_add (L.mem x (raA osc hi)) (L.mem x (raA osc ti))).val) (hba : osc ∈ Ac)
    (hready : (L.mem x (rtA osc hi)).val ≤ (L.curTime x).val)
    (hQt : Q (L.cpu x) 255#u64 = [t]) (htst : L.mem x (stA t) = sched.TS_RESTART)
    (htinq : L.mem x (inqA t) = sched.Q_QUEUED) (hty : L.mem x (yieldA t) = 0#u64) (htsc : L.mem x (scA t) = tsc)
    (htsc0 : tsc ≠ 0#u64) (hne : tsc ≠ osc) (hpt : L.mem x (prioA t) = 255#u64) (hat : L.mem x (affA t) = L.cpu x)
    (hrp : L.mem x (prioA (L.curW x)) = 255#u64) (hra : L.mem x (affA (L.curW x)) = L.cpu x)
    (htin : SCin st x Ω tsc zt) (htr : L.rperiod x tsc = 0#u64) (htact : L.rmax x tsc ≠ 0#u64)
    (htY : ∀ w, Aligned w → InSC tsc zt w → ¬ YChgW st x osc hi ti w)
    (htm : L.mem x (L.nodeAt x (L.cpu x) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem x (L.nodeAt x (L.cpu x) layout.node.RELEASE_HEAD) = 0#u64)
    (hdt : L.mem x (core.num.U64.wrapping_add (L.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hdtY : ¬ YChgW st x osc hi ti (core.num.U64.wrapping_add (L.ksb x) layout.ks.DOMAIN_TIME)) :
    (do let (s1, a1) ← syscall.dispatch_syscall st ar x a fl4_abi.syscall.SysYield
        syscall.finish st ar s1 a1) ⦃ s' _ =>
      WritesIn st x s' (YieldW st x Q osc hi ti t) ∧
      L.curW s' = t ∧ L.mem s' (stA t) = sched.TS_RUNNING ∧
      L.mem s' (core.num.U64.wrapping_add t 512#u64) = L.mem x (core.num.U64.wrapping_add t 528#u64) ∧
      SchedQueuesInv st T Cs Ω H s' (Function.update (QApp st x Q) (L.cpu x)
        (Function.update (QApp st x Q (L.cpu x)) 255#u64 [L.curW x])) R ∧
      L.mem s' (L.nodeA x layout.node.CUR_SC) = tsc ∧ L.mem s' (L.nodeA x layout.node.CONSUMED) = 0#u64 ∧
      L.actionW s' = 0#u64 ∧ L.mem s' (L.nodeA x layout.node.REPROGRAM) = 0#u64 ∧
      L.mem s' (inqA t) = 0#u64 ∧ L.mem s' (inqA (L.curW x)) = sched.Q_QUEUED ∧
      L.mem s' (core.num.U64.wrapping_add osc layout.sc.CONSUMED) =
        core.num.U64.wrapping_add (L.mem x (core.num.U64.wrapping_add osc layout.sc.CONSUMED)) c ∧
      L.mem s' (raA osc hi) = core.num.U64.wrapping_add (L.mem x (raA osc hi)) (L.mem x (raA osc ti)) ∧
      L.mem s' (raA osc ti) = 0#u64 ∧ L.idleW s' = L.idleW x ∧
      L.ksb s' = L.ksb x ∧ L.cpu s' = L.cpu x ∧
      (∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 512 → K.val ≠ 3328 → K.val ≠ 3480 → K.val ≠ 3488 →
        K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3592 →
        L.mem s' (core.num.U64.wrapping_add t K) = L.mem x (core.num.U64.wrapping_add t 528#u64)) ∧
      L.mem s' (L.nodeA x layout.node.TIMER_MIN) = 0#u64 ∧ L.mem s' (L.nodeA x layout.node.RELEASE_HEAD) = 0#u64 ⦄ := by
  have hG := syscall.yield.switchG (ts := sched.TS_RESTART) (K := 528#u64) hA x a h hB hS homega hosc hq hact hidle hrr hhi hti hdist hc hsc hosc0 hrinq0 hrun hact0 hmin hge hba hready hQt htst (Or.inl ⟨rfl, rfl⟩) htinq hty htsc htsc0 hne hpt hat hrp hra htin htr htact htY htm hrh hdt hdtY
  exact hG

end sw

end Fl4ProofsA64.P1
