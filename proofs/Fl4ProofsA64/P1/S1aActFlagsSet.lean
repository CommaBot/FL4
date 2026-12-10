import Fl4ProofsA64.P1.S1aActTrapStep
import Fl4ProofsA64.P2.AccessIoEnt

/-!
P1 (aarch64, Wave 33 slot 5): **`Send` of `TCBSetFlags` to the current thread's own `Thread` cap, with the written value**
(store-generic; the instance at `S2` is `S1aActFlagsSetS2`).

* **`sched.set_thread_state.curRun`**: for the current thread with action `RESUME_CURRENT`, setting `RUNNING` / `RESTART` on a
  schedulable thread is exactly the write of the `STATE` word.
* **`syscall.dispatch_syscall.setFlags`**: under the register / cap / message facts, `dispatch_syscall` at `SysSend` takes the success
  branch of `decode_set_flags` (message length 2, `clear = 0`, `set = TRAP_SYSCALLS`, no reply words) and ends in
  `wr (wr (wr s STATE Restart) FLAGS TRAP_SYSCALLS) STATE Running`.
* **`syscall.finish.resumeW`**: with nothing due, action `RESUME_CURRENT`, the current thread running and not yielding, `finish`
  writes only `SwB` (node words other than `CUR_THREAD`, and the current SC).

Depends on `P2` (`P2.AccessIoEnt`: `SwOK.of_bxi`, `SwOK.schedRes`; `FootTimerFin`: `schedule_res_eq`, `awaken.guard_none`).
Premises: none beyond the stated state facts. No `[S]`/`[J]`/`[W]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P2.PathObl

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, core.num.U64.MAX, U64.rMax]))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **Setting a runnable state on the current, schedulable thread only writes `STATE`** (module docstring). -/
theorem sched.set_thread_state.curRun {s : S} {t v c : U64}
    (hcur : L.curW (L.wr s (stA t) v) = t)
    (hact : L.actionW (L.wr s (stA t) v) = 0#u64)
    (hv : v = sched.TS_RUNNING ∨ v = sched.TS_RESTART)
    (hst : L.mem (L.wr s (stA t) v) (stA t) = v)
    (hsc : L.mem (L.wr s (stA t) v) (scA t) = c) (hc0 : c ≠ 0#u64)
    (hrm : L.mem (L.wr s (stA t) v) (core.num.U64.wrapping_add c layout.sc.REFILL_MAX) ≠ 0#u64)
    (hq : L.mem (L.wr s (stA t) v) (inqA t) &&& sched.Q_RELEASE = 0#u64) :
    sched.set_thread_state st s t v = ok (L.wr s (stA t) v) := by
  have w : obj.Tcb.set_state st t s v = ok (L.wr s (stA t) v) :=
    eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) s t v) |>.trans (by rfl)
  unfold sched.set_thread_state
  rw [w, bind_ok]
  generalize e : L.wr s (stA t) v = s1 at hcur hact hst hsc hrm hq
  have run : sched.is_runnable st s1 t = ok true := by
    unfold sched.is_runnable
    have r : obj.Tcb.state st t s1 = ok v := by
      rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s1 t)]; exact congrArg ok hst
    rw [r, bind_ok]
    rcases hv with rfl | rfl
    · simp
    · split <;> simp
  have scv : obj.Tcb.sc st t s1 = ok c := by
    rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s1 t)]; exact congrArg ok hsc
  have sch : sched.is_schedulable st s1 t = ok true := by
    unfold sched.is_schedulable
    rw [run, bind_ok, if_pos rfl, scv, bind_ok]
    have n : obj.Sc.is_null c = ok false := by
      unfold obj.Sc.is_null; exact congrArg ok (decide_eq_false hc0)
    rw [n, bind_ok]
    have act : sporadic.sc_active st s1 c = ok true := by
      unfold sporadic.sc_active obj.Sc.refill_max
      simp only [lift, bind_ok, L.read_eq]
      refine congrArg ok (decide_eq_true ?_)
      have : (L.mem s1 (core.num.U64.wrapping_add c layout.sc.REFILL_MAX)).val ≠ 0 := fun h =>
        hrm (UScalar.eq_of_val_eq (by simpa using h))
      scalar_tac
    simp only [Bool.false_eq_true, if_false]
    rw [act, bind_ok, if_pos rfl]
    have rq : sched.in_release_queue st s1 t = ok false := by
      unfold sched.in_release_queue
      have i : obj.Tcb.in_queues st t s1 = ok (L.mem s1 (inqA t)) := by
        rw [eq_of_spec_fd (obj.Tcb.in_queues.spec (L := L) s1 t)]
      rw [i, bind_ok]
      simp only [lift, bind_ok, hq, bne_self_eq_false]
    rw [rq, bind_ok]
    rfl
  have a : sched.action st s1 = ok 0#u64 := by
    unfold sched.action
    rw [L.cur_cpu_eq, bind_ok, node_get_ok]
    exact congrArg ok hact
  have res : (0#u64 : U64) = sched.ACTION_RESUME_CURRENT := by unfold sched.ACTION_RESUME_CURRENT; rfl
  unfold sched.schedule_tcb
  rw [cur_thread_ok, bind_ok, hcur]
  have eqt : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t = ok true := by
    simp [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq]
  rw [eqt, bind_ok, if_pos rfl, a, bind_ok, if_pos res, sch, bind_ok, if_pos rfl]

/-! ## `dispatch_syscall` at `SysSend` -/

/-- **A read of an aligned word other than the written one.** -/
theorem LawfulStore.mem_wr_off {s : S} {a v b : U64} (ha : Aligned a) (hb : Aligned b) (h : b ≠ a) :
    L.mem (L.wr s a v) b = L.mem s b := L.mem_wr_ne ha hb (fun e => h (UScalar.eq_of_val_eq e).symm)

/-- **The written word.** -/
theorem LawfulStore.mem_wr_on {s : S} {a v : U64} (ha : Aligned a) : L.mem (L.wr s a v) a = v := by
  rw [L.mem_wr _ _ _ _ ha ha, if_pos rfl]

set_option maxHeartbeats 4000000 in
/-- **`Send` of `TCBSetFlags(0, TRAP_SYSCALLS)` to the current thread** (module docstring). -/
theorem syscall.dispatch_syscall.setFlags {A : Type} {ar : machine.Arch A} {T : Set U64} {s : S} (a : A)
    {t c cptr buf bl : U64} {slot : obj.Slot}
    (htT : t ∈ T) (ht : TcbAddr t) (np : NodePlaced st T s (L.cpu s))
    (hcur : L.curW s = t) (hact : L.actionW s = 0#u64) (hst : L.mem s (stA t) = sched.TS_RUNNING)
    (hsc : L.mem s (scA t) = c) (hc0 : c ≠ 0#u64)
    (hca : Aligned (core.num.U64.wrapping_add c layout.sc.REFILL_MAX))
    (hcs : core.num.U64.wrapping_add c layout.sc.REFILL_MAX ≠ stA t)
    (hcf : core.num.U64.wrapping_add c layout.sc.REFILL_MAX ≠ core.num.U64.wrapping_add t 3456#u64)
    (hrm : L.mem s (core.num.U64.wrapping_add c layout.sc.REFILL_MAX) ≠ 0#u64)
    (hq : L.mem s (inqA t) &&& sched.Q_RELEASE = 0#u64)
    (hcap : obj.Tcb.reg st t s layout.reg.CAP = ok cptr)
    (hmi : msg.msg_info st s t =
      ok { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 2#u64 })
    (hlk : cspace.lookup_slot st s t cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hc : obj.Slot.cap st slot s = ok (.Thread t))
    (hbuf : msg.lookup_ipc_buffer st s false t = ok buf)
    (hex : ipc.lookup_extra_caps st s t buf
      { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 2#u64 } = ok (.Ok ipc.NO_EXTRA_CAPS))
    (haff : L.mem s (affA t) = L.cpu s) (hvc : vcpu.bound st s t = ok 0#u64)
    (ha0 : msg.syscall_arg st s t buf 0#u64 = ok 0#u64)
    (ha1 : msg.syscall_arg st s t buf 1#u64 = ok 2#u64)
    (hfl : L.mem s (core.num.U64.wrapping_add t 3456#u64) = 0#u64) :
    syscall.dispatch_syscall st ar s a fl4_abi.syscall.SysSend =
      ok (L.wr (L.wr (L.wr s (stA t) sched.TS_RESTART) (core.num.U64.wrapping_add t 3456#u64) 2#u64) (stA t)
        sched.TS_RUNNING, a) ∧
    syscall.decode_invocation st ar s a 17#u64 2#u64 slot (.Thread t) true false false false buf ipc.NO_EXTRA_CAPS =
      ok (.Ok (), L.wr (L.wr (L.wr s (stA t) sched.TS_RESTART) (core.num.U64.wrapping_add t 3456#u64) 2#u64) (stA t)
        sched.TS_RUNNING, a) ∧
    sched.set_thread_state st s t sched.TS_RESTART = ok (L.wr s (stA t) sched.TS_RESTART) ∧
    sched.set_thread_state st (L.wr (L.wr s (stA t) sched.TS_RESTART) (core.num.U64.wrapping_add t 3456#u64) 2#u64) t
        sched.TS_RUNNING =
      ok (L.wr (L.wr (L.wr s (stA t) sched.TS_RESTART) (core.num.U64.wrapping_add t 3456#u64) 2#u64) (stA t)
        sched.TS_RUNNING) := by
  set F := core.num.U64.wrapping_add t 3456#u64 with hF
  set s1 := L.wr s (stA t) sched.TS_RESTART with hs1
  set s2 := L.wr s1 F 2#u64 with hs2
  set s3 := L.wr s2 (stA t) sched.TS_RUNNING with hs3
  have aS : Aligned (stA t) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have aF : Aligned F := field_aligned ht (by simp) (by simp)
  have aQ : Aligned (inqA t) := field_aligned (K := 3592#u64) ht (by simp) (by simp)
  have aC : Aligned (scA t) := field_aligned (K := 3464#u64) ht (by simp) (by simp)
  have fne : ∀ K : U64, K.val < 4096 → K.val ≠ 3328 → core.num.U64.wrapping_add t K ≠ stA t := fun K hK h => by
    rw [stA_eq]; exact field_ne ht ht hK (by simp) (fun _ => by simpa using h)
  have fneF : ∀ K : U64, K.val < 4096 → K.val ≠ 3456 → core.num.U64.wrapping_add t K ≠ F := fun K hK h =>
    field_ne ht ht hK (by simp) (fun _ => by simpa using h)
  have hFS : F ≠ stA t := fne 3456#u64 (by simp) (by simp)
  have nS : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ stA t := fun o ho => by
    rw [stA_eq]; exact node_ne_field np ho htT ht (by simp)
  have nF : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ F := fun o ho =>
    node_ne_field np ho htT ht (by simp)
  -- reads off the two written words are those of `s`
  have off1 : ∀ b, Aligned b → b ≠ stA t → L.mem s1 b = L.mem s b := fun b hb h =>
    LawfulStore.mem_wr_off aS hb h
  have off2 : ∀ b, Aligned b → b ≠ stA t → b ≠ F → L.mem s2 b = L.mem s b := fun b hb h h' =>
    (LawfulStore.mem_wr_off aF hb h').trans (off1 b hb h)
  have off3 : ∀ b, Aligned b → b ≠ stA t → b ≠ F → L.mem s3 b = L.mem s b := fun b hb h h' =>
    (LawfulStore.mem_wr_off aS hb h).trans (off2 b hb h h')
  have k1 : L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s := ⟨by simp [hs1], by simp [hs1]⟩
  have k3 : L.ksb s3 = L.ksb s ∧ L.cpu s3 = L.cpu s := ⟨by simp [hs3, hs2, hs1], by simp [hs3, hs2, hs1]⟩
  have na : ∀ (x : S), L.ksb x = L.ksb s → ∀ o, L.nodeAt x (L.cpu x) o = L.nodeAt s (L.cpu x) o := fun x h o =>
    nodeAt_of_ksb h _ _
  have node1 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s1 (L.nodeAt s1 (L.cpu s1) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 => by
    rw [na s1 k1.1, k1.2]; exact off1 _ (nodeAt_aligned np ho h8) (nS o ho)
  have node3 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s3 (L.nodeAt s3 (L.cpu s3) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 => by
    rw [na s3 k3.1, k3.2]; exact off3 _ (nodeAt_aligned np ho h8) (nS o ho) (nF o ho)
  have hF0 : L.mem s1 F = 0#u64 := (off1 F aF hFS).trans hfl
  -- `restart_caller`
  have rs1 : sched.set_thread_state st s t sched.TS_RESTART = ok s1 := by
    refine sched.set_thread_state.curRun (c := c) ?_ ?_ (Or.inr rfl) (LawfulStore.mem_wr_on aS) ?_ hc0 ?_ ?_
    · exact (node1 layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
        (by simp [layout.node.CUR_THREAD])).trans hcur
    · exact (node1 layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])).trans hact
    · exact (off1 _ aC (fne _ (by simp) (by simp))).trans hsc
    · change L.mem s1 _ ≠ 0#u64
      rw [off1 _ hca hcs]; exact hrm
    · change L.mem s1 (inqA t) &&& _ = _
      rw [off1 (inqA t) aQ (fne 3592#u64 (by simp) (by simp))]; exact hq
  -- the running write
  have rs3 : sched.set_thread_state st s2 t sched.TS_RUNNING = ok s3 := by
    refine sched.set_thread_state.curRun (c := c) ?_ ?_ (Or.inl rfl) (LawfulStore.mem_wr_on aS) ?_ hc0 ?_ ?_
    · exact (node3 layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
        (by simp [layout.node.CUR_THREAD])).trans hcur
    · exact (node3 layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])).trans hact
    · exact (off3 _ aC (fne _ (by simp) (by simp)) (fneF _ (by simp) (by simp))).trans hsc
    · change L.mem s3 _ ≠ 0#u64
      rw [off3 _ hca hcs hcf]; exact hrm
    · change L.mem s3 (inqA t) &&& _ = _
      rw [off3 (inqA t) aQ (fne 3592#u64 (by simp) (by simp)) (fneF 3592#u64 (by simp) (by simp))]; exact hq
  -- the decode
  have st3 : L.mem s3 (stA t) = sched.TS_RUNNING := LawfulStore.mem_wr_on aS
  have ct : sched.cur_thread st s = ok t := by rw [cur_thread_ok, hcur]
  have affv : obj.Tcb.affinity st t s = ok (L.cpu s) := by
    rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s t)]; exact congrArg ok haff
  have stall : smp.remote_tcb_stall st ar s a t = ok (s, a) := by
    unfold smp.remote_tcb_stall
    rw [affv, bind_ok, L.cur_cpu_eq, bind_ok]
    simp [hvc]
  have dsf : tcb.decode_set_flags st ar s a t
      { length := 2#u64, buf, call := false, slot, extra := ipc.NO_EXTRA_CAPS } = ok (.Ok (), s3, a) := by
    have arg0 : tcb.arg st s { length := 2#u64, buf, call := false, slot, extra := ipc.NO_EXTRA_CAPS } 0#u64 =
        ok 0#u64 := by unfold tcb.arg; rw [ct, bind_ok]; exact ha0
    have arg1 : tcb.arg st s { length := 2#u64, buf, call := false, slot, extra := ipc.NO_EXTRA_CAPS } 1#u64 =
        ok 2#u64 := by unfold tcb.arg; rw [ct, bind_ok]; exact ha1
    have rc : tcb.restart_caller st s = ok s1 := by unfold tcb.restart_caller; rw [ct, bind_ok]; exact rs1
    have fr : obj.Tcb.flags st t s1 = ok 0#u64 := by rw [flags_ok]; exact congrArg ok hF0
    have fw : obj.Tcb.set_flags st t s1 2#u64 = ok s2 := by
      rw [eq_of_spec_fd (obj.Tcb.set_flags.wr s1 t 2#u64)]
    have m : (2#u64 : U64) &&& fl4_abi.consts.tcb_flag.MASK = 2#u64 := by
      simp only [fl4_abi.consts.tcb_flag.MASK, fl4_abi.consts.tcb_flag.FPU_DISABLED,
        fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]; rfl
    have o : (0#u64 &&& (~~~ (0#u64 : U64))) ||| (2#u64 : U64) = 2#u64 := by rfl
    have fp : (2#u64 : U64) &&& fl4_abi.consts.tcb_flag.FPU_DISABLED = 0#u64 := by
      simp only [fl4_abi.consts.tcb_flag.FPU_DISABLED]; rfl
    unfold tcb.decode_set_flags
    rw [if_neg (by simp), ct, bind_ok, arg0, bind_ok, arg1, bind_ok, rc, bind_ok, fr, bind_ok]
    simp only [lift, bind_ok, m, o]
    rw [fw, bind_ok]
    simp only [fp, bne_self_eq_false, Bool.false_eq_true, if_false]
    rw [rs3, bind_ok]
  have dec : tcb.decode st ar s a 17#u64 t
      { length := 2#u64, buf, call := false, slot, extra := ipc.NO_EXTRA_CAPS } = ok (.Ok (), s3, a) := by
    have hl : (17#u64 : U64) = fl4_abi.label.TCBSetFlags := by simp [fl4_abi.label.TCBSetFlags]
    unfold tcb.decode
    rw [stall, bind_ok]
    simp only [uncurry_apply_pair]
    iterate 22 rw [if_neg (by rw [hl]; lbl_ne)]
    rw [if_pos hl]
    exact dsf
  have di : syscall.decode_invocation st ar s a 17#u64 2#u64 slot (.Thread t) true false false false buf
      ipc.NO_EXTRA_CAPS = ok (.Ok (), s3, a) := by
    unfold syscall.decode_invocation
    rw [ct, bind_ok]
    simp only [Bool.false_eq_true, if_false]
    exact dec
  have hi : syscall.handle_invocation st ar s a false true false false cptr = ok (.Ok (), s3, a) := by
    have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
    have state : obj.Tcb.state st t s3 = ok sched.TS_RUNNING := by
      rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s3 t)]; exact congrArg ok st3
    have ne : sched.TS_RUNNING ≠ sched.TS_RESTART := by
      simp [sched.TS_RUNNING, sched.TS_RESTART]
    unfold syscall.handle_invocation
    rw [ct, bind_ok, hmi, bind_ok, hlk, bind_ok]
    try simp only
    rw [hc, bind_ok, hbuf, bind_ok, hex, bind_ok]
    try simp only
    rw [n, if_neg (by scalar_tac), bind_ok]
    try simp only
    rw [di, bind_ok]
    simp [state, ne]
  have creg : obj.Tcb.reg st t s layout.reg.REPLY = ok (L.mem s (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add t layout.tcb.REGS) (core.num.U64.wrapping_mul layout.reg.REPLY 8#u64))) := by
    unfold obj.Tcb.reg; simp only [lift, bind_ok, L.read_eq]
  refine ⟨?_, di, rs1, rs3⟩
  unfold syscall.dispatch_syscall
  rw [ct, bind_ok, hcap, bind_ok, creg, bind_ok, if_pos rfl, hi, bind_ok]
  simp only [uncurry_apply_pair, syscall.after_invocation, bind_ok]

/-- **The memory after the three writes**: `STATE` running, `FLAGS = TRAP_SYSCALLS`, every other aligned word as at `s`. -/
theorem syscall.setFlags.mem {s : S} {t : U64} (ht : TcbAddr t) :
    let x := L.wr (L.wr (L.wr s (stA t) sched.TS_RESTART) (core.num.U64.wrapping_add t 3456#u64) 2#u64) (stA t)
      sched.TS_RUNNING
    L.ksb x = L.ksb s ∧ L.cpu x = L.cpu s ∧ L.mem x (stA t) = sched.TS_RUNNING ∧
      L.mem x (core.num.U64.wrapping_add t 3456#u64) = 2#u64 ∧
      ∀ b, Aligned b → b ≠ stA t → b ≠ core.num.U64.wrapping_add t 3456#u64 → L.mem x b = L.mem s b := by
  intro x
  have aS : Aligned (stA t) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have aF : Aligned (core.num.U64.wrapping_add t 3456#u64) := field_aligned ht (by simp) (by simp)
  have hFS : core.num.U64.wrapping_add t 3456#u64 ≠ stA t := fun h => by
    rw [stA_eq] at h
    exact field_ne (K1 := 3456#u64) (K2 := 3328#u64) ht ht (by simp) (by simp) (fun _ => by simp) h
  refine ⟨by simp [x], by simp [x], LawfulStore.mem_wr_on aS, ?_, fun b hb h1 h2 => ?_⟩
  · exact (LawfulStore.mem_wr_off aS aF hFS).trans (LawfulStore.mem_wr_on aF)
  · exact (LawfulStore.mem_wr_off aS hb h1).trans
      ((LawfulStore.mem_wr_off aF hb h2).trans (LawfulStore.mem_wr_off aS hb h1))

/-! ## `finish` with the action `RESUME_CURRENT` and nothing due -/

/-- `st` answers as itself: the instances `guard_none` needs. -/
local instance : GRd st st (fun _ => True) :=
  { ks_base := rfl, cur_cpu := rfl, frame_masks := rfl, read := fun _ _ => rfl, read_pair := fun _ _ _ => rfl }

local instance : GWr st st (fun _ => True) :=
  { ks_base := rfl, cur_cpu := rfl, frame_masks := rfl, write := fun _ _ _ => rfl }

set_option maxHeartbeats 4000000 in
/-- **`finish` with nothing due writes only `SwB`** (module docstring). -/
theorem syscall.finish.resumeW {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {T Cs Ω : Set U64} {x y : S}
    {c : U64} {zc : Nat} {a a1 : A} (F : SwOK st T Cs Ω (fun _ => True) (fun _ => True) x c zc)
    (hact : L.actionW x = sched.ACTION_RESUME_CURRENT)
    (htm : L.mem x (L.nodeAt x (L.cpu x) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem x (L.nodeAt x (L.cpu x) layout.node.RELEASE_HEAD) = 0#u64)
    (hy : L.mem x (yieldA (L.curW x)) = 0#u64) (hst : L.mem x (stA (L.curW x)) = sched.TS_RUNNING)
    (e : syscall.finish st ar x a = ok (y, a1)) : WritesIn st x y (SwB st x c zc) := by
  have aw : sched.awaken st ar x a = ok (x, a) :=
    Fl4ProofsA64.P2.PathObl.LT.sched.awaken.guard_none (st := st) (gS := st) (R := fun _ => True)
      ar x a trivial trivial trivial htm hrh
  have ac : sched.action st x = ok sched.ACTION_RESUME_CURRENT := by
    unfold sched.action
    rw [L.cur_cpu_eq, bind_ok, node_get_ok]
    exact congrArg ok hact
  unfold syscall.finish at e
  rw [Fl4ProofsA64.P2.PathObl.LT.schedule_res_eq st ar x a aw ac] at e
  obtain ⟨⟨y1, a2⟩, h1, e⟩ := bind_eq_ok e
  have w := F.schedRes hA h1
  have ec : L.curW y1 = L.curW x := F.curM w
  have ht := F.tp _ F.cT
  have yv : L.mem y1 (yieldA (L.curW x)) = 0#u64 := by
    have := F.tcbM w (t := L.curW x) (K := 3472#u64) F.cT (by simp) (by simp)
    exact (show L.mem y1 (yieldA (L.curW x)) = L.mem x (yieldA (L.curW x)) from this).trans hy
  have sv : L.mem y1 (stA (L.curW x)) = sched.TS_RUNNING := by
    have := F.tcbM w (t := L.curW x) (K := 3328#u64) F.cT (by simp) (by simp)
    rw [stA_eq] at hst ⊢
    exact this.trans hst
  have act : sched.activate_thread st ar y1 a2 = ok (y1, a2) := by
    have yt : obj.Tcb.yield_to st (L.curW x) y1 = ok 0#u64 := by
      rw [eq_of_spec_fd (obj.Tcb.yield_to.spec (L := L) y1 _)]; exact congrArg ok yv
    have sr : obj.Tcb.state st (L.curW x) y1 = ok sched.TS_RUNNING := by
      rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) y1 _)]; exact congrArg ok sv
    have ne : sched.TS_RUNNING ≠ sched.TS_RESTART := by simp [sched.TS_RUNNING, sched.TS_RESTART]
    unfold sched.activate_thread
    rw [cur_thread_ok, ec, bind_ok, yt, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false, bind_ok, uncurry_apply_pair]
    rw [sr, bind_ok, if_neg ne]
  simp only [uncurry_apply_pair] at e
  rw [act, bind_ok] at e
  simp only [uncurry_apply_pair] at e
  rw [cur_thread_ok, ec, bind_ok,
    (Fl4ProofsA64.P2.PathObl.LT.vcpu.check.guard_running (R := fun _ => True) (st := st) (gS := st) ar y1 a2 _ trivial sv).2] at e
  have := ok_inj_ff e
  simp only [Prod.mk.injEq] at this
  rw [← this.1]; exact w
end
end Fl4ProofsA64.P1.W7.R.ST
