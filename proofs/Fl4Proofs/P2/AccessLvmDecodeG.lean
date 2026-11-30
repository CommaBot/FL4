/-
# P2 (localvm, line P2-LVM gen 3): **the leaves of `vcpu.decode`'s state arms on a guarded store**

For a store `gS` answering the reads `R` and the writes `W` as `st` (`PathObl.GRd` / `GWr`):

* **`vcpu.stall.guardC`** / `vcpu.stall_cur`: the stall of a VCPU bound to a thread of this core (`v.TCB = t`,
  `t`'s `AFFINITY` this core) reads `v.TCB` and `t`'s `AFFINITY` and stalls nothing;
* **`vcpu.read_vmcs.guard`**: the VMCS shadow word read (`vcpu.set` / `write_vmcs` / `vcpu.get` are
  `vset_guard` / `wvmcs_guard` / `vcpu.get.guard`);
* **`vcpu.reply.guard`**: the reply of a VCPU invocation (the current thread's IPC buffer lookup, its `R10`,
  `BADGE`, `MSG_INFO` registers, then `set_thread_state RUNNING` at the state after those register writes);
* **`vcpu.decode_loop0.guard`**: `X86VCPUWriteRegisters`' loop (its 15 syscall arguments: the registers and, past
  `N_MSG_REGISTERS`, the IPC-buffer words `buf + 8(i+1)`, `4 ≤ i < 15`; the VCPU's `REGS` words written);
* `vcpu.msr_addr.vew`: an MSR's VCPU word is an aligned non-binding word of the VCPU (`VEW`).

No named premises (hypotheses about the guarded store and the state only).
-/
import Fl4Proofs.P2.AccessLvmDecode
import Fl4Proofs.P2.AccessLvmEnterV
import Fl4Proofs.P2.InvCMAcc
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (Regs bind_guard_congr loop_guard_congr)

/-- The registers of `t`, as a write set. -/
def RegW (t b : U64) : Prop := ∃ r : U64, r.val < 384 ∧ b = regA t r

/-- A VCPU word at a constant non-binding offset. -/
theorem vew_c (v : U64) {o : U64} (h1 : o.val < 32768) (h8 : o.val % 8 = 0)
    (hg : o.val ≠ 20480 ∧ o.val ≠ 20488 ∧ o.val ≠ 20496) : VEW v (core.num.U64.wrapping_add v o) :=
  ⟨o, h1, h8, by unfold OwnMapV.VcpuGate; omega, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **An MSR's VCPU word is a `VEW` word.** -/
theorem vcpu.msr_addr.vew {v f x : U64} {amd : Bool} (h : vcpu.msr_addr v f amd = ok (some x)) : VEW v x := by
  unfold vcpu.msr_addr at h
  split at h
  · simp only [lift, bind_ok] at h
    cases ok_inj_ff h
    exact vew_c v (by simp [vcpu.XCR0]) (by simp [vcpu.XCR0]) (by simp [vcpu.XCR0])
  split at h
  · simp only [lift, bind_ok] at h
    cases ok_inj_ff h
    exact vew_c v (by simp [vcpu.VM_IBPB_DEFER]) (by simp [vcpu.VM_IBPB_DEFER]) (by simp [vcpu.VM_IBPB_DEFER])
  split at h
  · obtain ⟨o, eo, h⟩ := bind_eq_ok h
    rcases o with _ | k
    · have e := ok_inj_ff h; cases e
    simp only [core.option.Option.map, bind_ok, bind_tc_ok, vcpu.msr_addr.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64,
      vcpu.msr_addr.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once] at h
    cases ok_inj_ff h
    unfold vcpu.svm_msr at eo
    split at eo
    all_goals first
      | (have e := ok_inj_ff eo; cases e)
      | (obtain ⟨i, ei, eo⟩ := bind_eq_ok eo
         have e := Option.some.inj (ok_inj_ff eo)
         subst e
         simp only [vcpu.svm.STAR, vcpu.svm.LSTAR, vcpu.svm.CSTAR, vcpu.svm.SFMASK, vcpu.svm.KERNEL_GS_BASE,
           vcpu.svm.CR2] at ei
         have ev := PathObl.lv_addv ei (by simp only [vcpu.svm.SAVE]; scalar_tac)
         simp only [vcpu.svm.SAVE] at ev
         simp at ev
         exact vew_c (o := i) v (by omega) (by omega) (by omega))
  split at h
  · simp only [lift, bind_ok] at h
    cases ok_inj_ff h
    exact vew_c v (by simp [vcpu.CR2]) (by simp [vcpu.CR2]) (by simp [vcpu.CR2])
  obtain ⟨o, eo, h⟩ := bind_eq_ok h
  rcases o with _ | k
  · have e := ok_inj_ff h; cases e
  simp only [core.option.Option.map, bind_ok, bind_tc_ok, lift,
    vcpu.msr_addr.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64,
    vcpu.msr_addr.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once] at h
  cases ok_inj_ff h
  have hk : k.val < 5 := by
    unfold vcpu.msr_slot at eo
    split at eo <;> (have e := ok_inj_ff eo; cases e) <;> simp
  have hm : (core.num.U64.wrapping_mul k 8#u64).val = 8 * k.val := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  rw [wadd_assoc _ _ _ (by rw [hm]; simp [vcpu.MSRS]; omega)]
  have ha : (core.num.U64.wrapping_add vcpu.MSRS (core.num.U64.wrapping_mul k 8#u64)).val = 20864 + 8 * k.val := by
    simp [core.num.U64.wrapping_add_val_eq, hm, U64.size_def, U64.numBits, vcpu.MSRS]; omega
  exact vew_c v (by rw [ha]; omega) (by rw [ha]; omega) (by rw [ha]; omega)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
variable {A : Type} (ar : machine.Arch A)

/-- The stall of a VCPU bound to a thread of this core stalls nothing. -/
theorem vcpu.stall_cur (X : S) (a : A) (v : U64) {t : U64}
    (et : L.mem X (core.num.U64.wrapping_add v vcpu.TCB) = t) (hy : L.mem X (affA t) = L.cpu X) :
    vcpu.stall st ar X a v = (do let a1 ← ar.vcpu_barrier a; ok (X, a1)) := by
  unfold vcpu.stall
  have eg : vcpu.get st X v vcpu.TCB = ok t := by unfold vcpu.get; simp only [lift, bind_ok, L.read_eq, et]
  rw [eg]
  simp only [bind_ok, obj.Tcb.is_null]
  refine bind_guard_congr rfl fun a1 _ => ?_
  split
  · rfl
  · exact stall_none ar X a1 t hy

/-- **The stall of a VCPU bound to a thread of this core, guarded** (module docstring). -/
theorem vcpu.stall.guardC (X : S) (a : A) (v : U64) {t : U64}
    (rT : R (core.num.U64.wrapping_add v vcpu.TCB)) (et : L.mem X (core.num.U64.wrapping_add v vcpu.TCB) = t)
    (rA : R (affA t)) (hy : L.mem X (affA t) = L.cpu X) :
    vcpu.stall gS ar X a v = vcpu.stall st ar X a v := by
  rw [vcpu.stall_cur ar X a v et hy]
  unfold vcpu.stall
  have eg : vcpu.get st X v vcpu.TCB = ok t := by unfold vcpu.get; simp only [lift, bind_ok, L.read_eq, et]
  rw [vcpu.get.guard X v _ rT, eg]
  simp only [bind_ok, obj.Tcb.is_null]
  refine bind_guard_congr rfl fun a1 _ => ?_
  split
  · rfl
  · unfold smp.remote_tcb_stall
    rw [PathObl.obj.Tcb.affinity.guard t X rA, PathObl.gst_cur_cpu (g := gS), aff_ok, L.cur_cpu_eq, hy]
    simp

/-- **The VMCS shadow word read, guarded.** -/
theorem vcpu.read_vmcs.guard (X : S) (v f : U64) {b : U64} (hb : vcpu.vmcs_addr v f = ok b) (h : R b) :
    vcpu.read_vmcs gS X v f = vcpu.read_vmcs st X v f := by
  unfold vcpu.read_vmcs
  rw [hb]
  simp only [bind_ok]
  exact PathObl.gst_read h

/-- A register write of `t` is in `RegW t`. -/
theorem wi_reg {X : S} {t r x : U64} (ht : TcbAddr t) (hr : r.val < 384) :
    WritesIn st X (L.wr X (regA t r) x) (RegW t) := by
  obtain ⟨K, hK, e⟩ := regA_eq ht hr
  have ha : Aligned (regA t r) := by rw [e]; exact field_aligned ht (by omega) (by omega)
  exact (writesIn_wr ha).mono fun b hb => ⟨r, hr, hb⟩

/-- `msg.set_mr` of the first message register: the `R10` write. -/
theorem set_mr0_ok (X : S) (t buf x : U64) :
    msg.set_mr st X t buf 0#u64 x = ok (1#u64, L.wr X (regA t layout.reg.R10) x) := by
  have h0 : (0#u64 : U64) < msg.N_MSG_REGISTERS := by rw [PathObl.n_msg_regs]; scalar_tac
  unfold msg.set_mr
  simp only [if_pos h0, PathObl.msg_register_zero, bind_ok, PathObl.set_reg_ok', lift]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The reply of a VCPU invocation, guarded** (module docstring). -/
theorem vcpu.reply.guard (X : S) (call : Bool) (val : U64) {sl : U64} (ht : TcbAddr (L.curW X))
    (hc : R (L.nodeAt X (L.cpu X) layout.node.CUR_THREAD))
    (hsl : obj.Tcb.slot (L.curW X) layout.tcb.SLOT_BUFFER = ok sl)
    (hI : R (core.num.U64.wrapping_add (L.curW X) 3512#u64)) (hR0 : R sl)
    (hR8 : R (core.num.U64.wrapping_add sl 8#u64)) (hrw : Regs W (L.curW X))
    (hst : ∀ Y, WritesIn st X Y (RegW (L.curW X)) →
      sched.set_thread_state gS Y (L.curW X) sched.TS_RUNNING =
        sched.set_thread_state st Y (L.curW X) sched.TS_RUNNING) :
    vcpu.reply gS X call val = vcpu.reply st X call val := by
  unfold vcpu.reply
  rw [PathObl.sched.cur_thread.guard X hc, cur_thread_ok]
  simp only [bind_ok]
  cases call
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact hst X (WritesIn.refl X _)
  · simp only [↓reduceIte]
    refine bind_guard_congr ?_ fun Y hY => ?_
    · rw [PathObl.msg.lookup_ipc_buffer.guard X true _ hsl hI hR0 hR8]
      refine bind_guard_congr rfl fun b _ => ?_
      rw [PathObl.msg.set_mr.guard0 X _ b val (hrw layout.reg.R10 (by simp [layout.reg.R10]))]
      refine bind_guard_congr rfl fun p _ => ?_
      obtain ⟨n, s2⟩ := p
      show (do
          let s3 ← obj.Tcb.set_reg gS (L.curW X) s2 layout.reg.BADGE 0#u64
          let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 1#u64
          msg.set_msg_info gS s3 (L.curW X) mi) = (do
          let s3 ← obj.Tcb.set_reg st (L.curW X) s2 layout.reg.BADGE 0#u64
          let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 1#u64
          msg.set_msg_info st s3 (L.curW X) mi)
      rw [PathObl.obj.Tcb.set_reg.guard _ _ _ _ (hrw layout.reg.BADGE (by simp [layout.reg.BADGE]))]
      refine bind_guard_congr rfl fun Z _ => ?_
      refine bind_guard_congr rfl fun mi _ => ?_
      exact PathObl.msg.set_msg_info.guard _ _ mi (hrw layout.reg.MSG_INFO (by simp [layout.reg.MSG_INFO]))
    · obtain ⟨b, -, hY⟩ := bind_eq_ok hY
      rw [set_mr0_ok, bind_ok] at hY
      change (do
          let s3 ← obj.Tcb.set_reg st (L.curW X) (L.wr X (regA (L.curW X) layout.reg.R10) val) layout.reg.BADGE 0#u64
          let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 1#u64
          msg.set_msg_info st s3 (L.curW X) mi) = ok Y at hY
      rw [PathObl.set_reg_ok', bind_ok] at hY
      obtain ⟨mi, -, hY⟩ := bind_eq_ok hY
      unfold msg.set_msg_info at hY
      obtain ⟨w, -, hY⟩ := bind_eq_ok hY
      rw [PathObl.set_reg_ok'] at hY
      cases ok_inj_ff hY
      refine hst _ ?_
      exact (((wi_reg ht (by simp [layout.reg.R10])).trans (wi_reg ht (by simp [layout.reg.BADGE]))).trans
        (wi_reg ht (by simp [layout.reg.MSG_INFO]))).mono fun b hb => by
          rcases hb with (hb | hb) | hb <;> exact hb

set_option maxHeartbeats 4000000 in
/-- **`X86VCPUWriteRegisters`' loop, guarded** (module docstring). -/
theorem vcpu.decode_loop0.guard (X : S) (v buf ct i : U64) (rRg : ∀ r : U64, r.val < 384 → R (regA ct r))
    (hB : ∀ j : U64, 4 ≤ j.val → j.val < 15 → buf ≠ 0#u64 →
      R (core.num.U64.wrapping_add buf (core.num.U64.wrapping_mul (core.num.U64.wrapping_add j 1#u64) 8#u64)))
    (hW : ∀ o : U64, 20736 ≤ o.val → o.val < 20856 → o.val % 8 = 0 → W (core.num.U64.wrapping_add v o)) :
    vcpu.decode_loop0 gS X v buf ct i = vcpu.decode_loop0 st X v buf ct i := by
  unfold vcpu.decode_loop0
  refine loop_guard_congr (fun _ => True) (fun y => 15 - y.2.val) ?_ (X, i) trivial
  rintro ⟨s1, j⟩ -
  try dsimp only
  unfold vcpu.decode_loop0.body
  try dsimp only
  by_cases hj : j < 15#u64
  swap
  · rw [if_neg hj, if_neg hj]
    exact ⟨rfl, fun y hy => by have := ok_inj_ff hy; cases this⟩
  have hj' : j.val < 15 := by scalar_tac
  simp only [if_pos hj]
  have hreg : ∀ r, msg.msg_register j = ok r → R (regA ct r) := fun r hr => rRg r (by
    have := msg.msg_register.lt j
    rw [hr, WP.spec_ok] at this
    exact this)
  have hsa : msg.syscall_arg gS s1 ct buf j = msg.syscall_arg st s1 ct buf j := by
    by_cases h4 : j.val < 4
    · exact PathObl.msg.syscall_arg.guard_lt s1 ct buf j (by rw [PathObl.n_msg_regs]; scalar_tac) hreg
    · exact PathObl.msg.syscall_arg.guardB s1 ct buf j hreg (hB j (by omega) hj')
  rw [hsa]
  refine ⟨?_, ?_⟩
  · refine bind_guard_congr rfl fun val _ => ?_
    refine bind_guard_congr rfl fun i1 hi1 => ?_
    refine bind_guard_congr rfl fun i2 hi2 => ?_
    have e1 : i1.val = j.val * 8 := by have := PathObl.lv_mulv hi1 (by scalar_tac); simpa using this
    have e2 : i2.val = 20736 + j.val * 8 := by
      have := PathObl.lv_addv hi2 (by rw [e1]; simp only [vcpu.REGS]; scalar_tac)
      simp only [vcpu.REGS] at this; simp at this; omega
    rw [vset_guard _ _ _ _ (hW i2 (by omega) (by omega) (by omega))]
  · intro y hy
    obtain ⟨val, -, hy⟩ := bind_eq_ok hy
    obtain ⟨i1, -, hy⟩ := bind_eq_ok hy
    obtain ⟨i2, -, hy⟩ := bind_eq_ok hy
    obtain ⟨s2, -, hy⟩ := bind_eq_ok hy
    obtain ⟨j2, hj2, hy⟩ := bind_eq_ok hy
    have e := ok_inj_ff hy
    cases e
    have e3 : j2.val = j.val + 1 := by have := PathObl.lv_addv hj2 (by scalar_tac); simpa using this
    refine ⟨trivial, ?_⟩
    simp only
    omega

end

end Fl4Proofs.P2
