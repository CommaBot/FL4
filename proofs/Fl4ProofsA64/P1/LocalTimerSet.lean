/-
# P1 (AArch64): `TCB_SetTimer` beside the serial gate, the AArch64 pieces (line p2a64t)

`localtimer.handle_set_timer_local` over `Fl4CoreA64` is the x86_64 text with
`SYSCALL_INSN_LEN = 4`. The general path it must meet (`syscall.handle_syscall … SysCall`)
differs from x86_64 in two places the local entry's refinement (x86_64 `set_timer_local_same`)
crosses: `smp.remote_tcb_stall` also stalls the caller of a bound VCPU, and `tcb.decode` first
checks AArch64's `TCBSetPACKeys` / `TCBSetHighVSpace`. The facts here are those AArch64 pieces,
plus the two x86_64 `P1/LocalTimer.lean` / `P1/LocalInv.lean` read facts no AArch64 module has:

* `insn_len_eq` (x86_64 `insn_len_eq`, with 4);
* `set_timer_target_facts` (AArch64's own): an accepted `set_timer_target_ok` read `target`'s
  affinity as `cpu` and found no bound VCPU;
* `stall_none` (x86_64 `stall_none`, AArch64's own proof): `remote_tcb_stall` of a thread of this
  core with no bound VCPU stalls nothing (it takes neither the remote arm nor the bound caller's);
* `decode_set_timer` (x86_64 `decode_set_timer`, over AArch64's label chain);
* `lecLoop_unfold` (x86_64 `P1/LocalInv.lean`), `lec_none`, `syscall_arg_reg` (x86_64
  `P1/LocalTimer.lean`).

`set_timer_local_same` / `set_timer_local_decline` themselves need the read-congruence layer
(`CnOff`, `lookup_slot_keep`, `found_cap_keep`, `reg_keepK`, `utW` / `update_timestamp_ok`, the
`FAULT_IP` prefix, `LocalPre`, `check_budget_restart_suf`), which line p2a64 carries in
`P1/LocalVcpuKeep.lean` / `P1/LocalVcpuRun.lean` / `P1/FastVmLocal.lean`, not on main yet.

No named premises.
-/
import Fl4ProofsA64.P1.LocalTimer
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A)

theorem insn_len_eq : localtimer.SYSCALL_INSN_LEN = 4#u64 := by
  first | rfl | (unfold localtimer.SYSCALL_INSN_LEN; rfl) | simp [localtimer.SYSCALL_INSN_LEN]

/-- **An accepted target check**: `target`'s affinity is `cpu` and it has no bound VCPU. -/
theorem set_timer_target_facts {s : S} {cpu target : U64}
    (h : localtimer.set_timer_target_ok st s cpu target = ok true) :
    obj.Tcb.affinity st target s = ok cpu ∧ vcpu.bound st s target = ok 0#u64 := by
  unfold localtimer.set_timer_target_ok at h
  obtain ⟨ia, eia, h⟩ := bind_eq_ok h
  by_cases ca : (ia != cpu) = true
  · rw [if_pos ca] at h; simp at h
  rw [if_neg ca] at h
  have hia : ia = cpu := by simp only [bne_iff_ne, ne_eq, not_not] at ca; exact ca
  subst hia
  obtain ⟨v, ev, h⟩ := bind_eq_ok h
  by_cases cv : (v != 0#u64) = true
  · rw [if_pos cv] at h; simp at h
  have hv : v = 0#u64 := by simp only [bne_iff_ne, ne_eq, not_not] at cv; exact cv
  subst hv
  exact ⟨eia, ev⟩

/-- **`remote_tcb_stall` of a thread of this core with no bound VCPU stalls
nothing** (x86_64 `stall_none`; AArch64's stall also looks at a bound VCPU's
caller). -/
theorem stall_none {s : S} (a : A) {y c : U64} (haff : obj.Tcb.affinity st y s = ok c)
    (hc : st.cur_cpu s = ok c) (hv : vcpu.bound st s y = ok 0#u64) :
    smp.remote_tcb_stall st ar s a y = ok (s, a) := by
  unfold smp.remote_tcb_stall
  simp only [haff, hc, hv, bind_ok, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  try simp

set_option maxHeartbeats 4000000 in
/-- `tcb.decode` at `TCB_SetTimer` once the stall did nothing: its `SetTimer`
arm (x86_64 `decode_set_timer`, over AArch64's label chain). -/
theorem decode_set_timer {s : S} {a : A} {y : U64} {c : tcb.Ctx}
    (hst : smp.remote_tcb_stall st ar s a y = ok (s, a)) (hlen : ¬ c.length < 2#u64) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTimer y c =
      (do
        let deadline ← tcb.arg st s c 0#u64
        let badge ← tcb.arg st s c 1#u64
        let s2 ← tcb.restart_caller st s
        let s3 ← timer.insert st s2 y deadline badge
        ok (core.result.Result.Ok (), s3, a)) := by
  unfold tcb.decode
  rw [hst]; simp only [bind_ok, uncurry_apply_pair]
  simp (config := { decide := true }) only [fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBConfigure,
    fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority, fl4_abi.label.TCBSetSchedParams,
    fl4_abi.label.TCBSetIPCBuffer, fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSetTimeoutEndpoint,
    fl4_abi.label.TCBBindNotification, fl4_abi.label.TCBUnbindNotification,
    fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetFlags,
    ↓reduceIte, if_true, if_false, hlen]

/-- The extra-caps loop, one step (x86_64 `P1/LocalInv.lean` `lecLoop_unfold`). -/
theorem lecLoop_unfold (s : S) (t : obj.Tcb) (buf : U64) (caps : Array obj.Slot 3#usize) (n i : U64) :
    ipc.lookup_extra_caps_loop st s t buf caps n i =
      (do
        let r ← ipc.lookup_extra_caps_loop.body st s t buf n caps i
        match r with
        | ControlFlow.cont x => ipc.lookup_extra_caps_loop st s t buf x.1 n x.2
        | ControlFlow.done z => ok z) := by
  conv_lhs => unfold ipc.lookup_extra_caps_loop; rw [loop]
  congr 1
  funext r
  cases r with
  | cont x => obtain ⟨a, b⟩ := x; rfl
  | done z => rfl

/-- No extra caps: `lookup_extra_caps` returns (x86_64 `lec_none`). -/
theorem lec_none (s : S) (t : obj.Tcb) (buf : U64) {info : msginfo.MessageInfo} (h0 : info.extra_caps = 0#u64) :
    ∃ e, ipc.lookup_extra_caps st s t buf info = ok (core.result.Result.Ok e) := by
  unfold ipc.lookup_extra_caps
  by_cases hb : buf = 0#u64
  · rw [if_pos hb]; exact ⟨_, rfl⟩
  · rw [if_neg hb, lecLoop_unfold, h0]
    have h00 : ¬ (0#u64 < 0#u64) := by scalar_tac
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg h00]
    simp

/-- A message register argument does not read the buffer (x86_64 `syscall_arg_reg`). -/
theorem syscall_arg_reg (s : S) (t : obj.Tcb) (b b' i : U64) (hi : i < msg.N_MSG_REGISTERS) :
    msg.syscall_arg st s t b i = msg.syscall_arg st s t b' i := by
  unfold msg.syscall_arg; rw [if_pos hi, if_pos hi]

end

end Fl4ProofsA64.P1
