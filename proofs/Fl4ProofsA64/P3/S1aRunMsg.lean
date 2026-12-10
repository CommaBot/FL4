import Fl4ProofsA64.P3.S1aRunRead

/-!
P3 (aarch64, W36 slot 4): **the generic message reads of a `RunCtx` state** (`rc_msgInfo`, `rc_ipcBuffer`, `rc_extraCaps`): `wit_msgInfoSc` / `wit_ipcBuffer` / `wit_extraCapsK` at any state, from the thread's words.
`rc_msgInfo`: the `MSG_INFO` register word `163973 = 40·4096 + 133` reads as label `40` (`SchedControlConfigureFlags`), no unwrapped caps, one extra cap, length `5`.
`rc_ipcBuffer`: the IPC buffer is `ib` (the TCB's buffer word and its slot-2 frame cap, `RunCtx.ibv/ibcap`). `rc_extraCaps`: the one extra cap is the slot at `sa = cn + 32 k`, `k` the buffer's word `122`.
Premises: hypotheses only (`cn` does not wrap, `k < 8192`). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **`msg_info`** of the ConfigureFlags message, from the `MSG_INFO` register word. -/
theorem rc_msgInfo {s : BS} {c : U64} (hw : bL.mem s (regWA c layout.reg.MSG_INFO) = 163973#u64) :
    msg.msg_info bst s c = ok { label := 40#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } := by
  have s12 : (163973#u64 : U64) >>> 12#i32 = ok 40#u64 := by rfl
  have s9 : (163973#u64 : U64) >>> 9#i32 = ok 320#u64 := by rfl
  have s7 : (163973#u64 : U64) >>> 7#i32 = ok 1281#u64 := by rfl
  have m1 : (320#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (1281#u64 : U64) &&& 3#u64 = 1#u64 := by rfl
  have m3 : (163973#u64 : U64) &&& 127#u64 = 5#u64 := by rfl
  have le : ¬ (5#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [tcb_reg_eqA, bind_ok, hw]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

/-- **`lookup_ipc_buffer`**: the thread's IPC buffer, from its words. -/
theorem rc_ipcBuffer {T : Set U64} {s : BS} {c sc cn ib : U64} (R : RunCtx bst T c sc cn ib s) :
    msg.lookup_ipc_buffer bst s false c = ok ib := by
  have ipo : layout.tcb.IPC_BUFFER = ok 3512#u64 := by
    unfold layout.tcb.IPC_BUFFER layout.tcb.F; rfl
  obtain ⟨iv, hiv, hiv4⟩ := R.ibv
  have w : obj.Tcb.ipc_buffer bst c s = ok iv := by
    unfold obj.Tcb.ipc_buffer
    rw [ipo]
    simp only [bind_ok, lift]
    exact congrArg ok hiv
  have sb : layout.tcb.SLOT_BUFFER = 2#u64 := by simp [layout.tcb.SLOT_BUFFER]
  have s5 : wa ib 0#u64 = ib := by
    apply UScalar.eq_of_val_eq
    rw [wa_valm]
    have := ib.hBounds
    simp [U64.size_def, U64.numBits] at this ⊢
    try omega
  unfold msg.lookup_ipc_buffer
  rw [w, bind_ok, sb, tcb_slot_val c 2#u64, bind_ok, capA_eq, R.ibcap, bind_ok]
  have rw3 : (3#u64 : U64) = capability.VM_READ_WRITE := by simp [capability.VM_READ_WRITE]
  simp only [Bool.false_eq_true, if_false, rw3, if_true]
  have fb : capability.FrameSize.bits .Small = ok 12#u64 := by rfl
  have s1 : (12#u64 : U64) &&& 63#u64 = 12#u64 := by rfl
  have s2 : (1#u64 : U64) <<< (12#u64 : U64) = ok 4096#u64 := by rfl
  have s3 : core.num.U64.wrapping_sub 4096#u64 1#u64 = 4095#u64 := by rfl
  rw [fb, bind_ok]
  simp only [lift, bind_ok, s1]
  rw [s2, bind_ok]
  simp only [bind_ok, s3, hiv4, s5]

/-- The extra caps: root CNode slot `k`. -/
def rcExtra (sa : U64) : Aeneas.Std.Array obj.Slot 3#usize :=
  Array.make 3#usize [sa, 0#u64, 0#u64]

theorem rc_extraCaps {T : Set U64} {s : BS} {c sc cn ib : U64} (R : RunCtx bst T c sc cn ib s) (ne : ib ≠ 0#u64)
    (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) {k sa : U64} (hk : k.val < 8192) (hsa : sa.val = cn.val + 32 * k.val)
    (hw : bL.mem s (bufWA ib 122#u64) = k) :
    ipc.lookup_extra_caps bst s c ib
    { label := 40#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } = ok (.Ok (rcExtra sa)) := by
  have bc : msg.BUF_CAPS = ok 122#u64 := by
    have a : (1#u64 : U64) + 120#u64 = ok 121#u64 := by rfl
    have b : (121#u64 : U64) + 1#u64 = ok 122#u64 := by rfl
    have m : msg.MSG_MAX_LENGTH = 120#u64 := by simp [msg.MSG_MAX_LENGTH]
    unfold msg.BUF_CAPS msg.BUF_USER_DATA
    rw [m, a, bind_ok, b]
  have g : msg.buf_get bst s ib 122#u64 = ok k := by
    rw [buf_get_eqA, hw]
  have l := rc_lookupSlot R.cnode hcn hk hsa
  have b0 : ipc.lookup_extra_caps_loop.body bst s c ib 1#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.cont (rcExtra sa, 1#u64)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_pos (by simp), if_pos (by simp), bc, bind_ok]
    simp only [lift, bind_ok]
    have u : ipc.NO_EXTRA_CAPS.update (UScalar.cast .Usize 0#u64) sa = ok (rcExtra sa) := by
      have c : UScalar.cast .Usize 0#u64 = 0#usize := by
        apply UScalar.eq_of_val_eq; simp
      rw [c]
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (Aeneas.Std.Array.update_spec ipc.NO_EXTRA_CAPS 0#usize sa (by simp))
      rw [hz, hv]
      refine congrArg ok ?_
      first
        | (apply Subtype.eq; rfl)
        | (unfold ipc.NO_EXTRA_CAPS rcExtra Aeneas.Std.Array.make Aeneas.Std.Array.set; rfl)
        | (simp [ipc.NO_EXTRA_CAPS, rcExtra, Aeneas.Std.Array.make, Aeneas.Std.Array.set]; done)
    have q : (0#u64 : U64) + 1#u64 = ok 1#u64 := by rfl
    rw [show core.num.U64.wrapping_add 122#u64 0#u64 = 122#u64 from rfl, g, bind_ok, l, bind_ok]
    simp only []
    rw [u, bind_ok, q, bind_ok]
  have b1 : ipc.lookup_extra_caps_loop.body bst s c ib 1#u64 (rcExtra sa) 1#u64 =
      ok (ControlFlow.done (.Ok (rcExtra sa))) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]
  rw [loop.eq_def]
  simp only [b1, bind_ok]

end

end Fl4ProofsA64.P3.Wit
