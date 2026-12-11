import Fl4ProofsA64.P3.S1aActUtPreDefs
import Fl4ProofsA64.P3.S1aRunMsg
import Fl4ProofsA64.P3.S1aRunMsgGen

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **the entry reads of main-line step 3 (the Retype of a Thread), from the words** (`tcb_lookups`).

At a `RunCtx` state `s` (current thread `c`) with the step's message words `TcbMsg s c cn ib UT nfi` (S1's `S1aActUtPreDefs`): the `CAP` register reads `53`; `cspace.lookup_slot … 53` succeeds with the slot `s53 = cn + 32·53` (`rc_lookupSlot`);
that slot holds `Untyped UT 20 nfi false`; `msg_info` is `{label := 1 (UntypedRetype), caps_unwrapped := 0, extra_caps := 1, length := 6}` (the `MSG_INFO` word `4230`, `rc_msgInfoOf`); the IPC buffer is `ib` (`rc_ipcBuffer`);
`lookup_extra_caps` is `rcExtra s2` with `s2 = cn + 32·2` (the buffer's word `122` is `2`; `lookup_extra_caps` reads only `extra_caps`, so `rc_extraCaps` (label 36) transports).
Premises: hypotheses only (`cn` does not wrap). No [S]/[J]/[W]/[V?]. Not covered: the arguments `X2..X5` / buffer words `5, 6` (they are `TcbMsg`'s own words). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **`msg_info` of the Retype message** (`MSG_INFO` word `4230 = 1·4096 + 1·128 + 6`). -/
theorem rc_msgInfoRetype {s : BS} {c : U64} (hw : bL.mem s (regWA c layout.reg.MSG_INFO) = 4230#u64) :
    msg.msg_info bst s c = ok { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } := by
  have s12 : (4230#u64 : U64) >>> 12#i32 = ok 1#u64 := by rfl
  have s9 : (4230#u64 : U64) >>> 9#i32 = ok 8#u64 := by rfl
  have s7 : (4230#u64 : U64) >>> 7#i32 = ok 33#u64 := by rfl
  have m1 : (8#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (33#u64 : U64) &&& 3#u64 = 1#u64 := by rfl
  have m3 : (4230#u64 : U64) &&& 127#u64 = 6#u64 := by rfl
  have le : ¬ (6#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by simp [fl4_abi.consts.MSG_MAX_LENGTH]
  refine rc_msgInfoOf hw ?_
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

/-- `lookup_extra_caps` reads only the message's `extra_caps`. -/
theorem lookup_extra_caps_congr {S : Type _} {st : machine.Store S} (s : S) (c buf : U64) (i j : msginfo.MessageInfo)
    (h : i.extra_caps = j.extra_caps) : ipc.lookup_extra_caps st s c buf i = ipc.lookup_extra_caps st s c buf j := by
  unfold ipc.lookup_extra_caps; rw [h]

/-- **The entry reads of the Retype**, for any type. -/
theorem _root_.Fl4ProofsA64.P3.rt_lookups {T : Set U64} {s : BS} {c sc cn ib UT nfi nt us : U64} {cf : Tcb3Cfg} (R : RunCtx bst T c sc cn ib s)
    (M : RtMsg s c cn ib UT nfi nt us cf) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) :
    obj.Tcb.reg bst c s layout.reg.CAP = ok cf.k ∧
    cspace.lookup_slot bst s c cf.k = ok (.Ok { slot := tcbSrc cn cf, bits_left := 0#u64 }) ∧
    obj.Slot.cap bst (tcbSrc cn cf) s = ok (.Untyped UT cf.sb nfi false) ∧
    msg.msg_info bst s c = ok { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } ∧
    msg.lookup_ipc_buffer bst s false c = ok ib ∧
    ipc.lookup_extra_caps bst s c ib { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } =
      ok (.Ok (rcExtra (tcbExt cn cf))) := by
  have mk : (core.num.U64.wrapping_mul cf.k 32#u64).val = 32 * cf.k.val := by
    have := cf.klt
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have mx : (core.num.U64.wrapping_mul cf.x 32#u64).val = 32 * cf.x.val := by
    have := cf.xlt
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have hk : (tcbSrc cn cf).val = cn.val + 32 * cf.k.val := by
    have := cf.klt
    unfold tcbSrc
    rw [core.num.U64.wrapping_add_val_eq, mk]; simp [U64.size_def, U64.numBits]; omega
  have hx : (tcbExt cn cf).val = cn.val + 32 * cf.x.val := by
    have := cf.xlt
    unfold tcbExt
    rw [core.num.U64.wrapping_add_val_eq, mx]; simp [U64.size_def, U64.numBits]; omega
  have ne : ib ≠ 0#u64 := M.ibne
  refine ⟨?_, rc_lookupSlot R.cnode hcn cf.klt hk, ?_, rc_msgInfoRetype M.info, rc_ipcBuffer R, ?_⟩
  · rw [tcb_reg_eqA]; exact congrArg ok M.cptr
  · rw [capA_eq]; exact congrArg ok M.capUT
  · rw [lookup_extra_caps_congr (st := bst) s c ib { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } { label := 36#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } rfl]
    exact rc_extraCaps R ne hcn cf.xlt hx M.w122

/-- **The entry reads of the Retype of a Thread** (module docstring; the slot indices are the step's parameters `cf`): `rt_lookups` at `X2 = 1`, `X3 = 0`. -/
theorem tcb_lookups {T : Set U64} {s : BS} {c sc cn ib UT nfi : U64} {cf : Tcb3Cfg} (R : RunCtx bst T c sc cn ib s)
    (M : TcbMsg s c cn ib UT nfi cf) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) :
    obj.Tcb.reg bst c s layout.reg.CAP = ok cf.k ∧
    cspace.lookup_slot bst s c cf.k = ok (.Ok { slot := tcbSrc cn cf, bits_left := 0#u64 }) ∧
    obj.Slot.cap bst (tcbSrc cn cf) s = ok (.Untyped UT cf.sb nfi false) ∧
    msg.msg_info bst s c = ok { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } ∧
    msg.lookup_ipc_buffer bst s false c = ok ib ∧
    ipc.lookup_extra_caps bst s c ib { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } =
      ok (.Ok (rcExtra (tcbExt cn cf))) :=
  rt_lookups R M hcn
end

end Fl4ProofsA64.P3.Wit
