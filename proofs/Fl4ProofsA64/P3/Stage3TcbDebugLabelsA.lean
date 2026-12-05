/-
P3 (aarch64, A64-P3 Stage 4, tcbsigvm): **the debug labels are absent on this configuration** (no dispatch arm).

`TCBConfigureSingleStepping`, `TCBSetBreakpoint`, `TCBGetBreakpoint`, `TCBUnsetBreakpoint` are `u64::MAX` in
`fl4_abi::label` (the hardware-debug API is off on AArch64), and a message label has 52 bits
(`msg_info_label_ltA`), so `tcb.decode` never matches them: they fall to the unknown-label `Err IllegalOperation`
that `DecErrSpecPA.thread` (`Stage3DecErrTcbA`) already covers, and the spec numbering `fl4Numbering` has no such
label. Decision: **decode-`Err`, no arm.**

* `tcbDebugLabels_maxA`: the four constants are `U64::MAX`.
* `tcbDebugLabels_neA`: a decoded message label is none of them.

No premises beyond `msg.msg_info … = ok info`. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64

noncomputable section

theorem tcbDebugLabels_maxA :
    fl4_abi.label.TCBConfigureSingleStepping = core.num.U64.MAX ∧
    fl4_abi.label.TCBSetBreakpoint = core.num.U64.MAX ∧
    fl4_abi.label.TCBGetBreakpoint = core.num.U64.MAX ∧
    fl4_abi.label.TCBUnsetBreakpoint = core.num.U64.MAX :=
  ⟨by rw [fl4_abi.label.TCBConfigureSingleStepping], by rw [fl4_abi.label.TCBSetBreakpoint],
    by rw [fl4_abi.label.TCBGetBreakpoint], by rw [fl4_abi.label.TCBUnsetBreakpoint]⟩

theorem tcbDebugLabels_neA {S : Type} {st : machine.Store S} {s : S} {t : U64} {info : msginfo.MessageInfo}
    (h : msg.msg_info st s t = ok info) :
    info.label ≠ fl4_abi.label.TCBConfigureSingleStepping ∧ info.label ≠ fl4_abi.label.TCBSetBreakpoint ∧
    info.label ≠ fl4_abi.label.TCBGetBreakpoint ∧ info.label ≠ fl4_abi.label.TCBUnsetBreakpoint := by
  have hl := msg_info_label_ltA h
  obtain ⟨a, b, c, d⟩ := tcbDebugLabels_maxA
  have key : info.label ≠ core.num.U64.MAX := fun e => by
    rw [e] at hl
    have : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by decide
    omega
  exact ⟨a ▸ key, b ▸ key, c ▸ key, d ▸ key⟩

end

end Fl4ProofsA64.P3.ReplyErr
