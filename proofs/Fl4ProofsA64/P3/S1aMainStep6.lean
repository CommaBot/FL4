import Fl4ProofsA64.P3.S1aRunWr

/-!
P3 (aarch64, W36 slot 2): **the message-word premises of `rc_writeRegsResume` (mainline step 6)**.
**`msg_info_wr`**: `hmi`, `hlbl`, `hlen`, `hec` from `X1 = 12292` (label 3 = `TCBWriteRegisters`, no extra cap, length 4). **`wr_flags_bit`**: `hbit` for `flags = 1`.
Step 6 has no disjointness premise. Its other premises are persistent facts (`MainInv`) or the user step's words as they stand (`hcap`, `hX2`, `hX3`, `hcptr`, `hslot`).

Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem msg_info_wr (s : S) (r : U64) (h : L.mem s (regWA r layout.reg.X1) = 12292#u64) :
    ∃ info : msginfo.MessageInfo, msg.msg_info st s r = ok info ∧ info.label = fl4_abi.label.TCBWriteRegisters ∧
      4 ≤ info.length.val ∧ info.extra_caps = 0#u64 := by
  refine ⟨{ label := 3#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 4#u64 }, ?_,
    by simp [fl4_abi.label.TCBWriteRegisters], by simp, rfl⟩
  have e : obj.Tcb.reg st r s layout.reg.MSG_INFO = ok 12292#u64 := by
    rw [← h]; unfold obj.Tcb.reg regWA layout.reg.MSG_INFO
    simp only [lift, bind_ok, L.read_eq]
  have h1 : (12292#u64 >>> 12#i32 : Result U64) = ok 3#u64 := rfl
  have h2 : (12292#u64 >>> 9#i32 : Result U64) = ok 24#u64 := rfl
  have h3 : lift (24#u64 &&& 7#u64) = ok 0#u64 := rfl
  have h4 : (12292#u64 >>> 7#i32 : Result U64) = ok 96#u64 := rfl
  have h5 : lift (96#u64 &&& 3#u64) = ok 0#u64 := rfl
  have h6 : lift (12292#u64 &&& 127#u64) = ok 4#u64 := rfl
  unfold msg.msg_info
  rw [e, bind_ok]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  simp only [h1, h2, h3, h4, h5, h6, bind_ok]
  rw [if_neg (by simp)]

theorem wr_flags_bit : (1#u64 : U64) &&& 1#u64 ≠ 0#u64 := by decide

end

end Fl4ProofsA64.P3
