import Fl4ProofsA64.P1.S1aActG2S2

/-!
P1 (aarch64, Wave 33 slot 5): **the `TCBSetFlags(0, TRAP_SYSCALLS)` message at `S2`** and its lookups (`msg_info`, slot, cap,
extra caps, `FlagsArm`, the root TCB words off the message registers). Same shape as `flags_*` of `S1aActG2S2`, whose message has
length 1 (the `Truncated` error return); this one has length 2. Premises: none. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL1" => (bwv (RRb + 32))

/-- **The `TCBSetFlags(clear = 0, set = TRAP_SYSCALLS)` message** (module docstring). -/
abbrev WitMsg.flagsSet : WitMsg :=
  { x0 := 1#u64, x1 := 69634#u64, x2 := 0#u64, x3 := 2#u64, x4 := 0#u64, x5 := 0#u64, x6 := 0#u64 }

local notation "S2g" => witSc WitMsg.flagsSet r wNow mt sl uw

/-- **`msg_info`**: label 17, no extra cap, length 2. -/
theorem flagsSet_msgInfo : msg.msg_info bst S2g RT =
    ok { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 2#u64 } := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW WitMsg.flagsSet (256 + 8 * (1#u64 : U64).val) = 69634#u64 := by simp [witRtW, WitMsg.flagsSet]
  have s12 : (69634#u64 : U64) >>> 12#i32 = ok 17#u64 := by rfl
  have s9 : (69634#u64 : U64) >>> 9#i32 = ok 136#u64 := by rfl
  have s7 : (69634#u64 : U64) >>> 7#i32 = ok 544#u64 := by rfl
  have m1 : (136#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (544#u64 : U64) &&& 3#u64 = 0#u64 := by rfl
  have m3 : (69634#u64 : U64) &&& 127#u64 = 2#u64 := by rfl
  have le : ¬ (2#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [e, regW2 1#u64 (by simp), bind_ok, v]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

theorem flagsSet_slot1 : cspace.lookup_slot bst S2g RT 1#u64 = ok (.Ok { slot := SL1, bits_left := 0#u64 }) :=
  wit_lookupSlot (cptr := 1#u64) (by simp) (slot := SL1) (by rw [sl1v]; simp)

theorem flagsSet_cap1 : capA bst S2g SL1 = .Thread (bwv RTb) := by
  rw [capS2_rs (i := 1) (by omega) sl1v]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

theorem flagsSet_extra : ipc.lookup_extra_caps bst S2g RT (bwv IPb)
    { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 2#u64 } = ok (.Ok ipc.NO_EXTRA_CAPS) := by
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have b0 : ipc.lookup_extra_caps_loop.body bst S2g RT (bwv IPb) 0#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.done (.Ok ipc.NO_EXTRA_CAPS)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]

/-- **`FlagsArm` at the state** (cptr 1). -/
theorem flagsSet_flagsArm : FlagsArm bst (witSc WitMsg.flagsSet r wNow mt sl uw) 1#u64 := by
  refine ⟨{ slot := SL1, bits_left := 0#u64 }, bwv RTb, bwv IPb,
    { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 2#u64 }, ipc.NO_EXTRA_CAPS,
    ?_, ?_, ?_, ?_, ?_, by simp [fl4_abi.label.TCBSetFlags]⟩
  · rw [curW2]; exact flagsSet_slot1
  · change obj.Slot.cap bst SL1 _ = _
    rw [capA_eq, flagsSet_cap1]
  · rw [curW2]; exact flagsSet_msgInfo
  · rw [curW2]; exact wit_ipcBuffer
  · rw [curW2]; exact flagsSet_extra

/-- **A root TCB word off the message registers** is the boot word. -/
theorem flagsSet_rtWord (K : U64) (h : 552 ≤ K.val) (hK : K.val < 4096) (h76 : K.val ≠ 3576) :
    bL.mem S2g (core.num.U64.wrapping_add RT K) = rtW IB K.val := by
  have v : (core.num.U64.wrapping_add RT K).val = (bwv RTb).val + K.val := by
    have := rtAddr.fits
    rw [vRT] at this
    rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by omega)
  rw [wit_rtWords (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ K.val hK h76 v]
  unfold witRtW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]
  by_cases h' : K.val = 528
  · omega
  · rw [if_neg h']
end

end Fl4ProofsA64.P3.Wit
