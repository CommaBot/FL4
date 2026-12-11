import Fl4ProofsA64.P3.S1aRunMsg

/-!
P3 (aarch64, W36 slot 5, with S4's agreement): **the message reads of a `RunCtx` state, for three extra caps and the `TCBSetSchedParams` / `TCBConfigure` words** (a new file beside S4's `S1aRunMsg`, which is unchanged).

* **`rc_msgInfoSsp`**: the `MSG_INFO` register word `8·4096 + 3·128 + 2 = 33154` (label `8` = `TCBSetSchedParams`, three extra caps, length `2`) reads as that `MessageInfo` (`rc_msgInfo`'s proof at another word).
* **`rc_extraStep` / `rc_extra3`**: `ipc.lookup_extra_caps` with `extra_caps = 3` reads the IPC buffer words `122, 123, 124` (cptrs below `8192`) and returns the slots `cn + 32 k_i` (`rc_lookupSlot` each), as an array whose list is `[sa0, sa1, sa2]` (S1's `probe_extra3` on a `RunCtx` state instead of the witness state).
Premises: hypotheses only (`ib ≠ 0`, `cn` does not wrap, `k_i < 8192`, the three buffer words). No [S]/[J]/[W]. Not covered: other labels/lengths (the lemma is the instance for `SetSchedParams`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **`msg_info`** of the `SetSchedParams` message, from the `MSG_INFO` register word. -/
theorem rc_msgInfoSsp {s : BS} {c : U64} (hw : bL.mem s (regWA c layout.reg.MSG_INFO) = 33154#u64) :
    msg.msg_info bst s c = ok { label := 8#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 2#u64 } := by
  have s12 : (33154#u64 : U64) >>> 12#i32 = ok 8#u64 := by rfl
  have s9 : (33154#u64 : U64) >>> 9#i32 = ok 64#u64 := by rfl
  have s7 : (33154#u64 : U64) >>> 7#i32 = ok 259#u64 := by rfl
  have m1 : (64#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (259#u64 : U64) &&& 3#u64 = 3#u64 := by rfl
  have m3 : (33154#u64 : U64) &&& 127#u64 = 2#u64 := by rfl
  have le : ¬ (2#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [tcb_reg_eqA, bind_ok, hw]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

/-- **`msg_info` from the register word and its decode** (`from_word_clamped`): the shape shared by the per-label lemmas. -/
theorem rc_msgInfoOf {s : BS} {c w : U64} {X : msginfo.MessageInfo} (hw : bL.mem s (regWA c layout.reg.MSG_INFO) = w)
    (h : msginfo.MessageInfo.from_word_clamped w = ok X) : msg.msg_info bst s c = ok X := by
  unfold msg.msg_info
  rw [tcb_reg_eqA, bind_ok, hw]
  exact h

/-- **`msg_info` of the `TCBConfigure` message**: the `MSG_INFO` word `5·4096 + 3·128 + 3 = 20867` (label `5`, three extra caps, length `3`). -/
theorem rc_msgInfoCfg {s : BS} {c : U64} (hw : bL.mem s (regWA c layout.reg.MSG_INFO) = 20867#u64) :
    msg.msg_info bst s c = ok { label := 5#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 3#u64 } := by
  have s12 : (20867#u64 : U64) >>> 12#i32 = ok 5#u64 := by rfl
  have s9 : (20867#u64 : U64) >>> 9#i32 = ok 40#u64 := by rfl
  have s7 : (20867#u64 : U64) >>> 7#i32 = ok 163#u64 := by rfl
  have m1 : (40#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (163#u64 : U64) &&& 3#u64 = 3#u64 := by rfl
  have m3 : (20867#u64 : U64) &&& 127#u64 = 3#u64 := by rfl
  have le : ¬ (3#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by simp [fl4_abi.consts.MSG_MAX_LENGTH]
  refine rc_msgInfoOf hw ?_
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

/-- **One step of `lookup_extra_caps_loop`**: the `i`-th buffer cptr `k` resolves through the root CNode. -/
theorem rc_extraStep {T : Set U64} {s : BS} {c sc cn ib : U64} (R : RunCtx bst T c sc cn ib s)
    (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) (i n : U64) (hi : i.val < 3) (hn : i.val < n.val)
    (caps : Aeneas.Std.Array obj.Slot 3#usize) {k sa : U64} (hk : k.val < 8192) (hsa : sa.val = cn.val + 32 * k.val)
    (hw : bL.mem s (bufWA ib (wa 122#u64 i)) = k) :
    ∃ (caps' : Aeneas.Std.Array obj.Slot 3#usize) (i' : U64),
      ipc.lookup_extra_caps_loop.body bst s c ib n caps i = ok (ControlFlow.cont (caps', i')) ∧
      i'.val = i.val + 1 ∧ caps'.val = caps.val.set i.val sa := by
  have bc : msg.BUF_CAPS = ok 122#u64 := by
    have a : (1#u64 : U64) + 120#u64 = ok 121#u64 := by rfl
    have b : (121#u64 : U64) + 1#u64 = ok 122#u64 := by rfl
    have m : msg.MSG_MAX_LENGTH = 120#u64 := by simp [msg.MSG_MAX_LENGTH]
    unfold msg.BUF_CAPS msg.BUF_USER_DATA
    rw [m, a, bind_ok, b]
  have g : msg.buf_get bst s ib (wa 122#u64 i) = ok k := by rw [buf_get_eqA, hw]
  have l := rc_lookupSlot R.cnode hcn hk hsa
  have hnb : i.val < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have hc : (UScalar.cast .Usize i).val = i.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hnb
  have h3 : caps.length = 3 := by
    have := caps.property
    simpa using this
  obtain ⟨z, hz, hzv⟩ := spec_ex_fd (Aeneas.Std.Array.update_spec caps (UScalar.cast .Usize i) sa (by rw [hc]; omega))
  obtain ⟨i', hi', hiv⟩ := spec_ex_fd (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
  refine ⟨z, i', ?_, hiv.trans (by simp), ?_⟩
  · unfold ipc.lookup_extra_caps_loop.body
    rw [if_pos (by rw [UScalar.lt_equiv]; exact hn), if_pos (by rw [UScalar.lt_equiv]; simpa using hi), bc, bind_ok]
    simp only [lift, bind_ok]
    rw [g, bind_ok, l, bind_ok]
    simp only []
    rw [hz, bind_ok, hi', bind_ok]
  · rw [hzv]
    simp [hc]

/-- **`lookup_extra_caps` with three extra caps** (module docstring). -/
theorem rc_extra3 {T : Set U64} {s : BS} {c sc cn ib : U64} (R : RunCtx bst T c sc cn ib s) (ne : ib ≠ 0#u64)
    (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) {lbl len k0 k1 k2 sa0 sa1 sa2 : U64}
    (hk0 : k0.val < 8192) (hk1 : k1.val < 8192) (hk2 : k2.val < 8192)
    (hs0 : sa0.val = cn.val + 32 * k0.val) (hs1 : sa1.val = cn.val + 32 * k1.val) (hs2 : sa2.val = cn.val + 32 * k2.val)
    (hw0 : bL.mem s (bufWA ib (wa 122#u64 0#u64)) = k0) (hw1 : bL.mem s (bufWA ib (wa 122#u64 1#u64)) = k1)
    (hw2 : bL.mem s (bufWA ib (wa 122#u64 2#u64)) = k2) :
    ∃ caps : Aeneas.Std.Array obj.Slot 3#usize,
      ipc.lookup_extra_caps bst s c ib { label := lbl, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := len } =
        ok (.Ok caps) ∧ caps.val = [sa0, sa1, sa2] := by
  obtain ⟨c1, i1, e1, hi1, hc1⟩ := rc_extraStep R hcn 0#u64 3#u64 (by simp) (by simp) ipc.NO_EXTRA_CAPS hk0 hs0 hw0
  have ei1 : i1 = 1#u64 := UScalar.eq_of_val_eq (by simpa using hi1)
  subst ei1
  obtain ⟨c2, i2, e2, hi2, hc2⟩ := rc_extraStep R hcn 1#u64 3#u64 (by simp) (by simp) c1 hk1 hs1 hw1
  have ei2 : i2 = 2#u64 := UScalar.eq_of_val_eq (by simpa using hi2)
  subst ei2
  obtain ⟨c3, i3, e3, hi3, hc3⟩ := rc_extraStep R hcn 2#u64 3#u64 (by simp) (by simp) c2 hk2 hs2 hw2
  have ei3 : i3 = 3#u64 := UScalar.eq_of_val_eq (by simpa using hi3)
  subst ei3
  have b3 : ipc.lookup_extra_caps_loop.body bst s c ib 3#u64 c3 3#u64 = ok (ControlFlow.done (.Ok c3)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  refine ⟨c3, ?_, ?_⟩
  · unfold ipc.lookup_extra_caps
    rw [if_neg ne]
    unfold ipc.lookup_extra_caps_loop
    rw [loop.eq_def]
    simp only [e1, bind_ok]
    rw [loop.eq_def]
    simp only [e2, bind_ok]
    rw [loop.eq_def]
    simp only [e3, bind_ok]
    rw [loop.eq_def]
    simp only [b3, bind_ok]
  · rw [hc3, hc2, hc1]
    simp [ipc.NO_EXTRA_CAPS]

end

end Fl4ProofsA64.P3.Wit
