/-
P3 (aarch64, W36 slot 4): **the `SchedControl_ConfigureFlags` message at the witness, and FL4's prefix lookups of it** (parametric in the target SC's cptr).

The root thread invokes the `SchedControl 0` cap (root CNode slot `16`, `slotC_sch`) with `SchedControlConfigureFlags` (label `40`), one extra cap (the target SC), length `5`:
`budget_us = period_us = bud` (the round-robin branch: `refill_new(target, MIN_REFILLS, budget, 0)`), no extra refills, badge `0`, flags (`MR4`) in the IPC buffer.

* `WitMsg.schedCfg bud`: `x0 = 16` (CAP), `x1 = 163973 = 40 · 4096 + 133` (label `40`, no unwrapped caps, one extra cap, length `5`), `x2 = x3 = bud`, `x4 = x5 = x6 = 0`.
* `SchedCfgUw k fl uw`: the two IPC-buffer words: word 122 (the extra cap's cptr) is `k`, word 5 (`MR4`, `flags`) is `fl`.
* `wit_msgInfoSc`, `wit_extraCapsSc`, `wit_slotSc`, `wit_capSc`, `wit_capWordSc`, `wit_prefixSc`: `msg_info`, `lookup_extra_caps` (the cap of root CNode slot `k`, any `k < 8192`) and the CSpace walk of cptr `16`, at `witSc (WitMsg.schedCfg bud) …`.
* `wit_rootSc_cap`: root CNode slot `14` is the root SchedContext cap (`SchedContext SCb 7`): the target of the first milestone (the root SC configured by the root thread).

Named premise: the two IPC-buffer words (`SchedCfgUw`). New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitUtMsgA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

/-- **The `SchedControl_ConfigureFlags` message of the witness** (module docstring). -/
abbrev WitMsg.schedCfg (bud : U64) : WitMsg := ⟨16#u64, 163973#u64, bud, bud, 0#u64, 0#u64, 0#u64⟩

/-- The two IPC-buffer words of the message: the extra cap's cptr `k` and `flags`. -/
structure SchedCfgUw (k fl : U64) (uw : U64 → U64) : Prop where
  cap0 : ∀ b : U64, b.val = IPb + 976 → uw b = k
  flags : ∀ b : U64, b.val = IPb + 40 → uw b = fl

/-- Such user words exist. -/
theorem schedCfgUw_ex (k fl : U64) : ∃ uw, SchedCfgUw k fl uw :=
  ⟨fun b => if b.val = IPb + 976 then k else fl,
    ⟨fun _ h => if_pos h, fun _ h => by rw [if_neg (by omega)]⟩⟩

variable {r now mt sl : U64} {uw : U64 → U64} {bud : U64}

local notation "SC" => witSc (WitMsg.schedCfg bud) r now mt sl uw
local notation "RT" => (bwv RTb)
local notation "SL16" => (bwv (RRb + 32 * 16))

/-- **`msg_info`**: label `40`, one extra cap, length `5`. -/
theorem wit_msgInfoSc : msg.msg_info bst SC RT =
    ok { label := 40#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW (WitMsg.schedCfg bud) (256 + 8 * (1#u64 : U64).val) = 163973#u64 := by
    simp [witRtW, WitMsg.schedCfg]
  have s12 : (163973#u64 : U64) >>> 12#i32 = ok 40#u64 := by rfl
  have s9 : (163973#u64 : U64) >>> 9#i32 = ok 320#u64 := by rfl
  have s7 : (163973#u64 : U64) >>> 7#i32 = ok 1281#u64 := by rfl
  have m1 : (320#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (1281#u64 : U64) &&& 3#u64 = 1#u64 := by rfl
  have m3 : (163973#u64 : U64) &&& 127#u64 = 5#u64 := by rfl
  have le : ¬ (5#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [e, regW2 (c0 := WitMsg.schedCfg bud) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 1#u64 (by simp),
    bind_ok, v]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

/-- The extra caps: root CNode slot `k`. -/
def witExtraK (k : U64) : Aeneas.Std.Array obj.Slot 3#usize :=
  Array.make 3#usize [bwv (RRb + 32 * k.val), 0#u64, 0#u64]

theorem wit_extraCapsK {k fl : U64} (hk : k.val < 8192) (U : SchedCfgUw k fl uw) :
    ipc.lookup_extra_caps bst SC RT (bwv IPb)
    { label := 40#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } = ok (.Ok (witExtraK k)) := by
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have bc : msg.BUF_CAPS = ok 122#u64 := by
    have a : (1#u64 : U64) + 120#u64 = ok 121#u64 := by rfl
    have b : (121#u64 : U64) + 1#u64 = ok 122#u64 := by rfl
    have m : msg.MSG_MAX_LENGTH = 120#u64 := by simp [msg.MSG_MAX_LENGTH]
    unfold msg.BUF_CAPS msg.BUF_USER_DATA
    rw [m, a, bind_ok, b]
  have g : msg.buf_get bst SC (bwv IPb) 122#u64 = ok k := by
    have v : (bwv (IPb + 976)).val = IPb + 976 := bwv_val (by omega)
    rw [bufGet (k := 122#u64) (b := bwv (IPb + 976)) (by simp) (by rw [v]; simp), U.cap0 _ v]
  have l := wit_lookupSlot (c0 := WitMsg.schedCfg bud) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (cptr := k) hk
    (slot := bwv (RRb + 32 * k.val)) (bwv_val (by omega))
  have b0 : ipc.lookup_extra_caps_loop.body bst SC RT (bwv IPb) 1#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.cont (witExtraK k, 1#u64)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_pos (by simp), if_pos (by simp), bc, bind_ok]
    simp only [lift, bind_ok]
    have u : ipc.NO_EXTRA_CAPS.update (UScalar.cast .Usize 0#u64) (bwv (RRb + 32 * k.val)) = ok (witExtraK k) := by
      have c : UScalar.cast .Usize 0#u64 = 0#usize := by
        apply UScalar.eq_of_val_eq; simp
      rw [c]
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (Aeneas.Std.Array.update_spec ipc.NO_EXTRA_CAPS 0#usize (bwv (RRb + 32 * k.val)) (by simp))
      rw [hz, hv]
      refine congrArg ok ?_
      first
        | (apply Subtype.eq; rfl)
        | (unfold ipc.NO_EXTRA_CAPS witExtraK Aeneas.Std.Array.make Aeneas.Std.Array.set; rfl)
        | (simp [ipc.NO_EXTRA_CAPS, witExtraK, Aeneas.Std.Array.make, Aeneas.Std.Array.set]; done)
    have q : (0#u64 : U64) + 1#u64 = ok 1#u64 := by rfl
    rw [show core.num.U64.wrapping_add 122#u64 0#u64 = 122#u64 from rfl, g, bind_ok, l, bind_ok]
    simp only []
    rw [u, bind_ok, q, bind_ok]
  have b1 : ipc.lookup_extra_caps_loop.body bst SC RT (bwv IPb) 1#u64 (witExtraK k) 1#u64 =
      ok (ControlFlow.done (.Ok (witExtraK k))) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]
  rw [loop.eq_def]
  simp only [b1, bind_ok]

/-- **The CSpace walk of cptr `16`** is root CNode slot 16. -/
theorem wit_slotSc : cspace.lookup_slot bst SC RT 16#u64 = ok (.Ok { slot := SL16, bits_left := 0#u64 }) :=
  wit_lookupSlot (c0 := WitMsg.schedCfg bud) (cptr := 16#u64) (by simp) (slot := SL16)
    (by rw [bwv_val (by omega)]; simp)

/-- **The invoked cap**: `SchedControl 0` (the one core). -/
theorem wit_capSc : capA bst SC SL16 = .SchedControl 0#u64 := by
  rw [capS2_rs (c0 := WitMsg.schedCfg bud) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (i := 16) (by norm_num)
    (by rw [bwv_val (by omega)])]
  unfold capOf
  rw [slotC_sch (by omega) (by omega)]
  rfl

/-- **Root CNode slot `14` is the root SchedContext cap**. -/
theorem wit_rootSc_cap : capA bst SC (bwv (RRb + 32 * 14)) = .SchedContext (bwv SCb) 7#u64 := by
  rw [capS2_rs (c0 := WitMsg.schedCfg bud) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (i := 14) (by norm_num)
    (by rw [bwv_val (by omega)])]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

theorem wit_capWordSc : bL.mem SC (regWA RT layout.reg.CAP) = 16#u64 := by
  have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
  have h := regW2 (c0 := WitMsg.schedCfg bud) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 0#u64 (by simp)
  rw [tcb_reg_eqA] at h
  rw [e]
  exact (ok_inj_ff h).trans (by simp [witRtW, WitMsg.schedCfg])

/-- The message info the SchedControl witness reads. -/
def witInfoSc : msginfo.MessageInfo :=
  { label := 40#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 }

/-- The run's prefix, from any successful lookups: they are the SchedControl witness's. -/
theorem wit_prefixSc {k fl : U64} (hk : k.val < 8192) (U : SchedCfgUw k fl uw) {info : msginfo.MessageInfo} {buf : U64}
    {r1 : cspace.Resolved} {e : Aeneas.Std.Array obj.Slot 3#usize}
    (h1 : msg.msg_info bst SC (bL.curW SC) = ok info)
    (h2 : msg.lookup_ipc_buffer bst SC false (bL.curW SC) = ok buf)
    (h3 : cspace.lookup_slot bst SC (bL.curW SC) (bL.mem SC (regWA (bL.curW SC) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst SC (bL.curW SC) buf info = ok (.Ok e)) :
    info = witInfoSc ∧ buf = bwv IPb ∧ r1 = { slot := SL16, bits_left := 0#u64 } ∧ e = witExtraK k := by
  rw [curW2] at h1 h2 h3 h4
  rw [wit_msgInfoSc] at h1
  rw [wit_ipcBuffer (c0 := WitMsg.schedCfg bud)] at h2
  rw [wit_capWordSc, wit_slotSc] at h3
  have e1 := ok_inj_ff h1
  have e2 := ok_inj_ff h2
  have e3 := ok_inj_ff h3
  injection e3 with e3
  subst e1 e2
  rw [wit_extraCapsK hk U] at h4
  have e4 := ok_inj_ff h4
  injection e4 with e4
  exact ⟨rfl, rfl, e3.symm, e4.symm⟩

end

end Fl4ProofsA64.P3.Wit
