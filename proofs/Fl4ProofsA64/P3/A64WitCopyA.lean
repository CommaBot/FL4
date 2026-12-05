/-
P3 (aarch64, A64-P3 non-vacuity witness, part 5): **the CNode Copy send path runs `Ok` at the witness**.

At `witS` (`P3/A64WitStA`) with the IPC buffer holding the extra cap's CPtr (word 122) and the rights (word 5), the
current (root) thread's `Send` on CPtr `2` (its CSpace's root CNode cap) is a `CNodeCopy`:

* `msg_info` is label `CNodeCopy`, one extra cap, length 5; `lookup_ipc_buffer` the root IPC buffer;
* `lookup_slot` of CPtr 2 is root CNode slot 2, which holds the CNode cap (`wit_hSel`: the selector of Plan B's
  `cnodeCopyBodyA`);
* `lookup_extra_caps` returns slot 2 as the source root;
* `decode_invocation` returns `Ok` (`wit_decodeOk`): destination slot 1000 (empty), source slot 2 (the CNode cap),
  rights all.

Hypotheses: the two IPC-buffer words (`WitUw`). No premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitReadA
import Fl4ProofsA64.P0.Auto
import Fl4ProofsA64.P1.LocalVcpuKeep
import Fl4ProofsA64.P1.VcpuHooks
import Fl4ProofsA64.P2.GuardBase
import Fl4ProofsA64.P1.FastFault
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The two IPC-buffer words of the message: word 122 (the first extra cap's CPtr) is 2, word 5 (the rights) is 15. -/
structure WitUw (uw : U64 → U64) : Prop where
  cap0 : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64
  rights : ∀ b : U64, b.val = IPb + 40 → uw b = 15#u64

/-- Such user words exist. -/
theorem witUw_ex : ∃ uw, WitUw uw :=
  ⟨fun b => if b.val = IPb + 976 then 2#u64 else 15#u64,
    ⟨fun _ h => if_pos h, fun _ h => if_neg (by omega)⟩⟩

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "S2" => witS r now mt sl uw
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

/-! ## Reads -/

/-- **`msg_info`**: label `CNodeCopy`, one extra cap, length 5. -/
theorem wit_msgInfo : msg.msg_info bst S2 RT =
    ok { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW WitMsg.copy (256 + 8 * (1#u64 : U64).val) = 98437#u64 := by simp [witRtW, WitMsg.copy]
  have s12 : (98437#u64 : U64) >>> 12#i32 = ok 24#u64 := by rfl
  have s9 : (98437#u64 : U64) >>> 9#i32 = ok 192#u64 := by rfl
  have s7 : (98437#u64 : U64) >>> 7#i32 = ok 769#u64 := by rfl
  have m1 : (192#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (769#u64 : U64) &&& 3#u64 = 1#u64 := by rfl
  have m3 : (98437#u64 : U64) &&& 127#u64 = 5#u64 := by rfl
  have le : ¬ (5#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [e, regW2 1#u64 (by simp), bind_ok, v]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

/-- Root CNode slot 2. -/
local notation "SL2" => (bwv (RRb + 64))

/-- The extra caps: the source root, root CNode slot 2. -/
def witExtra : Aeneas.Std.Array obj.Slot 3#usize := Array.make 3#usize [bwv (RRb + 64), 0#u64, 0#u64]

theorem wit_extraCaps (U : WitUw uw) : ipc.lookup_extra_caps bst S2 RT (bwv IPb)
    { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } = ok (.Ok witExtra) := by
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
  have g : msg.buf_get bst S2 (bwv IPb) 122#u64 = ok 2#u64 := by
    have v : (bwv (IPb + 976)).val = IPb + 976 := bwv_val (by omega)
    rw [bufGet (k := 122#u64) (b := bwv (IPb + 976)) (by simp) (by rw [v]; simp), U.cap0 _ v]
  have l := wit_lookupSlot (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (cptr := 2#u64) (by simp)
    (slot := SL2) (by rw [sl2v]; simp)
  have b0 : ipc.lookup_extra_caps_loop.body bst S2 RT (bwv IPb) 1#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.cont (witExtra, 1#u64)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_pos (by simp), if_pos (by simp), bc, bind_ok]
    simp only [lift, bind_ok]
    have u : ipc.NO_EXTRA_CAPS.update (UScalar.cast .Usize 0#u64) SL2 = ok witExtra := by
      have c : UScalar.cast .Usize 0#u64 = 0#usize := by
        apply UScalar.eq_of_val_eq; simp
      rw [c]
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (Aeneas.Std.Array.update_spec ipc.NO_EXTRA_CAPS 0#usize SL2 (by simp))
      rw [hz, hv]
      refine congrArg ok ?_
      first
        | (apply Subtype.eq; rfl)
        | (unfold ipc.NO_EXTRA_CAPS witExtra Aeneas.Std.Array.make Aeneas.Std.Array.set; rfl)
        | (simp [ipc.NO_EXTRA_CAPS, witExtra, Aeneas.Std.Array.make, Aeneas.Std.Array.set]; done)
    have q : (0#u64 : U64) + 1#u64 = ok 1#u64 := by rfl
    rw [show core.num.U64.wrapping_add 122#u64 0#u64 = 122#u64 from rfl, g, bind_ok, l, bind_ok]
    simp only []
    rw [u, bind_ok, q, bind_ok]
  have b1 : ipc.lookup_extra_caps_loop.body bst S2 RT (bwv IPb) 1#u64 witExtra 1#u64 =
      ok (ControlFlow.done (.Ok witExtra)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]
  rw [loop.eq_def]
  simp only [b1, bind_ok]

/-! ## The decode -/

/-- **The selector of Plan B's `cnodeCopyBodyA`**: the label is in 24..28 and the invoked cap is a CNode cap. -/
theorem wit_hSel : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved),
    msg.msg_info bst S2 (bL.curW S2) = ok info → msg.lookup_ipc_buffer bst S2 false (bL.curW S2) = ok buf →
    cspace.lookup_slot bst S2 (bL.curW S2) (bL.mem S2 (regWA (bL.curW S2) layout.reg.CAP)) = ok (.Ok r1) →
    (24 ≤ info.label.val ∧ info.label.val ≤ 28) ∧ ∃ p rx gs g, capA bst S2 r1.slot = .CNode p rx gs g := by
  intro info buf r1 h1 _ h3
  rw [curW2] at h1 h3
  rw [wit_msgInfo] at h1
  have cp : bL.mem S2 (regWA RT layout.reg.CAP) = 2#u64 := by
    have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
    have h := regW2 (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 0#u64 (by simp)
    rw [tcb_reg_eqA] at h
    rw [e]
    exact (ok_inj_ff h).trans (by simp [witRtW, WitMsg.copy])
  rw [cp, wit_lookupSlot (cptr := 2#u64) (by simp) (slot := SL2) (by rw [sl2v]; simp)] at h3
  have e1 := ok_inj_ff h1
  have e3 := ok_inj_ff h3
  injection e3 with e3
  subst e1 e3
  exact ⟨by simp, _, _, _, _, sl2_cap⟩

/-- **The CNode Copy decode returns `Ok`** at the witness (module docstring). -/
theorem wit_decodeOk (U : WitUw uw) {A : Type} (ar : machine.Arch A) (a : A) (blk call don : Bool) :
    ∃ s' : BS, syscall.decode_invocation bst ar S2 a 24#u64 5#u64 SL2 RC blk call don false (bwv IPb) witExtra =
      ok (.Ok (), s', a) := by
  have ct : sched.cur_thread bst S2 = ok RT := by rw [cur_thread_ok, curW2]
  have arg : ∀ (i k : U64), i.val < 4 → msg.msg_register i = ok k → k.val < 6 →
      msg.syscall_arg bst S2 RT (bwv IPb) i = ok (witRtW WitMsg.copy (256 + 8 * k.val)) := fun i k hi e hk => by
    unfold msg.syscall_arg
    have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
    rw [n, if_pos (by scalar_tac), e, bind_ok, regW2 k hk]
  have a0 : msg.syscall_arg bst S2 RT (bwv IPb) 0#u64 = ok 1000#u64 := by
    rw [arg 0#u64 2#u64 (by simp) (by simp [msg.msg_register, layout.reg.X2]) (by simp)]
    simp [witRtW, WitMsg.copy]
  have a1 : msg.syscall_arg bst S2 RT (bwv IPb) 1#u64 = ok 64#u64 := by
    rw [arg 1#u64 3#u64 (by simp) (by simp [msg.msg_register, layout.reg.X3]) (by simp)]
    simp [witRtW, WitMsg.copy]
  have a2 : msg.syscall_arg bst S2 RT (bwv IPb) 2#u64 = ok 2#u64 := by
    rw [arg 2#u64 4#u64 (by simp) (by simp [msg.msg_register, layout.reg.X4]) (by simp)]
    simp [witRtW, WitMsg.copy]
  have a3 : msg.syscall_arg bst S2 RT (bwv IPb) 3#u64 = ok 64#u64 := by
    rw [arg 3#u64 5#u64 (by simp) (by simp [msg.msg_register, layout.reg.X5]) (by simp)]
    simp [witRtW, WitMsg.copy]
  -- the destination: slot 1000 of the invoked CNode, empty
  have d : (bwv (RRb + 32000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have dcap : capA bst S2 (bwv (RRb + 32000)) = .Null := by
    rw [capS2_rs (i := 1000) (by omega) d]
    unfold capOf
    rw [slotC_hi (by omega), tailC_big (by omega)]
  have tgt : cspace.lookup_target_slot bst S2 RC 1000#u64 64#u64 = ok (.Ok (bwv (RRb + 32000))) := by
    unfold cspace.lookup_target_slot
    exact wit_cnodeOp false (by simp) (by rw [d]; simp)
  have src : cspace.lookup_source_slot bst S2 RC 2#u64 64#u64 = ok (.Ok SL2) := by
    unfold cspace.lookup_source_slot
    exact wit_cnodeOp true (by simp) (by rw [sl2v]; simp)
  have empty : cdt.ensure_empty_slot bst S2 (bwv (RRb + 32000)) = ok (.Ok ()) := by
    unfold cdt.ensure_empty_slot
    rw [capA_eq, dcap, bind_ok]
    simp [capability.Cap.is_null]
  -- the derived cap
  have copied : cnode.copied_cap bst S2 24#u64 5#u64 (bwv IPb) SL2 RC = ok (.Ok (RC, false)) := by
    have a4 : msg.syscall_arg bst S2 RT (bwv IPb) 4#u64 = ok 15#u64 := by
      have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
      have ne : (bwv IPb) ≠ 0#u64 := fun e => by
        have := congrArg UScalar.val e
        rw [vIP] at this
        simp at this
      have v : (bwv (IPb + 40)).val = IPb + 40 := bwv_val (by omega)
      unfold msg.syscall_arg
      rw [n, if_neg (by scalar_tac), if_pos (by simpa using ne)]
      simp only [lift, bind_ok]
      rw [show core.num.U64.wrapping_add 4#u64 1#u64 = 5#u64 from rfl,
        bufGet (k := 5#u64) (b := bwv (IPb + 40)) (by simp) (by rw [v]; simp), U.rights _ v]
    have lc : (24#u64 : U64) = fl4_abi.label.CNodeCopy := by simp [fl4_abi.label.CNodeCopy]
    unfold cnode.copied_cap
    have fw : capability.Rights.from_word 15#u64 = ok ⟨true, true, true, true⟩ := by
      have a1 : (15#u64 : U64) &&& 1#u64 = 1#u64 := by rfl
      have a2 : (15#u64 : U64) &&& 2#u64 = 2#u64 := by rfl
      have a4 : (15#u64 : U64) &&& 4#u64 = 4#u64 := by rfl
      have a8 : (15#u64 : U64) &&& 8#u64 = 8#u64 := by rfl
      unfold capability.Rights.from_word
      simp only [lift, bind_ok, a1, a2, a4, a8]
      rfl
    have mk : capability.mask_cap_rights ⟨true, true, true, true⟩ RC = ok RC := by rfl
    have dv : objects.derive_cap bst S2 SL2 RC = ok (.Ok RC) := by rfl
    rw [ct, bind_ok, if_pos lc, if_neg (by scalar_tac), a4, bind_ok, fw, bind_ok, mk, bind_ok, dv, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- the effects
  obtain ⟨s2, h2, -⟩ := spec_ex_fd (Fl4ProofsA64.P0.sched.set_thread_state.p0 bst S2 RT sched.TS_RESTART bstTotal)
  obtain ⟨s3, h3, -⟩ := spec_ex_fd (Fl4ProofsA64.P0.cdt.insert_with_cap.p0 bst s2 RC RC SL2 (bwv (RRb + 32000)) bstTotal)
  have scap : obj.Slot.cap bst SL2 S2 = ok RC := by rw [capA_eq, sl2_cap]
  have copy : cnode.decode_copy bst S2 24#u64 5#u64 (bwv IPb) witExtra (bwv (RRb + 32000)) = ok (.Ok (), s3) := by
    have x0 : Aeneas.Std.Array.index_usize witExtra 0#usize = ok SL2 := by rfl
    have nn : obj.Slot.is_null SL2 = ok false := by
      unfold obj.Slot.is_null
      refine congrArg ok (decide_eq_false fun e => ?_)
      have := congrArg UScalar.val e
      rw [sl2v] at this
      simp at this
    unfold cnode.decode_copy
    rw [if_neg (by scalar_tac), x0, bind_ok, nn, bind_ok]
    simp only [Bool.false_eq_true, if_false]
    rw [ct, bind_ok, a2, bind_ok, a3, bind_ok, scap, bind_ok, empty, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [src, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [scap, bind_ok]
    simp only [capability.Cap.is_null, bind_ok, Bool.false_eq_true, if_false]
    rw [copied, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have nz : capability.Cap.is_null RC = ok false := by simp [capability.Cap.is_null]
    change (do
      let b2 ← capability.Cap.is_null RC
      if b2 then (do let r3 ← error.illegal Unit; ok (r3, S2))
      else do
        let t2 ← sched.set_thread_state bst S2 RT sched.TS_RESTART
        if false then (do let t3 ← cdt.move_cap bst t2 RC SL2 (bwv (RRb + 32000)); ok (core.result.Result.Ok (), t3))
        else (do
          let t3 ← cdt.insert_with_cap bst t2 RC RC SL2 (bwv (RRb + 32000))
          ok (core.result.Result.Ok (), t3))) = _
    simp only [nz, h2, h3, bind_tc_ok, bind_ok, Bool.false_eq_true, if_false]
  have cn : cnode.decode bst ar S2 a 24#u64 5#u64 RC (bwv IPb) witExtra = ok (.Ok (), s3, a) := by
    have l1 : ¬ (24#u64 : U64) < fl4_abi.label.CNodeRevoke := by simp [fl4_abi.label.CNodeRevoke]
    have l2 : ¬ (24#u64 : U64) > fl4_abi.label.CNodeRotate := by simp [fl4_abi.label.CNodeRotate]
    have l3 : (24#u64 : U64) >= fl4_abi.label.CNodeCopy := by simp [fl4_abi.label.CNodeCopy]
    have l4 : (24#u64 : U64) <= fl4_abi.label.CNodeMutate := by simp [fl4_abi.label.CNodeMutate]
    unfold cnode.decode
    rw [if_neg l1, if_neg l2, if_neg (by scalar_tac), ct, bind_ok, a0, bind_ok, a1, bind_ok, tgt, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [if_pos l3, if_pos l4, copy, bind_ok]
    rfl
  refine ⟨s3, ?_⟩
  unfold syscall.decode_invocation
  rw [ct, bind_ok]
  simp only [Bool.false_eq_true, if_false]
  exact cn

end

end Fl4ProofsA64.P3.Wit
