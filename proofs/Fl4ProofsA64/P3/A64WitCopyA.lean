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
import Fl4ProofsA64.P3.A64WitSyscA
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

/-- The concrete store is total (A64 P0's `StoreTotal`). -/
theorem bstTotal : Fl4ProofsA64.P0.StoreTotal bst :=
  ⟨fun _ => (WP.spec_ok _).2 trivial, fun _ _ => (WP.spec_ok _).2 trivial, fun _ _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ => (WP.spec_ok _).2 trivial, fun _ => (WP.spec_ok _).2 trivial, fun _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ => (WP.spec_ok _).2 trivial⟩

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "S2" => witS r now mt sl uw
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

/-! ## Reads -/

theorem regW2 (i : U64) (hi : i.val < 6) :
    obj.Tcb.reg bst RT S2 i = ok (witRtW WitMsg.copy (256 + 8 * i.val)) := by
  rw [tcb_reg_eqA]
  have v : (regWA RT i).val = RTb + (256 + 8 * i.val) := by
    have h := Endp.regA_val (t := RT) (i := i) rtAddr (by omega)
    rw [vRT] at h
    show (Endp.regA RT i).val = _
    omega
  exact congrArg ok (wit_rtWords _ _ (by omega) (by omega) (by rw [v, vRT]))

theorem ipb_word {k : Nat} (hk : k < 512) {b : U64} (hb : b.val = IPb + 8 * k) : bL.mem S2 b = uw b := by
  have e : bL.mem S2 b = bL.mem S1 b := ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  rw [e]
  change w1M KB IB 1 r now mt sl uw b = _
  rw [w1M_root lay1 (o := 401408 + 8 * k) (by omega) (by omega)]
  unfold rootW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem bufGet {k : U64} (hk : k.val < 512) {b : U64} (hb : b.val = IPb + 8 * k.val) :
    msg.buf_get bst S2 (bwv IPb) k = ok (uw b) := by
  rw [buf_get_eqA]
  have e : bufWA (bwv IPb) k = b := by
    apply UScalar.eq_of_val_eq
    unfold bufWA
    have e8 : (8#u64 : U64).val = 8 := rfl
    rw [wa_valm, core.num.U64.wrapping_mul_val_eq, vIP, hb, e8]
    have : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
    rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e, ipb_word hk hb]

/-- A root CNode slot is not changed. -/
theorem capS2_rs {x : U64} {i : Nat} (hi : i < 8192) (hx : x.val = RRb + 32 * i) : capA bst S2 x = capOf 1 i := by
  rw [← cap_root (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hi hx]
  have h8 : (wa x 8#u64).val = RRb + 32 * i + 8 := by
    rw [wa_valm, hx]; simp; omega
  have e1 : bL.mem S2 x = bL.mem S1 x := ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have e2 : bL.mem S2 (wa x 8#u64) = bL.mem S1 (wa x 8#u64) := ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  unfold capA
  rw [e1, e2]

/-- A root TCB slot is not changed. -/
theorem capS2_ts {i : U64} (hi : i.val < 7) : capA bst S2 (slotIdx RT i) =
    capA bst S1 (slotIdx RT i) := by
  have v : (slotIdx RT i).val = RTb + 32 * i.val := by
    have e : slotIdx RT i = ts i := rfl
    rw [e, ts_val (by omega)]
    omega
  have h8 : (wa (slotIdx RT i) 8#u64).val = RTb + 32 * i.val + 8 := by
    rw [wa_valm, v]; simp; omega
  have e1 : bL.mem S2 (slotIdx RT i) = bL.mem S1 (slotIdx RT i) :=
    ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have e2 : bL.mem S2 (wa (slotIdx RT i) 8#u64) = bL.mem S1 (wa (slotIdx RT i) 8#u64) :=
    ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  unfold capA
  rw [e1, e2]

theorem tcbSlot_ok (i : U64) (hi : i.val < 7) : obj.Tcb.slot RT i = ok (slotIdx RT i) := by
  have z : layout.cte.SIZE = 32#u64 := by simp [layout.cte.SIZE]
  unfold obj.Tcb.slot slotIdx
  simp only [lift, bind_ok, z]

/-! ## The prefix lookups -/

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

theorem wit_ipcBuffer : msg.lookup_ipc_buffer bst S2 false RT = ok (bwv IPb) := by
  have ipo : layout.tcb.IPC_BUFFER = ok 3512#u64 := by
    unfold layout.tcb.IPC_BUFFER layout.tcb.F; rfl
  have w : obj.Tcb.ipc_buffer bst RT S2 = ok (bwv 4198400) := by
    unfold obj.Tcb.ipc_buffer
    rw [ipo]
    simp only [bind_ok, lift]
    have v : (wa RT 3512#u64).val = RTb + 3512 := by
      rw [fldV rtMem1 (by simp), vRT]; simp
    refine congrArg ok ?_
    exact (wit_rtWords _ 3512 (by omega) (by omega) (by rw [v, vRT])).trans (by simp [witRtW, rtW])
  have sb : layout.tcb.SLOT_BUFFER = 2#u64 := by simp [layout.tcb.SLOT_BUFFER]
  have c : capA bst S2 (slotIdx RT 2#u64) = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) := by
    rw [capS2_ts (by simp), cap_rt lay1 (by simp)]
    simp
  unfold msg.lookup_ipc_buffer
  rw [w, bind_ok, sb, tcbSlot_ok 2#u64 (by simp), bind_ok, capA_eq, c, bind_ok]
  have rw3 : (3#u64 : U64) = capability.VM_READ_WRITE := by simp [capability.VM_READ_WRITE]
  simp only [Bool.false_eq_true, if_false, rw3, if_true]
  have fb : capability.FrameSize.bits .Small = ok 12#u64 := by rfl
  have s1 : (12#u64 : U64) &&& 63#u64 = 12#u64 := by rfl
  have s2 : (1#u64 : U64) <<< (12#u64 : U64) = ok 4096#u64 := by rfl
  have s3 : core.num.U64.wrapping_sub 4096#u64 1#u64 = 4095#u64 := by rfl
  have s4 : (bwv 4198400) &&& 4095#u64 = 0#u64 := by rfl
  have s5 : wa (bwv IPb) 0#u64 = bwv IPb := by
    apply UScalar.eq_of_val_eq
    rw [wa_valm, vIP]; simp
  rw [fb, bind_ok]
  simp only [lift, bind_ok, s1]
  rw [s2, bind_ok]
  simp only [bind_ok, s3, s4, s5]

/-- **The CSpace walk of the root CNode**: one level, 13 bits behind a 51-bit zero guard. -/
theorem wit_resolve {cptr : U64} (hc : cptr.val < 8192) {slot : U64} (hs : slot.val = RRb + 32 * cptr.val) :
    cspace.resolve_address_bits bst S2 RC cptr 64#u64 = ok (.Ok { slot := slot, bits_left := 0#u64 }) := by
  have body : cspace.resolve_address_bits_loop.body bst S2 cptr RC 64#u64 65#u64 =
      ok (ControlFlow.done (.Ok { slot := slot, bits_left := 0#u64 })) := by
    have l : core.num.U64.wrapping_add 13#u64 51#u64 = 64#u64 := by rfl
    have f : (65#u64 : U64) - 1#u64 = ok 64#u64 := by rfl
    have sh : (core.num.U64.wrapping_sub 64#u64 51#u64) &&& 63#u64 = 13#u64 := by rfl
    have c13 : cptr >>> (13#u64 : U64) = ok 0#u64 := by
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.ShiftRight_spec cptr 13#u64 (by simp))
      rw [hz]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      rw [hv.1]
      simp [Nat.shiftRight_eq_div_pow]
      omega
    have m51 : cspace.mask 51#u64 = ok 2251799813685247#u64 := by
      have a : (51#u64 : U64) &&& 63#u64 = 51#u64 := by rfl
      have b : (1#u64 : U64) <<< (51#u64 : U64) = ok 2251799813685248#u64 := by rfl
      unfold cspace.mask
      rw [if_neg (by scalar_tac)]
      simp only [lift, bind_ok, a]
      rw [b, bind_ok]
      rfl
    have g : (0#u64 : U64) &&& 2251799813685247#u64 = 0#u64 := by rfl
    have s64 : (64#u64 : U64) - 64#u64 = ok 0#u64 := by rfl
    have z63 : (0#u64 : U64) &&& 63#u64 = 0#u64 := by rfl
    have c0 : cptr >>> (0#u64 : U64) = ok cptr := by
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.ShiftRight_spec cptr 0#u64 (by simp))
      rw [hz]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      rw [hv.1]
      simp
    have m13 : cspace.mask 13#u64 = ok 8191#u64 := by
      have a : (13#u64 : U64) &&& 63#u64 = 13#u64 := by rfl
      have b : (1#u64 : U64) <<< (13#u64 : U64) = ok 8192#u64 := by rfl
      unfold cspace.mask
      rw [if_neg (by scalar_tac)]
      simp only [lift, bind_ok, a]
      rw [b, bind_ok]
      rfl
    have off : cptr &&& 8191#u64 = cptr := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and]
      have : (8191#u64 : U64).val = 2 ^ 13 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have idx : obj.Slot.index (bwv RRb) cptr = ok slot := by
      unfold obj.Slot.index
      simp only [lift, bind_ok]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      have z : layout.cte.SIZE.val = 32 := by simp [layout.cte.SIZE]
      have : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      rw [wa_valm, core.num.U64.wrapping_mul_val_eq, vRR, z, this, hs, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    unfold cspace.resolve_address_bits_loop.body
    simp only [lift, bind_ok, l, f, sh, c13, m51, g, s64, z63, c0, m13, off, idx]
    simp
  unfold cspace.resolve_address_bits
  rw [rabLoop_unfold, body, bind_ok]

theorem wit_lookupSlot {cptr : U64} (hc : cptr.val < 8192) {slot : U64} (hs : slot.val = RRb + 32 * cptr.val) :
    cspace.lookup_slot bst S2 RT cptr = ok (.Ok { slot := slot, bits_left := 0#u64 }) := by
  have ct : layout.tcb.SLOT_CTABLE = 0#u64 := by simp [layout.tcb.SLOT_CTABLE]
  have c : capA bst S2 (slotIdx RT 0#u64) = RC := by
    rw [capS2_ts (by simp), cap_rt lay1 (by simp)]
    simp
  have w : cspace.WORD_BITS = 64#u64 := by simp [cspace.WORD_BITS]
  unfold cspace.lookup_slot
  rw [ct, tcbSlot_ok 0#u64 (by simp), bind_ok, capA_eq, c, bind_ok, w]
  exact wit_resolve hc hs

theorem wit_cnodeOp (src : Bool) {cptr : U64} (hc : cptr.val < 8192) {slot : U64} (hs : slot.val = RRb + 32 * cptr.val) :
    cspace.lookup_slot_for_cnode_op bst S2 src RC cptr 64#u64 = ok (.Ok slot) := by
  have w : cspace.WORD_BITS = 64#u64 := by simp [cspace.WORD_BITS]
  unfold cspace.lookup_slot_for_cnode_op
  simp only [bind_ok, if_true, w]
  rw [if_neg (by simp), if_neg (by simp), wit_resolve hc hs, bind_ok]
  simp

/-- Root CNode slot 2. -/
local notation "SL2" => (bwv (RRb + 64))

theorem sl2v : (SL2).val = RRb + 32 * 2 := bwv_val (by omega)

theorem sl2_cap : capA bst S2 SL2 = RC := by
  rw [capS2_rs (i := 2) (by omega) sl2v]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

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
  have l := wit_lookupSlot (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (cptr := 2#u64) (by simp)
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
    have h := regW2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 0#u64 (by simp)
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
