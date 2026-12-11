/-
P3 (aarch64, A64-P5 line wit, S1b): **the witness's generic reads**: what any root-task message at `witSc c0` reads.

Split out of `P3/A64WitCopyA` (which keeps the CNode Copy message's own lookups). At `witSc c0 r now mt sl uw` for every
message `c0 : WitMsg` and IPC buffer `uw`:

* `bstTotal`, `regW2` (the register words of the message), `ipb_word` / `bufGet` (IPC buffer words), `capS2_rs` (root CNode slots
  are unchanged);
* `wit_ipcBuffer` (the root thread's IPC buffer), `wit_resolve` / `wit_lookupSlot` / `wit_cnodeOp` (the CSpace walk of a cptr
  below `8192` in the root CNode), `sl2_cap` (root CNode slot 2 is the root CNode cap).

No premise. New module; every statement is that of `P3/A64WitCopyA` generalised from `witS` to `witSc c0`.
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

/-- The concrete store is total (A64 P0's `StoreTotal`). -/
theorem bstTotal : Fl4ProofsA64.P0.StoreTotal bst :=
  ⟨fun _ => (WP.spec_ok _).2 trivial, fun _ _ => (WP.spec_ok _).2 trivial, fun _ _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ => (WP.spec_ok _).2 trivial, fun _ => (WP.spec_ok _).2 trivial, fun _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ => (WP.spec_ok _).2 trivial⟩

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "S2" => witSc c0 r now mt sl uw
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

/-! ## Reads -/

theorem regW2 (i : U64) (hi : i.val < 6) :
    obj.Tcb.reg bst RT S2 i = ok (witRtW c0 (256 + 8 * i.val)) := by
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
  refine (w1S_m (by show b.val % 8 = 0; rw [hb]; omega)).trans ?_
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

/-! ## The prefix lookups -/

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

theorem wit_extraCapsG {lbl len : U64} (hcap : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64) :
    ipc.lookup_extra_caps bst S2 RT (bwv IPb)
    { label := lbl, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := len } = ok (.Ok witExtra) := by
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
    rw [bufGet (k := 122#u64) (b := bwv (IPb + 976)) (by simp) (by rw [v]; simp), hcap _ v]
  have l := wit_lookupSlot (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (cptr := 2#u64) (by simp)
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


end

end Fl4ProofsA64.P3.Wit
