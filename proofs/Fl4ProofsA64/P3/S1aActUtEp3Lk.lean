import Fl4ProofsA64.P3.S1aActUtInvRunWit
import Fl4ProofsA64.P1.S1aActFlagsSetS2

/-!
P3 (aarch64, Wave 34 slot 4): **pieces of the Retype syscall's exit** (`S1aActUtEp3`).

* **`ut_resolveAny`**, **`ut_lookupAny`**: the one-level walk of the root CNode at **any** state whose root TCB holds the root CNode cap.
  `ut_resolveAny` is a copy, with the state generalised, of `wit_resolve` (`P3/A64WitReadA:122`), whose proof reads no state; delete the copy once the original is generalised (needs a full rebuild).
* **`ut_msgLen`**: the message length of the witness's Retype message. **`ut_nodeZero`**: a node word that is zero at boot is zero at the Retype state.
* **`UtSaW`**: the words `SchedAct` reads. **`ut_io`**: the access facts `SwOK.of_bxi` takes, with everything readable and writable.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The words `SchedAct` reads: the core's action, current and idle node words, the current thread's `STATE` and `IN_QUEUES`. -/
def UtSaW (z : BS) (b : U64) : Prop :=
  (∃ o : U64, (o.val = 0 ∨ o.val = 8 ∨ o.val = 16) ∧ b = bL.nodeAt z (bL.cpu z) o) ∨
  (∃ k : U64, (k.val = 3328 ∨ k.val = 3592) ∧ b = wa (bL.curW z) k)

-- same shape as `P3/A64WitReadA:122` `wit_resolve`, state generalised; delete after generalising the original (W35 Phase-1, full rebuild)
theorem ut_resolveAny (z : BS) {cptr : U64} (hc : cptr.val < 8192) {slot : U64} (hs : slot.val = RRb + 32 * cptr.val) :
    cspace.resolve_address_bits bst z (.CNode (bwv RRb) 13#u64 51#u64 0#u64) cptr 64#u64 = ok (.Ok { slot := slot, bits_left := 0#u64 }) := by
  have body : cspace.resolve_address_bits_loop.body bst z cptr (.CNode (bwv RRb) 13#u64 51#u64 0#u64) 64#u64 65#u64 =
      ok (ControlFlow.done (.Ok { slot := slot, bits_left := 0#u64 })) := by
    have l : core.num.U64.wrapping_add 13#u64 51#u64 = 64#u64 := by rfl
    have f : (65#u64 : U64) - 1#u64 = ok 64#u64 := by rfl
    have sh : (core.num.U64.wrapping_sub 64#u64 51#u64) &&& 63#u64 = 13#u64 := by rfl
    have c13 : cptr >>> (13#u64 : U64) = ok 0#u64 := by
      obtain ⟨w, hz, hv⟩ := spec_ex_fd (U64.ShiftRight_spec cptr 13#u64 (by simp))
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
      obtain ⟨w, hz, hv⟩ := spec_ex_fd (U64.ShiftRight_spec cptr 0#u64 (by simp))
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
      have size : layout.cte.SIZE.val = 32 := by simp [layout.cte.SIZE]
      have : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      rw [wa_valm, core.num.U64.wrapping_mul_val_eq, vRR, size, this, hs, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    unfold cspace.resolve_address_bits_loop.body
    simp only [lift, bind_ok, l, f, sh, c13, m51, g, s64, z63, c0, m13, off, idx]
    simp
  unfold cspace.resolve_address_bits
  rw [rabLoop_unfold, body, bind_ok]

theorem ut_lookupAny (z : BS) (root : capA bst z (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64)
    {cptr : U64} (hc : cptr.val < 8192) {slot : U64} (hs : slot.val = RRb + 32 * cptr.val) :
    cspace.lookup_slot bst z (bwv RTb) cptr = ok (.Ok { slot := slot, bits_left := 0#u64 }) := by
  have ct : layout.tcb.SLOT_CTABLE = 0#u64 := by simp [layout.tcb.SLOT_CTABLE]
  have w : cspace.WORD_BITS = 64#u64 := by simp [cspace.WORD_BITS]
  unfold cspace.lookup_slot
  rw [ct, tcbSlot_ok 0#u64 (by simp), bind_ok, capA_eq, root, bind_ok, w]
  exact ut_resolveAny z hc hs

/-- Every access is allowed when the read and write sets are everything. -/
theorem ut_io (z : BS) (c : U64) (zc : Nat) : IoAcc bst (fun _ => True) (fun _ => True) z c zc :=
  { acc := { rd := fun _ _ _ => trivial, wr := fun _ _ _ => trivial, cons := trivial }
    nd := fun _ _ _ => ⟨trivial, trivial⟩, sc := trivial, dt := trivial, td := fun _ => trivial,
    rs := fun _ => ⟨trivial, trivial, trivial, trivial⟩, ryl := trivial, rst := trivial, rfi := trivial,  -- audit:anon-ok conjunctions inside the fields of a named-field record
    wnx := trivial, rin := trivial }

theorem ut_msgLen : (if witInfoU.length > msg.N_MSG_REGISTERS then
    if bwv IPb = 0#u64 then ok msg.N_MSG_REGISTERS else ok witInfoU.length
    else ok witInfoU.length) = ok 6#u64 := by
  have ne : bwv IPb ≠ 0#u64 := fun h => by
    have := congrArg UScalar.val h
    rw [bwv_val (n := IPb) (by norm_num)] at this
    revert this
    norm_num
  have long : witInfoU.length > msg.N_MSG_REGISTERS := by
    show (6#u64 : U64) > msg.N_MSG_REGISTERS
    simp [msg.N_MSG_REGISTERS]
  rw [ite_eq_left long, ite_eq_right ne]
  rfl

theorem ut_nodeZero {r mt sl : U64} {uw : U64 → U64} (K : U64) (k : Nat) (hk : K.val = k) (hK : k < 4288) (hz : NZ k)
    (h16 : k ≠ 16) (h0 : k ≠ 0) (h24 : k ≠ 24) (h8 : k % 8 = 0) :
    bL.mem (witSu r wNow mt sl uw) (bL.nodeAt (witSu r wNow mt sl uw) (bL.cpu (witSu r wNow mt sl uw)) K) = 0#u64 := by
  have h1 := nz1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (c := 0#u64) (by simp [bootCs])
    (K := K) hk hK hz h16
  have h2 := node_keep (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (c := 0#u64) (o := K) (by simp) (by omega) (fun _ => by omega)
  rw [show bL.cpu (witSu r wNow mt sl uw) = 0#u64 from cpu2, nodeAt21]
  exact h2.trans h1

end

end Fl4ProofsA64.P3.Wit
