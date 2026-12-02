/-
P3 (AArch64): check an already derived native IPC-buffer cap, and follow
the live insertion through the same conditional reschedule as a clear.
[J] Deletion, the buffer-address write and live cap checks supply the named
intermediate states. The staged slot install still uses the shared CDT rule.
-/
import Fl4ProofsA64.P3.TcbInvokeBufferA
import Fl4ProofsA64.P3.EpBufA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Classical

private theorem tcbBufferAlignBitsA : msgAlignBits = 10 := by
  unfold msgAlignBits
  have h : Nat.find (⟨7, by decide⟩ : ∃ n, maxIpcLength ≤ 2 ^ n) = 7 := by
    rw [Nat.find_eq_iff]
    refine ⟨by decide, fun n hn => ?_⟩
    interval_cases n <;> decide
  rw [h]
  rfl

private theorem tcbBufferAlignedA (addr : U64) :
    isAligned addr.bv msgAlignBits ↔ (addr &&& 1023#u64) = 0#u64 := by
  rw [tcbBufferAlignBitsA, isAligned]
  have h : (addr &&& 1023#u64).val = addr.val % 1024 := by
    change (addr.bv &&& (1023 : Word)).toNat = addr.bv.toNat % 1024
    rw [BitVec.toNat_and, show (1023 : Word).toNat = 2 ^ 10 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨fun e => UScalar.eq_of_val_eq (h.trans (Nat.mod_eq_zero_of_dvd e)),
    fun e => Nat.dvd_of_mod_eq_zero (h.symm.trans (congrArg UScalar.val e))⟩

set_option trace.profiler true in
/-- The concrete native-frame guard tests the device bit before alignment. -/
theorem tcbBufferCheck_nativeA (addr ptr rights : U64) (sz : capability.FrameSize) (dev : Bool) :
    vspace.check_valid_ipc_buffer addr (.Frame ptr sz rights dev false false 0#u64 0#u64) =
      ok (if dev then .Err (.Sys .IllegalOperation) else
        if isAligned addr.bv msgAlignBits then .Ok () else .Err (.Sys .AlignmentError)) := by
  have hShift : (1#u64 <<< fl4_abi.consts.bits.IPC_BUFFER : Result U64) = ok 1024#u64 := by
    rw [fl4_abi.consts.bits.IPC_BUFFER]
    rfl
  have hSub : (1024#u64 - 1#u64 : Result U64) = ok 1023#u64 := rfl
  cases dev
  · simp only [vspace.check_valid_ipc_buffer, Bool.false_eq_true, ite_false, hShift, hSub,
      bind_ok, lift, tcbBufferAlignedA, bne_iff_ne, ite_not]
    by_cases he : (addr &&& 1023#u64) = 0#u64
    · simp only [if_pos he]
    · simp only [if_neg he]
  · rfl

set_option trace.profiler true in
/-- The matching l4v guard returns the exact error or succeeds in the same
state using the same native cap, device bit, and alignment observation. -/
theorem tcbBufferCheck_specA (addr ptr rights : U64) (sz : capability.FrameSize) (dev : Bool) (σ : State Unit) :
    (checkValidIpcBuffer (Z := Unit) addr.bv (absCapA (.Frame ptr sz rights dev false false 0#u64 0#u64))).run σ =
      ({(if dev then .error .illegalOperation else
        if isAligned addr.bv msgAlignBits then .ok () else .error .alignmentError, σ)}, False) := by
  cases dev
  · have hSpec : checkValidIpcBuffer (Z := Unit) addr.bv
        (absCapA (.Frame ptr sz rights false false false 0#u64 0#u64)) =
      Fl4Spec.NonDetE.whenE (¬isAligned addr.bv msgAlignBits)
        (Fl4Spec.NonDetE.throwError .alignmentError) := rfl
    simp only [hSpec, Bool.false_eq_true, ite_false]
    by_cases ha : isAligned addr.bv msgAlignBits
    · simp only [if_pos ha, Fl4Spec.NonDetE.whenE, if_neg (not_not_intro ha)]
      rfl
    · simp only [if_neg ha, Fl4Spec.NonDetE.whenE, if_pos ha]
      rfl
  · rfl

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

set_option trace.profiler true in
/-- After the live post-delete check, the new cap goes into slot 2. The
current thread is read after insertion and the architecture state from
deletion is returned. -/
theorem tcbInstallBuffer_liveA {s sDeleted sBuffer sInserted : S} {a aDeleted : A}
    {t invSlot src dest addr : U64} {cap : capability.Cap}
    (hSlot : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok dest)
    (hDelete : cdt.delete st ar s a dest true = ok (.Ok (), sDeleted, aDeleted))
    (hBuffer : obj.Tcb.set_ipc_buffer st t sDeleted addr = ok sBuffer)
    (hLive : tcb.still_valid st sBuffer t invSlot cap src = ok true)
    (hInsert : cdt.insert st sBuffer cap src dest = ok sInserted) :
    tcb.install_buffer st ar s a t invSlot addr (cap, src) = (do
      let sFinal ← if t = L.curW sInserted then sched.reschedule_required st sInserted else ok sInserted
      ok (.Ok (), sFinal, aDeleted)) := by
  rw [tcb.install_buffer]
  simp only [hSlot, hDelete, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hBuffer]
  simp only [hLive, ite_true, hInsert, bind_ok, cur_thread_ok,
    obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_true_eq]
  by_cases h : t = L.curW sInserted
  · simp only [if_pos h, Std.bind_assoc, bind_ok]
  · simp only [if_neg h, bind_ok]

/-- Installing a derived native frame preserves the slot invariant when
the cap frame from the actual deletion and insertion covers other TCBs. -/
theorem tcbBufferNative_afterInstallA {T : Set U64} {s s' : S} {t ptr rights : U64}
    {sz : capability.FrameSize} {dev : Bool}
    (hOld : Endp.BufNativeA T (L.mem s))
    (hCap : capAtA (L.mem s') (sbWordA t) =
      .Frame ptr sz rights dev false false 0#u64 0#u64)
    (hOther : ∀ y ∈ T, y ≠ t → capAtA (L.mem s') (sbWordA y) = capAtA (L.mem s) (sbWordA y)) :
    Endp.BufNativeA T (L.mem s') := by
  intro y hy
  by_cases e : y = t
  · subst y
    rw [Endp.bufSlot_eqA, hCap]
  · rw [Endp.bufSlot_eqA, hOther y hy e, ← Endp.bufSlot_eqA]
    exact hOld y hy

end
end Fl4ProofsA64.P3
