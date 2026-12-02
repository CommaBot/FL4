/-
P3 (AArch64): the Store part of ReadFPU and WriteFPU.
[P] Flush, sanitise and reload are the architecture transitions. On
AArch64 reload is the backend's forget operation, with no eager restore.
[S] The matching Ext owner transition applies when there is no remote
FPU owner. The concrete copy and its frame have no architecture premise.
-/
import Fl4ProofsA64.P3.TcbInvokeDispatchA
import Fl4ProofsA64.P1.QueueFpu

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private def copyWordAddrA (base : U64) (index : Nat) : U64 :=
  wa base ⟨BitVec.ofNat 64 (index * 8)⟩

private def copyPrefixA (st : machine.Store S) [L : LawfulStore st] (s : S)
    (src dst : U64) (n : Nat) : S :=
  (List.range n).foldl (fun q i => L.wr q (copyWordAddrA dst i) (L.mem q (copyWordAddrA src i))) s

/-- Sequential Store semantics of the 520-byte image copy. -/
def tcbFpuCopyA (st : machine.Store S) [L : LawfulStore st] (s : S) (src dst : U64) : S :=
  copyPrefixA st s src dst (fl4FpuStateSize / 8)

private theorem copyPrefix_succA (s : S) (src dst : U64) (n : Nat) :
    copyPrefixA st s src dst (n + 1) =
      L.wr (copyPrefixA st s src dst n) (copyWordAddrA dst n)
        (L.mem (copyPrefixA st s src dst n) (copyWordAddrA src n)) := by
  simp only [copyPrefixA, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The extracted loop copies exactly 65 words. Its frame is the destination image. -/
theorem tcbFpuCopy_exactA (s : S) (src dst : U64) (ha : Aligned dst)
    (hfit : dst.val + fl4FpuStateSize ≤ 2 ^ 64) :
    tcb.copy_words st s src dst 65#u64 = ok (tcbFpuCopyA st s src dst) ∧
      WritesIn st s (tcbFpuCopyA st s src dst) (CWW dst 65#u64) := by
  have he : tcb.copy_words st s src dst 65#u64 = ok (tcbFpuCopyA st s src dst) := by
    apply eq_of_spec_fd
    unfold tcbFpuCopyA tcb.copy_words tcb.copy_words_loop
    change (loop (fun p => tcb.copy_words_loop.body st src dst 65#u64 p.1 p.2) (s, 0#u64)) ⦃
      s' => s' = copyPrefixA st s src dst 65 ⦄
    apply loop.spec_decr_nat (measure := fun p => 65 - p.2.val)
      (inv := fun p => p.2.val ≤ 65 ∧ p.1 = copyPrefixA st s src dst p.2.val)
    · rintro ⟨q, i⟩ ⟨hi, hq⟩
      dsimp only at hi hq ⊢
      unfold tcb.copy_words_loop.body
      by_cases h : i < 65#u64
      swap
      · rw [if_neg h]
        have he : i.val = 65 := by scalar_tac
        exact (WP.spec_ok _).2 (hq.trans (congrArg (copyPrefixA st s src dst) he))
      rw [if_pos h]
      have hi' : i.val < 65 := by scalar_tac
      simp only [lift, bind_ok, L.read_eq, L.write_eq]
      step as ⟨j, hj⟩
      have off : core.num.U64.wrapping_mul i 8#u64 = ⟨BitVec.ofNat 64 (i.val * 8)⟩ := by
        apply UScalar.eq_of_val_eq
        rw [core.num.U64.wrapping_mul_val_eq]
        change i.val * (8#u64 : U64).val % _ = (BitVec.ofNat 64 (i.val * 8)).toNat
        simp [U64.size_def, U64.numBits]
      have hj' : j.val = i.val + 1 := by omega
      have hstep : L.wr q (wa dst (core.num.U64.wrapping_mul i 8#u64))
          (L.mem q (wa src (core.num.U64.wrapping_mul i 8#u64))) = copyPrefixA st s src dst j.val := by
        rw [hj', copyPrefix_succA, hq, off]
        rfl
      first
        | exact ⟨⟨by omega, hstep⟩, by omega⟩
        | exact ⟨by omega, hstep, by omega⟩
    · exact ⟨by change (0#u64 : U64).val ≤ 65; decide, rfl⟩
  have hw := tcb.copy_words_loop.w (st := st) s src dst 65#u64 0#u64 ha (by
    simpa [fl4FpuStateSize] using hfit)
  change tcb.copy_words st s src dst 65#u64 ⦃ s' => WritesIn st s s' (CWW dst 65#u64) ⦄ at hw
  rw [he, WP.spec_ok] at hw
  exact ⟨he, hw⟩


private def fpuFrameBitsA : capability.FrameSize → U64
  | .Small => 12#u64
  | .Large => 21#u64
  | .Huge => 30#u64

private def fpuFrameBytesA : capability.FrameSize → U64
  | .Small => 4096#u64
  | .Large => 2097152#u64
  | .Huge => 1073741824#u64

private theorem fpuFrameSize_eqA (size : capability.FrameSize) :
    capability.FrameSize.bits size = ok (fpuFrameBitsA size) ∧
      (1#u64 <<< (fpuFrameBitsA size &&& 63#u64)) = ok (fpuFrameBytesA size) := by
  cases size <;> constructor <;> with_unfolding_all rfl

private theorem fpuOffAlign_eqA (offset : U64) (h : offset.val % 64 = 0) :
    offset % 64#u64 = ok (0#u64 : U64) := by
  apply eq_of_spec_fd
  step as ⟨r, hr⟩
  apply UScalar.eq_of_val_eq
  simpa [h] using hr

private theorem fpuOffRoom_eqA (offset : U64) (size : capability.FrameSize)
    (h : offset.val + fl4FpuStateSize ≤ (fpuFrameBytesA size).val) :
    ∃ room, (fpuFrameBytesA size - offset) = ok room ∧ ¬ room < 520#u64 := by
  have hs := (show fl4FpuStateSize = 520 by decide)
  have hsub : (fpuFrameBytesA size - offset) ⦃ r => ¬ r < 520#u64 ⦄ := by
    step as ⟨room, hroom⟩
    scalar_tac
  exact spec_ex_fd hsub

/-- The accepted decoder path for both frame kinds. The Stage-2 tag and
mapping metadata have no effect on the 520-byte image transfer. -/
theorem tcbFpuTransfer_exactA {A : Type} {ar : machine.Arch A}
    {s s1 : S} {a aFlush aSanitised aForget : A}
    {t slot ptr offset rights asid va : U64} {size : capability.FrameSize}
    {mapped stage2 toFrame : Bool} {ctx : tcb.Ctx}
    (he : tcb.extra ctx 0#usize = ok (some slot)) (hlen : ctx.length ≥ 1#u64)
    (hoff : tcb.arg st s ctx 0#u64 = ok offset)
    (hcap : obj.Slot.cap st slot s = ok (.Frame ptr size rights false mapped stage2 asid va))
    (hread : rights ≠ capability.VM_KERNEL_ONLY)
    (hwrite : toFrame = true → rights = capability.VM_READ_WRITE)
    (halign : offset.val % 64 = 0)
    (hroom : offset.val + fl4FpuStateSize ≤ (fpuFrameBytesA size).val)
    (hr : tcb.restart_caller st s = ok s1)
    (hflush : ar.fpu_flush a t = ok aFlush)
    (hsanitise : toFrame = false → ar.fpu_sanitise aFlush t = ok aSanitised)
    (hforget : toFrame = false → ar.fpu_reload aSanitised t = ok aForget)
    (harea : let dst := if toFrame then wa ptr offset else wa t layout.tcb.FPU
      Aligned dst ∧ dst.val + fl4FpuStateSize ≤ 2 ^ 64) :
    tcb.fpu_transfer st ar s a t ctx toFrame = (if toFrame then
      ok (.Ok (), tcbFpuCopyA st s1 (wa t layout.tcb.FPU) (wa ptr offset), aFlush)
    else ok (.Ok (), tcbFpuCopyA st s1 (wa ptr offset) (wa t layout.tcb.FPU), aForget)) := by
  have hs : fl4FpuStateSize = 520 := by decide
  have hf : ¬ offset ≥ fpuFrameBytesA size := by
    rw [hs] at hroom
    scalar_tac
  obtain ⟨room, hsub, hlarge⟩ := fpuOffRoom_eqA offset size hroom
  obtain ⟨hbits, hbytes⟩ := fpuFrameSize_eqA size
  have hn := eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.FPU_STATE_SIZE.spec
  have hadd : (520#u64 + 7#u64) = ok (527#u64 : U64) := by with_unfolding_all rfl
  have hdiv : (527#u64 / 8#u64) = ok (65#u64 : U64) := by with_unfolding_all rfl
  unfold tcb.fpu_transfer
  simp only [he, hlen, bind_ok, ite_true, hoff, hcap, Bool.false_eq_true, ite_false, if_neg hread]
  cases toFrame
  · obtain ⟨ha, hfit⟩ := harea
    simp only [Bool.false_eq_true, ite_false] at ha hfit
    simp only [Bool.false_eq_true, ite_false, hbits, hbytes, hn, hsub, if_neg hf, if_neg hlarge,
      fpuOffAlign_eqA offset halign, bne_self_eq_false, bind_ok, lift, hr, hflush, hadd, hdiv,
      obj.Tcb.fpu_addr, (tcbFpuCopy_exactA s1 _ _ ha hfit).1, hsanitise rfl, hforget rfl]
  · obtain ⟨ha, hfit⟩ := harea
    simp only [ite_true] at ha hfit
    simp only [ite_true, hwrite rfl, bne_self_eq_false, Bool.false_eq_true, ite_false,
      hbits, hbytes, hn, hsub, if_neg hf, if_neg hlarge, fpuOffAlign_eqA offset halign,
      bind_ok, lift, hr, hflush, hadd, hdiv, obj.Tcb.fpu_addr, (tcbFpuCopy_exactA s1 _ _ ha hfit).1]

end
end Fl4ProofsA64.P3
