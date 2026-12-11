/-
P4 (DESIGN.md §9), X2 W4, x86: **the debug error reply** (`fl4ReplyFromKernelError true`, FL4's
`KERNEL_INVOCATION_REPORT_ERROR_IPC`, set in the P3 entry relation: `rep = true`). It is `reply_from_kernel` plus a read-modify-write of
word `DEBUG_MESSAGE_START + 1` of the caller's IPC buffer (`loadWordOffs`/`storeWordOffs`), which lies in the buffer frame the thread may
write, and a message length one longer. `errReply_kept`: either flag keeps `Integrity ∧ PasRefined` of an error reply to the subject's own thread,
given its buffer facts (`BufFactsA`). No premises.
-/
import Fl4Proofs.P4.AcReplyKernelS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

/-- The debug error reply to the subject's own thread. -/
theorem errReplyDbg_own {t : ObjRef} {label : Data} {msg : List Data} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (hb : BufFactsA σ t) {x : Unit × State Unit}
    (h : x ∈ ((fl4ReplyFromKernelError true t (label, msg) : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  let B : Set ObjRef := {a | aag.hasAuthTo {aag.subject} .write a}
  suffices X : XferA t B σ x.2 from ⟨X.integrity_own hown (fun a ha => Or.inr ha), X.pas hp⟩
  obtain ⟨tcb, hk, hal, hnw⟩ := hb
  unfold fl4ReplyFromKernelError at h
  rw [if_pos rfl] at h
  obtain ⟨y0, hy0, h⟩ := bind_mem h
  rw [pure_mem hy0] at h
  dsimp only at h
  obtain ⟨⟨buf, s1⟩, hy1, h⟩ := bind_mem h
  have e1 : s1 = σ := (lookupIpcBuffer_ro (Z := Unit) true t).ro σ _ hy1
  rw [e1] at h
  obtain ⟨y2, hy2, h⟩ := bind_mem h
  have X1 : XferA t B σ y2.2 := asUser_setRegister_xfer t B hy2
  obtain ⟨y3, hy3, h⟩ := bind_mem h
  have Hb : ∀ b, buf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B := fun b hb' => by
    obtain ⟨-, R⟩ := lookupIpcBuffer_recv hp hy1 hk hal (fun p R sz dev md mt => hnw dev p R mt sz md)
    obtain ⟨hn, -, hw⟩ := R b hb'
    exact ⟨hn, fun a ha => ⟨aag.subject, rfl, hown ▸ hw a ha⟩⟩
  have X2 : XferA t B y2.2 y3.2 := setMrs_xfer Hb hy3
  refine X1.trans (X2.trans ?_)
  cases buf with
  | none => exact setMessageInfo_xfer t B h
  | some p =>
    dsimp only at h
    obtain ⟨y4, hy4, h⟩ := bind_mem h
    have e4 := (roLoadWordOffs (Z := Unit) p (debugMessageStart + 1)).ro y3.2 y4 hy4
    obtain ⟨y5, hy5, h⟩ := bind_mem h
    have X3 : XferA t B y3.2 y5.2 := by
      rw [e4] at hy5
      exact storeWordOffs_xfer t (Hb p rfl).1 (Hb p rfl).2 (by decide) hy5
    exact X3.trans (setMessageInfo_xfer t B h)

/-- An error reply to the subject's own thread, with or without the debug word. -/
theorem errReplyRep_kept (rep : Bool) (hp : PasRefined aag σ) {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    (hb : BufFactsA σ t) (e : SyscallError) {x : Unit × State Unit}
    (h : x ∈ ((fl4ReplyFromKernelError rep t (msgFromSyscallError e) : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases rep with
  | true => exact errReplyDbg_own hp hown hb h
  | false =>
    have h' : x ∈ ((replyFromKernel t ((msgFromSyscallError e).1, (msgFromSyscallError e).2) :
        SMonad Unit Unit) σ).1 := by
      simpa [fl4ReplyFromKernelError] using h
    exact replyFromKernel_own hp hown (Or.inr hb) h'

end

end Fl4Proofs.P4
