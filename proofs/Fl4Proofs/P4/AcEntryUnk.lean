/-
P4 (DESIGN.md §9), X2 W4, x86: **the unknown-syscall and trap-fault events through `callKernel`** (`callKernel_unknownSyscall_iv`, `callKernel_userFault_iv`): the same gated
body as the fault entries (`gatedBody`: timestamp, budget gate, the fault delivered to the current thread, `curFault_body`), for `unknownSyscall m`
(`handleFault thread (.unknownSyscallException m)`) and for `userLevelFault w1 w2` (the trap's #GP user exception). They are the `hIV` of
`kernelEntryFipEv_integrity` (`AcEntrySysTop`) at the post-`FAULT_IP` state. Premises as `AcEntryFaultTops`: `FaultPre`, `hSig`.
-/
import Fl4Proofs.P4.AcEntrySysTop

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {Sg : Set ObjRef}

theorem callKernel_unknownSyscall_iv [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (m : Nat) (P : State Unit → Prop) (hP : ∀ σ, P σ → PasRefined aag σ)
    (hF : ∀ σ, P σ → FaultPre aag σ)
    (hSig : ∀ σ, P σ → ∀ x ∈ (gatedBody (do
        let thread ← NonDet.gets fun s : State Unit => s.curThread
        handleFault thread (.unknownSyscallException (BitVec.ofNat 64 m))) σ).1, SigInv aag Sg x.2) :
    IV aag P (fl4CallKernel true (.unknownSyscall m) : SMonad Unit Unit) (fun _ s => PasRefined aag s) :=
  callKernel_gated_integrity (Sg := Sg) hm hact hfire true (.unknownSyscall m) _ rfl P hP hF
    (fun τ hpτ hI hv hown y hy => curFault_body hm hpτ hI hv hown _ y hy) hSig

theorem callKernel_userFault_iv [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (w1 w2 : Word) (P : State Unit → Prop) (hP : ∀ σ, P σ → PasRefined aag σ)
    (hF : ∀ σ, P σ → FaultPre aag σ)
    (hSig : ∀ σ, P σ → ∀ x ∈ (gatedBody (do
        let thread ← NonDet.gets fun s : State Unit => s.curThread
        handleFault thread (.userException (w1 &&& mask 32) (w2 &&& mask 28))) σ).1, SigInv aag Sg x.2) :
    IV aag P (fl4CallKernel true (.userLevelFault w1 w2) : SMonad Unit Unit) (fun _ s => PasRefined aag s) :=
  callKernel_gated_integrity (Sg := Sg) hm hact hfire true (.userLevelFault w1 w2) _ rfl P hP hF
    (fun τ hpτ hI hv hown y hy => curFault_body hm hpτ hI hv hown _ y hy) hSig

end

end Fl4Proofs.P4
