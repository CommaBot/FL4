/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, F5: the fault events with a donating handler, and `callKernel`**: the fault arm of
`handle_fault` is `FaultArmPreX` (a handler waiting, the faulting thread without a context, `xfw_handleFault_rr`) or now also a
handler waiting for a faulting thread that donates its context (`Xc4Head`, `xc4ft_handleFault_rr`); `unknownSyscall` / `userLevelFault`
through `evPfxX` and `evStageX`, and `callKernel_event_rr3` for `unknownSyscall`. Pure additions: the frozen `EventPreX` is not
changed, `xc4ft_callKernel_event_rr3` takes the event stage premise itself. [S]: `Xc4ArmPre`; the scheduler premises are those of
`callKernel_event_rr3`. [P]: `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfC4FaultRrX
import Fl4Proofs.P4.ConfTop2KernelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- [S] A fault of a blocking call is delivered to a waiting handler, with or without the donation of the faulting thread's context. -/
def Xc4ArmPre (aag : PASX L) (blocking : Bool) (thread : ObjRef) (f : Fault) (s t : State DetExt) : Prop :=
  blocking = true → (∃ e d r b R, aag.canRead e ∧ XfwHead thread e d r b R f s ∧ XfwHead thread e d r b R f t) ∨
    (∃ e d r b R sc, aag.canRead e ∧ aag.canRead d ∧ aag.canRead sc ∧ Xc4Head aag thread e d r b R f sc s ∧
      Xc4Head aag thread e d r b R f sc t)

theorem xc4ft_faultArm_rrX {aag : PASX L} {l : L} {blocking : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {thread : ObjRef} (hr : aag.canRead thread) (f : Fault) (h : Xc4ArmPre aag blocking thread f s t) :
    ERun aag l (NonDet.when blocking (handleFault thread f) : SMonad DetExt Unit) s t := fun a ha b hb => by
  refine ⟨rfl, ?_⟩
  unfold NonDet.when at ha hb
  cases hc : blocking with
  | false =>
    rw [hc, if_neg (by simp)] at ha hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]; exact ⟨hI, hA⟩
  | true =>
    rw [hc, if_pos rfl] at ha hb
    rcases h hc with ⟨e, d, r, bg, R, he, h1, h2⟩ | ⟨e, d, r, bg, R, sc, he, hd, hscr, h1, h2⟩
    · exact (xfw_handleFault_rr aag l thread e d r bg R f hr he s t hI hA h1 h2 a ha b hb).2
    · exact (xc4ft_handleFault_rr aag l thread e d r sc bg R f hr he hd hscr s t hI hA h1 h2 a ha b hb).2

/-- [S] The current thread is readable and its fault has a waiting handler. -/
def Xc4CurFault (aag : PASX L) (f : Fault) (s t : State DetExt) : Prop :=
  aag.canRead s.curThread ∧ Xc4ArmPre aag true s.curThread f s t

theorem xc4ft_curFault_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {f : Fault} (h : Xc4CurFault aag f s t) : ERun aag l (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      handleFault thread f : SMonad DetExt Unit) s t := fun x hx y hy => by
  have g : ∀ σ : State DetExt, (NonDet.gets fun s : State DetExt => s.curThread : SMonad DetExt ObjRef) σ =
      ({(σ.curThread, σ)}, False) := fun σ => rfl
  rw [nd_bind_one (g s)] at hx
  rw [nd_bind_one (g t), ← hI.curThread] at hy
  exact xc4ft_faultArm_rrX (blocking := true) hI hA h.1 f h.2 x hx y hy

theorem xc4ft_unknownSyscall_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (n : Nat)
    (h : FaultEvPreX aag l (Xc4CurFault aag (.unknownSyscallException (BitVec.ofNat 64 n))) s t) :
    ERun aag l (handleEvent (.unknownSyscall n) : PMonad DetExt Unit) s t := by
  have e : (handleEvent (.unknownSyscall n) : PMonad DetExt Unit) = withoutPreemption (evPfxX (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      handleFault thread (.unknownSyscallException (BitVec.ofNat 64 n)))) := rfl
  rw [e]
  exact liftE_rr (evPfx_rrX hI hA h (fun _ _ I A q => xc4ft_curFault_rrX I A q))

theorem xc4ft_userLevelFault_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (w1 w2 : Word)
    (h : FaultEvPreX aag l (Xc4CurFault aag (.userException (w1 &&& mask 32) (w2 &&& mask 28))) s t) :
    ERun aag l (handleEvent (.userLevelFault w1 w2) : PMonad DetExt Unit) s t := by
  have e : (handleEvent (.userLevelFault w1 w2) : PMonad DetExt Unit) = withoutPreemption (evPfxX (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      handleFault thread (.userException (w1 &&& mask 32) (w2 &&& mask 28)))) := rfl
  rw [e]
  exact liftE_rr (evPfx_rrX hI hA h (fun _ _ I A q => xc4ft_curFault_rrX I A q))

theorem xc4ft_event_unknownSyscall_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (n : Nat)
    (h : FaultEvPreX aag l (Xc4CurFault aag (.unknownSyscallException (BitVec.ofNat 64 n))) s t) :
    ∀ x ∈ (evStageX (.unknownSyscall n) s).1, ∀ y ∈ (evStageX (.unknownSyscall n) t).1,
      ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 :=
  evStage_rrX (xc4ft_unknownSyscall_rrX hI hA n h) (fun _ _ g _ => (lift_no_errX g).elim)

/-- **`callKernel` for an `unknownSyscall` whose fault is delivered to a waiting handler, donating or not**, over `callKernel_rrX2`. -/
theorem xc4ft_callKernel_event_rr3 [X86HwP] (aag : PASX L) (l : L) (n : Nat) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t)
    (hev : FaultEvPreX aag l (Xc4CurFault aag (.unknownSyscallException (BitVec.ofNat 64 n))) s t)
    (hAw : ∀ x ∈ (evStageX (.unknownSyscall n) s).1, AwInvX aag l x.2)
    (hAwT : ∀ y ∈ (evStageX (.unknownSyscall n) t).1, AwInvX aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hSev : ∀ x ∈ (evStageX (.unknownSyscall n) s).1, ∀ y ∈ (evStageX (.unknownSyscall n) t).1, sev_PreX aag l x.2 y.2)
    (hSc : ∀ x ∈ (evStageX (.unknownSyscall n) s).1, ∀ y ∈ (evStageX (.unknownSyscall n) t).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1,
      ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1,
      ScPreX aag l z.2 z'.2)
    (hAct : ∀ x ∈ (evStageX (.unknownSyscall n) s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOneX aag z.2)
    (hActT : ∀ y ∈ (evStageX (.unknownSyscall n) t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOneX aag z.2) :
    ∀ a ∈ ((callKernel (.unknownSyscall n) : SMonad DetExt Unit) s).1,
      ∀ b ∈ ((callKernel (.unknownSyscall n) : SMonad DetExt Unit) t).1, KernOutX aag l a.2 b.2 :=
  callKernel_rrX2 aag l (.unknownSyscall n) (xc4ft_event_unknownSyscall_rrX hI hA n hev) hAw hAwT hd hcls hSev hSc hAct hActT

end

end Fl4Proofs.P4

#print axioms Fl4Proofs.P4.xc4ft_faultArm_rrX
#print axioms Fl4Proofs.P4.xc4ft_callKernel_event_rr3
