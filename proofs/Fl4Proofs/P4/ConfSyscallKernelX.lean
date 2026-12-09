/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the event stage for every event, and `callKernel`**: `handleEvent` followed by
`preemptionPath` on a preempted outcome (`evStageX`), then `callKernel_rrX` with its `hE` discharged.
Premises (`EventPreX`), all [S] on the entry pair or on outcomes of earlier stages, per event: the system-call premises of
`syscallEvent_rrX` and, for a preempted call, `PpPreX`; `FaultEvPreX` for the fault events; the budget and IRQ premises of the X-C2
theorems for `interrupt` and `hypervisorEvent`. [P] `X86HwP`; [P] `FaultAddrAgreeX` inside the `vmFaultEvent` case only. No [J]/[W], no hook.
-/
import Fl4Proofs.P4.ConfEventFaultX
import Fl4Proofs.P4.ConfTopKernelX
import Fl4Proofs.P4.ConfTopPreemptX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- [S] What `preemptionPath` needs. -/
structure PpPreX (aag : PASX L) (l : L) (s t : State DetExt) : Prop extends ChargePreX aag l s.consumedTime true s t where
  irq : ∀ r ∈ ((ppPre : SMonad DetExt Unit) s).1, ∀ irq, gaiRes r.2.machineState = some irq → IrqOkX aag r.2 irq

/-- The event stage of a related `handleEvent`, with the preemption path after a preempted outcome. -/
theorem evStage_rrX {aag : PASX L} {l : L} {ev : Event} {s t : State DetExt}
    (h : ERun aag l (handleEvent ev : PMonad DetExt Unit) s t)
    (hp : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent ev : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((handleEvent ev : PMonad DetExt Unit) t).1 → PpPreX aag l s1 t1) :
    ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  intro x hx y hy
  unfold evStageX NonDetE.handleE at hx hy
  obtain ⟨a, ha, hx⟩ := bind_mem (show x ∈ ((ExceptT.run (handleEvent ev : PMonad DetExt Unit) >>= _) s).1 from hx)
  obtain ⟨b, hb, hy⟩ := bind_mem (show y ∈ ((ExceptT.run (handleEvent ev : PMonad DetExt Unit) >>= _) t).1 from hy)
  obtain ⟨e, I1, A1⟩ := h a ha b hb
  obtain ⟨r1, s1⟩ := a
  obtain ⟨r2, t1⟩ := b
  dsimp only at e hx hy I1 A1
  subst e
  cases r1 with
  | ok u =>
    have ex : x = (Except.ok u, s1) := hx
    have ey : y = (Except.ok u, t1) := hy
    rw [ex, ey]; exact ⟨I1, A1⟩
  | error u =>
    have p := hp s1 t1 ha hb
    have q : ERun aag l (preemptionPath : SMonad DetExt Unit) s1 t1 := fun c hc d hd =>
      ⟨rfl, preemptionPath_rrX aag l I1 A1 p.sc p.cur p.hasSc p.hasT p.tsc p.sw p.swSc p.mid p.midT p.irq hc hd⟩
    have r := liftE_rr (ε := Unit) q x hx y hy
    exact r.2

/-- [S] The premises of the event stage, per event. -/
def EventPreX (aag : PASX L) (l : L) [X86HwP] (s t : State DetExt) : Event → Prop
  | .syscallEvent call =>
    (∀ s1 t1, ((), s1) ∈ ((updateTimeStamp : SMonad DetExt Unit) s).1 → ((), t1) ∈ ((updateTimeStamp : SMonad DetExt Unit) t).1 →
      CbrPreX aag l s1 t1 ∧ ∀ s2 t2, (true, s2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) s1).1 →
        (true, t2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) t1).1 → CallPreX aag l s2 t2 call) ∧
    (∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent (.syscallEvent call) : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((handleEvent (.syscallEvent call) : PMonad DetExt Unit) t).1 → PpPreX aag l s1 t1)
  | .unknownSyscall n => FaultEvPreX aag l (CurFaultX aag (.unknownSyscallException (BitVec.ofNat 64 n))) s t
  | .userLevelFault w1 w2 => FaultEvPreX aag l (CurFaultX aag (.userException (w1 &&& mask 32) (w2 &&& mask 28))) s t
  | .vmFaultEvent ft => FaultEvPreX aag l (VmPreX aag ft) s t
  | .interrupt => BudgetPreX aag l (tsF s) (tsF t) ∧
      ∀ c ∈ ((checkBudget : SMonad DetExt Bool) (tsF s)).1, ∀ irq, gaiRes c.2.machineState = some irq → IrqOkX aag c.2 irq
  | .hypervisorEvent _ => BudgetPreX aag l (tsF s) (tsF t) ∧
      ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (tsF s)).1, aag.canRead r.2.curThread ∧
        ∀ xt, r.2.kheap r.2.curThread = some (.tcb xt) → ∀ c, xt.tcbSchedContext = some c → aag.canRead c

/-- A fault event is never preempted. -/
theorem lift_no_errX {m : SMonad DetExt Unit} {s s1 : State DetExt}
    (h : (Except.error (), s1) ∈ ((withoutPreemption m : PMonad DetExt Unit) s).1) : False := by
  obtain ⟨y, s', -, e⟩ := liftE_mem h
  cases (Prod.mk.inj e).1

/-- **The event stage respects the equivalence, for every event.** -/
theorem event_rrX [X86HwP] {aag : PASX L} {l : L} {ev : Event} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (h : EventPreX aag l s t ev) :
    ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  cases ev with
  | syscallEvent call => exact evStage_rrX (syscallEvent_rrX hI hA call h.1) h.2
  | unknownSyscall n => exact evStage_rrX (unknownSyscall_rrX hI hA n h) (fun _ _ g _ => (lift_no_errX g).elim)
  | userLevelFault w1 w2 => exact evStage_rrX (userLevelFault_rrX hI hA w1 w2 h) (fun _ _ g _ => (lift_no_errX g).elim)
  | vmFaultEvent ft => exact evStage_rrX (vmFault_rrX hI hA ft h) (fun _ _ g _ => (lift_no_errX g).elim)
  | interrupt => exact interrupt_full_rrX aag l hI hA h.1 h.2
  | hypervisorEvent ht => exact hypervisor_full_rrX aag l ht hI hA h.1 h.2

/-- **`callKernel` respects the equivalence**, from the entry pair: `callKernel_rrX` with the event stage discharged. -/
theorem callKernel_event_rrX [X86HwP] (aag : PASX L) (l : L) (ev : Event) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hev : EventPreX aag l s t ev)
    (hAw : ∀ x ∈ (evStageX ev s).1, AwInvX aag l x.2) (hAwT : ∀ y ∈ (evStageX ev t).1, AwInvX aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hChk : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ChkPreX aag l u.2 v.2)
    (hArm : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1,
      ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPreX aag l u'.2 v'.2)
    (hSc : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1,
      ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1,
      ScPreX aag l z.2 z'.2)
    (hAct : ∀ x ∈ (evStageX ev s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOneX aag z.2)
    (hActT : ∀ y ∈ (evStageX ev t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOneX aag z.2) :
    ∀ a ∈ ((callKernel ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel ev : SMonad DetExt Unit) t).1, KernOutX aag l a.2 b.2 :=
  callKernel_rrX aag l ev (event_rrX hI hA hev) hAw hAwT hd hcls hChk hArm hSc hAct hActT

end

end Fl4Proofs.P4
