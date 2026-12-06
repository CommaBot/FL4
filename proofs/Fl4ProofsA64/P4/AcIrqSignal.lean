/-
P4 (DESIGN.md §9), S1, AArch64: **`fl4HandleInterrupt`, signal branch.** The IRQ node's notification cap is signalled:
the authority comes from the policy (`PasRefined`: the node's cap confers `notify`; `irqMap`; `PolicyWf` under the flag
`maySendIrqs`). Tags: [S] `IrqNtfnNotRecvBound irq` (the signalled notification's bound thread is not receive-blocked);
[J]/[S] as in `SigInv`; policy flags `maySendIrqs`, `mayEditReadyQueues`. No other premises.
-/
import Fl4ProofsA64.P4.AcSignal6

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- [S] The notification the IRQ's node names, if any, has no receive-blocked bound thread. -/
def IrqNtfnNotRecvBound (irq : Irq) (σ : State Z) : Prop :=
  ∀ cap, capsOfState σ (σ.interruptIrqNode irq, []) = some cap → isNtfnCap cap = true → NotRecvBound (objRefOf cap) σ

theorem getCap_mem {σ : State Z} {slot : CslotPtr} {x : Cap × State Z} (h : x ∈ (getCap slot σ).1) :
    x.2 = σ ∧ capsOfState σ slot = some x.1 := by
  obtain ⟨o, c⟩ := slot
  unfold getCap at h
  obtain ⟨⟨obj, s1⟩, h1, h2⟩ := h
  obtain ⟨hk, hs⟩ := getObject_mem h1
  simp only at hk hs
  subst hs
  have fin : ∀ (caps : CnodeIndex → Option Cap) s2, s2 = s1 → x ∈ (NonDet.assertOpt (caps c) s2).1 →
      x.2 = s1 ∧ caps c = some x.1 := by
    intro caps s2 e hx
    cases hc : caps c with
    | none => simp [hc, NonDet.assertOpt, NonDet.fail] at hx
    | some a =>
      rw [hc] at hx
      have : x = (a, s2) := hx
      rw [this]; exact ⟨e, rfl⟩
  have cs : ∀ f, capOf obj = f → capsOfState s1 (o, c) = f c := by
    intro f e; unfold capsOfState; simp only [hk, e]
  cases obj
  case cnode sz cn =>
    obtain ⟨⟨u, s2⟩, h3, h4⟩ := h2
    have e : (u, s2) = ((), s1) := h3.2
    cases e
    have h5 : x ∈ (NonDet.assertOpt (cn c) s1).1 := by
      first
      | exact h4
      | (obtain ⟨y, hy, hx⟩ := h4
         have e2 : y = (cn, s1) := hy
         rw [e2] at hx
         exact hx)
    obtain ⟨a, b⟩ := fin _ _ rfl h5
    exact ⟨a, (cs _ rfl).trans b⟩
  case tcb t =>
    have h5 : x ∈ (NonDet.assertOpt (tcbCnodeMap t c) s1).1 := by
      first
      | exact h2
      | (obtain ⟨y, hy, hx⟩ := h2
         have e2 : y = (tcbCnodeMap t, s1) := hy
         rw [e2] at hx
         exact hx)
    obtain ⟨a, b⟩ := fin _ _ rfl h5
    exact ⟨a, (cs _ rfl).trans b⟩
  all_goals
    first
    | (obtain ⟨y, hy, _⟩ := h2
       simp [NonDet.fail] at hy)
    | simp [NonDet.fail] at h2

theorem fl4HandleInterrupt_signal_iv (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) (irq : Irq) :
    IV aag (fun σ => SigInv aag σ ∧ ¬ irq > maxIRQ ∧ σ.interruptStates irq = .irqSignal ∧ IrqNtfnNotRecvBound irq σ)
      (fl4HandleInterrupt irq : SMonad Z Unit) (fun _ σ => PasRefined aag σ) := by
  unfold fl4HandleInterrupt
  refine IV.ite (irq > maxIRQ) (fun hc => fun σ hs => absurd hc hs.2.1) (fun _ => ?_)
  refine IV.bind (Q' := fun st σ => (SigInv aag σ ∧ IrqNtfnNotRecvBound irq σ) ∧ st = .irqSignal)
    (IV.gets _ fun σ hs => ⟨⟨hs.1, hs.2.2.2⟩, hs.2.2.1⟩) fun st => ?_
  by_cases h : st = .irqSignal
  swap
  · exact fun σ hs => absurd hs.2 h
  subst h
  show IV aag _ (getIrqSlot irq >>= fun slot => getCap slot >>= fun cap =>
    (NonDet.when (isNtfnCap cap ∧ AllowSend ∈ capRights cap) (sendSignal (objRefOf cap) (capEpBadge cap))) >>= fun _ =>
      fl4ArchMaskIrqSignal irq >>= fun _ => doMachineOp (ackInterrupt irq)) _
  refine IV.bind (Q' := fun slot σ => (SigInv aag σ ∧ IrqNtfnNotRecvBound irq σ) ∧ slot = (σ.interruptIrqNode irq, []))
    (IV.gets _ fun σ hs => ⟨hs.1, rfl⟩) fun slot => ?_
  refine IV.bind (Q' := fun cap σ => (SigInv aag σ ∧ IrqNtfnNotRecvBound irq σ) ∧
      capsOfState σ (σ.interruptIrqNode irq, []) = some cap) ?_ fun cap => ?_
  · intro σ hs x hx
    obtain ⟨e, hc⟩ := getCap_mem hx
    rw [e]
    exact ⟨Integrity.refl _ _, hs.1, by rw [← hs.2]; exact hc⟩
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ) ?_ fun _ => ?_
  · refine IV.when' _ _ (fun hc => ?_) fun σ hs _ => hs.1.1.pas
    intro σ hs x hx
    obtain ⟨⟨hI, hnr⟩, hcap⟩ := hs
    have hn : (aag.subject, .notify, aag.objAbs (objRefOf cap)) ∈ aag.policy := by
      have hedge : (aag.objAbs (σ.interruptIrqNode irq), .notify, aag.objAbs (objRefOf cap)) ∈ aag.policy := by
        refine hI.pas.objs _ _ _ (.caps _ cap _ _ hcap ?_ ?_)
        · obtain ⟨h1, _⟩ := hc
          cases cap <;> simp [isNtfnCap] at h1
          simp [objRefsAc, objRefs, objRefOf]
        · obtain ⟨h1, h2⟩ := hc
          cases cap <;> simp [isNtfnCap] at h1
          simp only [capRights, AllowSend] at h2
          simp [capAuthConferred, capRightsToAuth, h2]
      rw [hI.pas.irqMap irq] at hedge
      exact hI.pas.wf.2.2.2.1 hsend irq _ hedge
    obtain ⟨hi, hq⟩ := sendSignal_iv hm (objRefOf cap) (capEpBadge cap) hn σ ⟨hI, hnr cap hcap hc.1⟩ x hx
    exact ⟨hi, hq.pas⟩
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ) ?_ fun _ => ?_
  · exact IV.doMachineOp' _ (KeepOp.mask true irq) fun a s ms' hs _ => PasRefined.of_frame hs rfl rfl rfl rfl
  · exact IV.doMachineOp' _ (KeepOp.ack irq) fun a s ms' hs _ => PasRefined.of_frame hs rfl rfl rfl rfl

end

end Fl4ProofsA64.P4
