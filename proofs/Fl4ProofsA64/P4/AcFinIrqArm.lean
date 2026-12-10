/-
P4 (DESIGN.md §9), S2f, AArch64: **the final IRQ-handler arm** of `fl4FinaliseCap` at `FinK''`: `deletingIrqHandler i` deletes the
cap in the IRQ node's slot (`capDeleteOne`: `fastFinalise` then `emptySlot`). The subject's `irqHandlerCap i` gives it
`control` over `irqAbs i`, hence (`PolicyWf`) `irqAbs i = subject`, and the IRQ node carries that label (`irqMap`): the cap
in the slot is the subject's, and `fastFinalise` of a reply, endpoint or notification cap is the final arm of that cap
(`finaliseCap` is `fastFinalise` plus the returned null caps). **No `FinK''` field is added**: the slot read by `capDeleteOne`
succeeds only on a TCB or a well-formed CNode (`getCap_holder`), which is the `HolderOkA` the arms read.
-/
import Fl4ProofsA64.P4.AcFinReplyArm

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

theorem when_false_mem {m : SMonad Unit Unit} {σ : State Unit} {x : Unit × State Unit}
    (h : x ∈ ((NonDet.when (false = true) m : SMonad Unit Unit) σ).1) : x = ((), σ) := by
  unfold NonDet.when at h
  rw [if_neg (by simp)] at h
  exact pure_mem h

/-- **`fastFinalise`** of the cap in a slot of the subject: the final arm of a reply, endpoint or notification cap. -/
theorem fastFinalise_fin (hm : aag.mayEditReadyQueues) {σ : State Unit} {slot : CslotPtr} {cap : Cap} {fin : Bool}
    {x : Unit × State Unit} (hp : PasRefined aag σ) (hk : FinK'' σ) (hh : HolderOkA σ slot.1)
    (hc : capsOfState σ slot = some cap) (ho : aag.objAbs slot.1 = aag.subject)
    (hf : fin = true → isFinalCap' cap σ) (h : x ∈ ((fastFinalise cap fin : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have same : x = ((), σ) → Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun e => by
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  cases fin with
  | false =>
    cases cap with
    | nullCap => exact same h
    | replyCap r rr => exact same (when_false_mem h)
    | endpointCap p b r => exact same (when_false_mem h)
    | notificationCap p b r => exact same (when_false_mem h)
    | _ => exact absurd (show x ∈ ((NonDet.fail : SMonad Unit Unit) σ).1 from h) (by simp [NonDet.fail])
  | true =>
    have fin := hf rfl
    cases cap with
    | nullCap => exact same h
    | replyCap r rr =>
      have := replyArm_finK'' hm r rr σ slot hp hk hh hc ho fin ((Cap.nullCap, Cap.nullCap), x.2)
        (by unfold fl4FinaliseCap finaliseCap NonDet.liftM; exact ⟨x, h, rfl⟩)
      exact ⟨this.1, this.2.1⟩
    | endpointCap p b r =>
      have := endpointArm_finK'' hm p b r σ slot hp hk hh hc ho fin ((Cap.nullCap, Cap.nullCap), x.2)
        (by unfold fl4FinaliseCap finaliseCap NonDet.liftM; exact ⟨x, h, rfl⟩)
      exact ⟨this.1, this.2.1⟩
    | notificationCap p b r =>
      have := notificationArm_finK'' hm p b r σ slot hp hk hh hc ho fin ((Cap.nullCap, Cap.nullCap), x.2)
        (by unfold fl4FinaliseCap finaliseCap NonDet.liftM; exact ⟨x, h, rfl⟩)
      exact ⟨this.1, this.2.1⟩
    | _ => exact absurd (show x ∈ ((NonDet.fail : SMonad Unit Unit) σ).1 from h) (by simp [NonDet.fail])

/-- **The final IRQ-handler arm** at `FinK''`. -/
theorem irqArm_finK'' (hm : aag.mayEditReadyQueues) (i : Irq) : FinalArm aag FinK'' (.irqHandlerCap i) := by
  intro σ slot hp hk hh hc ho _ x hx
  have K' := finaliseCap_K'' hk hh hc (fun _ e => by cases e) hx
  have hedge := hp.irqs _ _ _ (.controlled slot _ i hc (by simp [capIrqsControlled]))
  rw [ho] at hedge
  have hirq : aag.irqAbs i = aag.subject := (hp.wf.1 _ hedge).symm
  have hnode : aag.objAbs (σ.interruptIrqNode i) = aag.subject := (hp.irqMap i).trans hirq
  have hx' : x ∈ ((finaliseCap (.irqHandlerCap i) true : SMonad Unit (Cap × Cap)) σ).1 := hx
  unfold finaliseCap at hx'
  have hx'' : x ∈ ((deletingIrqHandler i >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.irqHandlerCap i) : SMonad Unit (Cap × Cap))) σ).1 := hx'
  obtain ⟨⟨u, s⟩, w, v⟩ := bind_mem hx''
  have e := pure_mem v
  subst e
  suffices hIP : Integrity aag σ s ∧ PasRefined aag s from
    ⟨hIP.1, hIP.2, K', Or.inl rfl, CapPolicyOk.nullCap _ _, fun j hj => by cases hj; exact hirq⟩
  unfold deletingIrqHandler getIrqSlot capDeleteOne at w
  obtain ⟨y, hy, v1⟩ := bind_mem w
  have e1 : y = ((σ.interruptIrqNode i, []), σ) := hy
  subst e1
  obtain ⟨⟨cap, s1⟩, w2, v2⟩ := bind_mem v1
  have hh2 := getCap_holder w2
  obtain ⟨hcs, es⟩ := getCap_memC w2
  dsimp only at es v2 hh2 hcs
  have es' : s1 = σ := es
  rw [es'] at v2
  unfold NonDet.unless at v2
  split at v2
  · have e2 : (u, s) = ((), σ) := pure_mem v2
    rw [(Prod.mk.inj e2).2]; exact ⟨Integrity.refl _ _, hp⟩
  · obtain ⟨⟨f, s2⟩, w3, v3⟩ := bind_mem v2
    have e3 : (f, s2) = (decide (isFinalCap' cap σ), σ) := w3
    obtain ⟨hf1, hf2⟩ := Prod.mk.inj e3
    obtain ⟨⟨u4, s4⟩, w4, v4⟩ := bind_mem v3
    rw [hf2] at w4 
    obtain ⟨I1, P1⟩ := fastFinalise_fin hm hp hk hh2 hcs hnode (hf := fun hfin => by
      rw [hf1] at hfin; exact of_decide_eq_true hfin) w4
    obtain ⟨I2, P2⟩ := emptySlot_fin P1 hnode CleanupOk.null v4
    exact ⟨Integrity.trans I1 I2, P2⟩

end

end Fl4ProofsA64.P4
