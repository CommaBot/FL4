/-
P4 (DESIGN.md §9), S2f, AArch64: **`FinK'' := FinK' ∧ Links`**, the loop invariant of the final arms: `FinK` (`P4/AcFinInv`),
"blocked ⇒ in queue" (`BlkQ`, `P4/AcFinBlk`) and the SC ↔ notification link (`Links`, `P4/AcFinLinks`). It holds at every
kernel entry (`FinK''.ofEntry`) and is stable under the cap writes of `recDel` (`finStable_k''`). No premises.
-/
import Fl4Proofs.P4.AcFinArmsK
import Fl4Proofs.P4.AcFinLinksFin
import Fl4Proofs.P4.AcFinLinksCap
import Fl4Proofs.P4.AcFinNtfnArm

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

/-- **`FinK''`**. -/
structure FinK'' (σ : State Unit) : Prop where
  k' : FinK' σ
  links : Links σ

theorem FinK''.k {σ : State Unit} (h : FinK'' σ) : FinK σ := h.k'.k
theorem FinK''.blk {σ : State Unit} (h : FinK'' σ) : BlkQ σ := h.k'.blk

/-- `FinK''` is stable under the cap writes of `recDel`. -/
theorem finStable_k'' {L : Type} [HasIoAbs L] (aag : PASX L) : FinStable aag FinK'' where
  setCap σ c slot x hp h hz ho hx :=
    ⟨(finStable_k' aag).setCap σ c slot x hp h.k' hz ho hx, (finStable_links aag).setCap σ c slot x hp h.links hz ho hx⟩
  empty σ slot cl x hp h ho hx :=
    ⟨(finStable_k' aag).empty σ slot cl x hp h.k' ho hx, (finStable_links aag).empty σ slot cl x hp h.links ho hx⟩
  swap σ s1 s2 x hp h h1 h2 hx :=
    ⟨(finStable_k' aag).swap σ s1 s2 x hp h.k' h1 h2 hx, (finStable_links aag).swap σ s1 s2 x hp h.links h1 h2 hx⟩
  preempt σ y h hy :=
    ⟨(finStable_k' aag).preempt σ y h.k' hy, (finStable_links aag).preempt σ y h.links hy⟩

/-- **Every `finaliseCap` arm keeps `FinK''`** (the arch caps `ArchFinOk` covers excepted). -/
theorem finaliseCap_K'' {σ : State Unit} (h : FinK'' σ) {cap : Cap} {slot : CslotPtr}
    (hh : HolderOkA σ slot.1) (hc : capsOfState σ slot = some cap)
    (harch : ∀ a, cap ≠ .archObjectCap a) {final : Bool} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (finaliseCap cap final σ).1) : FinK'' x.2 :=
  ⟨finaliseCap_K' h.k' hh hc harch hx, fl4FinaliseCap_L schedKeepB h.links ⟨slot, hh, hc⟩ harch hx⟩

variable {L : Type} [HasIoAbs L] {aag : PASX L}

/-- **The final endpoint-cap arm** at `FinK''`. -/
theorem endpointArm_finK'' (hm : aag.mayEditReadyQueues) (p : ObjRef) (b : Badge) (r : CapRights) :
    FinalArm aag FinK'' (.endpointCap p b r) :=
  endpointArm_fin hm (replyCancelStep aag) p b r (fun _ slot hk hh hc => hk.k.epQueueOk ⟨b, r, slot, hh, hc⟩)
    (fun _ _ _ hk hh hc _ hx => finaliseCap_K'' hk hh hc (fun _ e => by cases e) hx)

/-- **The final notification-cap arm** at `FinK''`. -/
theorem notificationArm_finK'' (hm : aag.mayEditReadyQueues) (p : ObjRef) (b : Badge) (r : CapRights) :
    FinalArm aag FinK'' (.notificationCap p b r) :=
  notificationArm_fin hm p b r
    (fun σ slot hk hh hc => by
      obtain ⟨y, hy0, h1, h2⟩ := hk.k.ofNtfn ⟨b, r, slot, hh, hc⟩
      refine ⟨fun y' q hy hq u hu => ?_, fun y' t hy ht => ?_,
        fun nt sc y k hn hs hy => hk.links.ntfnSc p ⟨b, r, slot, hh, hc⟩ nt sc y k hn hs hy⟩
      · cases hy0.symm.trans hy
        obtain ⟨x, hx, hs⟩ := h1 q hq u hu
        simp [tcbStates, tcbOf, hx, hs]
      · cases hy0.symm.trans hy
        exact h2 t ht)
    (fun _ _ _ hk hh hc _ hx => finaliseCap_K'' hk hh hc (fun _ e => by cases e) hx)

end

end Fl4Proofs.P4
