/-
P4 (DESIGN.md §9), S2f, AArch64: **`FinK'' := FinK' ∧ Links`**, the loop invariant of the final arms: `FinK` (`P4/AcFinInv`),
"blocked ⇒ in queue" (`BlkQ`, `P4/AcFinBlk`) and the SC ↔ notification link (`Links`, `P4/AcFinLinks`). It holds at every
kernel entry (`FinK''.ofEntry`) and is stable under the cap writes of `recDel` (`finStable_k''`). No premises.
-/
import Fl4ProofsA64.P4.AcFinArmsK
import Fl4ProofsA64.P4.AcFinLinksFin
import Fl4ProofsA64.P4.AcFinLinksCap
import Fl4ProofsA64.P4.AcFinNtfnArm

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- **`FinK''`**. -/
structure FinK'' (σ : State Unit) : Prop where
  k' : FinK' σ
  links : Links σ

theorem FinK''.k {σ : State Unit} (h : FinK'' σ) : FinK σ := h.k'.k
theorem FinK''.blk {σ : State Unit} (h : FinK'' σ) : BlkQ σ := h.k'.blk

/-- `FinK''` is stable under the cap writes of `recDel`. -/
theorem finStable_k'' {L : Type} (aag : PASA L) : FinStable aag FinK'' where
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
    (harch : ∀ a, cap = .archObjectCap a → ∃ v, a = .vcpuCap v) {final : Bool} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (fl4FinaliseCap cap final σ).1) : FinK'' x.2 :=
  ⟨finaliseCap_K' h.k' hh hc harch hx, fl4FinaliseCap_L schedKeepB h.links ⟨slot, hh, hc⟩ harch hx⟩

variable {L : Type} {aag : PASA L}

/-- **The VCPU cap arm** at `FinK''`. -/
theorem vcpuArm_finK'' (v : ObjRef) : FinArm aag FinK'' fl4FinaliseCap (.archObjectCap (.vcpuCap v)) :=
  vcpuArm_fin (fun _ h => h.k.frame) v
    (fun σ final _ hk _ x hx => ⟨⟨vcpuArm_K v σ final hk.k x hx, vcpuArm_Q v σ final hk.blk x hx⟩,
      vcpuArm_L v final hk.links hx⟩)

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

open Aeneas Aeneas.Std Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST fl4_core_a64 in
/-- **`FinK''` holds at every kernel entry** (no premise beyond the entry record). -/
theorem FinK''.ofEntry {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {s : S}
    {a : A} {σ : State Unit} {m : McState}
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : FinK'' σ :=
  ⟨FinK'.ofEntry X.toJStage3A, Links.ofEntry X.toJStage3A⟩

end

end Fl4ProofsA64.P4
