/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I6 (3/3): `transferCaps_rr`** (l4v `transfer_caps_reads_respects`).

`transferCaps mi caps ep rcv (some rb)` = `getReceiveSlots rcv (some rb)` (read-only, `xcp_getReceiveSlots_sim`) followed by
`transferCapsLoop` (`xcp_transferCapsLoop_rr`): for a receiver of the subject's label, an aligned, non-wrapping, readable buffer and
at most three caps from the subject's own slots, two related `PasRefined` runs (`PolicyWfNI` gives `CdtLab`) end in related states
with the same message info. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcCapsX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xcp_transferCaps_rr (aag : PASX L) (l : L) (hwf : PolicyWfNI aag) (ep : Option ObjRef) (rb rcv : ObjRef)
    (hown : aag.objAbs rcv = aag.subject) (hal : rb.toNat % 2 ^ msgAlignBits = 0)
    (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64) (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a)
    (mi : MessageInfo) (caps : List (Cap × CslotPtr)) (hn : caps.length ≤ 3) (hc : ∀ e ∈ caps, aag.objAbs e.2.1 = aag.subject) :
    ReadsRespectsX aag l (fun s => PasRefined aag s ∧ ∀ i, i < caps.length → inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) s)
      (transferCaps (Z := DetExt) mi caps ep rcv (some rb) : SMonad DetExt MessageInfo) := by
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  have hal' : rb.toNat % 8 = 0 := by rw [h2] at hal; omega
  have hbal : ∀ k, bufferCptrIndex ≤ k → k < bufferCptrIndex + 3 → (bufAddr rb k).toNat % 8 = 0 := fun k _ hk =>
    xcp_bufAddr_align (by simpa [bufAddr] using hal') hnw k (by have : bufferCptrIndex = 122 := rfl; omega)
  unfold transferCaps
  have hpb : ∀ {α β : Type} (a : α) (f : α → SMonad DetExt β), ((pure a : SMonad DetExt α) >>= f) = f a :=
    fun a f => funext (nd_pure_bind' a f)
  show ReadsRespectsX aag l _ (getReceiveSlots rcv (some rb) >>= fun slots => (pure _ : SMonad DetExt MessageInfo) >>= fun mi' =>
    transferCapsLoop ep rb 0 caps slots mi')
  simp only [hpb]
  refine EquivValid.mono (EquivValid.bind (B := AffectsEquivX aag l)
    (Pg := fun sl s => XcpLoopP aag rb 0 caps sl s ∧ (sl = [] ∨ ∃ d, sl = [d] ∧ aag.objAbs d.1 = aag.subject))
    (Q := fun s => PasRefined aag s ∧ ∀ i, i < caps.length → inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) s)
    (fun sl => ?_) ?_ ?_) (fun s hs => ⟨hs, hs⟩)
  · by_cases hr : sl = [] ∨ ∃ d, sl = [d] ∧ aag.objAbs d.1 = aag.subject
    · exact EquivValid.mono (xcp_transferCapsLoop_rr aag l ep rb hbal caps 0 sl _ (by omega) hr hc) (fun s hs => hs.1)
    · intro s t hI hA hs
      exact absurd hs.2 hr
  · exact ReadsRespectsX.of_ndsim aag l (fun s t hI hA hs ht => xcp_getReceiveSlots_sim aag l hs.1 hI hA hown hal hnw hrd)
  · intro s hs z hz
    have hk := NdSim.keep (xcp_getReceiveSlots_sim aag l hs.1 (ReadsEquivX.refl aag s) (AffectsEquivX.refl aag l s) hown hal hnw hrd)
    have e := hk z hz
    refine ⟨⟨fun _ => ?_, fun i hi => ?_⟩, getReceiveSlots_own hs.1 hown hz⟩
    · rw [e]; exact CdtLab.ofPas hs.1 hwf
    · rw [e]; exact hs.2 i hi

end

end Fl4Proofs.P4
