/-
P4 (DESIGN.md §9), confidentiality **C3x-B, `transferCaps`** (l4v `transfer_caps_reads_respects`).

`transferCaps mi caps ep rcv (some rb)` = `getReceiveSlots rcv (some rb)` (read-only, `getReceiveSlots_sim`) followed by the loop
`transferCapsLoop ep rb 0 caps slots ⟨…⟩` (`transferCapsLoop_rr`): for a receiver of the subject's label whose buffer is aligned, not wrapping
and readable, and caps from the subject's own slots (at most three), two related `PasRefined` runs end in related states with the same
resulting message info. This is the copy of capabilities (and the unwrap into badge words) of an IPC transfer.

Precondition per run: `PasRefined` and the badge words (`122 ..`) in a user frame.
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfExtraLoopB

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open scoped Fl4SpecA64.P3xLaws
open Classical

noncomputable section

variable {L : Type}

theorem transferCaps_rr (aag : PASA L) (l : L) (ep : Option ObjRef) (rb rcv : ObjRef) (hown : aag.objAbs rcv = aag.subject)
    (hal : rb.toNat % 2 ^ msgAlignBits = 0) (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64)
    (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a) (mi : MessageInfo) (caps : List (Cap × CslotPtr))
    (hn : caps.length ≤ 3) (hc : ∀ e ∈ caps, aag.objAbs e.2.1 = aag.subject) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ ∀ i, i < caps.length → inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) s)
      (transferCaps (Z := Unit) mi caps ep rcv (some rb) : SMonad Unit MessageInfo) := by
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  have hal8 : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0 := by
    have hal' : rb.toNat % 8 = 0 := by rw [h2] at hal; omega
    exact fun k hk => bufAddr_align (by simpa [bufAddr] using hal') k hk
  have hbal : ∀ k, bufferCptrIndex ≤ k → k < bufferCptrIndex + 3 → (bufAddr rb k).toNat % 8 = 0 :=
    fun k _ hk => hal8 k (by have : bufferCptrIndex = 122 := rfl; omega)
  unfold transferCaps
  have hpb : ∀ {α β : Type} (a : α) (f : α → SMonad Unit β), ((pure a : SMonad Unit α) >>= f) = f a :=
    fun a f => funext (nd_pure_bind' a f)
  show ReadsRespects aag l _ (getReceiveSlots rcv (some rb) >>= fun slots => (pure _ : SMonad Unit MessageInfo) >>= fun mi' =>
    transferCapsLoop ep rb 0 caps slots mi')
  simp only [hpb]
  refine EquivValid.mono (EquivValid.bind (B := AffectsEquiv aag l) (Pg := fun sl s => LoopP aag rb 0 caps sl s ∧ (sl = [] ∨ ∃ d, sl = [d] ∧ aag.objAbs d.1 = aag.subject))
    (Q := fun s => PasRefined aag s ∧ ∀ i, i < caps.length → inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) s) (fun sl => ?_) ?_ ?_)
    (fun s hs => ⟨hs, hs⟩)
  · by_cases hr : sl = [] ∨ ∃ d, sl = [d] ∧ aag.objAbs d.1 = aag.subject
    · exact EquivValid.mono (transferCapsLoop_rr aag l ep rb hbal caps 0 sl _ (by omega) hr hc) (fun s hs => hs.1)
    · intro s t hI hA hs
      exact absurd hs.2 hr
  · exact ReadsRespects.of_ndsim aag l (fun s t hI hA hs ht => getReceiveSlots_sim aag l hs.1 hI hA hown hal hnw hrd)
  · intro s hs z hz
    have hk := NdSim.keep (getReceiveSlots_sim aag l hs.1 (ReadsEquiv.refl aag s) (AffectsEquiv.refl aag l s) hown hal hnw hrd)
    have e := hk z hz
    refine ⟨⟨fun _ => ?_, fun i hi => ?_⟩, getReceiveSlots_own hs.1 hown hz⟩
    · rw [e]; exact hs.1
    · rw [e]; exact hs.2 i hi

end

end Fl4ProofsA64.P4
