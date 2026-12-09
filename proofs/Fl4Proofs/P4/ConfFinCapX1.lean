/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `fastFinalise` of a final cap** (l4v `fast_finalise_reads_respects`; the A64
`ConfInvFfArm`): the reply, endpoint and notification arms, and `capDeleteOne` with its final-cap hook discharged. Unlike the A64 file
the reply arm covers a Reply object on a reply stack (`xfr_replyRemove_rr`).
Premises (`XffPre`, per run): **[S]** the cap's object is readable, the arm's shape and queue invariants, and `XfrPre`'s donation facts.
`[S] FinalAgree` of `capDeleteOne` is unchanged. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFinReplyX
import Fl4Proofs.P4.ConfFinKeepBX
import Fl4Proofs.P4.ConfCancelKeepBX
import Fl4Proofs.P4.ConfFinAuxX
import Fl4Proofs.P4.ConfDelOneBX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The final Reply cap: its Reply object is readable and unlinked, or linked to a readable caller that is cancelled or removed. -/
def XffReplyPre (aag : PASX L) (r : ObjRef) (σ : State DetExt) : Prop :=
  PasRefined aag σ ∧ aag.canRead r ∧ ∃ y, σ.kheap r = some (.reply y) ∧
    (y.replyTcb = none ∨ ∃ tp x, y.replyTcb = some tp ∧ aag.canRead tp ∧ σ.kheap tp = some (.tcb x) ∧
      ((∀ r', x.tcbState ≠ .blockedOnReply r') → CxPre aag tp σ) ∧
      ∀ r', x.tcbState = .blockedOnReply r' → XfrPre aag tp r' σ)

/-- **The final Reply arm.** -/
theorem xff_reply_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {r : ObjRef} {rs : CapRights} (ps : XffReplyPre aag r s) (pt : XffReplyPre aag r t) {x y : Unit × State DetExt}
    (hx : x ∈ ((fastFinalise (.replyCap r rs) true : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((fastFinalise (.replyCap r rs) true : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨hp, hr, ys, hys, cs⟩ := ps
  obtain ⟨hp', -, yt, hyt, ct⟩ := pt
  have e := xix_kheap_eq hI hA (Or.inl hr)
  rw [hys, hyt] at e
  obtain rfl : ys = yt := KernelObject.reply.inj (Option.some.inj e)
  simp only [fastFinalise] at hx hy
  rcases when_memS hx with ⟨-, hx1⟩ | ⟨hc, -⟩
  swap
  · exact absurd trivial hc
  rcases when_memS hy with ⟨-, hy1⟩ | ⟨hc, -⟩
  swap
  · exact absurd trivial hc
  rw [nd_bind_one (show getReplyTcb (Z := DetExt) r s = ({(ys.replyTcb, s)}, False) from xsc_liftM (getReply_eq hys) _)] at hx1
  rw [nd_bind_one (show getReplyTcb (Z := DetExt) r t = ({(ys.replyTcb, t)}, False) from xsc_liftM (getReply_eq hyt) _)] at hy1
  rcases cs with hnone | ⟨tp, xs, htp, htr, hxs, cps, bs⟩
  · rw [hnone] at hx1 hy1
    rw [pure_mem hx1, pure_mem hy1]
    exact ⟨hI, hA⟩
  rcases ct with hnone | ⟨tp', xt, htp', -, hxt, cpt, bt⟩
  · rw [htp] at hnone; cases hnone
  obtain rfl : tp = tp' := Option.some.inj (htp.symm.trans htp')
  obtain rfl := cx_tcb_same hI hA htr hxs hxt
  rw [htp] at hx1 hy1
  dsimp only at hx1 hy1
  rw [nd_bind_one (getThreadState_eq hxs)] at hx1
  rw [nd_bind_one (getThreadState_eq hxt)] at hy1
  by_cases hbl : ∃ r', xs.tcbState = .blockedOnReply r'
  · obtain ⟨r', hst⟩ := hbl
    rw [hst] at hx1 hy1
    exact (xfr_replyRemove_rr aag l tp r' htr s t hI hA ⟨hp, bs r' hst⟩ ⟨hp', bt r' hst⟩ x hx1 y hy1).2
  · have hne : ∀ r', xs.tcbState ≠ .blockedOnReply r' := fun r' h => hbl ⟨r', h⟩
    have hx2 : x ∈ ((cancelIpc tp : SMonad DetExt Unit) s).1 := by
      revert hx1; cases h : xs.tcbState <;> first | exact id | exact absurd h (hne _)
    have hy2 : y ∈ ((cancelIpc tp : SMonad DetExt Unit) t).1 := by
      revert hy1; cases h : xs.tcbState <;> first | exact id | exact absurd h (hne _)
    exact (cancelIpc_rr aag l tp htr s t hI hA (cps hne) (cpt hne) x hx2 y hy2).2

/-- What one run needs of the final cap. -/
def XffPre (aag : PASX L) (σ : State DetExt) : Cap → Prop
  | .replyCap r _ => XffReplyPre aag r σ
  | .endpointCap r _ _ => aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CaInvX aag r σ z.epQueue
  | .notificationCap n _ _ => aag.canRead n ∧ ∃ z, σ.kheap n = some (.notification z) ∧
      (∀ a ∈ ((schedContextMaybeUnbindNtfn n : SMonad DetExt Unit) σ).1, ∃ z1, a.2.kheap n = some (.notification z1) ∧
        ∀ b ∈ ((unbindMaybeNotification n : SMonad DetExt Unit) a.2).1, ∃ z2, b.2.kheap n = some (.notification z2) ∧
          CsInvX aag n b.2 (ntfnQueueOf z2))
  | _ => True

/-- **`fast_finalise_reads_respects`** for a final cap. -/
theorem fastFinalise_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {cap : Cap} (ps : XffPre aag s cap) (pt : XffPre aag t cap) {x y : Unit × State DetExt}
    (hx : x ∈ ((fastFinalise cap true : SMonad DetExt Unit) s).1) (hy : y ∈ ((fastFinalise cap true : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  cases cap with
  | nullCap =>
    rw [pure_mem hx, pure_mem hy]
    exact ⟨hI, hA⟩
  | replyCap r rs => exact xff_reply_rr hI hA ps pt hx hy
  | endpointCap r b g =>
    obtain ⟨hr, z, hz, hinv⟩ := ps
    obtain ⟨-, z', hz', hinv'⟩ := pt
    have e := xix_kheap_eq hI hA (Or.inl hr)
    rw [hz, hz'] at e
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e)
    simp only [fastFinalise] at hx hy
    rcases when_memS hx with ⟨-, hx1⟩ | ⟨hc, -⟩
    swap
    · exact absurd trivial hc
    rcases when_memS hy with ⟨-, hy1⟩ | ⟨hc, -⟩
    swap
    · exact absurd trivial hc
    exact cancelAllIpc_rr hI hA hz hz' hinv hinv' hx1 hy1
  | notificationCap n b rs =>
    obtain ⟨hn, z, hz, hinv⟩ := ps
    obtain ⟨-, z', hz', hinv'⟩ := pt
    simp only [fastFinalise] at hx hy
    rcases when_memS hx with ⟨-, hx1⟩ | ⟨hc, -⟩
    swap
    · exact absurd trivial hc
    rcases when_memS hy with ⟨-, hy1⟩ | ⟨hc, -⟩
    swap
    · exact absurd trivial hc
    obtain ⟨a, ha, hx2⟩ := bind_mem hx1
    obtain ⟨a', ha', hy2⟩ := bind_mem hy1
    have U1 := (schedContextMaybeUnbindNtfn_rr hI hA hn a ha a' ha').2
    obtain ⟨z1, -, k1⟩ := hinv a ha
    obtain ⟨z1', -, k1'⟩ := hinv' a' ha'
    obtain ⟨b1, hb1, hx3⟩ := bind_mem hx2
    obtain ⟨b1', hb1', hy3⟩ := bind_mem hy2
    have U2 := (unbindMaybeNotification_rr U1.1 U1.2 hn b1 hb1 b1' hb1').2
    obtain ⟨z2, h2, c2⟩ := k1 b1 hb1
    obtain ⟨z2', h2', c2'⟩ := k1' b1' hb1'
    have e := xix_kheap_eq U2.1 U2.2 (Or.inl hn)
    rw [h2, h2'] at e
    obtain rfl : z2 = z2' := KernelObject.notification.inj (Option.some.inj e)
    exact cancelAllSignals_rr U2.1 U2.2 h2 h2' c2 c2' hx3 hy3
  | _ => exact absurd hx (by simp [fastFinalise, NonDet.fail])

/-- **`capDeleteOne` at an observed slot**, with the final-cap hook discharged. -/
theorem capDeleteOne_rr_fin {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {slot : CslotPtr} (hsl : aag.canRead slot.1) (hs : CdtLab aag s) (ht : CdtLab aag t) (hfin : FinalAgree aag s t)
    (hP : ∀ cap, capsOfState s slot = some cap → isFinalCap' cap s → XffPre aag s cap ∧ XffPre aag t cap)
    {x y : Unit × State DetExt} (hx : x ∈ ((capDeleteOne slot : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((capDeleteOne slot : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  refine capDeleteOne_rr hI hA hsl hs ht hfin (fun cap hc hf a ha b hb => ?_) hx hy
  obtain ⟨ps, pt⟩ := hP cap hc hf
  have e := fastFinalise_rr hI hA ps pt ha hb
  have ka := fastFinalise_keepCdt cap true s a ha
  have kb := fastFinalise_keepCdt cap true t b hb
  exact ⟨e.1, e.2, fun q p h => hs q p (ka ▸ h), fun q p h => ht q p (kb ▸ h)⟩

end

end Fl4Proofs.P4
