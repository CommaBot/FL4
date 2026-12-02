import Fl4ProofsA64.P3.EpSendRecvA
import Fl4ProofsA64.P3.EpRecvSendA

open Aeneas Aeneas.Std
namespace Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec

noncomputable section

theorem sendIpc_recv_pushSpecA {σ : State Unit} {t e d r : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    (hde : d ≠ e) {e' : ObjRef} {dd : ReceiverPayload}
    (hst : xd.tcbState = .blockedOnReceive e' (some r) dd)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool) {σ2 σ3 : State Unit}
    (hT : doIpcTransfer (Z := Unit) t (some e) badge g d (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))) =
      ({((), σ2)}, False))
    (hU : replyUnlinkTcb (Z := Unit) d r σ2 = ({((), σ3)}, False))
    {xt3 x3 : Tcb} (hkt3 : σ3.kheap t = some (.tcb xt3)) (hkd3 : σ3.kheap d = some (.tcb x3))
    (hcf : call = true ∨ xt3.tcbFault ≠ none) (hg : g = true ∨ gr = true) :
    sendIpc (Z := Unit) blk call badge g gr cd t e σ =
      (do
        replyPush t d r cd
        setThreadState d .running
        specSendTailA d) σ3 := by
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hde, hkd]
  have hg' : (g = true ∨ gr = true) ∧ (some r : Option ObjRef) ≠ none :=
    ⟨hg, Option.some_ne_none _⟩
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases blk <;> dsimp only <;>
  · rw [nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])), nd_bind_one (getThreadState_eq hkd1), hst]
    dsimp only
    rw [nd_pure_bind']
    change _ = _
    rw [nd_bind_one hT]
    change (replyUnlinkTcb d r >>= _) σ2 = _
    rw [nd_bind_one hU, nd_bind_one (getTcbObjRef_eq _ hkd3), nd_bind_one (threadGet_eq _ hkt3),
      if_pos hcf, if_pos hg']
    rfl

theorem recvSend_pushSpecA {σ : State Unit} {t e sd r : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.sendEP (sd :: q)))) {xs : Tcb} (hks : σ.kheap sd = some (.tcb xs))
    (hse : sd ≠ e) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    {σ2 σ3 : State Unit}
    (hT : doIpcTransfer (Z := Unit) sd (some e) dd.senderBadge dd.senderCanGrant t
      (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd))) = ({((), σ2)}, False))
    (hks2 : σ2.kheap sd = some (.tcb xs))
    (hA : ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) xs.tcbSchedContext σ2 = ({((), σ3)}, False))
    {xs3 : Tcb} (hks3 : σ3.kheap sd = some (.tcb xs3))
    (hcf : dd.senderIsCall = true ∨ xs3.tcbFault ≠ none)
    (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) :
    specRecvSendA t e (some r) (sd :: q) σ =
      replyPush (Z := Unit) sd t r
        (decide (xs3.tcbSchedContext ≠ none ∧
          ¬ (xs3.tcbFault.elim false isTimeoutFault = true))) σ3 := by
  have hks1 : (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd))).kheap sd = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne hse, hks]
  have hg' : (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ (some r : Option ObjRef) ≠ none :=
    ⟨hg, Option.some_ne_none _⟩
  unfold specRecvSendA
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind']
  rw [show the (sd :: q).head? = sd from rfl, nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])),
    nd_bind_one (getThreadState_eq hks1), hst]
  dsimp only
  rw [nd_pure_bind', nd_bind_one hT, nd_bind_one (getTcbObjRef_eq _ hks2), nd_bind_one hA,
    nd_bind_one (threadGet_eq _ hks3), if_pos hcf, if_pos hg', nd_bind_one (getTcbObjRef_eq _ hks3),
    nd_pure_bind']
  rfl

end
end Fl4ProofsA64.P3.Endp
