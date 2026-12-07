/-
P4 (DESIGN.md §9), confidentiality **the unified witness family: the variants** (`P4/ConfWitFam`). Concrete members of the family for
each branch of the stitched tops, with `FamOk`/`FamQ` (so `PasRefined`, `AcInvQcapA` and `EpCapPre`), the branch predicates of the
tops at both states of a pair, and the pair facts. Replaces the states `pW`, `qW` (`P4/ConfSendPartnerWit`, `P4/ConfRecvPartnerWit`,
`P4/ConfTopWit`) and `iW` (`P4/ConfIpcInvWit`, `P4/ConfTopInv`). No premises.
-/
import Fl4ProofsA64.P4.ConfWitFam
import Fl4ProofsA64.P4.ConfSendTop
import Fl4ProofsA64.P4.ConfRecvTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- The base member: an idle endpoint, a running subject thread, an inactive partner thread, a free Reply object. -/
def fBase (o : Notification) : WFam :=
  { n0 := o, t1 := tcbF .running none, ep := .idleEP, rp := defaultReply, t5 := tcbF .inactive none, n6 := nIdle }

def rcvSt (r : Option ObjRef) : ThreadState := .blockedOnReceive 2 r { receiverCanGrant := false }

/-- A receiver `5` waiting at the endpoint; its Reply object (`r = some 3`) links it. -/
def fSend (r : Option ObjRef) (o : Notification) : WFam :=
  { fBase o with ep := .recvEP [5], t5 := tcbF (rcvSt r) none, rp := { replyTcb := some 5, replySc := none } }

/-- A sender `5` with payload `pl` waiting at the endpoint, Reply object `3` free. -/
def fRecv (pl : SenderPayload) (o : Notification) : WFam :=
  { fBase o with ep := .sendEP [5], t5 := tcbF (.blockedOnSend 2 pl) none }

/-- The subject's thread is bound to the active notification `6`. -/
def fBound (o : Notification) : WFam :=
  { fBase o with t1 := tcbF .running (some 6), n6 := ⟨.activeNtfn 9, none, none⟩ }

theorem wt_run {bn : Option ObjRef} (h : ∀ n, bn = some n → n ≠ 0) : WitTcb (tcbF .running bn) :=
  witTcb_of (stAuth_none (Or.inl rfl)) (fun h => nomatch h) (fun _ _ _ h => nomatch h) h

theorem wt_inact : WitTcb (tcbF .inactive none) :=
  witTcb_of (stAuth_none (Or.inr (Or.inl rfl))) (fun h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)

theorem wt_recv {r : Option ObjRef} (hr : ∀ r', r = some r' → r' ≠ 0) (pl : ReceiverPayload) :
    WitTcb (tcbF (.blockedOnReceive 2 r pl) none) :=
  witTcb_of (stAuth_recv (by decide) r pl) (fun h => nomatch h)
    (fun ep r' pl' h => by
      simp only [ThreadState.blockedOnReceive.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hr _ rfl)
    (fun _ h => nomatch h)

theorem wt_send (pl : SenderPayload) : WitTcb (tcbF (.blockedOnSend 2 pl) none) :=
  witTcb_of (stAuth_send (by decide) pl) (fun h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)

theorem fBase_ok (o : Notification) (ho : o.ntfnSc = none) : FamOk (fBase o) :=
  { n0 := ho, n6 := rfl, t1 := wt_run (fun _ h => nomatch h), t5 := wt_inact, nw1 := (fun h => nomatch h), nw5 := (fun h => nomatch h),
    rp := rfl, rpt := (fun _ h => nomatch h) }

theorem fSend_ok (r : Option ObjRef) (hr : ∀ r', r = some r' → r' ≠ 0) (o : Notification) (ho : o.ntfnSc = none) :
    FamOk (fSend r o) :=
  { n0 := ho, n6 := rfl, t1 := wt_run (fun _ h => nomatch h), t5 := wt_recv hr _, nw1 := (fun h => nomatch h),
    nw5 := (fun h => nomatch h), rp := rfl, rpt := fun t h => by simp only [fSend, Option.some.injEq] at h; subst h; decide }

theorem fRecv_ok (pl : SenderPayload) (o : Notification) (ho : o.ntfnSc = none) : FamOk (fRecv pl o) :=
  { n0 := ho, n6 := rfl, t1 := wt_run (fun _ h => nomatch h), t5 := wt_send pl, nw1 := (fun h => nomatch h),
    nw5 := (fun h => nomatch h), rp := rfl, rpt := (fun _ h => nomatch h) }

theorem fBound_ok (o : Notification) (ho : o.ntfnSc = none) : FamOk (fBound o) :=
  { n0 := ho, n6 := rfl, t1 := wt_run (fun n h => by simp only [Option.some.injEq] at h; subst h; decide), t5 := wt_inact,
    nw1 := (fun h => nomatch h), nw5 := (fun h => nomatch h), rp := rfl, rpt := (fun _ h => nomatch h) }

theorem fBase_q (o : Notification) : FamQ (fBase o) := ⟨fun u hu => by simp [fBase, Endpoint.epQueue] at hu⟩

theorem fSend_q (r : Option ObjRef) (o : Notification) : FamQ (fSend r o) :=
  ⟨fun u hu => by
    simp only [fSend, fBase, Endpoint.epQueue, List.mem_singleton] at hu
    subst hu
    exact ⟨rfl, r, _, rfl⟩⟩

theorem fRecv_q (pl : SenderPayload) (o : Notification) : FamQ (fRecv pl o) :=
  ⟨fun u hu => by
    simp only [fRecv, fBase, Endpoint.epQueue, List.mem_singleton] at hu
    subst hu
    exact ⟨rfl, pl, rfl⟩⟩

theorem fBound_q (o : Notification) : FamQ (fBound o) := ⟨fun u hu => by simp [fBound, fBase, Endpoint.epQueue] at hu⟩

end

end Fl4ProofsA64.P4
