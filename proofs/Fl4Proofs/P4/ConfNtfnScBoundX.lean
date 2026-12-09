/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: a Signal to a bound receiving thread** (l4v `send_signal_reads_respects`,
`IdleNtfn` branch with a bound TCB): `cancelIpc` (`cancelIpc_rr`), the thread runs with the badge, then the tail of
`ConfNtfnScX1` (`xnsc_wakeTail_rr`).

[S]: the notification and the bound thread are readable; `CxPre` for the cancel; on its outcomes the thread is not current,
and `XnscWakeOk`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfNtfnScX2
import Fl4Proofs.P4.ConfIpcCancelX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The bound thread after the cancel: Running, with the badge. -/
def xnscRun (σ : State DetExt) (d : ObjRef) (x : Tcb) (b : Badge) : State DetExt :=
  updK σ d (.tcb (xnkTcb x b))

/-- [S] A Signal on an idle notification bound to the receiving thread `d`. -/
structure XnscBound (aag : PASX L) (l : L) (n d : ObjRef) (b : Badge) (σ : State DetExt) : Prop where
  ntfn : ∃ x, σ.kheap n = some (.notification x) ∧ x.ntfnObj = .idleNtfn ∧ x.ntfnBoundTcb = some d
  blocked : ∃ xd, σ.kheap d = some (.tcb xd) ∧ receiveBlocked xd.tcbState = true
  cancel : CxPre aag d σ
  after : ∀ c ∈ ((cancelIpc d : SMonad DetExt Unit) σ).1, (∃ x, c.2.kheap d = some (.tcb x)) ∧ d ≠ c.2.curThread ∧
    ∀ x, c.2.kheap d = some (.tcb x) → XnscWakeOk aag l d n (xnscRun c.2 d x b)

theorem xnsc_sendSignal_bound_rr (aag : PASX L) (l : L) (n d : ObjRef) (b : Badge) (hn : aag.canRead n) (hd : aag.canRead d) :
    ReadsRespectsX aag l (XnscBound aag l n d b) (sendSignal n b : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  refine ⟨rfl, ?_⟩
  obtain ⟨xn, kn, hidle, hb⟩ := hs.ntfn
  obtain ⟨xd, kd, hr⟩ := hs.blocked
  have kn' : t.kheap n = some (.notification xn) := by
    rw [← kheap_obsX hI hA (Or.inl hn)]
    exact kn
  have kd' : t.kheap d = some (.tcb xd) := by
    rw [← kheap_obsX hI hA (Or.inl hd)]
    exact kd
  have eval : ∀ σ : State DetExt, σ.kheap n = some (.notification xn) → σ.kheap d = some (.tcb xd) →
      sendSignal (Z := DetExt) n b σ = (cancelIpc d >>= fun _ => setThreadState d .running >>= fun _ =>
        asUser d (setRegister badge_register b) >>= fun _ => xnscWakeTail d n : SMonad DetExt Unit) σ := by
    intro σ k1 k2
    unfold sendSignal
    show (getNotification n >>= _) σ = _
    rw [nd_bind_one (getNotification_eq k1)]
    have : (match xn.ntfnObj, xn.ntfnBoundTcb with
        | .idleNtfn, some tcb => (getThreadState tcb >>= fun st => if receiveBlocked st = true then
            (cancelIpc tcb >>= fun _ => setThreadState tcb .running >>= fun _ => asUser tcb (setRegister badge_register b) >>= fun _ =>
              maybeDonateSc tcb n >>= fun _ => NonDet.gets (schedulable tcb) >>= fun sched =>
              NonDet.when (sched = true) (possibleSwitchTo tcb) >>= fun _ => getTcbObjRef Tcb.tcbSchedContext tcb >>= fun scopt =>
              ifSporadicCurScTestRefillUnblockCheck scopt)
            else setNotification n (ntfnObjUpdate (fun _ => .activeNtfn b) xn) : SMonad DetExt Unit)
        | .idleNtfn, none => setNotification n (ntfnObjUpdate (fun _ => .activeNtfn b) xn)
        | .waitingNtfn queue, _ => updateWaitingNtfn n queue b
        | .activeNtfn badge', _ => setNotification n (ntfnObjUpdate (fun _ => .activeNtfn (combineNtfnBadges b badge')) xn)) =
        (getThreadState d >>= fun st => if receiveBlocked st = true then
            (cancelIpc d >>= fun _ => setThreadState d .running >>= fun _ => asUser d (setRegister badge_register b) >>= fun _ =>
              xnscWakeTail d n)
            else setNotification n (ntfnObjUpdate (fun _ => .activeNtfn b) xn) : SMonad DetExt Unit) := by
      rw [hidle, hb]
      rfl
    refine (congrFun this σ).trans ?_
    rw [nd_bind_one (getThreadState_eq k2), if_pos hr]
  rw [eval s kn kd] at hx
  rw [eval t kn' kd'] at hy
  obtain ⟨c, hc, h1⟩ := bind_mem hx
  obtain ⟨c', hc', g1⟩ := bind_mem hy
  obtain ⟨-, I1, A1⟩ := cancelIpc_rr aag l d hd s t hI hA hs.cancel ht.cancel c hc c' hc'
  obtain ⟨⟨z, kz⟩, dc, T⟩ := hs.after c hc
  obtain ⟨⟨z', kz'⟩, dc', T'⟩ := ht.after c' hc'
  obtain rfl : z = z' := xix_tcb_eq I1 A1 (Or.inl hd) kz kz'
  have run : ∀ σ : State DetExt, σ.kheap d = some (.tcb z) → d ≠ σ.curThread → ∀ k : SMonad DetExt Unit,
      (setThreadState d .running >>= fun _ => asUser d (setRegister badge_register b) >>= fun _ => k : SMonad DetExt Unit) σ =
        k (xnscRun σ d z b) := by
    intro σ k1 k2 k
    have sts : setThreadState (Z := DetExt) d .running σ = ({((), updK σ d (.tcb { z with tcbState := .running }))}, False) := by
      rw [setThreadState_eq _ k1]
      unfold stsAct
      rw [if_neg (fun q => k2 q.1)]
    have reg : asUser (Z := DetExt) d (setRegister badge_register b) (updK σ d (.tcb { z with tcbState := .running })) =
        ({((), xnscRun σ d z b)}, False) := by
      rw [asUser_setRegister_eq _ _ (x := { z with tcbState := .running }) (by rw [updK_kheap, Function.update_self])]
      unfold xnscRun xnkTcb updK
      simp only [Function.update_idem]
    rw [nd_bind_one sts, nd_bind_one reg]
  rw [run c.2 kz dc] at h1
  rw [run c'.2 kz' dc'] at g1
  have W := xbl_write2 I1 A1 d (a := .tcb (xnkTcb z b)) (b := .tcb (xnkTcb z b)) trivial trivial (fun _ => rfl)
  obtain ⟨Ds, ms⟩ := T z kz
  obtain ⟨Dt, mt⟩ := T' z kz'
  exact xnsc_wakeTail_rr aag l W.1 W.2 hd hn Ds Dt ms mt h1 g1

end

end Fl4Proofs.P4
