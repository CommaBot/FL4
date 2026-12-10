/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: Signal wake and pending-signal delivery with a scheduling context** (l4v
`send_signal_reads_respects`, `complete_signal_reads_respects`): `xnsc_sendSignal_wake_rr` wakes the head of a readable
notification's queue and runs `xnsc_wakeTail_rr`; `xnsc_completeSignal_rr` delivers an active badge and donates.

[S]: the notification and the waiter are readable and the same in both runs (an unobserved notification with a context is not
covered), the waiter is not current, and the facts of the intermediate states on the outcomes of one run. The bound-thread
Signal branch (`cancelIpc`) is not here. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfNtfnScX1
import Fl4Proofs.P4.ConfNtfnWakeX
import Fl4Proofs.P4.ConfNtfnCompleteX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The tail premises shared by the two runs of one side. -/
def XnscWakeOk (aag : PASX L) (l : L) (d n : ObjRef) (σ : State DetExt) : Prop :=
  XnscDon aag l d n σ ∧ ∀ a ∈ ((maybeDonateSc d n : SMonad DetExt Unit) σ).1, XnscAfter aag d a.2 ∧
    ∀ b ∈ ((NonDet.when (schedulable d a.2 = true) (possibleSwitchTo d) : SMonad DetExt Unit) a.2).1,
      ∃ x, b.2.kheap d = some (.tcb x) ∧ ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc

/-- [S] A Signal that wakes the head `d` of the queue of `n`. -/
structure XnscWake (aag : PASX L) (l : L) (n d : ObjRef) (rest : List ObjRef) (b : Badge) (σ : State DetExt) : Prop where
  ntfn : ∃ x, σ.kheap n = some (.notification x) ∧ x.ntfnObj = .waitingNtfn (d :: rest)
  waiter : ∃ xd, σ.kheap d = some (.tcb xd)
  cur : d ≠ σ.curThread
  tail : ∀ x xd, σ.kheap n = some (.notification x) → σ.kheap d = some (.tcb xd) → XnscWakeOk aag l d n (xnkStep σ n d x xd b)

theorem xnsc_sendSignal_wake_rr (aag : PASX L) (l : L) (n d : ObjRef) (rest : List ObjRef) (b : Badge)
    (hn : aag.canRead n) (hd : aag.canRead d) :
    ReadsRespectsX aag l (XnscWake aag l n d rest b) (sendSignal n b : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  refine ⟨rfl, ?_⟩
  obtain ⟨xn, kn, hq⟩ := hs.ntfn
  obtain ⟨xd, kd⟩ := hs.waiter
  have kn' : t.kheap n = some (.notification xn) := by
    rw [← kheap_obsX hI hA (Or.inl hn)]
    exact kn
  have kd' : t.kheap d = some (.tcb xd) := by
    rw [← kheap_obsX hI hA (Or.inl hd)]
    exact kd
  have nd : n ≠ d := fun e => by
    rw [e, kd] at kn
    cases kn
  have eval : ∀ σ : State DetExt, σ.kheap n = some (.notification xn) → σ.kheap d = some (.tcb xd) → d ≠ σ.curThread →
      sendSignal (Z := DetExt) n b σ = (xnscWakeTail d n) (xnkStep σ n d xn xd b) := by
    intro σ k1 k2 dc
    have hqx : ntfnQueueOf xn = d :: rest := by
      unfold ntfnQueueOf
      rw [hq]
      rfl
    have ka : (updK σ n (.notification (xnkDeq d xn))).kheap d = some (.tcb xd) := by
      rw [updK_kheap, Function.update_of_ne nd.symm]
      exact k2
    have run : setThreadState (Z := DetExt) d .running (updK σ n (.notification (xnkDeq d xn))) =
        ({((), updK (updK σ n (.notification (xnkDeq d xn))) d (.tcb { xd with tcbState := .running }))}, False) := by
      rw [setThreadState_eq _ ka]
      unfold stsAct
      rw [if_neg (fun c => dc c.1)]
    have kb : (updK (updK σ n (.notification (xnkDeq d xn))) d (.tcb { xd with tcbState := .running })).kheap d =
        some (.tcb { xd with tcbState := .running }) := by rw [updK_kheap, Function.update_self]
    have reg : asUser (Z := DetExt) d (setRegister badge_register b)
        (updK (updK σ n (.notification (xnkDeq d xn))) d (.tcb { xd with tcbState := .running })) =
        ({((), xnkStep σ n d xn xd b)}, False) := by
      rw [asUser_setRegister_eq _ _ kb]
      unfold xnkStep xnkTcb updK
      simp only [Function.update_idem]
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
        updateWaitingNtfn (Z := DetExt) n (d :: rest) b := by rw [hq]
    refine (congrFun this σ).trans ?_
    unfold updateWaitingNtfn
    rw [nd_bind_one (show NonDet.assert (σ := State DetExt) (d :: rest ≠ []) σ = ({((), σ)}, False) by simp [NonDet.assert])]
    simp only [nd_pure_bind', show the (d :: rest).head? = d from rfl]
    show (tcbNtfnDequeue d n >>= _) σ = _
    rw [nd_bind_one (show tcbNtfnDequeue (Z := DetExt) d n σ = ({((), updK σ n (.notification (xnkDeq d xn)))}, False) from
      tcbNtfnDequeue_eq k1 (by rw [hqx]; exact List.mem_cons_self ..))]
    show (setThreadState d .running >>= _) (updK σ n (.notification (xnkDeq d xn))) = _
    rw [nd_bind_one run]
    show (asUser d (setRegister badge_register b) >>= _) _ = _
    rw [nd_bind_one reg]
    rfl
  rw [eval s kn kd hs.cur] at hx
  rw [eval t kn' kd' ht.cur] at hy
  have W1 := xbl_write2 hI hA n (a := .notification (xnkDeq d xn)) (b := .notification (xnkDeq d xn)) trivial trivial
    (fun _ => rfl)
  have W2 := xbl_write2 W1.1 W1.2 d (a := .tcb (xnkTcb xd b)) (b := .tcb (xnkTcb xd b)) trivial trivial (fun _ => rfl)
  obtain ⟨Ds, ms⟩ := hs.tail xn xd kn kd
  obtain ⟨Dt, mt⟩ := ht.tail xn xd kn' kd'
  exact xnsc_wakeTail_rr aag l W2.1 W2.2 hd hn Ds Dt ms mt hx hy

/-- The end of `completeSignal`: donate, then the refill check of a sporadic context that is the notification's. -/
def xnscDeliverTail (p n : ObjRef) : SMonad DetExt Unit := do
  maybeDonateSc p n
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext p
  NonDet.maybeM (fun scp => do
      let sc ← getSchedContext scp
      NonDet.when sc.scSporadic <| do
        let ntfnScp ← getNtfnObjRef Notification.ntfnSc n
        let curScPtr ← NonDet.gets fun s : State DetExt => s.curSc
        NonDet.when (scOpt = ntfnScp ∧ scp ≠ curScPtr) <| refillUnblockCheck scp)
    scOpt

/-- [S] Delivery of a pending badge of `n` to `p`. -/
structure XnscComplete (aag : PASX L) (l : L) (p n : ObjRef) (σ : State DetExt) : Prop where
  thread : ∃ x, σ.kheap p = some (.tcb x)
  ntfn : ∃ nt badge, σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn badge
  tail : ∀ x nt badge, σ.kheap p = some (.tcb x) → σ.kheap n = some (.notification nt) → nt.ntfnObj = .activeNtfn badge →
    XnscDon aag l p n (updK (updK σ p (.tcb (setReg x badge_register badge))) n
      (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt))) ∧
    ∀ a ∈ ((maybeDonateSc p n : SMonad DetExt Unit) (updK (updK σ p (.tcb (setReg x badge_register badge))) n
        (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt)))).1,
      (∃ z, a.2.kheap p = some (.tcb z) ∧ ∀ sc, z.tcbSchedContext = some sc → aag.canRead sc ∧ aag.canRead a.2.curSc) ∧
      ∃ nt', a.2.kheap n = some (.notification nt')

theorem xnsc_completeSignal_rr (aag : PASX L) (l : L) (p n : ObjRef) (hp : aag.canRead p) (hn : aag.canRead n) :
    ReadsRespectsX aag l (XnscComplete aag l p n) (completeSignal n p : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  refine ⟨rfl, ?_⟩
  obtain ⟨xp, kp⟩ := hs.thread
  obtain ⟨nt, badge, kn, ha⟩ := hs.ntfn
  have kp' : t.kheap p = some (.tcb xp) := by
    rw [← kheap_obsX hI hA (Or.inl hp)]
    exact kp
  have kn' : t.kheap n = some (.notification nt) := by
    rw [← kheap_obsX hI hA (Or.inl hn)]
    exact kn
  have np : n ≠ p := fun e => by
    rw [e, kp] at kn
    cases kn
  have eval : ∀ σ : State DetExt, σ.kheap p = some (.tcb xp) → σ.kheap n = some (.notification nt) →
      completeSignal (Z := DetExt) n p σ = (xnscDeliverTail p n)
        (updK (updK σ p (.tcb (setReg xp badge_register badge))) n (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt))) := by
    intro σ k1 k2
    have kb : (updK σ p (.tcb (setReg xp badge_register badge))).kheap n = some (.notification nt) := by
      rw [updK_kheap, Function.update_of_ne np]
      exact k2
    unfold completeSignal
    rw [nd_bind_one (getNotification_eq k2), ha]
    dsimp only
    rw [nd_bind_one (asUser_setRegister_eq _ _ k1),
      nd_bind_one (show setNotification (Z := DetExt) n (ntfnObjUpdate (fun _ => .idleNtfn) nt)
        (updK σ p (.tcb (setReg xp badge_register badge))) = ({((), updK (updK σ p (.tcb (setReg xp badge_register badge))) n
          (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt)))}, False) from setNotification_eq _ kb)]
    rfl
  rw [eval s kp kn] at hx
  rw [eval t kp' kn'] at hy
  have W1 := xbl_write2 hI hA p (a := .tcb (setReg xp badge_register badge)) (b := .tcb (setReg xp badge_register badge))
    trivial trivial (fun _ => rfl)
  have W2 := xbl_write2 W1.1 W1.2 n (a := .notification (ntfnObjUpdate (fun _ => .idleNtfn) nt))
    (b := .notification (ntfnObjUpdate (fun _ => .idleNtfn) nt)) trivial trivial (fun _ => rfl)
  obtain ⟨Ds, ms⟩ := hs.tail xp nt badge kp kn ha
  obtain ⟨Dt, mt⟩ := ht.tail xp nt badge kp' kn' ha
  unfold xnscDeliverTail at hx hy
  obtain ⟨a, ham, h1⟩ := bind_mem hx
  obtain ⟨a', ham', g1⟩ := bind_mem hy
  obtain ⟨I1, A1⟩ := xnsc_donate_rr aag l W2.1 W2.2 hp hn Ds Dt ham ham'
  obtain ⟨⟨z, kz, zr⟩, nt1, kn1⟩ := ms a ham
  obtain ⟨⟨z', kz', -⟩, -⟩ := mt a' ham'
  obtain rfl : z = z' := xix_tcb_eq I1 A1 (Or.inl hp) kz kz'
  have kn1' : a'.2.kheap n = some (.notification nt1) := by
    rw [← kheap_obsX I1 A1 (Or.inl hn)]
    exact kn1
  rw [nd_bind_one (xsc_getTcbObjRef kz _)] at h1
  rw [nd_bind_one (xsc_getTcbObjRef kz' _)] at g1
  cases hsc : z.tcbSchedContext with
  | none =>
    rw [hsc] at h1 g1
    have e1 : x = ((), a.2) := h1
    have e2 : y = ((), a'.2) := g1
    rw [e1, e2]
    exact ⟨I1, A1⟩
  | some scp =>
    rw [hsc] at h1 g1
    simp only [NonDet.maybeM] at h1 g1
    obtain ⟨hr, hcur⟩ := zr scp hsc
    obtain ⟨c, hc, h2⟩ := bind_mem h1
    obtain ⟨c', hc', g2⟩ := bind_mem g1
    obtain ⟨m, ks⟩ := getSC_mem hc
    obtain ⟨m', kt⟩ := getSC_mem hc'
    have ek := kheap_obsX I1 A1 (Or.inl hr)
    rw [ks, kt] at ek
    obtain ⟨esc, em⟩ := KernelObject.schedContext.inj (Option.some.inj ek)
    rw [← esc, ← em] at kt
    have f1 : c = (c.1, a.2) := by
      rw [xsc_getScG ks] at hc
      exact Set.mem_singleton_iff.mp hc
    have f2 : c' = (c.1, a'.2) := by
      rw [xsc_getScG kt] at hc'
      exact Set.mem_singleton_iff.mp hc'
    rw [f1] at h2
    rw [f2] at g2
    dsimp only at h2 g2
    have ecur : a'.2.curSc = a.2.curSc := (I1.curSc (Or.inl hcur)).symm
    rcases when_memS h2 with ⟨sp, h3⟩ | ⟨sp, e⟩
    swap
    · rcases when_memS g2 with ⟨sp', -⟩ | ⟨-, e'⟩
      · exact absurd sp' sp
      rw [e, e']
      exact ⟨I1, A1⟩
    rcases when_memS g2 with ⟨-, g3⟩ | ⟨sp', -⟩
    swap
    · exact absurd sp sp'
    rw [nd_bind_one (xrc_getNtfnObjRef kn1 _), nd_gets_bind] at h3
    rw [nd_bind_one (xrc_getNtfnObjRef kn1' _), nd_gets_bind, ecur] at g3
    rcases when_memS h3 with ⟨q, k⟩ | ⟨q, e⟩
    · rcases when_memS g3 with ⟨-, k'⟩ | ⟨q', -⟩
      swap
      · exact absurd q q'
      exact refillUnblockCheck_rrX aag l I1 A1 hr k k'
    · rcases when_memS g3 with ⟨q', -⟩ | ⟨-, e'⟩
      · exact absurd q' q
      rw [e, e']
      exact ⟨I1, A1⟩

end

end Fl4Proofs.P4
