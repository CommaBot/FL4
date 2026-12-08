/-
P4 (DESIGN.md §9), confidentiality **C4, `removeAndRestartEpQueuedThread`** (the per-thread step of `cancelAllIpc`, l4v `cancel_all_ipc_reads_respects`).

For a readable thread `t` queued on the endpoint `e` (the endpoint's queue lists it and its state names `e`), `removeAndRestartEpQueuedThread t e` dequeues it (`tcbEpDequeue`), when it is
receiving with a Reply object unlinks that object (`replyUnlinkTcb`: the object's `replyTcb := none`, the thread `Inactive`) and runs `restartThreadIfNoFault t` (`restartThreadIfNoFault_rr`).
The writes are the endpoint (equal when observed), the Reply object (readable by `recvReplyLabel`, equal) and the thread's TCB (equal): the same pattern as `cancelIpc_ep_reads_respects` /
`cancelIpc_rcv_reads_respects` with the tail `restartThreadIfNoFault_rr`, which needs `SwOk` and `TcbOk` and not `NoSwitch`.
-/
import Fl4ProofsA64.P4.ConfInvRestart
import Fl4ProofsA64.P4.ConfCancelReply
import Fl4ProofsA64.P4.ConfCancelIpc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

theorem rae_ep_prefix {σ : State DetExt} {t e : ObjRef} {x : Tcb} {z : Endpoint} (hk : σ.kheap t = some (.tcb x))
    (hs : (∃ p, x.tcbState = .blockedOnSend e p) ∨ (∃ d, x.tcbState = .blockedOnReceive e none d))
    (hke : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) :
    removeAndRestartEpQueuedThread (Z := DetExt) t e σ = restartThreadIfNoFault t (updK σ e (.endpoint (epDeq z t))) := by
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have hk1 : (updK σ e (.endpoint (epDeq z t))).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hk
  unfold removeAndRestartEpQueuedThread
  rw [nd_bind_one (tcbEpDequeue_eq hke hq), nd_bind_one (getThreadState_eq hk1)]
  have hro : (if isBlockedOnReceive x.tcbState then replyObject x.tcbState else none) = none := by
    rcases hs with ⟨p, hs⟩ | ⟨d, hs⟩
    · rw [if_neg]
      rintro ⟨a, b, c, h⟩
      rw [hs] at h; cases h
    · rw [hs]; simp [replyObject]
  first | rw [hro] | simp only [hro]
  rw [nd_pure_bind']
  simp only [NonDet.maybeM]
  erw [nd_pure_bind']

theorem rae_rcv_prefix {σ : State DetExt} {t e r : ObjRef} {x : Tcb} {z : Endpoint} {xr : Reply} {d : ReceiverPayload}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .blockedOnReceive e (some r) d) (hke : σ.kheap e = some (.endpoint z))
    (hq : t ∈ z.epQueue) (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t) :
    removeAndRestartEpQueuedThread (Z := DetExt) t e σ = restartThreadIfNoFault t (stsAct (updK (updK (updK σ e (.endpoint (epDeq z t))) r
      (.reply { xr with replyTcb := none })) t (.tcb { x with tcbState := .inactive })) t) := by
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hre : r ≠ e := fun c => by subst c; rw [hke] at hkr; cases hkr
  have hk1 : (updK σ e (.endpoint (epDeq z t))).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hk
  have hkr1 : (updK σ e (.endpoint (epDeq z t))).kheap r = some (.reply xr) := by
    rw [updK_kheap, Function.update_of_ne hre]; exact hkr
  unfold removeAndRestartEpQueuedThread
  rw [nd_bind_one (tcbEpDequeue_eq hke hq), nd_bind_one (getThreadState_eq hk1)]
  have hro : (if isBlockedOnReceive x.tcbState then replyObject x.tcbState else none) = some r := by
    rw [if_pos ⟨e, some r, d, hs⟩, hs]; rfl
  first | rw [hro] | simp only [hro]
  rw [nd_pure_bind']
  simp only [NonDet.maybeM]
  rw [nd_bind_one (replyUnlinkTcb_eqD hkr1 hback hk1 hs)]

/-- **`removeAndRestartEpQueuedThread` of a thread queued on an endpoint without a Reply object**, without `NoSwitch`. -/
theorem rae_ep_rr (aag : PASA L) (l : L) {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hs : SwOk aag s) (hP : TcbOk aag s) {t e : ObjRef} (hp : aag.canRead t) (hpre : CancelEpPre t e s) (hpre' : CancelEpPre t e s')
    {x y : Unit × State DetExt} (hx : x ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
  obtain ⟨xs, z, hk, hst, hke, hq⟩ := hpre
  obtain ⟨xs', z', hk', hst', hke', hq'⟩ := hpre'
  obtain rfl : xs = xs' := tcb_same hI hA hp hk hk'
  rw [rae_ep_prefix hk hst hke hq] at hx
  rw [rae_ep_prefix hk' hst' hke' hq'] at hy
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have het' : e ≠ t := het
  have w := write2_equiv hI hA e (NonArch.endpoint (epDeq z t)) (NonArch.endpoint (epDeq z' t)) (fun hobs => by
    have e2 := kheap_eq_of_obs hI hA hobs
    rw [hke, hke'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    rfl)
  have k1 : (updK s e (.endpoint (epDeq z t))).kheap t = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hk
  have k1' : (updK s' e (.endpoint (epDeq z' t))).kheap t = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hk'
  exact restartThreadIfNoFault_rr aag l w.1 w.2 (fun q hq => hs q hq)
    (hP.upd_other (fun c n h => by rw [hke] at h; cases h) (fun x h => by cases h)) hp k1 k1' hx hy

/-- **`removeAndRestartEpQueuedThread` of a thread queued on an endpoint, receiving with a Reply object**, without `NoSwitch`. -/
theorem rae_rcv_rr (aag : PASA L) (l : L) {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hs : SwOk aag s) (hP : TcbOk aag s) {t e r : ObjRef} (hp : aag.canRead t) (hpre : PasRefined aag s ∧ CancelRcvPre t e r s)
    (hpre' : PasRefined aag s' ∧ CancelRcvPre t e r s')
    {x y : Unit × State DetExt} (hx : x ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
  obtain ⟨hPR, xs, z, xr, d, hk, hst, hke, hq, hkr, hb⟩ := hpre
  obtain ⟨-, xs', z', xr', d', hk', hst', hke', hq', hkr', hb'⟩ := hpre'
  obtain rfl : xs = xs' := tcb_same hI hA hp hk hk'
  rw [rae_rcv_prefix hk hst hke hq hkr hb] at hx
  rw [rae_rcv_prefix hk' hst' hke' hq' hkr' hb'] at hy
  have hrr : aag.canRead r := by
    have := hPR.recvReplyLabel t xs e r d hk hst
    show SubjectReads aag.policy aag.subject (aag.objAbs r)
    rw [← this]; exact hp
  have e3 := kheap_eq_of_obs hI hA (Or.inl hrr : aag.canRead r ∨ aag.canAffect l r)
  rw [hkr, hkr'] at e3
  obtain rfl : xr = xr' := KernelObject.reply.inj (Option.some.inj e3)
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hre : r ≠ e := fun c => by subst c; rw [hke] at hkr; cases hkr
  have w1 := write2_equiv hI hA e (NonArch.endpoint (epDeq z t)) (NonArch.endpoint (epDeq z' t)) (fun hobs => by
    have e2 := kheap_eq_of_obs hI hA hobs
    rw [hke, hke'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    rfl)
  have w2 := write2_equiv w1.1 w1.2 r (NonArch.reply { xr with replyTcb := none }) (NonArch.reply { xr with replyTcb := none }) (fun _ => rfl)
  have w3 := write2_equiv w2.1 w2.2 t (NonArch.tcb { xs with tcbState := .inactive }) (NonArch.tcb { xs with tcbState := .inactive }) (fun _ => rfl)
  have hns : ∀ σ' : State DetExt, ¬ schedulable t (updK σ' t (.tcb { xs with tcbState := .inactive })) = true := fun σ' h => by
    have := (Fl4ProofsA64.P3.Sched.schedulable_partsAD h).1 { xs with tcbState := .inactive } (by rw [updK_kheap, Function.update_self])
    cases this
  have w4 := And.intro (ReadsEquiv.stsAct_equiv w3.1 (hns _) (hns _)) (AffectsEquiv.stsAct_equiv w3.1 w3.2 (hns _) (hns _))
  have kS : ∀ σ' : State DetExt, (stsAct (updK σ' t (.tcb { xs with tcbState := .inactive })) t).kheap t =
      some (.tcb { xs with tcbState := .inactive }) := fun _ => by rw [stsAct_kheapD, updK_kheap, Function.update_self]
  have hsw : ∀ σ' : State DetExt, SwOk aag σ' → SwOk aag (stsAct (updK σ' t (.tcb { xs with tcbState := .inactive })) t) :=
    fun σ' h => stsAct_swOk (σ := updK σ' t _) (fun q hq => h q hq) t
  have hP3 : TcbOk aag (updK (updK (updK s e (.endpoint (epDeq z t))) r (.reply { xr with replyTcb := none })) t (.tcb { xs with tcbState := .inactive })) := by
    have h1 : TcbOk aag (updK s e (.endpoint (epDeq z t))) := hP.upd_other (fun c n h => by rw [hke] at h; cases h) (fun x h => by cases h)
    have h2 : TcbOk aag (updK (updK s e (.endpoint (epDeq z t))) r (.reply { xr with replyTcb := none })) :=
      h1.upd_other (fun c n h => by
        rw [updK_kheap, Function.update_of_ne hre, hkr] at h; cases h) (fun x h => by cases h)
    exact h2.upd_tcb (x := xs) (by rw [updK_kheap, Function.update_of_ne hrt.symm, updK_kheap, Function.update_of_ne het.symm]; exact hk) rfl
  exact restartThreadIfNoFault_rr aag l w4.1 w4.2 (hsw _ (fun q hq => hs q hq))
    (hP3.of_kheap (stsAct_kheapD t)) hp (kS _) (kS _) hx hy

end

end Fl4ProofsA64.P4
