/-
P4 (DESIGN.md §9), confidentiality **C3e, Wait: the blocking receive on a notification** (l4v `receive_signal_reads_respects`,
blocking branch; `reads_read_queued_thread_read_ep`).

`receiveSignal t (notificationCap n ..) true` on a notification that is idle or waiting: the thread `t` goes `blockedOnNotification n`
(`set_thread_state` and its scheduler tail), is inserted into the notification's queue **in priority order**
(`specIns` with the queue members' priorities), and `maybeReturnSc` does nothing (the notification's SC is not the thread's: `BlockPre`).

Confidentiality content:
* the subject is the blocking thread `t` (`hsub : aag.canRead t`): its TCB is equal in two related states, the same TCB is written;
* the scheduler tail of `set_thread_state` (`stsAct`) changes the scheduler action iff `t` is the current thread under
  `resume_cur_thread`: equal in both runs (`curThread`, `schedulerAction` are compared), the thread being no longer schedulable;
* the notification's queue: observed ⇒ equal, and **each queued thread is observed** (it is blocked on the notification: a `Receive`
  edge, `epReceivers`), so the priorities that order the insertion agree; unobserved ⇒ the notification may differ and is not read.

Not covered: the active receive (badge transfer, `maybeDonateSc`, the refill check), the case where the notification's SC is the thread's.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfWake
import Fl4ProofsA64.P4.ConfSched
import Fl4ProofsA64.P3.NtfnBlockA
import Fl4ProofsA64.P3.EpRecvBndA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- `set_thread_state_act` of a thread that is not schedulable afterwards: the scheduler action changes iff the thread is the
current one under `resume_cur_thread`. -/
theorem stsAct_blocked {σ : State Z} {t : ObjRef} (hb : ¬ schedulable t σ = true) :
    Fl4ProofsA64.P3.Notif.stsAct σ t = if t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread then schedUpd σ .chooseNewThread else σ := by
  unfold stsAct
  by_cases c : t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread
  · rw [if_pos ⟨c.1, c.2, hb⟩, if_pos c]; rfl
  · rw [if_neg (fun h => c ⟨h.1, h.2.1⟩), if_neg c]

theorem ReadsEquiv.stsAct_equiv {aag : PASA L} {s s' : State Z} (h : ReadsEquiv aag s s') {t : ObjRef}
    (hb : ¬ schedulable t s = true) (hb' : ¬ schedulable t s' = true) : ReadsEquiv aag (Fl4ProofsA64.P3.Notif.stsAct s t) (Fl4ProofsA64.P3.Notif.stsAct s' t) := by
  rw [stsAct_blocked hb, stsAct_blocked hb']
  by_cases c : t = s.curThread ∧ s.schedulerAction = .resumeCurThread
  · have c' : t = s'.curThread ∧ s'.schedulerAction = .resumeCurThread := ⟨h.curThread ▸ c.1, h.schedulerAction ▸ c.2⟩
    rw [if_pos c, if_pos c']
    exact ReadsEquiv.schedUpd_same h _
  · have c' : ¬ (t = s'.curThread ∧ s'.schedulerAction = .resumeCurThread) := fun hc =>
      c ⟨h.curThread.symm ▸ hc.1, h.schedulerAction.symm ▸ hc.2⟩
    rw [if_neg c, if_neg c']
    exact h

theorem AffectsEquiv.stsAct_equiv {aag : PASA L} {l : L} {s s' : State Z} (hr : ReadsEquiv aag s s') (h : AffectsEquiv aag l s s')
    {t : ObjRef} (hb : ¬ schedulable t s = true) (hb' : ¬ schedulable t s' = true) :
    AffectsEquiv aag l (Fl4ProofsA64.P3.Notif.stsAct s t) (Fl4ProofsA64.P3.Notif.stsAct s' t) := by
  rw [stsAct_blocked hb, stsAct_blocked hb']
  by_cases c : t = s.curThread ∧ s.schedulerAction = .resumeCurThread
  · have c' : t = s'.curThread ∧ s'.schedulerAction = .resumeCurThread := ⟨hr.curThread ▸ c.1, hr.schedulerAction ▸ c.2⟩
    rw [if_pos c, if_pos c']
    exact AffectsEquiv.schedUpd_any h _ _
  · have c' : ¬ (t = s'.curThread ∧ s'.schedulerAction = .resumeCurThread) := fun hc =>
      c ⟨hr.curThread.symm ▸ hc.1, hr.schedulerAction.symm ▸ hc.2⟩
    rw [if_neg c, if_neg c']
    exact h

/-! ### The outcome -/

/-- The state after the thread `t` blocked on `n`, inserted in the queue by the priorities `g`. -/
def blockSt (σ : State Z) (t n : ObjRef) (x : Notification) (xt : Tcb) (g : ObjRef → Priority) : State Z :=
  updK (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n })) t) n
    (.notification { x with ntfnObj := .waitingNtfn (specIns (ntfnQueueOf x) g xt.tcbPriority t) })

/-- The one outcome of a blocking Wait on an idle or waiting notification (the notification's SC is not the thread's). -/
theorem receiveSignal_block_eq {σ : State Z} {t n : ObjRef} (b : Badge) (r : CapRights) {x : Notification} {xt : Tcb}
    (hk : σ.kheap n = some (.notification x)) (hkt : σ.kheap t = some (.tcb xt)) (hnt : n ≠ t)
    (hna : ∀ b', x.ntfnObj ≠ .activeNtfn b') (g : ObjRef → Priority)
    (hq : ∀ y ∈ ntfnQueueOf x, ∃ z, (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n })) t).kheap y =
      some (.tcb z) ∧ z.tcbPriority = g y)
    (hret : ¬ (x.ntfnSc = xt.tcbSchedContext ∧ x.ntfnSc ≠ none)) :
    receiveSignal t (.notificationCap n b r) true σ = ({((), blockSt σ t n x xt g)}, False) := by
  unfold receiveSignal
  show ((pure n : NonDet (State Z) ObjRef) >>= _) σ = _
  rw [nd_pure_bind']
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  obtain ⟨o, bt, sc⟩ := x
  cases o with
  | activeNtfn b' => exact absurd rfl (hna b')
  | idleNtfn =>
    show receiveSignalBlocked t n true σ = _
    rw [receiveSignalBlocked_eqD (x := ⟨.idleNtfn, bt, sc⟩) hk hkt hnt g hq]
    apply Fl4ProofsA64.P3.Endp.maybeReturnSc_noopAD (xt := { xt with tcbState := .blockedOnNotification n })
    · rw [updK_kheap, Function.update_self]
    · rw [updK_kheap, Function.update_of_ne hnt.symm, stsAct_kheap, updK_kheap, Function.update_self]
    · exact hret
  | waitingNtfn q =>
    show receiveSignalBlocked t n true σ = _
    rw [receiveSignalBlocked_eqD (x := ⟨.waitingNtfn q, bt, sc⟩) hk hkt hnt g hq]
    apply Fl4ProofsA64.P3.Endp.maybeReturnSc_noopAD (xt := { xt with tcbState := .blockedOnNotification n })
    · rw [updK_kheap, Function.update_self]
    · rw [updK_kheap, Function.update_of_ne hnt.symm, stsAct_kheap, updK_kheap, Function.update_self]
    · exact hret

/-! ### The precondition and the theorem -/

theorem specIns_congr {qs : List ObjRef} {g g' : ObjRef → Priority} (h : ∀ y ∈ qs, g y = g' y) (v : Priority) (t : ObjRef) :
    specIns qs g v t = specIns qs g' v t := by
  unfold specIns
  have hp : ∀ y ∈ qs, (@decide (g y ≥ v) (Classical.propDecidable _)) = (@decide (g' y ≥ v) (Classical.propDecidable _)) := by
    intro y hy; rw [h y hy]
  rw [Fl4ProofsA64.P3.Notif.takeWhile_congr' hp, Fl4ProofsA64.P3.Notif.dropWhile_congr' hp]

/-- `t` blocks on the idle or waiting notification `n`: every queued thread is blocked on `n`, `t` is not, the SC link is absent. -/
def BlockPre (t n : ObjRef) (σ : State Z) : Prop :=
  ∃ x xt, σ.kheap n = some (.notification x) ∧ σ.kheap t = some (.tcb xt) ∧ (∀ b', x.ntfnObj ≠ .activeNtfn b') ∧
    (∀ y ∈ ntfnQueueOf x, ∃ ty, σ.kheap y = some (.tcb ty) ∧ ty.tcbState = .blockedOnNotification n) ∧
    xt.tcbState ≠ .blockedOnNotification n ∧ ¬ (x.ntfnSc = xt.tcbSchedContext ∧ x.ntfnSc ≠ none)

theorem block_outcome {σ : State Z} {t n : ObjRef} (b : Badge) (r : CapRights) (h : BlockPre t n σ) :
    ∃ x xt, σ.kheap n = some (.notification x) ∧ σ.kheap t = some (.tcb xt) ∧
      (∀ y ∈ ntfnQueueOf x, ∃ ty, σ.kheap y = some (.tcb ty) ∧ ty.tcbState = .blockedOnNotification n) ∧
      receiveSignal t (.notificationCap n b r) true σ = ({((), blockSt σ t n x xt (prioOfD σ))}, False) := by
  obtain ⟨x, xt, hk, hkt, hna, hqb, hst, hret⟩ := h
  refine ⟨x, xt, hk, hkt, hqb, ?_⟩
  have hnt : n ≠ t := fun e => by subst e; rw [hk] at hkt; cases hkt
  apply receiveSignal_block_eq b r hk hkt hnt hna (prioOfD σ) _ hret
  intro y hy
  obtain ⟨ty, hky, hsty⟩ := hqb y hy
  have hyt : y ≠ t := fun e => by subst e; rw [hky] at hkt; obtain rfl := KernelObject.tcb.inj (Option.some.inj hkt); exact hst hsty
  refine ⟨ty, ?_, ?_⟩
  · rw [stsAct_kheap, updK_kheap, Function.update_of_ne hyt]; exact hky
  · unfold prioOfD; rw [hky]

/-- **`reads_respects` of a blocking Wait** on an idle or waiting notification. `hsub`: the blocking thread is the subject's own; `hauth`: the subject has `receive` to the notification (l4v's `aag_has_auth_to aag Receive`; not used by the proof, which only needs the state to be `PasRefined`). -/
theorem receiveSignal_block_reads_respects (aag : PASA L) (l : L) (t n : ObjRef) (b : Badge) (r : CapRights)
    (hsub : aag.canRead t) (hauth : (aag.subject, Auth.receive, aag.objAbs n) ∈ aag.policy) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ BlockPre t n s) (receiveSignal t (.notificationCap n b r) true : SMonad Z Unit) := by
  intro s s' hI hA ⟨hps, hpre⟩ ⟨hpt, hpre'⟩ x hx y hy
  obtain ⟨xs, xts, hks, hkts, hqs, he⟩ := block_outcome b r hpre
  obtain ⟨xs', xtt, hks', hktt, hqs', he'⟩ := block_outcome b r hpre'
  rw [he] at hx
  rw [he'] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  refine ⟨rfl, ?_⟩
  dsimp only
  have e := kheap_eq_of_obs hI hA (Or.inl hsub)
  rw [hkts, hktt] at e
  obtain rfl : xts = xtt := KernelObject.tcb.inj (Option.some.inj e)
  have I1 := hI.write_same t (NonArch.tcb { xts with tcbState := .blockedOnNotification n })
  have A1 := hA.write_same t (NonArch.tcb { xts with tcbState := .blockedOnNotification n })
  have hns : ∀ σ' : State Z, ¬ schedulable t (updK σ' t (.tcb { xts with tcbState := .blockedOnNotification n })) = true :=
    fun σ' h => by
      have := (Fl4ProofsA64.P3.Sched.schedulable_partsAD h).1 { xts with tcbState := .blockedOnNotification n }
        (by rw [updK_kheap, Function.update_self])
      simp [runnable] at this
  have I2 := ReadsEquiv.stsAct_equiv I1 (hns s) (hns s')
  have A2 := AffectsEquiv.stsAct_equiv I1 A1 (hns s) (hns s')
  unfold blockSt
  by_cases hobs : aag.canRead n ∨ aag.canAffect l n
  · have e2 := kheap_eq_of_obs hI hA hobs
    rw [hks, hks'] at e2
    obtain rfl : xs = xs' := KernelObject.notification.inj (Option.some.inj e2)
    have hg : ∀ y ∈ ntfnQueueOf xs, prioOfD s y = prioOfD s' y := by
      intro y hy
      obtain ⟨ty, hky, hsty⟩ := hqs y hy
      have ey := kheap_eq_of_obs hI hA (wake_obs aag l (recvEdge hps hky hsty) hobs)
      unfold prioOfD; rw [ey]
    rw [specIns_congr hg]
    exact ⟨I2.write_same n (NonArch.notification _), A2.write_same n (NonArch.notification _)⟩
  · push_neg at hobs
    exact ⟨I2.write_unobs (NonArch.notification _) (NonArch.notification _) hobs.1,
      A2.write_unobs (NonArch.notification _) (NonArch.notification _) hobs.2⟩

end

end Fl4ProofsA64.P4
