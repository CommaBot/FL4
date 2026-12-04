/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the spec of a blocking `receive_signal` on a notification whose SC is the
waiter's own**: `maybe_return_sc` really unbinds (passive server returning its SC to the notification).

* `maybeReturnSc_unbA`: with the notification's SC equal to the thread's SC, `t` the current thread and no pending
  switch, `maybe_return_sc` unbinds both sides (`unbStA`) and `reschedule_required` leaves `choose_new_thread`.
* `blkWait_specRetA`: the blocking `receive_signal` is the block (`blkWaitA`) followed by `maybe_return_sc`
  (`blkWait_specA` without its SC hypothesis).
* **`blkWaitScA`** / **`blkWaitSc_specA`**: the spec's one outcome when the notification's SC is the waiter's.

[S] the notification idle or waiting, its SC `sc` is the waiter's SC; the waiter is the current thread and no switch
is pending. No premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvWaitA
import Fl4ProofsA64.P3.ScRetA
import Fl4ProofsA64.P3.ScSwitchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
  Fl4Spec Fl4SpecA64

noncomputable section

/-- **`maybe_return_sc` unbinds** (module docstring). -/
theorem maybeReturnSc_unbA {σ : State Unit} {n t sc : ObjRef} {xn : Notification} {xt : Tcb} {xs : SchedContext}
    {ns : Nat} (hkn : σ.kheap n = some (.notification xn)) (hkt : σ.kheap t = some (.tcb xt))
    (hsn : xn.ntfnSc = some sc) (hst : xt.tcbSchedContext = some sc)
    (hks : σ.kheap sc = some (.schedContext xs ns)) (hNT : sc ≠ t) (hct : t = σ.curThread)
    (hns : ∀ u, σ.schedulerAction ≠ .switchThread u) :
    maybeReturnSc (Z := Unit) n t σ =
      ({((), { unbStA σ sc t xs ns xt with schedulerAction := .chooseNewThread })}, False) := by
  unfold maybeReturnSc getTcbObjRef
  rw [nd_bind_oneSc (getNtfnSc_eqSc hkn), nd_bind_oneSc (threadGet_eqSc _ hkt), hsn, hst]
  rw [Fl4Spec.NonDet.when, if_pos ⟨rfl, by simp⟩]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some sc) σ = ({(sc, σ)}, False) from rfl)]
  rw [nd_bind_oneSc (threadSet_eqSc _ hkt)]
  have hks1 : (updKSc σ t (.tcb (tcbSchedContextUpdate (fun _ => none) xt))).kheap sc =
      some (.schedContext xs ns) := by simp [updKSc, hNT, hks]
  show (updateSchedContext sc _ >>= _) _ = _
  rw [nd_bind_oneSc (Fl4ProofsA64.P3.Sched.updateSchedContext_eqA hks1 _), nd_gets_bindSc]
  show Fl4Spec.NonDet.when (t = (unbStA σ sc t xs ns xt).curThread) rescheduleRequired
    (unbStA σ sc t xs ns xt) = _
  rw [Fl4Spec.NonDet.when, if_pos (show t = (unbStA σ sc t xs ns xt).curThread from hct)]
  exact rescheduleRequired_noswitchA (σ := unbStA σ sc t xs ns xt) (fun u => hns u)

/-- **A blocking `receive_signal` is the block followed by `maybe_return_sc`** (`blkWait_specA` without its SC
hypothesis). -/
theorem blkWait_specRetA {σ : State Unit} {t n : U64} {x : Notification} {xt : Tcb}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
    (htq : specPtr t ∉ ntfnQueueOf x)
    (hq : ∀ y ∈ ntfnQueueOf x, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ y)
    (cb : Badge) (cr : CapRights) :
    receiveSignal (Z := Unit) (specPtr t) (.notificationCap (specPtr n) cb cr) true σ =
      maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) (blkWaitA σ (specPtr t) (specPtr n) x xt) := by
  have hnt : specPtr n ≠ specPtr t := fun e => by rw [e, hkt] at hk; cases hk
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, stsAct (updK σ (specPtr t)
      (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) })) (specPtr t) = σ2 := ⟨_, rfl⟩
  obtain ⟨y4, hy4⟩ : ∃ y4, waitNtfnA σ (specPtr t) x xt = y4 := ⟨_, rfl⟩
  have hσ4 : blkWaitA σ (specPtr t) (specPtr n) x xt = updK σ2 (specPtr n) (.notification y4) := by
    unfold blkWaitA waitStsA waitTcbA; rw [hσ2, hy4]
  have hkh : σ2.kheap = Function.update σ.kheap (specPtr t)
      (some (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) })) := by
    rw [← hσ2, stsAct_kheap, updK_kheap]
  have heq : ∀ y ∈ ntfnQueueOf x, σ2.kheap y = σ.kheap y := fun y hy => by
    rw [hkh, Function.update_of_ne (show y ≠ specPtr t from fun e => htq (e ▸ hy))]
  have hpo : ∀ y ∈ ntfnQueueOf x, prioOf σ2 y = prioOf σ y := fun y hy => by
    simp only [prioOf, Fl4Spec.optMapSome, Fl4Spec.optMap, tcbsOf, tcbsOfKh, heq y hy]
  have hq2 : ∀ y ∈ ntfnQueueOf x, ∃ z, σ2.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ2 y := fun y hy => by
    obtain ⟨z, hz, e⟩ := hq y hy
    exact ⟨z, (heq y hy).trans hz, by rw [hpo y hy]; exact e⟩
  have hl : specIns (ntfnQueueOf x) (prioOf σ2) xt.tcbPriority (specPtr t) =
      specIns (ntfnQueueOf x) (prioOf σ) xt.tcbPriority (specPtr t) := by
    have hc : ∀ z ∈ ntfnQueueOf x,
        (fun y => @decide (prioOf σ2 y ≥ xt.tcbPriority) (Classical.propDecidable _)) z =
        (fun y => @decide (prioOf σ y ≥ xt.tcbPriority) (Classical.propDecidable _)) z := fun z hz => by
      exact decide_eq_decide.2 (by rw [hpo z hz])
    unfold specIns
    rw [takeWhile_congr' hc, dropWhile_congr' hc]
  obtain ⟨l, hl'⟩ : ∃ l, specIns (ntfnQueueOf x) (prioOf σ) xt.tcbPriority (specPtr t) = l := ⟨_, rfl⟩
  have ey : y4 = { x with ntfnObj := .waitingNtfn l } := by
    rw [← hy4]; unfold waitNtfnA; rw [hl']
  rw [block_spec_eq hk hkt hna hσ2 hq2 (l := l) (hl.trans hl') cb cr, hσ4, ← ey]

/-- **The spec's state after a blocking `receive_signal` whose notification's SC `sc` is the waiter's**: the block,
then both sides of the binding cleared and the scheduler told to choose a new thread. -/
def unbWaitA (σ4 : State Unit) (t sc : ObjRef) (xs : SchedContext) (ns : Nat) (xt' : Tcb) : State Unit :=
  { unbStA σ4 sc t xs ns xt' with schedulerAction := .chooseNewThread }

/-- `blkWaitScA` (module docstring). -/
def blkWaitScA (σ : State Unit) (t n : ObjRef) (x : Notification) (xt : Tcb) (sc : ObjRef) (xs : SchedContext)
    (ns : Nat) : State Unit :=
  unbWaitA (blkWaitA σ t n x xt) t sc xs ns (waitTcbA xt n)

/-- **`maybe_return_sc` after the block unbinds** (the second half of `blkWaitSc_specA`). `xs` is the SC object at `sc`
in the spec state before the block. -/
theorem blkWait_retA {σ : State Unit} {t n : U64} {x : Notification} {xt : Tcb} {sc : ObjRef} {xs : SchedContext}
    {ns : Nat} (hk : σ.kheap (specPtr n) = some (.notification x)) (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsn : x.ntfnSc = some sc) (hst : xt.tcbSchedContext = some sc)
    (hks : σ.kheap sc = some (.schedContext xs ns)) (hct : specPtr t = σ.curThread)
    (hns : ∀ u, σ.schedulerAction ≠ .switchThread u) :
    maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) (blkWaitA σ (specPtr t) (specPtr n) x xt) =
      ({((), blkWaitScA σ (specPtr t) (specPtr n) x xt sc xs ns)}, False) := by
  have hnt : specPtr n ≠ specPtr t := fun e => by rw [e, hkt] at hk; cases hk
  have hNT : sc ≠ specPtr t := fun e => by rw [e, hkt] at hks; cases hks
  have hSn : sc ≠ specPtr n := fun e => by rw [e, hk] at hks; cases hks
  obtain ⟨σ4, hσ4⟩ : ∃ σ4, blkWaitA σ (specPtr t) (specPtr n) x xt = σ4 := ⟨_, rfl⟩
  have kh : σ4.kheap = Function.update (Function.update σ.kheap (specPtr t) (some (.tcb (waitTcbA xt (specPtr n)))))
      (specPtr n) (some (.notification (waitNtfnA σ (specPtr t) x xt))) := by
    rw [← hσ4]; unfold blkWaitA; rw [updK_kheap, waitStsA_kheap]
  have k1 : σ4.kheap (specPtr n) = some (.notification (waitNtfnA σ (specPtr t) x xt)) := by
    rw [kh, Function.update_self]
  have k2 : σ4.kheap (specPtr t) = some (.tcb (waitTcbA xt (specPtr n))) := by
    rw [kh, Function.update_of_ne (Ne.symm hnt), Function.update_self]
  have k3 : σ4.kheap sc = some (.schedContext xs ns) := by
    rw [kh, Function.update_of_ne hSn, Function.update_of_ne hNT, hks]
  have B := blkWait_stepA (σ := σ) (x := x) (xt := xt) hnt.symm
  rw [hσ4] at B
  have hct4 : specPtr t = σ4.curThread := by rw [B.curThread]; exact hct
  have hns4 : ∀ u, σ4.schedulerAction ≠ .switchThread u := fun u e => by
    rcases B.act with h | h
    · exact hns u (h.symm.trans e)
    · rw [h] at e; cases e
  have e5 := maybeReturnSc_unbA (n := specPtr n) (t := specPtr t) (xn := waitNtfnA σ (specPtr t) x xt)
    (xt := waitTcbA xt (specPtr n)) k1 k2 hsn hst k3 hNT hct4 hns4
  rw [hσ4, e5]
  show _ = ({((), unbWaitA (blkWaitA σ (specPtr t) (specPtr n) x xt) (specPtr t) sc xs ns (waitTcbA xt (specPtr n)))},
    False)
  rw [hσ4]
  rfl

/-- **The spec's blocking `receive_signal` on a notification whose SC is the waiter's has this one outcome.** -/
theorem blkWaitSc_specA {σ : State Unit} {t n : U64} {x : Notification} {xt : Tcb} {sc : ObjRef} {xs : SchedContext}
    {ns : Nat} (hk : σ.kheap (specPtr n) = some (.notification x)) (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (hsn : x.ntfnSc = some sc) (hst : xt.tcbSchedContext = some sc)
    (hks : σ.kheap sc = some (.schedContext xs ns)) (hct : specPtr t = σ.curThread)
    (hns : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (htq : specPtr t ∉ ntfnQueueOf x)
    (hq : ∀ y ∈ ntfnQueueOf x, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ y)
    (cb : Badge) (cr : CapRights) :
    receiveSignal (Z := Unit) (specPtr t) (.notificationCap (specPtr n) cb cr) true σ =
      ({((), blkWaitScA σ (specPtr t) (specPtr n) x xt sc xs ns)}, False) := by
  rw [blkWait_specRetA hk hkt hna htq hq cb cr]
  exact blkWait_retA hk hkt hsn hst hks hct hns

/-- The unique outcome of a singleton step. -/
theorem single_outA {σa σb : State Unit} (h : (({((), σa)} : Set (Unit × State Unit)), False) =
    (({((), σb)} : Set (Unit × State Unit)), False)) : σa = σb := by
  have h1 := (Prod.mk.inj h).1
  have h2 := Set.singleton_eq_singleton_iff.1 h1
  exact (Prod.mk.inj h2).2

end

end Fl4ProofsA64.P3
