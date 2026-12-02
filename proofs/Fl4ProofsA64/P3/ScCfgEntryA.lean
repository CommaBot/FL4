import Fl4ProofsA64.P3.ScBootA
import Fl4ProofsA64.P3.ScSwitchA
import Fl4ProofsA64.P3.JEntW1A

/-!
[J] The current SC and offset invariants used by the x86 ConfigureFlags and
entry proofs, for the AArch64 current-core view. The idle SC has the view's
reserved name `idleScPtr`. The boot views establish the predicates below.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

/-- [J] The current TCB is bound to the current SC and is outside the IPC
and release queues. An ordinary current SC is active. -/
structure CurInvA (σ : State Unit) : Prop where
  tcb : ∃ t, σ.kheap σ.curThread = some (.tcb t) ∧ t.tcbSchedContext = some σ.curSc ∧
    ipcQueuedThreadState t.tcbState = false
  sc : ∃ y n, σ.kheap σ.curSc = some (.schedContext y n)
  active : σ.curSc ≠ idleScPtr → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → scActive y = true
  notRel : σ.curThread ∉ σ.releaseQueue

/-- [J] The current head, displaced by the elapsed consumption without
wraparound, is still ready. This is the pre-charge part of `OffOKA`. -/
def OffReadyA (σ : State Unit) : Prop :=
  ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
    (refillHd y).rTime.toNat + σ.consumedTime.toNat ≤ σ.curTime.toNat

/-- [J] A positive offset can be billed, leaves the FL4 minimum, and
keeps the head ready before and after moving it. -/
def OffOKA (σ : State Unit) : Prop :=
  0 < σ.consumedTime → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
    (σ.curSc ≠ idleScPtr → scActive y = true) →
    fl4MinBudget ≤ refillCapacity σ.consumedTime (refillHd y) ∧
    refillReady' σ.consumedTime σ.curTime (refillHd y) = true ∧
    refillReady σ.curTime (refillHd y) = true

/-- [J] The switch target is schedulable and the idle thread has its
distinguished SC, idle state, and no release-queue membership. -/
def ActIdleA (σ : State Unit) : Prop :=
  (∀ t, σ.schedulerAction = .switchThread t → schedulable t σ = true) ∧
    ∃ t, σ.kheap σ.idleThread = some (.tcb t) ∧ t.tcbSchedContext = some idleScPtr ∧
      t.tcbState = .idleThreadState ∧ σ.idleThread ∉ σ.releaseQueue

theorem OffReadyA.ok {σ : State Unit} (h : OffReadyA σ)
    (hs : ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
      fl4MinBudget ≤ refillCapacity σ.consumedTime (refillHd y)) : OffOKA σ := by
  intro _ y n hy _
  have h1 := h y n hy
  refine ⟨hs y n hy, ?_, ?_⟩
  · simp only [refillReady', decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add]
    have hmax := σ.curTime.isLt
    rw [Nat.mod_eq_of_lt (by omega)]; exact h1
  · change decide ((refillHd y).rTime + (0 : Ticks) ≤ σ.curTime) = true
    have h0 : (refillHd y).rTime + (0 : Ticks) = (refillHd y).rTime := by bv_omega
    rw [h0]
    apply decide_eq_true
    rw [BitVec.le_def]
    omega

theorem CurInvA.congr {σ σ' : State Unit} (h : CurInvA σ) (hk : σ'.kheap = σ.kheap)
    (ht : σ'.curThread = σ.curThread) (hc : σ'.curSc = σ.curSc) (hr : σ'.releaseQueue = σ.releaseQueue) :
    CurInvA σ' := by
  obtain ⟨t, hkt, hsc, hb⟩ := h.tcb
  refine ⟨⟨t, by rw [hk, ht]; exact hkt, by rw [hc]; exact hsc, hb⟩, ?_, ?_, ?_⟩
  · simpa only [hk, hc] using h.sc
  · simpa only [hk, hc] using h.active
  · simpa only [ht, hr] using h.notRel

theorem OffOKA.congr {σ σ' : State Unit} (h : OffOKA σ)
    (hc : σ'.curSc = σ.curSc) (ht : σ'.curTime = σ.curTime) (hu : σ'.consumedTime = σ.consumedTime)
    (hk : σ'.kheap σ.curSc = σ.kheap σ.curSc) : OffOKA σ' := by
  unfold OffOKA at *
  simpa only [hc, ht, hu, hk] using h

private theorem idleCurAtBootA {σ : State Unit} (hcur : σ.curThread = σ.idleThread)
    (hsc : σ.curSc = idleScPtr) {t : Tcb} (ht : σ.kheap σ.idleThread = some (.tcb t))
    (hb : t.tcbSchedContext = some idleScPtr) (hs : t.tcbState = .idleThreadState)
    (hk : ∃ y n, σ.kheap idleScPtr = some (.schedContext y n)) (hr : σ.releaseQueue = []) : CurInvA σ := by
  refine ⟨⟨t, by rw [hcur]; exact ht, by rw [hsc]; exact hb, by rw [hs]; rfl⟩, ?_, ?_, ?_⟩
  · simpa only [hsc] using hk
  · intro e; exact (e hsc).elim
  · simp [hr]

private theorem offAtBootA {σ : State Unit} {y : SchedContext} {n : Nat}
    (hy : σ.kheap σ.curSc = some (.schedContext y n)) (hc : σ.consumedTime = 0)
    (ht : (refillHd y).rTime.toNat ≤ σ.curTime.toNat) : OffOKA σ ∧ OffReadyA σ := by
  refine ⟨fun hu => ?_, ?_⟩
  · rw [hc] at hu; exact (BitVec.lt_irrefl _ hu).elim
  · intro z k hz
    rw [hy] at hz; cases hz
    simp only [hc]
    simpa using ht

theorem w0_curTimingA {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc) :
    CurInvA (bootSA kb ib nc now mt) ∧ OffOKA (bootSA kb ib nc now mt) ∧
      OffReadyA (bootSA kb ib nc now mt) ∧ ActIdleA (bootSA kb ib nc now mt) := by
  have ht := bootKA_tcb (kb := kb) (now := now) (mt := mt) hL hL.nc0
  have hsc := bootKA_sc0 (kb := kb) (now := now) (mt := mt) hL
  have hb : (idleTcbA (scRenA (bootMA ib nc) (idleSA ib 0))).tcbSchedContext = some idleScPtr := by
    rw [bootRen0 hL]; rfl
  have h := offAtBootA (σ := bootSA kb ib nc now mt) hsc rfl (Nat.le_refl _)
  refine ⟨idleCurAtBootA rfl rfl ht hb rfl ⟨_, _, hsc⟩ rfl, h.1, h.2, ?_⟩
  refine ⟨fun t e => ?_, ⟨_, ht, hb, rfl, by simp [bootSA, initASt]⟩⟩
  change SchedulerAction.resumeCurThread = .switchThread t at e
  cases e

theorem w1_curTimingA {kb ib now mt sl : U64} {nc : Nat} (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) :
    CurInvA (w1SA kb ib nc now mt sl) ∧ OffOKA (w1SA kb ib nc now mt sl) ∧
      OffReadyA (w1SA kb ib nc now mt sl) ∧ ActIdleA (w1SA kb ib nc now mt sl) := by
  have ht := w1KA_idle (now := now) (mt := mt) (sl := sl) hL P hL.nc0
  have hsc := w1KA_sc0 (now := now) (mt := mt) (sl := sl) (kb := kb) hL
  have hb : (idleTcbA (scRenA (bootMA ib nc) (idleSA ib 0))).tcbSchedContext = some idleScPtr := by
    rw [bootRen0 hL]; rfl
  have h := offAtBootA (σ := w1SA kb ib nc now mt sl) hsc rfl (Nat.le_refl _)
  refine ⟨idleCurAtBootA rfl rfl ht hb rfl ⟨_, _, hsc⟩ rfl, h.1, h.2, ?_⟩
  refine ⟨fun t e => ?_, ⟨_, ht, hb, rfl, by simp [w1SA, bootSA, initASt]⟩⟩
  change SchedulerAction.switchThread (specPtr (bwv RTb)) = .switchThread t at e
  cases e
  have hkt := w1KA_rt (kb := kb) (ib := ib) (nc := nc) (now := now) (mt := mt) (sl := sl)
  have hks := w1KA_sc (kb := kb) (ib := ib) (nc := nc) (now := now) (mt := mt) (sl := sl)
  classical
  unfold schedulable
  apply decide_eq_true
  have ht0 : tcbsOf (w1SA kb ib nc now mt sl) (specPtr (bwv RTb)) = some rootTcbA := by
    show tcbsOfKh (w1KA kb ib nc now mt sl) (specPtr (bwv RTb)) = _
    simp [tcbsOfKh, optMap, tcbOf, hkt]
  have hs0 : scsOf (w1SA kb ib nc now mt sl) (specPtr (bwv SCb)) = some (rootScA now sl) := by
    show scsOfKh (w1KA kb ib nc now mt sl) (specPtr (bwv SCb)) = _
    simp [scsOfKh, optMap, scOf, hks]
  have hr0 : (w1SA kb ib nc now mt sl).releaseQueue = [] := rfl
  simp [optPred, optMapSome, optMap, ht0, hs0, rootTcbA, rootScA, scActive, activeSc, hr0, runnable]

end

end Fl4ProofsA64.P3.Sched
