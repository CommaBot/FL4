/-
P4 (DESIGN.md §9), S3b, AArch64: **the syscall entry before the dispatch**: the `FAULT_IP` write (`faultIP_kept`) and the
budget gate `fl4BudgetOk` (`budgetOk_kept`: the timestamp, S4d's `fl4CheckBudget_iv`, the `restart` write).

No premises. New module.
-/
import Fl4ProofsA64.P4.AcShellS3b
import Fl4ProofsA64.P4.AcVcpuBudget
import Fl4ProofsA64.P4.AcCurKeepS3b
import Fl4ProofsA64.P4.AcFinVcpu
import Fl4ProofsA64.P3.Stage3BudgetFalseA

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

/-- The `FAULT_IP` write of the subject's current thread. -/
theorem faultIP_kept (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    {x : Unit × State Unit} (h : x ∈ ((fl4SyscallFaultIP σ.curThread : SMonad Unit Unit) σ).1) :
    Kept aag σ x.2 := by
  unfold fl4SyscallFaultIP at h
  exact asUser_owned hp hown h

instance ctEndTimeslice (b : Bool) : IsCT (fl4EndTimeslice b : SMonad Unit Unit) :=
  ⟨fun s x hx => (Fl4ProofsA64.P3.fl4EndTimeslice_blA s x hx).ct⟩

/-- `fl4CheckBudget` keeps the current thread. -/
instance ctCheckBudget : IsCT (fl4CheckBudget : SMonad Unit Bool) := by
  unfold fl4CheckBudget fl4ChargeBudget fl4ChargeHead
  infer_instance

theorem timestamp_frameC {x : Unit × State Unit} (h : x ∈ ((fl4UpdateTimestamp : SMonad Unit Unit) σ).1) :
    FrameC σ x.2 ∧ x.2.curThread = σ.curThread := by
  unfold fl4UpdateTimestamp at h
  obtain ⟨⟨now, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨ms, e1, hm⟩ := doMachineOp_mem h1
  have e2 : x = ((), fl4TimestampState now s1) := h2
  have es : s1 = { σ with machineState := ms } := e1
  rw [e2, es]
  exact ⟨⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, fl4ReadRawCounter_keep _ hm, rfl⟩, rfl⟩

/-- **The budget gate.** -/
theorem budgetOk_kept (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ)
    (hown : aag.objAbs σ.curThread = aag.subject) (htc : ∃ tc, σ.kheap σ.curThread = some (.tcb tc))
    (I : IpcInvA σ) (hv : VfhSpecA σ) {x : Bool × State Unit}
    (h : x ∈ ((fl4BudgetOk : SMonad Unit Bool) σ).1) : Kept aag σ x.2 := by
  unfold fl4BudgetOk at h
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem h
  have R1 := fl4UpdateTimestamp_iv aag σ hp _ h1
  obtain ⟨F1, c1⟩ := timestamp_frameC h1
  have B1 : BudP aag s1 := (BudP.ofInv hp hown htc I hv).fck F1 c1
  unfold fl4CheckBudgetRestart at h2
  obtain ⟨⟨res, s2⟩, g1, g2⟩ := bind_mem h2
  have R2 := fl4CheckBudget_iv hm s1 B1 _ g1
  have c2 : s2.curThread = s1.curThread := ctCheckBudget.ct s1 _ g1
  have K : Integrity aag σ s2 := Integrity.trans R1.1 R2.1
  have own2 : aag.objAbs s2.curThread = aag.subject := by rw [c2, c1]; exact hown
  obtain ⟨⟨cur, t2⟩, k1, k2⟩ := bind_mem g2
  have e1 : (cur, t2) = (s2.curThread, s2) := k1
  rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at k2
  obtain ⟨⟨st, t3⟩, k3, k4⟩ := bind_mem k2
  have e3 : t3 = s2 := (roGetThreadState s2.curThread).ro s2 _ k3
  rw [e3] at k4
  obtain ⟨⟨u2, t4⟩, k5, k6⟩ := bind_mem k4
  have e6 : x.2 = t4 := by
    have : x = (res, t4) := k6
    rw [this]
  rw [e6]
  dsimp only [NonDet.when] at k5
  split at k5
  · have W := setState_idle_kept hm R2.2 own2 (Or.inr (Or.inl rfl)) k5
    exact ⟨Integrity.trans K W.1, W.2⟩
  · have : (u2, t4) = ((), s2) := k5
    rw [(Prod.mk.inj this).2]
    exact ⟨K, R2.2⟩

end

end Fl4ProofsA64.P4
