/-
P4 (DESIGN.md §9), AcVcpuFinish ③, AArch64: **`fl4FinishAfterSchedule` without `Inv0`** (`fl4FinishAfterSchedule_vm_iv`):
the activation, then the guest check: a current thread of the subject by `VK.check`, any other by `fl4VcpuCheck_vmInt`.
Named premises: `PostSchedVm` at the start state (not yet proved: AcVcpuFinish's line) and `∀ vc, FlushViewOk vc` (E2's).
New module.
-/
import Fl4ProofsA64.P4.AcVcpuFinish5
import Fl4ProofsA64.P4.AcVcpuCheck
import Fl4ProofsA64.P4.AcFinishY

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- The guest check's heap facts. -/
structure VmBase (σ : State Unit) : Prop where
  lr : σ.archState.armGicvcpuNumlistregs ≤ 2 ^ 64
  bound : ∀ p t n y, σ.kheap p = some (.tcb t) → t.tcbBoundNotification = some n →
    σ.kheap n = some (.notification y) → y.ntfnBoundTcb ≠ none
  runVcpu : ∀ p t vc, σ.kheap p = some (.tcb t) → t.tcbExt.tcbRunVcpu = some vc →
    ∃ v, σ.kheap vc = some (.archObj (.vcpu v))

/-- **[J]** At the start `τ` of `fl4FinishAfterSchedule`: if the activation leaves the current thread running a guest, the
invariant `FinK` and `VmBase` hold there. -/
def PostSchedVm (τ : State Unit) : Prop :=
  ∀ x ∈ ((fl4ActivateThread : SMonad Unit Unit) τ).1, ∀ t, x.2.kheap x.2.curThread = some (.tcb t) →
    t.tcbState = .ext .runningVM → FinK x.2 ∧ VmBase x.2

theorem fl4FinishAfterSchedule_vm_iv (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (FV : ∀ vc, FlushViewOk vc) :
    IV aag (fun σ => PasRefined aag σ ∧ PostSchedVm σ) (fl4FinishAfterSchedule : SMonad Unit Unit)
      (fun _ s => PasRefined aag s) := by
  intro σ hs x hx
  unfold fl4FinishAfterSchedule at hx
  obtain ⟨⟨u, s1⟩, h1, g⟩ := bind_mem hx
  obtain ⟨I1, P1, -⟩ := fl4ActivateThread_ivI (aag := aag) hm hact (I := fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) σ ⟨hs.1, trivial⟩ _ h1
  obtain ⟨⟨ct, s2⟩, h2, g2⟩ := bind_mem g
  simp only [NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at h2
  obtain ⟨ect, es⟩ := h2
  rw [ect, es] at g2
  have R : Integrity aag s1 x.2 ∧ PasRefined aag x.2 := by
    have g3 := g2
    unfold fl4VcpuCheck getThreadState at g3
    obtain ⟨⟨st, s3⟩, h3, g4⟩ := bind_mem g3
    obtain ⟨t, hk, e3⟩ := threadGet_memF h3
    obtain ⟨est, es3⟩ := Prod.mk.inj e3
    rw [est, es3] at g4
    by_cases hst : t.tcbState = .ext .runningVM
    · obtain ⟨K, B⟩ := hs.2 _ h1 t hk hst
      by_cases hc : aag.objAbs s1.curThread = aag.subject
      · obtain ⟨I, P, -⟩ := VK.check hc s1 P1 K _ g2
        exact ⟨I, P⟩
      · exact fl4VcpuCheck_vmInt hm hact hc P1 hk K.frame B.lr (fun n y => B.bound _ t n y hk) (fun vc => B.runVcpu _ t vc hk)
          FV g2
    · unfold NonDet.when at g4
      rw [if_neg hst] at g4
      have e : x = ((), s1) := g4
      rw [e]
      exact ⟨Integrity.refl _ _, P1⟩
  exact ⟨I1.trans R.1, R.2⟩

end

end Fl4ProofsA64.P4
