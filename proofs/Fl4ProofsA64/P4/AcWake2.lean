/-
P4 (DESIGN.md §9), S1, AArch64: **the wake-up, part 2: `SigInv` across a TCB update, and the state / registers
sequence.** `SigInv.of_tcbUpdate`, `SigInv.of_frameC`, `wakeRegs_ivh`. Tags as in `P4/AcWake`.
-/
import Fl4ProofsA64.P4.AcWake

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem NotQueued.of_frameC {d : ObjRef} {σ σ' : State Z} (h : NotQueued d σ) (hf : FrameC σ σ') : NotQueued d σ' := by
  intro m y q2 hm hy
  exact h m y q2 (hf.back hm (by rintro ⟨a, b, e⟩; cases e)) hy

theorem SigInv.of_frameC {σ σ' : State Z} (hI : SigInv aag σ) (hf : FrameC σ σ') : SigInv aag σ' where
  pas := PasRefined.of_frameC hI.pas hf
  qb := fun m y q2 hm hy t ht => by
    obtain ⟨tc, htc, hts⟩ := hI.qb m y q2 (hf.back hm (by rintro ⟨a, b, e⟩; cases e)) hy t ht
    exact ⟨tc, hf.fwd htc (by rintro ⟨a, b, e⟩; cases e), hts⟩
  inv0 := Inv0.of_frameC hI.inv0 hf
  nrb := fun m y tp tc hm hb ht =>
    hI.nrb m y tp tc (hf.back hm (by rintro ⟨a, b, e⟩; cases e)) hb (hf.back ht (by rintro ⟨a, b, e⟩; cases e))

/-- A TCB update at a thread no waiting notification queues keeps `SigInv` and `NotQueued`. -/
theorem SigInv.of_tcbUpdate {σ σ' : State Z} {d : ObjRef} {t t' : Tcb} (hI : SigInv aag σ) (hnq : NotQueued d σ)
    (hold : σ.kheap d = some (.tcb t)) (hk : σ'.kheap = Function.update σ.kheap d (some (.tcb t')))
    (hcdt : σ'.cdt = σ.cdt) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (harch : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hcaps : capOf (.tcb t') = capOf (.tcb t)) (hbound : t'.tcbBoundNotification = t.tcbBoundNotification)
    (hvcpu : t'.tcbArch.tcbVcpu = t.tcbArch.tcbVcpu) (hrun : t'.tcbExt.tcbRunVcpu = t.tcbExt.tcbRunVcpu)
    (hsc : t'.tcbSchedContext = t.tcbSchedContext) (hdom : t'.tcbDomain = t.tcbDomain)
    (hst : ∀ x ∈ tcbStToAuth t'.tcbState, x ∈ tcbStToAuth t.tcbState) (hy : t'.tcbYieldTo = none)
    (hv : t'.tcbState ≠ .ext .runningVM) (hrb : receiveBlocked t'.tcbState = true → t'.tcbState = t.tcbState) :
    SigInv aag σ' ∧ NotQueued d σ' := by
  have nt : ∀ v ko, σ'.kheap v = some ko → (∀ t2, ko ≠ .tcb t2) → σ.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = d
    · subst hx; rw [hk, Function.update_self] at hv; cases hv; exact absurd rfl (hn _)
    · rw [hk, Function.update_of_ne hx] at hv; exact hv
  refine ⟨⟨PasRefined.of_tcbUpdate hI.pas hold hk hcdt hirq harch hcaps hbound hvcpu hrun hsc hdom hst, ?_, ?_, ?_⟩, ?_⟩
  · intro m y q2 hm hy2 t2 ht2
    have hm' := nt m _ hm (by simp)
    obtain ⟨tc, htc, hts⟩ := hI.qb m y q2 hm' hy2 t2 ht2
    have hne : t2 ≠ d := fun e => hnq m y q2 hm' hy2 (e ▸ ht2)
    exact ⟨tc, by rw [hk, Function.update_of_ne hne]; exact htc, hts⟩
  · intro q u hq
    by_cases hx : q = d
    · subst hx
      rw [hk, Function.update_self] at hq
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hq
      subst hq
      exact ⟨hy, hv⟩
    · rw [hk, Function.update_of_ne hx] at hq
      exact hI.inv0 q u hq
  · intro m y tp tc hm hb ht
    have hm' := nt m _ hm (by simp)
    by_cases hx : tp = d
    · subst hx
      rw [hk, Function.update_self] at ht
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at ht
      subst ht
      cases hc : receiveBlocked t'.tcbState with
      | false => rfl
      | true =>
        rw [← hc, hrb hc]
        exact hI.nrb m y tp t hm' hb hold
    · rw [hk, Function.update_of_ne hx] at ht
      exact hI.nrb m y tp tc hm' hb ht
  · intro m y q2 hm hy2
    exact hnq m y q2 (nt m _ hm (by simp)) hy2

end

end Fl4ProofsA64.P4
