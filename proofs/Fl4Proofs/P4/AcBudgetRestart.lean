/-
P4 (DESIGN.md §9), X2 W4, x86: **the budget gate of the fault entries** (`checkBudgetRestart`, `Fl4Spec/Ipc.lean`) with the budget sufficient
([S] `BudgetSuff`): `checkBudget` then reads only (`checkBudget_suff_state`), and `checkBudgetRestart` either returns `true` with the state
unchanged, or `false` after writing `restart` to the current thread, which the subject owns (`setThreadState_own_iv`). So the gate keeps
`Integrity` and `PasRefined`, and a `true` outcome is the state it started from (`checkBudgetRestart_spec`). Premises: policy flag
`mayEditReadyQueues`; [S] `BudgetSuff` at the state; the current thread is the subject's.
-/
import Fl4Proofs.P4.AcReplyKernelS3b
import Fl4Proofs.P4.AcIrqTop

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

theorem checkBudget_suff_state (hS : BudgetSuff σ) : ∀ x ∈ ((checkBudget : SMonad Unit Bool) σ).1, x.2 = σ := by
  intro x hx
  unfold checkBudget at hx
  obtain ⟨⟨c, s1⟩, h1, h⟩ := bind_mem hx
  have e1 : (c, s1) = (σ.curSc, σ) := h1
  obtain ⟨ec, es1⟩ := Prod.mk.inj e1
  rw [ec, es1] at h
  obtain ⟨⟨k, s2⟩, h2, h⟩ := bind_mem h
  have e2 : (k, s2) = (σ.consumedTime, σ) := h2
  obtain ⟨ek, es2⟩ := Prod.mk.inj e2
  rw [ek, es2] at h
  obtain ⟨⟨suf, s3⟩, h3, h⟩ := bind_mem h
  have hs : suf = true := hS (suf, s3) h3
  have es3 : s3 = σ := (getsThe_mem' h3).2
  rw [es3, hs] at h
  dsimp only at h
  rw [if_pos rfl] at h
  obtain ⟨⟨d, s4⟩, h4, h5⟩ := bind_mem h
  have e4 : (d, s4) = (isCurDomainExpired σ, σ) := h4
  have es4 : s4 = σ := (Prod.mk.inj e4).2
  have e5 : x = (!d, s4) := pure_mem h5
  rw [e5]
  exact es4

theorem checkBudgetRestart_spec (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (hS : BudgetSuff σ)
    (hown : aag.objAbs σ.curThread = aag.subject) :
    ∀ x ∈ ((checkBudgetRestart : SMonad Unit Bool) σ).1,
      Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ (x.1 = true → x.2 = σ) := by
  intro x hx
  unfold checkBudgetRestart at hx
  obtain ⟨⟨b, s1⟩, h1, h⟩ := bind_mem hx
  have es1 : s1 = σ := checkBudget_suff_state hS (b, s1) h1
  rw [es1] at h
  obtain ⟨⟨cur, s2⟩, h2, h⟩ := bind_mem h
  have e2 : (cur, s2) = (σ.curThread, σ) := h2
  obtain ⟨ec, es2⟩ := Prod.mk.inj e2
  rw [ec, es2] at h
  obtain ⟨⟨st, s3⟩, h3, h⟩ := bind_mem h
  have es3 : s3 = σ := (inferInstance : IsRO (getThreadState σ.curThread : SMonad Unit ThreadState)).ro σ _ h3
  rw [es3] at h
  obtain ⟨⟨u, s4⟩, h4, h5⟩ := bind_mem h
  have ex : x = (b, s4) := pure_mem h5
  unfold NonDet.when at h4
  split at h4
  · rename_i hc
    have R := setThreadState_own_iv hm σ.curThread .restart hown (fun x hx => by simp [tcbStToAuth] at hx)
      (fun _ => True) (fun _ _ _ _ _ e => by cases e) σ ⟨hp, trivial⟩ (u, s4) h4
    rw [ex]
    exact ⟨R.1, R.2.1, fun e => absurd e hc.1⟩
  · have e : (u, s4) = ((), σ) := h4
    have es4 : s4 = σ := (Prod.mk.inj e).2
    rw [ex, es4]
    exact ⟨Integrity.refl _ _, hp, fun _ => rfl⟩

end

end Fl4Proofs.P4
