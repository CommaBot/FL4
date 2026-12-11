/-
P4 (DESIGN.md §9), S1, AArch64: **`activate_thread` integrity.** `IV.asUser_ctx`: `asUser` is a read of the TCB
and one `setObject` of the same TCB with a new register context. `fl4ActivateState_iv`: activating a thread (running or
running-VM: nothing; restart: `NextIP := FaultIP`, then `running`) is a chain of the atomic steps `tcbActivateRegs`,
`tcbActivateRun` (guarded by `mayActivate`) and keeps `PasRefined`. Tags: premises `mayEditReadyQueues`, `mayActivate`
(policy flags). The yield-to completion of `fl4ActivateThread` is [S]-excluded (`P4/AcIrqTop`).
-/
import Fl4ProofsA64.P4.AcTcbUpd

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `asUser`: one `setObject` of the TCB with the register context `f` leaves. -/
theorem IV.asUser_ctx (hm : aag.mayEditReadyQueues) (t : ObjRef) {α : Type} (f : UserMonad α)
    {P : State Z → Prop} {Q : α → State Z → Prop}
    (hstep : ∀ σ tcb a uc', P σ → σ.kheap t = some (.tcb tcb) → (a, uc') ∈ (f tcb.tcbArch.tcbContext).1 →
      IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs t)) (some (.tcb tcb))
        (some (.tcb { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })) ∧
      (∀ hw, objFpu hw (.tcb tcb) = objFpu hw (.tcb { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })) ∧
      Q a { σ with kheap := Function.update σ.kheap t (some (.tcb { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })) }) :
    IV aag P (asUser t f : SMonad Z α) Q := by
  unfold asUser
  refine IV.bind (Q' := fun tcb σ => P σ ∧ σ.kheap t = some (.tcb tcb))
    (IV.getsThe (getTcb t) fun σ tcb hs h => ⟨hs, getTcb_eq.mp h⟩) fun tcb => ?_
  refine IV.bind (Q' := fun uc σ => P σ ∧ σ.kheap t = some (.tcb tcb) ∧ uc = archTcbContextGet tcb.tcbArch)
    (IV.pure _ fun σ hs => ⟨hs.1, hs.2, rfl⟩) fun uc => ?_
  refine IV.bind (Q' := fun p σ => P σ ∧ σ.kheap t = some (.tcb tcb) ∧ uc = archTcbContextGet tcb.tcbArch ∧
      p ∈ (f uc).1) (IV.selectF _ fun p hp σ hs => ⟨hs.1, hs.2.1, hs.2.2, hp⟩) fun p => ?_
  obtain ⟨a, uc'⟩ := p
  refine IV.bind (Q' := fun nt σ => P σ ∧ σ.kheap t = some (.tcb tcb) ∧
      nt = { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch } ∧ (a, uc') ∈ (f uc).1 ∧
      uc = archTcbContextGet tcb.tcbArch) (IV.pure _ fun σ hs => ⟨hs.1, hs.2.1, rfl, hs.2.2.2, hs.2.2.1⟩) fun nt => ?_
  refine IV.bind (Q' := fun _ σ => Q a σ) ?_ fun _ => IV.pure a fun σ hs => hs
  refine IV.setObject_rule hm t _ (fun σ hs => ?_) fun σ hs => ?_
  · obtain ⟨hP, hk, rfl, hmem, hu⟩ := hs
    subst hu
    obtain ⟨hi, hf, _⟩ := hstep σ tcb a uc' hP hk hmem
    exact ⟨_, hk, trivial, trivial, hf, hi⟩
  · obtain ⟨hP, hk, rfl, hmem, hu⟩ := hs
    subst hu
    exact (hstep σ tcb a uc' hP hk hmem).2.2

end

end Fl4ProofsA64.P4
