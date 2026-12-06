/-
P4 (DESIGN.md §9), S1, AArch64: **`fl4ActivateState` integrity** (`activate_thread` without the yield-to completion):
a running or running-VM thread is left alone; a restarting thread has `NextIP := FaultIP` written and is set running,
two atomic steps (`tcbActivateRegs`, `tcbActivateRun`, both guarded by `mayActivate`); the idle thread is left alone;
every other state fails. Keeps `PasRefined`. Policy flags: `mayEditReadyQueues`, `mayActivate`.
-/
import Fl4ProofsA64.P4.AcActivate

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

instance (t : ObjRef) : IsFC (setThreadStateAct t : SMonad Z Unit) := by fcInst setThreadStateAct

theorem pasRefined_update_same {σ : State Z} (hp : PasRefined aag σ) {p : ObjRef} {ko : KernelObject}
    (hk : σ.kheap p = some ko) :
    PasRefined aag { σ with kheap := Function.update σ.kheap p (some ko) } :=
  PasRefined.of_frame hp (Function.update_eq_self_iff.mpr hk.symm) rfl rfl rfl

theorem fl4ActivateState_iv (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (ct : ObjRef) :
    IV aag (PasRefined aag) (fl4ActivateState ct : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  unfold fl4ActivateState
  refine IV.bind (Q' := fun st σ => PasRefined aag σ ∧ ∃ t, σ.kheap ct = some (.tcb t) ∧ t.tcbState = st) ?_
    fun st => ?_
  · unfold getThreadState threadGet
    refine IV.bind (Q' := fun tcb σ => PasRefined aag σ ∧ σ.kheap ct = some (.tcb tcb))
      (IV.getsThe (getTcb ct) fun σ tcb hs h => ⟨hs, getTcb_eq.mp h⟩) fun tcb => ?_
    exact IV.pure _ fun σ hs => ⟨hs.1, tcb, hs.2, rfl⟩
  · cases st
    case restart =>
      refine IV.bind (Q' := fun pc σ => PasRefined aag σ ∧ ∃ t, σ.kheap ct = some (.tcb t) ∧
          t.tcbState = .restart ∧ pc = t.tcbArch.tcbContext.userRegs faultRegister) ?_ fun pc => ?_
      · refine IV.asUser_ctx hm ct getRestartPC ?_
        rintro σ tcb a uc' ⟨hs, t, hk, hrs⟩ hk' hmem
        rw [hk] at hk'
        cases hk'
        simp only [getRestartPC, getRegister, NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        have e : ({ tcb with tcbArch := archTcbContextSet tcb.tcbArch.tcbContext tcb.tcbArch } : Tcb) = tcb := rfl
        rw [e]
        exact ⟨IntegrityObj.refl _ _, fun _ => rfl, pasRefined_update_same hs hk, tcb, by simp [hk], hrs, rfl⟩
      · refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ ∃ t, σ.kheap ct = some (.tcb t) ∧
            t.tcbState = .restart) ?_ fun _ => ?_
        · refine IV.asUser_ctx hm ct (setNextPC pc) ?_
          rintro σ tcb a uc' ⟨hs, t, hk, hrs, hpc⟩ hk' hmem
          rw [hk] at hk'
          cases hk'
          simp only [setNextPC, setRegister, NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          obtain ⟨_, rfl⟩ := hmem
          have e : ({ tcb with tcbArch := archTcbContextSet ⟨tcb.tcbArch.tcbContext.userFpuState,
              Function.update tcb.tcbArch.tcbContext.userRegs .nextIP pc⟩ tcb.tcbArch } : Tcb) =
              { tcb with tcbArch := ipUpdate tcb.tcbArch } := by
            subst hpc; rfl
          rw [e]
          refine ⟨Relation.ReflTransGen.single (IntegrityAtomic.tcbActivateRegs tcb hrs hact), fun hw => rfl,
            ?_, { tcb with tcbArch := ipUpdate tcb.tcbArch }, by simp, hrs⟩
          exact PasRefined.of_tcbUpdate hs hk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun x hx => hx)
        · unfold setThreadState
          refine IV.bind (Q' := fun _ σ => PasRefined aag σ) ?_ fun _ => IV.ofFC hm (inferInstance : IsFC _).fc
          refine IV.threadSet_obj hm _ ct ?_ ?_
          · rintro σ t ⟨hs, t0, hk, hrs⟩ hk'
            rw [hk] at hk'
            cases hk'
            exact ⟨Relation.ReflTransGen.single (IntegrityAtomic.tcbActivateRun t hrs hact), fun hw => rfl⟩
          · rintro σ t ⟨hs, t0, hk, hrs⟩ hk'
            rw [hk] at hk'
            cases hk'
            exact PasRefined.of_tcbUpdate hs hk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun x hx => by simp [tcbStToAuth] at hx)
    all_goals first
      | exact IV.fail
      | exact IV.pure () (fun σ hs => hs.1)
      | (rename_i x; cases x; exact IV.pure () fun σ hs => hs.1)

end

end Fl4ProofsA64.P4
