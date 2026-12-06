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

/-- **[S] entry scope** (S1): no thread has a pending scheduling-context yield (`tcbYieldTo`), and none runs a VCPU
(`runningVM`). Both are properties of the objects of the entry state. They are kept by every step of the entry
(`Inv0.of_frameC`, `Inv0.update_tcb`) until `fl4ActivateThread` / `fl4VcpuCheck` read them; the yield-to completion and
the guest check are the S2 / S4 work. -/
def Inv0 (σ : State Z) : Prop :=
  ∀ p t, σ.kheap p = some (.tcb t) → t.tcbYieldTo = none ∧ t.tcbState ≠ .ext .runningVM

theorem Inv0.of_frameC {σ σ' : State Z} (h : Inv0 σ) (hf : FrameC σ σ') : Inv0 σ' :=
  fun q u hq => h q u (hf.back hq (by rintro ⟨a, b, e⟩; cases e))

theorem Inv0.update_tcb {σ : State Z} (h : Inv0 σ) {p : ObjRef} {t' : Tcb} (hy : t'.tcbYieldTo = none)
    (hs : t'.tcbState ≠ .ext .runningVM) :
    Inv0 { σ with kheap := Function.update σ.kheap p (some (.tcb t')) } := by
  intro q u hq
  by_cases hx : q = p
  · subst hx
    simp only [Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hq
    subst hq
    exact ⟨hy, hs⟩
  · exact h q u (by simpa [Function.update_of_ne hx] using hq)

theorem Inv0.same {σ : State Z} (h : Inv0 σ) {p : ObjRef} {ko : KernelObject} (hk : σ.kheap p = some ko) :
    Inv0 { σ with kheap := Function.update σ.kheap p (some ko) } := by
  have e : Function.update σ.kheap p (some ko) = σ.kheap := Function.update_eq_self_iff.mpr hk.symm
  intro q u hq
  exact h q u (by simpa [e] using hq)

theorem IV.ofFC_inv (hm : aag.mayEditReadyQueues) {α : Type} {m : SMonad Z α} (h : FCOp m) :
    IV aag (fun σ => PasRefined aag σ ∧ Inv0 σ) m (fun _ s => PasRefined aag s ∧ Inv0 s) :=
  fun σ hs x hx => ⟨Integrity.of_frameC (h σ x hx) hm, PasRefined.of_frameC hs.1 (h σ x hx),
    Inv0.of_frameC hs.2 (h σ x hx)⟩

theorem fl4ActivateState_iv (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (ct : ObjRef) :
    IV aag (fun σ => PasRefined aag σ ∧ Inv0 σ) (fl4ActivateState ct : SMonad Z Unit)
      (fun _ s => PasRefined aag s ∧ Inv0 s) := by
  unfold fl4ActivateState
  refine IV.bind (Q' := fun st σ => (PasRefined aag σ ∧ Inv0 σ) ∧ ∃ t, σ.kheap ct = some (.tcb t) ∧ t.tcbState = st)
    ?_ fun st => ?_
  · unfold getThreadState threadGet
    refine IV.bind (Q' := fun tcb σ => (PasRefined aag σ ∧ Inv0 σ) ∧ σ.kheap ct = some (.tcb tcb))
      (IV.getsThe (getTcb ct) fun σ tcb hs h => ⟨hs, getTcb_eq.mp h⟩) fun tcb => ?_
    exact IV.pure _ fun σ hs => ⟨hs.1, tcb, hs.2, rfl⟩
  · cases st
    case restart =>
      refine IV.bind (Q' := fun pc σ => (PasRefined aag σ ∧ Inv0 σ) ∧ ∃ t, σ.kheap ct = some (.tcb t) ∧
          t.tcbState = .restart ∧ pc = t.tcbArch.tcbContext.userRegs faultRegister) ?_ fun pc => ?_
      · refine IV.asUser_ctx hm ct getRestartPC ?_
        rintro σ tcb a uc' ⟨⟨hs, hi⟩, t, hk, hrs⟩ hk' hmem
        rw [hk] at hk'
        cases hk'
        simp only [getRestartPC, getRegister, NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        have e : ({ tcb with tcbArch := archTcbContextSet tcb.tcbArch.tcbContext tcb.tcbArch } : Tcb) = tcb := rfl
        rw [e]
        exact ⟨IntegrityObj.refl _ _, fun _ => rfl, ⟨pasRefined_update_same hs hk, hi.same hk⟩, tcb, by simp, hrs, rfl⟩
      · refine IV.bind (Q' := fun _ σ => (PasRefined aag σ ∧ Inv0 σ) ∧ ∃ t, σ.kheap ct = some (.tcb t) ∧
            t.tcbState = .restart) ?_ fun _ => ?_
        · refine IV.asUser_ctx hm ct (setNextPC pc) ?_
          rintro σ tcb a uc' ⟨⟨hs, hi⟩, t, hk, hrs, hpc⟩ hk' hmem
          rw [hk] at hk'
          cases hk'
          simp only [setNextPC, setRegister, NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          obtain ⟨_, rfl⟩ := hmem
          have e : ({ tcb with tcbArch := archTcbContextSet ⟨tcb.tcbArch.tcbContext.userFpuState,
              Function.update tcb.tcbArch.tcbContext.userRegs .nextIP pc⟩ tcb.tcbArch } : Tcb) =
              { tcb with tcbArch := ipUpdate tcb.tcbArch } := by
            subst hpc; rfl
          rw [e]
          obtain ⟨hy, hv⟩ := hi ct tcb hk
          refine ⟨Relation.ReflTransGen.single (IntegrityAtomic.tcbActivateRegs tcb hrs hact), fun hw => rfl,
            ⟨?_, hi.update_tcb hy (by rw [hrs]; simp)⟩, { tcb with tcbArch := ipUpdate tcb.tcbArch }, by simp, hrs⟩
          exact PasRefined.of_tcbUpdate hs hk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun x hx => hx)
        · unfold setThreadState
          refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ Inv0 σ) ?_ fun _ => IV.ofFC_inv hm (inferInstance : IsFC _).fc
          refine IV.threadSet_obj hm _ ct ?_ ?_
          · rintro σ t ⟨⟨hs, hi⟩, t0, hk, hrs⟩ hk'
            rw [hk] at hk'
            cases hk'
            exact ⟨Relation.ReflTransGen.single (IntegrityAtomic.tcbActivateRun t hrs hact), fun hw => rfl⟩
          · rintro σ t ⟨⟨hs, hi⟩, t0, hk, hrs⟩ hk'
            rw [hk] at hk'
            cases hk'
            obtain ⟨hy, hv⟩ := hi ct t hk
            exact ⟨PasRefined.of_tcbUpdate hs hk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun x hx => by simp [tcbStToAuth] at hx), hi.update_tcb hy (by simp)⟩
    all_goals first
      | exact IV.fail
      | exact IV.pure () (fun σ hs => hs.1)
      | (rename_i x; cases x; exact IV.pure () fun σ hs => hs.1)

end

end Fl4ProofsA64.P4
