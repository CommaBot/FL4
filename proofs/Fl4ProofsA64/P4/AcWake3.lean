/-
P4 (DESIGN.md §9), S1, AArch64: **the wake-up, part 3: the state and register writes.** `wakeRegs_ivh`: from a start state
`σ0` in which `d` is blocked on `n` (`t0`), `setThreadState d running` and `asUser d (setRegister badge_register badge)`
are one `tcbNtfnWake` chain from `σ0`'s TCB and keep `SigInv` and `NotQueued`. Tags as in `P4/AcWake`.
-/
import Fl4ProofsA64.P4.AcWake2

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

theorem wakeRegs_ivh (hm : aag.mayEditReadyQueues) (d n : ObjRef) (badge : Badge)
    (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy) (σ0 : State Z) (t0 : Tcb)
    (h0 : σ0.kheap d = some (.tcb t0)) (hb : t0.tcbState = .blockedOnNotification n)
    (hI : SigInv aag S σ0) (hnq : NotQueued S d σ0) :
    IVH aag σ0 (fun σ => Hold aag σ0 σ ∧ σ = σ0)
      ((setThreadState d .running >>= fun _ => asUser d (setRegister badge_register badge)) : SMonad Z Unit)
      (fun _ σ => (SigInv aag S σ ∧ NotQueued S d σ) ∧ ∃ regs, σ.kheap d = some
        (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running })) := by
  have hrecv := recv_edge hI.pas h0 hb
  have hy := (hI.inv0 d t0 h0).1
  unfold setThreadState
  refine IVH.bind (Q' := fun _ σ => (SigInv aag S σ ∧ NotQueued S d σ) ∧
      σ.kheap d = some (.tcb { t0 with tcbState := .running })) ?_ fun _ => ?_
  · refine IVH.bind (Q' := fun _ σ => (SigInv aag S σ ∧ NotQueued S d σ) ∧
        σ.kheap d = some (.tcb { t0 with tcbState := .running })) ?_ fun _ => ?_
    · refine IVH.threadSet_obj hm σ0 _ d (fun σ hs => hs.1) ?_ ?_
      · rintro σ t ⟨hh, hσ⟩ hk
        subst hσ
        rw [h0] at hk
        cases hk
        refine ⟨?_, fun hw => rfl⟩
        rw [h0]
        exact wake_chain hauth hrecv hb t0.tcbArch.tcbContext.userRegs t0.tcbSchedContext t0.tcbFault
          (Or.inl rfl) (Or.inl rfl)
      · rintro σ t ⟨hh, hσ⟩ hk
        subst hσ
        rw [h0] at hk
        cases hk
        refine ⟨?_, by simp⟩
        exact SigInv.of_tcbUpdate hI hnq h0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun x hx => by simp [tcbStToAuth] at hx) hy (by simp)
          (by simp [receiveBlocked])
    · refine IVH.ofFC hm (inferInstance : IsFC _).fc (fun σ hs => hs.1) ?_
      rintro σ x ⟨hh, ⟨hK, hk⟩⟩ hx
      have hf := (inferInstance : IsFC (setThreadStateAct (Z := Z) d)).fc σ x hx
      exact ⟨⟨hK.1.of_frameC hf, hK.2.of_frameC hf⟩, hf.fwd hk (by rintro ⟨a, b, e⟩; cases e)⟩
  · refine IVH.asUser_ctx hm σ0 d (setRegister badge_register badge) (fun σ hs => hs.1) ?_
    rintro σ tcb a uc' ⟨hh, ⟨hK, hk1⟩⟩ hk hmem
    rw [hk1] at hk
    cases hk
    simp only [setRegister, NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    refine ⟨?_, fun hw => rfl, ?_⟩
    · rw [h0]
      exact wake_chain hauth hrecv hb (Function.update t0.tcbArch.tcbContext.userRegs badge_register badge)
        t0.tcbSchedContext t0.tcbFault (Or.inl rfl) (Or.inl rfl)
    · refine ⟨?_, ⟨Function.update t0.tcbArch.tcbContext.userRegs badge_register badge, ?_⟩⟩
      · exact SigInv.of_tcbUpdate hK.1 hK.2 hk1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun x hx => hx) hy (by simp) (fun _ => rfl)
      · show Function.update _ _ _ d = _
        rw [Function.update_self]
        rfl

end

end Fl4ProofsA64.P4
