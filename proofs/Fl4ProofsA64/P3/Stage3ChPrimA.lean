/-
P3 (aarch64, A64-P3 Stage-3 integration, line chg): **`ChKA` of the scheduler primitives** the SchedContext / Thread
finalisers use (`setSchedulerAction`, `tcbSchedAction tcbSchedDequeue`, `tcbReleaseRemove`, `reschedule_required`,
`setThreadState .inactive`), and `PreO ChKA`, so that the `PresR` combinators compose them.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3DelFinReplyA
import Fl4ProofsA64.P3.Stage3ChReplyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

instance : PreO ChKA where
  refl σ := ChKA.refl σ
  trans h1 h2 := ChKA.trans h1 h2

theorem chA_ofEq {α : Type} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) : PresR ChKA m :=
  PresR.ofEq' h

theorem cancelIpc_chP (t : ObjRef) : PresR ChKA (cancelIpc (Z := Unit) t) :=
  fun _ r hr => cancelIpc_chA (show ((), r.2) ∈ _ from hr)

theorem setSchedulerAction_chA (a : SchedulerAction) : PresR ChKA (setSchedulerAction (Z := Unit) a) := by
  unfold setSchedulerAction
  exact PresR.modify _ fun σ => ChKA.ofKheap rfl rfl rfl

theorem tcbSchedDequeue_chA (t : ObjRef) : PresR ChKA (tcbSchedAction (Z := Unit) tcbSchedDequeue t) := by
  intro σ r hr
  unfold tcbSchedAction getTcbQueue setTcbQueue at hr
  obtain ⟨d, h1, hr⟩ := mem_bindA.1 hr
  have e1 : σ = d.2 := threadGet_eqPres _ _ σ d h1
  obtain ⟨pr, h2, hr⟩ := mem_bindA.1 hr
  have e2 : d.2 = pr.2 := threadGet_eqPres _ _ d.2 pr h2
  rw [← e2, ← e1] at hr
  obtain ⟨q, hq, hr⟩ := mem_bindA.1 hr
  obtain ⟨q0, hq0, hq⟩ := mem_bindA.1 hq
  obtain rfl : q0 = (σ.readyQueues, σ) := hq0
  obtain rfl : q = (σ.readyQueues d.1 pr.1, σ) := hq
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  obtain rfl : u = (tcbSchedDequeue t (σ.readyQueues d.1 pr.1), σ) := hu
  obtain rfl : r = ((), _) := hr
  exact ChKA.ofKheap rfl rfl rfl

theorem tcbReleaseRemove_chA (t : ObjRef) : PresR ChKA (tcbReleaseRemove (Z := Unit) t) := by
  unfold tcbReleaseRemove setReleaseQueue
  intro σ r hr
  obtain ⟨q, hq, hr⟩ := mem_bindA.1 hr
  obtain rfl : q = (σ.releaseQueue, σ) := hq
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have k : ChKA σ u.2 := by
    unfold NonDet.when at hu
    split at hu
    · obtain rfl : u = ((), _) := hu
      exact ChKA.ofKheap rfl rfl rfl
    · obtain rfl : u = ((), σ) := hu
      exact ChKA.refl σ
  obtain ⟨w, hw, hr⟩ := mem_bindA.1 hr
  obtain rfl : w = (tcbSchedDequeue t σ.releaseQueue, u.2) := hw
  obtain rfl : r = ((), _) := hr
  exact ChKA.trans k (ChKA.ofKheap rfl rfl rfl)

theorem rescheduleRequired_chA : PresR ChKA (rescheduleRequired (Z := Unit)) := by
  intro σ r hr
  obtain ⟨Q, e, -⟩ := rescheduleRequired_shapeA hr
  rw [e]
  exact ChKA.ofKheap rfl rfl rfl

theorem setInactive_chA (t : ObjRef) : PresR ChKA (setThreadState (Z := Unit) t .inactive) := by
  intro σ r hr
  unfold setThreadState at hr
  obtain ⟨a, ha, h2⟩ := mem_bindA.1 hr
  obtain ⟨x, hx, ea⟩ := threadSet_memA _ t ha
  unfold setThreadStateAct at h2
  obtain ⟨c, hc, h2⟩ := mem_bindA.1 h2
  obtain rfl : c = (a.2.curThread, a.2) := hc
  obtain ⟨d, hd, h2⟩ := mem_bindA.1 h2
  obtain rfl : d = (a.2.schedulerAction, a.2) := hd
  obtain ⟨e, he, h2⟩ := mem_bindA.1 h2
  obtain rfl : e = (schedulable t a.2, a.2) := he
  have hk : a.2.kheap = Function.update σ.kheap t (some (.tcb { x with tcbState := .inactive })) := by rw [ea]
  have T : ChKA σ a.2 := by
    refine ⟨by rw [ea], by rw [ea], fun p x' hx' => ?_, fun y' n o hy ho => ?_⟩
    · rw [hk] at hx'
      by_cases e : p = t
      · subst e
        rw [Function.update_self] at hx'
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
        exact ⟨x, hx, fun c => by simp [inClassRSc, runnable] at c, fun q => by simp [ipcQueuedThreadState] at q⟩
      · rw [Function.update_of_ne e] at hx'
        exact ⟨x', hx', id, id⟩
    · rw [hk] at hy
      by_cases e : σ.curSc = t
      · rw [e, Function.update_self] at hy; cases hy
      · rw [Function.update_of_ne e] at hy
        exact Or.inl ⟨y', n, hy, ho⟩
  unfold NonDet.when at h2
  split at h2
  · unfold setSchedulerAction at h2
    obtain rfl : r = ((), _) := h2
    exact ChKA.trans T (ChKA.ofKheap rfl rfl rfl)
  · obtain rfl : r = ((), a.2) := h2
    exact T

end

end Fl4ProofsA64.P3.Sched
