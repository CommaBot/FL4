/-
P3 (AArch64): spec facts of the live Reply path.

* `setThreadState_memA`: every outcome of `set_thread_state t ts` has `t` a TCB in state `ts`.
* `replyUnlinkTcb_memA`, **`replyRemove_inactiveA`**: every outcome of l4v `reply_remove t r`
  ends with `reply_unlink_tcb t r`, so `t` is `Inactive` there.

No named premise.
-/
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.ReplyRemoveKeepA

namespace Fl4ProofsA64.P3.Endp
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Notif

noncomputable section

theorem setThreadState_memA {σ σ1 : State Unit} {t : ObjRef} {ts : ThreadState}
    (h : ((), σ1) ∈ (setThreadState (Z := Unit) t ts σ).1) :
    ∃ y, σ1.kheap t = some (.tcb y) ∧ y.tcbState = ts := by
  unfold setThreadState at h
  obtain ⟨x, hx, h2⟩ := mem_bindA.1 h
  unfold threadSet at hx
  obtain ⟨y, hy, hx2⟩ := mem_bindA.1 hx
  change y ∈ (NonDet.assertOpt (getTcb t σ) σ).1 at hy
  cases hg : getTcb t σ with
  | none => rw [hg] at hy; exact absurd hy (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hy
    obtain rfl : y = (tcb, σ) := hy
    obtain ⟨-, -, e⟩ := setObject_mem hx2
    rw [setThreadStateAct_eq] at h2
    have e1 : σ1 = stsAct x.2 t := congrArg Prod.snd (Set.mem_singleton_iff.mp h2)
    refine ⟨{ tcb with tcbState := ts }, ?_, rfl⟩
    rw [e1, stsAct_kheap, e]
    simp

theorem replyUnlinkTcb_memA {σ σ1 : State Unit} {t r : ObjRef}
    (h : ((), σ1) ∈ (replyUnlinkTcb (Z := Unit) t r σ).1) :
    ∃ y, σ1.kheap t = some (.tcb y) ∧ y.tcbState = .inactive := by
  unfold replyUnlinkTcb at h
  obtain ⟨_, -, h⟩ := mem_bindA.1 h
  obtain ⟨_, -, h⟩ := mem_bindA.1 h
  obtain ⟨_, -, h⟩ := mem_bindA.1 h
  obtain ⟨_, -, h⟩ := mem_bindA.1 h
  obtain ⟨_, -, h⟩ := mem_bindA.1 h
  exact setThreadState_memA h

/-- **Every outcome of `reply_remove t r` has `t` `Inactive`.** -/
theorem replyRemove_inactiveA {σ σ1 : State Unit} {t r : ObjRef}
    (h : replyRemove (Z := Unit) t r σ = ({((), σ1)}, False)) :
    ∃ y, σ1.kheap t = some (.tcb y) ∧ y.tcbState = .inactive := by
  have hm : ((), σ1) ∈ (replyRemove (Z := Unit) t r σ).1 := by rw [h]; exact Set.mem_singleton _
  unfold replyRemove at hm
  obtain ⟨_, -, hm⟩ := mem_bindA.1 hm
  obtain ⟨_, -, hm⟩ := mem_bindA.1 hm
  obtain ⟨⟨o, σ2⟩, -, hm⟩ := mem_bindA.1 hm
  cases o with
  | none =>
    repeat (first | exact replyUnlinkTcb_memA hm | (obtain ⟨_, -, hm⟩ := mem_bindA.1 hm))
  | some p =>
    repeat (first | exact replyUnlinkTcb_memA hm | (obtain ⟨_, -, hm⟩ := mem_bindA.1 hm))

end
end Fl4ProofsA64.P3.Endp
