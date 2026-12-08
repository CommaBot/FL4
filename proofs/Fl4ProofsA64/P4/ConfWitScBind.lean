/-
P4 (DESIGN.md §9), confidentiality **C9-SC W2, `ConfWitScBind`**: a concrete witness of the `bind` (thread) arm of `invokeSchedContext`.

The entry states are `wmU o` / `wmU o'` (`ConfWitScMore`: `yS false` after unbinding `2` from `9`, so neither is bound); the runs differ only in the hidden notification `3`. `2` is runnable and `9` has a ready,
sufficient refill, so the arm enqueues `2` and requests a reschedule. `PasRefined` of the entry states is inherited from `yS false` through `schedContextUnbindTcb_step`, run under the same policy with the
ready-queue flag set (`pas_rqFlag`: `PasRefined` does not depend on it). `PolicyWfNI`, the arm preconditions, both outcomes, related and different. Not covered: the notification arm. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitScMore
import Fl4ProofsA64.P4.AcScInv

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section

theorem pas_rqFlag {L : Type} {aag : PASA L} {σ : State DetExt} (b : Prop) (h : PasRefined aag σ) : PasRefined { aag with mayEditReadyQueues := b } σ where
  wf := h.wf
  irqMap := h.irqMap
  domMap := h.domMap
  objs := h.objs
  asids l a l' h' := h.asids l a l' (by
    cases h' with
    | asid p c s h1 h2 => exact .asid p c s h1 h2
    | pool s p h1 h2 => exact .pool s p h1 h2
    | lookup s p r h1 h2 => exact .lookup s p r h1 h2)
  irqs l a l' h' := h.irqs l a l' (by
    cases h' with
    | controlled p c i h1 h2 => exact .controlled p c i h1 h2)
  replyCapLabel := h.replyCapLabel
  recvReplyLabel := h.recvReplyLabel
  replyGrantLabel := h.replyGrantLabel

/-- The thread `2` and the context `9` after the unbind. -/
def wbX : Tcb := { y2 with tcbSchedContext := none }
def wbC : SchedContext := scTcbUpdate (fun _ => none) (y9 false)

theorem wb_shape (o : Notification) : wmU o = updK (updK (relDeq (rqMap (yS false o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)) 2
    (if (yS false o).releaseQueue ≠ [] ∧ the (yS false o).releaseQueue.head? = 2 then true else (yS false o).reprogramTimer)) 2 (.tcb wbX)) 9 (.schedContext wbC 0) := by
  unfold wmU scuStep donMid
  rw [if_neg (show ¬ (2 : ObjRef) = (yS false o).curThread by show (2 : ObjRef) ≠ 1; decide)]
  rfl

theorem wb_k2 (o : Notification) : (wmU o).kheap 2 = some (.tcb wbX) := by
  rw [wb_shape, updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_self]

theorem wb_ns (o : Notification) : NoSwitch (wmU o) := fun p h => by
  have e : (wmU o).schedulerAction = .resumeCurThread := by rw [wb_shape]; rfl
  rw [e] at h; cases h

theorem wb_refined (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (wmU o) := by
  have mem : ((), wmU o) ∈ ((schedContextUnbindTcb 9 : SMonad DetExt Unit) (yS false o)).1 := by rw [wm_tcb]; exact Set.mem_singleton _
  exact pas_rqFlag wAagS.mayEditReadyQueues (schedContextUnbindTcb_step (aag := { wAagS with mayEditReadyQueues := True }) trivial
    (pas_rqFlag True (y_refined false o ho)) (y_lo (Or.inr (Or.inr (Or.inr rfl)))) mem).2.1

theorem wb_pre (o : Notification) : ScbPre 9 2 (wmU o) := by
  have t : (wmU o).curTime = 10 := by rw [wb_shape]; rfl
  exact ⟨wbX, wbC, 0, wb_k2 o, wm_k9 o, rfl, rfl, by simp [wbC, scTcbUpdate, y9, scT], by rw [t]; unfold refillHd; simp [wbC, scTcbUpdate, y9, scT, the, refillReady'],
    y_suff rfl, wb_ns o⟩

/-- The state after binding. -/
def wbB (o : Notification) : State DetExt := scbStep (wmU o) 9 2 wbC 0 wbX

theorem wb_run (o : Notification) : (([] : List Data), wbB o) ∈ ((invokeSchedContext (.invokeSchedContextBind 9 (.threadCap 2)) : SMonad DetExt (List Data)) (wmU o)).1 := by
  have eq : (schedContextBindTcb (Z := DetExt) 9 2) (wmU o) = ({((), wbB o)}, False) := by
    obtain ⟨x, c, n, hk, hsc, hxs, hspor, hne, h1, h2, hq⟩ := wb_pre o
    rw [wb_k2] at hk
    have hc := hsc; rw [show (wmU o).kheap 9 = some (.schedContext wbC 0) from wm_k9 o] at hc
    cases hk; cases hc
    exact schedContextBindTcb_eq (wb_k2 o) (wm_k9 o) hxs hspor hne h1 h2 hq
  show _ ∈ ((schedContextBindTcb 9 2 >>= fun _ => pure [] : SMonad DetExt (List Data)) (wmU o)).1
  rw [nd_bind_one eq]; exact Set.mem_singleton _

theorem wb_k3 (o : Notification) : (wbB o).kheap 3 = some (.notification o) := by
  have m : (scbMid (wmU o) 9 2 wbC 0 wbX).kheap 3 = some (.notification o) := by
    unfold scbMid
    rw [updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide)]; exact wm_k3 o
  unfold wbB scbStep
  split_ifs <;> exact m

theorem wb_resched (o : Notification) : (wbB o).schedulerAction = .chooseNewThread := by
  have hS : schedulable 2 (scbMid (wmU o) 9 2 wbC 0 wbX) = true := by
    rw [schedulable_bind (by decide)]
    refine ⟨rfl, by unfold scActive wbC; decide, ?_⟩
    rw [wb_shape]
    intro h
    change (2 : ObjRef) ∈ tcbSchedDequeue 2 [] at h
    simp [tcbSchedDequeue] at h
  unfold wbB scbStep
  rw [if_pos hS]; rfl

/-- **`bind` (thread arm), witnessed.** -/
theorem scBind_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (wmU o) ∧ PasRefined wAagS (wmU o') ∧ wmU o ≠ wmU o' ∧ ScbPre 9 2 (wmU o) ∧ ScbPre 9 2 (wmU o') ∧
    ∃ x y : List Data × State DetExt, x ∈ ((invokeSchedContext (.invokeSchedContextBind 9 (.threadCap 2)) : SMonad DetExt (List Data)) (wmU o)).1 ∧
      y ∈ ((invokeSchedContext (.invokeSchedContextBind 9 (.threadCap 2)) : SMonad DetExt (List Data)) (wmU o')).1 ∧
      x.2.schedulerAction = .chooseNewThread ∧ x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have h2 : wAagS.canRead 2 := y_read (Or.inr (Or.inl rfl))
  have h9 : wAagS.canRead 9 := y_read (Or.inr (Or.inr (Or.inr rfl)))
  have mem : ∀ o, ((), wmU o) ∈ ((schedContextUnbindTcb 9 : SMonad DetExt Unit) (yS false o)).1 := fun o => by rw [wm_tcb]; exact Set.mem_singleton _
  have P := schedContextUnbindTcb_rr wAagS ExL.lo (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 (scp := 9) h9 (wm_scu o) (wm_scu o') (mem o) (mem o')
  have r := invokeSchedContext_rr3 wAagS ExL.lo P.1 P.2 (.invokeSchedContextBind 9 (.threadCap 2)) ⟨h2, h9, wb_pre o⟩ ⟨h2, h9, wb_pre o'⟩ (wb_run o) (wb_run o')
  refine ⟨wAagS_wfNI, wb_refined o ho, wb_refined o' ho', wm_differ hne, wb_pre o, wb_pre o', _, _, wb_run o, wb_run o', wb_resched o, r.1, r.2.1, r.2.2, fun h => hne ?_⟩
  have e : (wbB o).kheap 3 = (wbB o').kheap 3 := congrArg (fun σ : State DetExt => σ.kheap 3) h
  rw [wb_k3, wb_k3] at e; cases e; rfl


end
end Fl4ProofsA64.P4
