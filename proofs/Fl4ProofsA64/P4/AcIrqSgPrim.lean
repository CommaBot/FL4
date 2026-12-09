/-
P4 (DESIGN.md §9), S1/S2f, AArch64: **the primitives of the fault IPC are `SgOp` steps** (`P4/AcIrqSgOp`). A write to a TCB
that keeps its bound notification and its cap slots, at one of the two exempt threads or keeping the state; a write to
a Reply / scheduling-context / endpoint object (no cap slots, not a notification); the frame steps. Then the compound
steps `replyUnlinkTcb`, `replyUnlinkSc`, `schedContextDonate`, `bindScReply`, `replyPush`, `tcbEpDequeue`, `tcbEpAppend`,
`sendIpcBlocked`, copied from the `TkOp` tower of `P4/AcIpcTmoKeep`. No [J]/[P]/[W]/[S] premises.
-/
import Fl4ProofsA64.P4.AcIrqSgOp
import Fl4ProofsA64.P4.AcFinInvIpc
import Fl4ProofsA64.P4.AcIpcBlock

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {σ σ' : State Z} {a b : ObjRef}

/-- A TCB write keeping the bound notification and the cap slots, at an exempt thread or keeping the state. -/
theorem SgKeep.of_upd_tcb {q : ObjRef} {t0 t1 : Tcb} (hk : σ.kheap q = some (.tcb t0))
    (hk' : σ'.kheap = Function.update σ.kheap q (some (.tcb t1))) (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (ha : σ'.archState = σ.archState)
    (hc : capOf (.tcb t1) = capOf (.tcb t0)) (hb : SgSame t0 t1)
    (hs : q = a ∨ q = b ∨ t1.tcbState = t0.tcbState) : SgKeep a b σ σ' where
  ntfn p y := by
    by_cases e : p = q
    · subst e; rw [hk', Function.update_self, hk]; simp
    · rw [hk', Function.update_of_ne e]
  caps := capsOfState_update_same hk hk' hc
  irqNode := hi
  arch := ha
  tcbF t x hx := by
    by_cases e : t = q
    · subst e
      rw [hk] at hx; cases hx
      refine ⟨t1, by rw [hk', Function.update_self], hb, fun ha hb' => ?_⟩
      rcases hs with h | h | h
      · exact absurd h ha
      · exact absurd h hb'
      · exact h
    · exact ⟨x, by rw [hk', Function.update_of_ne e]; exact hx, rfl, fun _ _ => rfl⟩
  tcbB t x' hx := by
    by_cases e : t = q
    · subst e
      rw [hk', Function.update_self] at hx; cases hx
      exact ⟨t0, hk, hb⟩
    · exact ⟨x', by rwa [hk', Function.update_of_ne e] at hx, rfl⟩

/-- A write of a non-TCB, non-notification object with another such, with the same cap slots. -/
theorem SgKeep.of_upd_obj {q : ObjRef} {old new : KernelObject} (hk : σ.kheap q = some old)
    (hk' : σ'.kheap = Function.update σ.kheap q (some new)) (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (ha : σ'.archState = σ.archState)
    (h1 : ∀ t, old ≠ .tcb t) (h2 : ∀ y, old ≠ .notification y) (h3 : ∀ t, new ≠ .tcb t)
    (h4 : ∀ y, new ≠ .notification y) (hc : capOf new = capOf old) : SgKeep a b σ σ' where
  ntfn p y := by
    by_cases e : p = q
    · subst e
      rw [hk', Function.update_self, hk]
      exact ⟨fun h => absurd (Option.some.inj h) (h4 y), fun h => absurd (Option.some.inj h) (h2 y)⟩
    · rw [hk', Function.update_of_ne e]
  caps := capsOfState_update_same hk hk' hc
  irqNode := hi
  arch := ha
  tcbF t x hx := by
    by_cases e : t = q
    · subst e; rw [hk] at hx; exact absurd (Option.some.inj hx) (h1 x)
    · exact ⟨x, by rw [hk', Function.update_of_ne e]; exact hx, rfl, fun _ _ => rfl⟩
  tcbB t x' hx := by
    by_cases e : t = q
    · subst e; rw [hk', Function.update_self] at hx; exact absurd (Option.some.inj hx) (h3 x')
    · exact ⟨x', by rwa [hk', Function.update_of_ne e] at hx, rfl⟩

theorem sgOp_threadSet (f : Tcb → Tcb) (t : ObjRef)
    (hf : ∀ tc, capOf (.tcb (f tc)) = capOf (.tcb tc) ∧ SgSame tc (f tc) ∧
      (t = a ∨ t = b ∨ (f tc).tcbState = tc.tcbState)) : SgOp a b (threadSet f t : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨t', hk, e⟩ := threadSet_memT hx
  rw [e]
  exact SgKeep.of_upd_tcb hk rfl rfl rfl (hf t').1 (hf t').2.1 (hf t').2.2

theorem sgOp_setThreadState (t : ObjRef) (st : ThreadState) (h : t = a ∨ t = b) :
    SgOp a b (setThreadState t st : SMonad Z Unit) := by
  unfold setThreadState
  exact SgOp.bind (sgOp_threadSet _ _ fun _ => ⟨rfl, rfl, h.imp id Or.inl⟩) fun _ => SgOp.of_fc

theorem sgOp_setReplyObjRef (u : (Option ObjRef → Option ObjRef) → Reply → Reply) (r : ObjRef) (new : Option ObjRef) :
    SgOp a b (setReplyObjRef u r new : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨n, hk, e⟩ := setReplyRef_mem u hx
  rw [e]
  exact SgKeep.of_upd_obj hk rfl rfl rfl (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e) rfl

theorem sgOp_updateSchedContext (q : ObjRef) (f : SchedContext → SchedContext) :
    SgOp a b (updateSchedContext q f : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨s, n, hk, e⟩ := updateSchedContext_mem hx
  rw [e]
  exact SgKeep.of_upd_obj hk rfl rfl rfl (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e) rfl

theorem sgOp_getReply (r : ObjRef) : SgOp a b (getReply r : SMonad Z Reply) := fun σ x hx => by
  rw [(getSimpleKo_reply hx).2]
  exact SgKeep.refl _ _ _

theorem sgOp_liftSc {γ : Type} (f : SchedContext → γ) (p : ObjRef) :
    SgOp a b (NonDet.liftM f (getSchedContext p) : SMonad Z γ) := by
  unfold NonDet.liftM
  exact SgOp.bind SgOp.of_ro fun _ => SgOp.pure _

theorem sgOp_setEndpoint (p : ObjRef) (e : Endpoint) : SgOp a b (setEndpoint p e : SMonad Unit Unit) := fun σ x hx => by
  obtain ⟨old, hk, e⟩ := setEndpoint_mem hx
  rw [e]
  exact SgKeep.of_upd_obj hk rfl rfl rfl (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e) rfl

theorem sgOp_replyUnlinkTcb (t r : ObjRef) (h : t = a ∨ t = b) : SgOp a b (replyUnlinkTcb t r : SMonad Z Unit) := by
  unfold replyUnlinkTcb
  exact SgOp.bind (sgOp_getReply _) fun _ => SgOp.bind SgOp.of_ro fun _ => SgOp.bind SgOp.of_fc fun _ =>
    SgOp.bind SgOp.of_ro fun _ => SgOp.bind (sgOp_setReplyObjRef _ _ _) fun _ => sgOp_setThreadState _ _ h

theorem sgOp_replyUnlinkSc (sc r : ObjRef) : SgOp a b (replyUnlinkSc sc r : SMonad Z Unit) := by
  unfold replyUnlinkSc
  refine SgOp.bind (sgOp_liftSc (Z := Z) _ _) fun scReplies => ?_
  refine SgOp.bind (sgOp_getReply _) fun reply => ?_
  refine SgOp.ite ?_ ?_
  · refine SgOp.bind SgOp.of_ro fun _ => SgOp.bind (sgOp_updateSchedContext _ _) fun _ => ?_
    dsimp only
    cases scReplies.tail with
    | nil => exact sgOp_setReplyObjRef _ _ _
    | cons r' _ => exact SgOp.bind (sgOp_setReplyObjRef _ _ _) fun _ => sgOp_setReplyObjRef _ _ _
  · exact SgOp.bind SgOp.of_ro fun _ => sgOp_updateSchedContext _ _

theorem sgOp_schedContextDonate (sc t : ObjRef) : SgOp a b (schedContextDonate sc t : SMonad Z Unit) := by
  unfold schedContextDonate
  refine SgOp.bind SgOp.of_ro fun fromOpt => ?_
  refine SgOp.bind (SgOp.when ?_) fun _ => SgOp.bind (sgOp_updateSchedContext _ _) fun _ =>
    sgOp_threadSet _ _ fun _ => ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩
  exact SgOp.bind SgOp.of_ro fun _ => SgOp.bind SgOp.of_fc fun _ => SgOp.bind SgOp.of_fc fun _ =>
    SgOp.bind (sgOp_threadSet _ _ fun _ => ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩) fun _ => SgOp.of_fc

theorem sgOp_bindScReply (sc r : ObjRef) : SgOp a b (bindScReply sc r : SMonad Z Unit) := by
  unfold bindScReply
  refine SgOp.bind (sgOp_liftSc (Z := Z) _ _) fun scReplies => ?_
  cases scReplies with
  | nil => dsimp only; exact SgOp.bind (sgOp_updateSchedContext _ _) fun _ => sgOp_setReplyObjRef _ _ _
  | cons r' _ =>
    dsimp only
    exact SgOp.bind (sgOp_setReplyObjRef _ _ _) fun _ =>
      SgOp.bind (sgOp_updateSchedContext _ _) fun _ => sgOp_setReplyObjRef _ _ _

theorem sgOp_replyPush (caller callee r : ObjRef) (canDonate : Bool) (h : caller = a ∨ caller = b) :
    SgOp a b (replyPush caller callee r canDonate : SMonad Z Unit) := by
  unfold replyPush
  exact SgOp.bind SgOp.of_fc fun _ => SgOp.bind SgOp.of_fc fun _ => SgOp.bind (sgOp_setReplyObjRef _ _ _) fun _ =>
    SgOp.bind (sgOp_setThreadState _ _ h) fun _ => SgOp.when (SgOp.bind (sgOp_bindScReply _ _) fun _ =>
      sgOp_schedContextDonate _ _)

theorem sgOp_tcbEpDequeue (t p : ObjRef) : SgOp a b (tcbEpDequeue t p : SMonad Unit Unit) := by
  unfold tcbEpDequeue
  exact SgOp.bind SgOp.of_fc fun _ => SgOp.bind SgOp.of_ro fun _ => SgOp.bind SgOp.of_ro fun _ =>
    SgOp.bind SgOp.of_ro fun _ => SgOp.bind SgOp.of_ro fun _ => sgOp_setEndpoint _ _

theorem sgOp_tcbEpAppend (t p : ObjRef) (isRecv : Bool) : SgOp a b (tcbEpAppend t p isRecv : SMonad Unit Unit) := by
  unfold tcbEpAppend
  exact SgOp.bind SgOp.of_fc fun _ => SgOp.bind SgOp.of_ro fun _ => SgOp.bind SgOp.of_fc fun _ => sgOp_setEndpoint _ _

theorem sgOp_sendIpcBlocked (t p : ObjRef) (badge : Badge) (g gr c : Bool) (h : t = a ∨ t = b) :
    SgOp a b (sendIpcBlocked t p badge g gr c : SMonad Unit Unit) := by
  unfold sendIpcBlocked
  exact SgOp.bind (sgOp_setThreadState _ _ h) fun _ => sgOp_tcbEpAppend _ _ _

end

end Fl4ProofsA64.P4
