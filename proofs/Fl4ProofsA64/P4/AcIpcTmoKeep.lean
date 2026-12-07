/-
P4 (DESIGN.md §9), S3a-T, AArch64: **the Reply prefix leaves endpoint objects alone** (`EpIff`). The timeout fault of a
replied-to thread is sent at the end of `fl4DoReplyTransfer`, after `replyRemove`, the message transfer, and the
caller's state change; whether the thread's handler endpoint then has a waiting receiver is a fact about that later
state, and it is read off the entry state through `EpIff σ σ1` (`σ.kheap q` is an endpoint `e` iff `σ1.kheap q` is).

`EpOp m` (every outcome of `m` is an `EpIff` step) is closed under bind, `when`, and the primitive writes (a thread,
Reply object or scheduling-context write never touches an endpoint). No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcTmo

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {σ σ' σ'' : State Z}

/-- The endpoint objects of two states are the same. -/
def EpIff (σ σ' : State Z) : Prop := ∀ q e, σ.kheap q = some (.endpoint e) ↔ σ'.kheap q = some (.endpoint e)

theorem EpIff.refl (σ : State Z) : EpIff σ σ := fun _ _ => Iff.rfl

theorem EpIff.trans (h1 : EpIff σ σ') (h2 : EpIff σ' σ'') : EpIff σ σ'' := fun q e => (h1 q e).trans (h2 q e)

/-- Writing a non-endpoint object with a non-endpoint object. -/
theorem EpIff.of_upd {q : ObjRef} {old new : KernelObject} (hold : σ.kheap q = some old)
    (ho : ∀ e, old ≠ .endpoint e) (hn : ∀ e, new ≠ .endpoint e) : EpIff σ (updHeap σ q new) := by
  intro q' e
  by_cases h : q' = q
  · subst h
    rw [hold, updHeap_eq]
    exact ⟨fun h => absurd (Option.some.inj h) (ho e), fun h => absurd (Option.some.inj h) (hn e)⟩
  · rw [updHeap_ne h]

theorem EpIff.of_frameC (f : FrameC σ σ') : EpIff σ σ' := by
  intro q e
  rcases f.kheap q with h | ⟨sc, n, sc', a, b, _⟩
  · rw [h]
  · rw [a, b]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩

theorem EpIff.of_xfer {recv : ObjRef} {B : Set ObjRef} (x : XferA recv B σ σ') : EpIff σ σ' := by
  intro q e
  rcases x.heap with h | ⟨t, regs, hk, h⟩
  · rw [h]
  · rw [h]
    by_cases hq : q = recv
    · subst hq
      rw [hk, Function.update_self]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
    · rw [Function.update_of_ne hq]

/-- Every outcome of `m` is an `EpIff` step. -/
def EpOp {α : Type} (m : SMonad Z α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, EpIff σ x.2

variable {α β : Type}

theorem EpOp.pure (a : α) : EpOp (Pure.pure a : SMonad Z α) := fun σ x hx => by
  rw [(Prod.mk.inj (pure_mem hx)).2]
  exact EpIff.refl _

theorem EpOp.bind {m : SMonad Z α} {f : α → SMonad Z β} (hm : EpOp m) (hf : ∀ a, EpOp (f a)) :
    EpOp (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (hm σ y hy).trans (hf y.1 y.2 x hx')

theorem EpOp.of_ro {m : SMonad Z α} [h : IsRO m] : EpOp m := fun σ x hx => by
  rw [h.ro σ x hx]
  exact EpIff.refl _

theorem EpOp.of_fc {m : SMonad Z α} [h : IsFC m] : EpOp m := fun σ x hx => EpIff.of_frameC (h.fc σ x hx)

theorem EpOp.when {c : Prop} {d : Decidable c} {m : SMonad Z Unit} (h : EpOp m) :
    EpOp (@NonDet.when _ c d m) := fun σ x hx => by
  rcases when_memS hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · exact h σ x hx
  · rw [(Prod.mk.inj hx).2]
    exact EpIff.refl _

theorem EpOp.ite {c : Prop} {d : Decidable c} {m1 m2 : SMonad Z α} (h1 : EpOp m1) (h2 : EpOp m2) :
    EpOp (@ite _ c d m1 m2) := by
  by_cases hc : c
  · simp only [hc, if_true]; exact h1
  · simp only [hc, if_false]; exact h2

theorem epOp_threadSet (f : Tcb → Tcb) (t : ObjRef) : EpOp (threadSet f t : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨t', hk, e⟩ := threadSet_mem hx
  rw [e]
  exact EpIff.of_upd hk (fun _ e => by cases e) (fun _ e => by cases e)

theorem epOp_setThreadState (t : ObjRef) (st : ThreadState) : EpOp (setThreadState t st : SMonad Z Unit) := by
  unfold setThreadState
  exact EpOp.bind (epOp_threadSet _ _) fun _ => EpOp.of_fc

theorem epOp_setReplyObjRef (u : (Option ObjRef → Option ObjRef) → Reply → Reply) (r : ObjRef) (new : Option ObjRef) :
    EpOp (setReplyObjRef u r new : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨n, hk, e⟩ := setReplyRef_mem u hx
  rw [e]
  exact EpIff.of_upd hk (fun _ e => by cases e) (fun _ e => by cases e)

theorem epOp_updateSchedContext (q : ObjRef) (f : SchedContext → SchedContext) :
    EpOp (updateSchedContext q f : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨s, n, hk, e⟩ := updateSchedContext_mem hx
  rw [e]
  exact EpIff.of_upd hk (fun _ e => by cases e) (fun _ e => by cases e)

theorem epOp_getReply (r : ObjRef) : EpOp (getReply r : SMonad Z Reply) := fun σ x hx => by
  rw [(getSimpleKo_reply hx).2]
  exact EpIff.refl _

theorem EpOp.assert (c : Prop) : EpOp (NonDet.assert c : SMonad Z Unit) := EpOp.of_ro

theorem epOp_liftSc {γ : Type} (f : SchedContext → γ) (p : ObjRef) :
    EpOp (NonDet.liftM f (getSchedContext p) : SMonad Z γ) := by
  unfold NonDet.liftM
  exact EpOp.bind EpOp.of_ro fun _ => EpOp.pure _

theorem epOp_replyUnlinkTcb (t r : ObjRef) : EpOp (replyUnlinkTcb t r : SMonad Z Unit) := by
  unfold replyUnlinkTcb
  exact EpOp.bind (epOp_getReply _) fun _ => EpOp.bind (EpOp.assert _) fun _ => EpOp.bind EpOp.of_fc fun _ =>
    EpOp.bind (EpOp.assert _) fun _ => EpOp.bind (epOp_setReplyObjRef _ _ _) fun _ => epOp_setThreadState _ _

theorem epOp_replyUnlinkSc (sc r : ObjRef) : EpOp (replyUnlinkSc sc r : SMonad Z Unit) := by
  unfold replyUnlinkSc
  refine EpOp.bind (epOp_liftSc (Z := Z) _ _) fun scReplies => ?_
  refine EpOp.bind (epOp_getReply _) fun reply => ?_
  refine EpOp.ite ?_ ?_
  · refine EpOp.bind (EpOp.assert _) fun _ => EpOp.bind (epOp_updateSchedContext _ _) fun _ => ?_
    refine EpOp.bind (Z := Z) (α := Unit) ?_ fun _ => epOp_setReplyObjRef _ _ _
    cases scReplies.tail with
    | nil => exact EpOp.pure _
    | cons r' _ => exact epOp_setReplyObjRef _ _ _
  · exact EpOp.bind (EpOp.assert _) fun _ => epOp_updateSchedContext _ _

theorem epOp_schedContextDonate (sc t : ObjRef) : EpOp (schedContextDonate sc t : SMonad Z Unit) := by
  unfold schedContextDonate
  refine EpOp.bind EpOp.of_ro fun fromOpt => ?_
  refine EpOp.bind (EpOp.when ?_) fun _ => EpOp.bind (epOp_updateSchedContext _ _) fun _ =>
    epOp_threadSet _ _
  exact EpOp.bind EpOp.of_ro fun _ => EpOp.bind EpOp.of_fc fun _ => EpOp.bind EpOp.of_fc fun _ =>
    EpOp.bind (epOp_threadSet _ _) fun _ => EpOp.of_fc

theorem epOp_replyRemove (c r : ObjRef) : EpOp (Fl4SpecA64.replyRemove c r : SMonad Z Unit) := by
  unfold Fl4SpecA64.replyRemove
  refine EpOp.bind (epOp_getReply _) fun reply => EpOp.bind (EpOp.assert _) fun _ =>
    EpOp.bind EpOp.of_ro fun rScOpt => ?_
  refine EpOp.bind (Z := Z) (α := Unit) ?_ fun _ => epOp_replyUnlinkTcb _ _
  cases rScOpt with
  | none => exact EpOp.pure _
  | some scPtr =>
    refine EpOp.bind (epOp_liftSc (Z := Z) _ _) fun replies => ?_
    refine EpOp.bind EpOp.of_ro fun callerSc => EpOp.bind (epOp_replyUnlinkSc _ _) fun _ => ?_
    exact EpOp.when (epOp_schedContextDonate _ _)

end

end Fl4ProofsA64.P4
