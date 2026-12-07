/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, non-vacuity of the waiting branches** (`P4/ConfIpcWait`). One two-label pair of
states: thread `1`, idle endpoint `2` and Reply object `3` are `lo`'s; the states differ in `hi`'s notification at `0`. `lo` has
`syncSend` and `receive` on its own endpoint and nothing on `hi`. Each theorem's preconditions hold at both states, each run has
an outcome, the outcomes still differ and are `ReadsEquiv` for `lo`. `wW_noPartner` adds the preconditions of the
whole-function theorems. No premises.
-/
import Fl4ProofsA64.P4.ConfIpcNoPartner
import Fl4ProofsA64.P4.ConfReplyPush
import Fl4ProofsA64.P4.ConfSignal

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- `lo` sends and receives on its own endpoints. -/
def gW : AuthGraph ExL := gOf [(ExL.lo, .syncSend, ExL.lo), (ExL.lo, .receive, ExL.lo)]

/-- The common part of the two states. -/
def wB : State Unit :=
  { exS with
    kheap := fun x => if x = 1 then some (.tcb (defaultTcb 0)) else if x = 2 then some (.endpoint .idleEP)
      else if x = 3 then some (.reply defaultReply) else none }

/-- `wB` with the notification `o` of `hi` at `0`. -/
def wW (o : Notification) : State Unit := updK wB 0 (.notification o)

theorem gW_reads {d : ExL} (h : SubjectReads gW ExL.lo d) : d = ExL.lo := by
  have m : ∀ a b c, (a, b, c) ∈ gW → a = ExL.lo ∧ c = ExL.lo := fun a b c h => by
    simp only [gW, gOf, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ <;> exact ⟨h1, h2⟩
  induction h <;> first
    | rfl
    | exact (m _ _ _ (by assumption)).1
    | exact (m _ _ _ (by assumption)).2

theorem wW_hidden : ¬ (wAag gW ExL.lo).canRead (0 : ObjRef) := fun h => by
  have := gW_reads h
  simp [wAag] at this

theorem wW_equiv :
    ReadsEquiv (wAag gW ExL.lo) (wW nIdle) (wW nAct) ∧ AffectsEquiv (wAag gW ExL.lo) ExL.lo (wW nIdle) (wW nAct) :=
  ⟨(ReadsEquiv.refl _ wB).write_unobs (NonArch.notification _) (NonArch.notification _) wW_hidden,
    (show AffectsEquiv (wAag gW ExL.lo) ExL.lo wB wB from fun _ => StatesEquivForLabels.refl _ _ _).write_unobs
      (NonArch.notification _) (NonArch.notification _) fun h => wW_hidden h.2⟩

theorem wW_pre (o : Notification) : EpWaitReplyPre (wAag gW ExL.lo) 1 2 3 (wW o) where
  thread := ⟨defaultTcb 0, by simp [wW, wB, updK]⟩
  peer := ⟨.syncSend, Or.inl rfl, by simp [wAag, gW, gOf]⟩
  ep := ⟨.idleEP, by simp [wW, wB, updK], fun y hy => by simp [Endpoint.epQueue] at hy⟩
  reply := ⟨defaultReply, by simp [wW, wB, updK]⟩

/-- What a witness of a covered computation says. -/
def WaitNonvacuous (f : SMonad Unit Unit) : Prop :=
  ∃ s' t' : State Unit, ((), s') ∈ (f (wW nIdle)).1 ∧ ((), t') ∈ (f (wW nAct)).1 ∧ s' ≠ t' ∧
    ReadsEquiv (wAag gW ExL.lo) s' t'

theorem waitNonvacuous_of {f : SMonad Unit Unit} {P : State Unit → Prop} {step : State Unit → State Unit}
    (rr : ReadsRespects (wAag gW ExL.lo) ExL.lo P f) (hs : P (wW nIdle)) (ht : P (wW nAct))
    (es : (f (wW nIdle)).1 = {((), step (wW nIdle))}) (et : (f (wW nAct)).1 = {((), step (wW nAct))})
    (ks : (step (wW nIdle)).kheap 0 = some (.notification nIdle))
    (kt : (step (wW nAct)).kheap 0 = some (.notification nAct)) : WaitNonvacuous f := by
  have ms : ((), step (wW nIdle)) ∈ (f (wW nIdle)).1 := by rw [es]; rfl
  have mt : ((), step (wW nAct)) ∈ (f (wW nAct)).1 := by rw [et]; rfl
  refine ⟨_, _, ms, mt, fun h => ?_, (rr _ _ wW_equiv.1 wW_equiv.2 hs ht _ ms _ mt).2.1⟩
  rw [h, kt] at ks
  simp [nIdle, nAct] at ks

theorem waitStep_kheap0 (o : Notification) (ts : ThreadState) (isRecv : Bool) :
    (waitStep (wW o) 1 2 ts isRecv).kheap 0 = some (.notification o) := by
  unfold waitStep
  rw [updK_kheap, Function.update_of_ne (by decide), blockStep_kheap, Function.update_of_ne (by decide)]
  simp [wW, updK]

theorem sendIpcBlocked_nonvacuous : WaitNonvacuous (sendIpcBlocked 1 2 7 false false true) := by
  have p := fun o => (wW_pre o).toEpWaitPre
  exact waitNonvacuous_of (step := fun σ => waitStep σ 1 2 (.blockedOnSend 2
      { senderBadge := 7, senderCanGrant := false, senderCanGrantReply := false, senderIsCall := true }) false)
    (sendIpcBlocked_reads_respects _ _ 1 2 7 false false true) (p _) (p _)
    (congrArg Prod.fst (wait_out (p nIdle) rfl false)) (congrArg Prod.fst (wait_out (p nAct) rfl false))
    (waitStep_kheap0 _ _ _) (waitStep_kheap0 _ _ _)

theorem receiveIpcBlocked_reply_nonvacuous : WaitNonvacuous (receiveIpcBlocked true 1 2 (some 3)) := by
  have k : ∀ o, (waitReplyStep (wW o) 1 2 3).kheap 0 = some (.notification o) := fun o => by
    unfold waitReplyStep
    rw [updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide), blockStep_kheap,
      Function.update_of_ne (by decide)]
    simp [wW, updK]
  exact waitNonvacuous_of (step := fun σ => waitReplyStep σ 1 2 3) (receiveIpcBlocked_reply_reads_respects _ _ 1 2 3)
    (wW_pre _) (wW_pre _) (congrArg Prod.fst (waitReply_out (wW_pre nIdle)))
    (congrArg Prod.fst (waitReply_out (wW_pre nAct))) (k _) (k _)

theorem receiveIpcBlocked_nonvacuous : WaitNonvacuous (receiveIpcBlocked true 1 2 none) := by
  have p := fun o => (wW_pre o).toEpWaitPre
  have e : ∀ o, (receiveIpcBlocked (Z := Unit) true 1 2 none (wW o)).1 =
      {((), waitStep (wW o) 1 2 (.blockedOnReceive 2 none { receiverCanGrant := false }) true)} := fun o => by
    rw [receiveIpcBlocked_none_eq]
    exact congrArg Prod.fst (wait_out (p o) rfl true)
  exact waitNonvacuous_of (step := fun σ => waitStep σ 1 2 (.blockedOnReceive 2 none { receiverCanGrant := false }) true)
    (receiveIpcBlocked_reads_respects _ _ 1 2) (p _) (p _) (e _) (e _) (waitStep_kheap0 _ _ _) (waitStep_kheap0 _ _ _)

theorem receiveIpcBlocked_nb_nonvacuous : WaitNonvacuous (receiveIpcBlocked false 1 2 none) := by
  have h : ∀ o, ∃ x, (wW o).kheap 1 = some (.tcb x) := fun o => (wW_pre o).thread
  have e : ∀ o, (receiveIpcBlocked (Z := Unit) false 1 2 none (wW o)).1 =
      {((), updK (wW o) 1 (.tcb (setReg (tcbAt (wW o) 1) badge_register 0)))} := fun o => by
    obtain ⟨x, hx⟩ := h o
    have et : tcbAt (wW o) 1 = x := by simp only [tcbAt, hx]
    unfold receiveIpcBlocked doNbrecvFailedTransfer
    rw [if_neg (by decide), nd_bind_one (asUser_setRegister_eq badge_register 0 hx), et]
    rfl
  have k : ∀ o, (updK (wW o) 1 (.tcb (setReg (tcbAt (wW o) 1) badge_register 0))).kheap 0 = some (.notification o) :=
    fun o => by simp [wW, updK, Function.update_of_ne]
  exact waitNonvacuous_of (step := fun σ => updK σ 1 (.tcb (setReg (tcbAt σ 1) badge_register 0)))
    (receiveIpcBlocked_nb_reads_respects _ _ 1 2 none) (h _) (h _) (e _) (e _) (k _) (k _)

/-! ### The whole-function theorems' preconditions (`P4/ConfIpcNoPartner`) hold at both states -/

theorem wW_noPartner (o : Notification) :
    NoReceiver 2 (wW o) ∧ NoSender 2 (wW o) ∧ Unbound 1 (wW o) ∧ ReplyFree 3 (wW o) := by
  have k2 : (wW o).kheap 2 = some (.endpoint .idleEP) := by simp [wW, wB, updK]
  have k1 : (wW o).kheap 1 = some (.tcb (defaultTcb 0)) := by simp [wW, wB, updK]
  have k3 : (wW o).kheap 3 = some (.reply defaultReply) := by simp [wW, wB, updK]
  refine ⟨fun q h => Or.inl ?_, fun q h => Or.inl ?_, fun x h => ?_, fun y h => ?_⟩
  · rw [k2] at h; simp at h; exact h.symm
  · rw [k2] at h; simp at h; exact h.symm
  · rw [k1] at h; simp at h; subst h; rfl
  · rw [k3] at h; simp at h; subst h; rfl

theorem replyPush_noDonate_nonvacuous : WaitNonvacuous (replyPush 1 1 3 false) := by
  have p : ∀ o, NoDonatePre 1 1 3 false (wW o) := fun o =>
    ⟨(wW_pre o).thread, (wW_pre o).thread, (wW_pre o).reply, fun h => Bool.noConfusion h.2.2⟩
  have k : ∀ o, (replyPushStep (wW o) 1 3).kheap 0 = some (.notification o) := fun o => by
    unfold replyPushStep
    rw [blockStep_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide)]
    simp [wW, updK]
  exact waitNonvacuous_of (step := fun σ => replyPushStep σ 1 3) (replyPush_noDonate_reads_respects _ _ 1 1 3 false)
    (p _) (p _) (congrArg Prod.fst (replyPush_noDonate_out (p nIdle)))
    (congrArg Prod.fst (replyPush_noDonate_out (p nAct))) (k _) (k _)

end

end Fl4ProofsA64.P4
