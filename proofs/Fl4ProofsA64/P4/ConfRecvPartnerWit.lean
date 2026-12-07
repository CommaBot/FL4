/-
P4 (DESIGN.md §9), confidentiality **C3c, non-vacuity of `receiveIpc` from a waiting sender** (`P4/ConfRecvPartner`): receiver `1`,
endpoint `2`, Reply object `3` and sender `5` are `lo`'s; the states differ in `hi`'s notification at `0`. Both theorems'
preconditions hold at both states, and `lo` cannot tell the states apart. No premises.
-/
import Fl4ProofsA64.P4.ConfRecvPartner
import Fl4ProofsA64.P4.ConfSendPartnerWit

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

def plP : SenderPayload := { senderBadge := 7, senderCanGrant := false, senderCanGrantReply := false, senderIsCall := false }
def clP : SenderPayload := { senderBadge := 7, senderCanGrant := false, senderCanGrantReply := true, senderIsCall := true }

def sndT (pl : SenderPayload) : Tcb :=
  { defaultTcb 0 with tcbState := .blockedOnSend 2 pl }

def qB (pl : SenderPayload) : State Unit :=
  { exS with
    kheap := fun x => if x = 1 then some (.tcb (defaultTcb 0)) else if x = 2 then some (.endpoint (.sendEP [5]))
      else if x = 3 then some (.reply { replyTcb := none, replySc := none }) else if x = 5 then some (.tcb (sndT pl))
      else none }

def qW (pl : SenderPayload) (o : Notification) : State Unit := updK (qB pl) 0 (.notification o)

theorem qW_pair (pl : SenderPayload) :
    ReadsEquiv (wAag gW ExL.lo) (qW pl nIdle) (qW pl nAct) ∧ AffectsEquiv (wAag gW ExL.lo) ExL.lo (qW pl nIdle) (qW pl nAct) ∧
      qW pl nIdle ≠ qW pl nAct := by
  refine ⟨(ReadsEquiv.refl _ (qB pl)).write_unobs (NonArch.notification _) (NonArch.notification _) wW_hidden,
    (show AffectsEquiv (wAag gW ExL.lo) ExL.lo (qB pl) (qB pl) from fun _ => StatesEquivForLabels.refl _ _ _).write_unobs
      (NonArch.notification _) (NonArch.notification _) fun h => wW_hidden h.2, fun h => ?_⟩
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [qW, updK, nIdle, nAct] at this

theorem qW_head (pl : SenderPayload) (hg : pl.senderCanGrant = false) (o : Notification) : SendHead 1 2 5 pl (qW pl o) := by
  have k1 : (qW pl o).kheap 1 = some (.tcb (defaultTcb 0)) := by simp [qW, qB, updK]
  have k5 : (qW pl o).kheap 5 = some (.tcb (sndT pl)) := by simp [qW, qB, updK]
  refine ⟨⟨[], by simp [qW, qB, updK]⟩, ⟨by decide, _, _, k5, k1, rfl, ?_, Or.inl hg⟩, fun x h => ?_, fun x h => ?_⟩
  · simp [ipcBufOfA, defaultTcb]
  · rw [k5] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  · rw [k1] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h
    exact Or.inl rfl

theorem qW_call (o : Notification) : CallWait 1 2 5 3 clP (qW clP o) where
  toSendHead := qW_head clP rfl o
  reply := ⟨{ replyTcb := none, replySc := none }, by simp [qW, qB, updK], rfl⟩

theorem qW_sender : (wAag gW ExL.lo).canRead (5 : ObjRef) := by
  have e : (wAag gW ExL.lo).objAbs (5 : ObjRef) = ExL.lo := by
    show (if (5 : ObjRef) = 0 then ExL.hi else ExL.lo) = ExL.lo
    exact if_neg (by decide)
  show SubjectReads gW ExL.lo ((wAag gW ExL.lo).objAbs (5 : ObjRef))
  rw [e]
  exact .lrefl

/-- Both runs of the plain receive have an outcome and the outcomes are `ReadsEquiv`. -/
theorem receiveIpc_plain_nonvacuous :
    ∃ s' t' : State Unit,
      ((), s') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 {}) true .nullCap (qW plP nIdle)).1 ∧
      ((), t') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 {}) true .nullCap (qW plP nAct)).1 ∧
      ReadsEquiv (wAag gW ExL.lo) s' t' := by
  have ms := receiveIpc_plain_out (qW_head plP rfl nIdle) rfl 0 {} true
  have mt := receiveIpc_plain_out (qW_head plP rfl nAct) rfl 0 {} true
  refine ⟨_, _, by rw [ms]; exact Set.mem_singleton _, by rw [mt]; exact Set.mem_singleton _, ?_⟩
  exact (receiveIpc_plain_reads_respects _ ExL.lo 1 2 5 plP qW_sender rfl 0 {} true _ _
    (qW_pair _).1 (qW_pair _).2.1 (qW_head plP rfl _) (qW_head plP rfl _) _ (by rw [ms]; exact Set.mem_singleton _)
    _ (by rw [mt]; exact Set.mem_singleton _)).2.1

/-- The same for the Call (with GrantReply). -/
theorem receiveIpc_call_nonvacuous :
    ∃ s' t' : State Unit,
      ((), s') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 {}) true (.replyCap 3 {}) (qW clP nIdle)).1 ∧
      ((), t') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 {}) true (.replyCap 3 {}) (qW clP nAct)).1 ∧
      ReadsEquiv (wAag gW ExL.lo) s' t' := by
  have ms := receiveIpc_call_out (qW_call nIdle) rfl (Or.inr rfl) 0 {} {} true
  have mt := receiveIpc_call_out (qW_call nAct) rfl (Or.inr rfl) 0 {} {} true
  refine ⟨_, _, by rw [ms]; exact Set.mem_singleton _, by rw [mt]; exact Set.mem_singleton _, ?_⟩
  exact (receiveIpc_call_reads_respects _ ExL.lo 1 2 5 3 clP qW_sender rfl (Or.inr rfl) 0 {} {} true _ _
    (qW_pair _).1 (qW_pair _).2.1 (qW_call _) (qW_call _) _ (by rw [ms]; exact Set.mem_singleton _)
    _ (by rw [mt]; exact Set.mem_singleton _)).2.1

end

end Fl4ProofsA64.P4
