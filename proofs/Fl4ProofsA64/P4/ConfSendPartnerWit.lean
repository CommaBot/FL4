/-
P4 (DESIGN.md §9), confidentiality **C3b, non-vacuity of `sendIpc` to a waiting receiver** (`P4/ConfSendPartner`): sender `1`,
endpoint `2`, Reply object `3` and receiver `5` are `lo`'s; the states differ in `hi`'s notification at `0`. Both theorems'
preconditions hold at both states, and `lo` cannot tell the states apart. No premises.
-/
import Fl4ProofsA64.P4.ConfSendPartner
import Fl4ProofsA64.P4.ConfIpcWaitWit

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

def rcvT (r : Option ObjRef) : Tcb :=
  { defaultTcb 0 with tcbState := .blockedOnReceive 2 r { receiverCanGrant := false } }

def pB (r : Option ObjRef) : State Unit :=
  { exS with
    kheap := fun x => if x = 1 then some (.tcb (defaultTcb 0)) else if x = 2 then some (.endpoint (.recvEP [5]))
      else if x = 3 then some (.reply { replyTcb := some 5, replySc := none }) else if x = 5 then some (.tcb (rcvT r))
      else none }

def pW (r : Option ObjRef) (o : Notification) : State Unit := updK (pB r) 0 (.notification o)

theorem pW_pair (r : Option ObjRef) :
    ReadsEquiv (wAag gW ExL.lo) (pW r nIdle) (pW r nAct) ∧ AffectsEquiv (wAag gW ExL.lo) ExL.lo (pW r nIdle) (pW r nAct) ∧
      pW r nIdle ≠ pW r nAct := by
  refine ⟨(ReadsEquiv.refl _ (pB r)).write_unobs (NonArch.notification _) (NonArch.notification _) wW_hidden,
    (show AffectsEquiv (wAag gW ExL.lo) ExL.lo (pB r) (pB r) from fun _ => StatesEquivForLabels.refl _ _ _).write_unobs
      (NonArch.notification _) (NonArch.notification _) fun h => wW_hidden h.2, fun h => ?_⟩
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [pW, updK, nIdle, nAct] at this

theorem pW_head (r : Option ObjRef) (o : Notification) : RecvHead 1 2 5 false r (pW r o) := by
  have k1 : (pW r o).kheap 1 = some (.tcb (defaultTcb 0)) := by simp [pW, pB, updK]
  have k5 : (pW r o).kheap 5 = some (.tcb (rcvT r)) := by simp [pW, pB, updK]
  refine ⟨⟨[], by simp [pW, pB, updK]⟩, ⟨by decide, _, _, k1, k5, rfl, ?_, Or.inl rfl⟩, fun x h => ?_⟩
  · simp [ipcBufOfA, rcvT, defaultTcb]
  · rw [k5] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h
    exact ⟨⟨_, rfl⟩, rfl⟩

theorem pW_call (o : Notification) : CallHead 1 2 5 3 false (pW (some 3) o) where
  toRecvHead := pW_head (some 3) o
  reply := ⟨{ replyTcb := some 5, replySc := none }, by simp [pW, pB, updK], rfl⟩

theorem pW_sender : (wAag gW ExL.lo).canRead (1 : ObjRef) := by
  have e : (wAag gW ExL.lo).objAbs (1 : ObjRef) = ExL.lo := by
    show (if (1 : ObjRef) = 0 then ExL.hi else ExL.lo) = ExL.lo
    exact if_neg (by decide)
  show SubjectReads gW ExL.lo ((wAag gW ExL.lo).objAbs (1 : ObjRef))
  rw [e]
  exact .lrefl

/-- Both runs of the plain Send have an outcome and the outcomes are `ReadsEquiv`. -/
theorem sendIpc_plain_nonvacuous :
    ∃ s' t' : State Unit, ((), s') ∈ (sendIpc (Z := Unit) true false 7 false false false 1 2 (pW none nIdle)).1 ∧
      ((), t') ∈ (sendIpc (Z := Unit) true false 7 false false false 1 2 (pW none nAct)).1 ∧
      ReadsEquiv (wAag gW ExL.lo) s' t' := by
  have ms : ((), plainStep (pW none nIdle) 1 2 5 7) ∈
      (sendIpc (Z := Unit) true false 7 false false false 1 2 (pW none nIdle)).1 := by
    rw [sendIpc_plain_out (pW_head none nIdle)]; rfl
  have mt : ((), plainStep (pW none nAct) 1 2 5 7) ∈
      (sendIpc (Z := Unit) true false 7 false false false 1 2 (pW none nAct)).1 := by
    rw [sendIpc_plain_out (pW_head none nAct)]; rfl
  exact ⟨_, _, ms, mt, (sendIpc_plain_reads_respects _ ExL.lo 1 2 5 pW_sender true 7 false false _ _
    (pW_pair none).1 (pW_pair none).2.1 (pW_head none _) (pW_head none _) _ ms _ mt).2.1⟩

/-- The same for the Call (with GrantReply). -/
theorem sendIpc_call_nonvacuous :
    ∃ s' t' : State Unit, ((), s') ∈ (sendIpc (Z := Unit) true true 7 false true false 1 2 (pW (some 3) nIdle)).1 ∧
      ((), t') ∈ (sendIpc (Z := Unit) true true 7 false true false 1 2 (pW (some 3) nAct)).1 ∧
      ReadsEquiv (wAag gW ExL.lo) s' t' := by
  have ms : ((), callStep (pW (some 3) nIdle) 1 2 5 3 7) ∈
      (sendIpc (Z := Unit) true true 7 false true false 1 2 (pW (some 3) nIdle)).1 := by
    rw [sendIpc_call_out (pW_call nIdle) (Or.inr rfl)]; rfl
  have mt : ((), callStep (pW (some 3) nAct) 1 2 5 3 7) ∈
      (sendIpc (Z := Unit) true true 7 false true false 1 2 (pW (some 3) nAct)).1 := by
    rw [sendIpc_call_out (pW_call nAct) (Or.inr rfl)]; rfl
  exact ⟨_, _, ms, mt, (sendIpc_call_reads_respects _ ExL.lo 1 2 5 3 pW_sender true 7 false true (Or.inr rfl) _ _
    (pW_pair _).1 (pW_pair _).2.1 (pW_call _) (pW_call _) _ ms _ mt).2.1⟩

end

end Fl4ProofsA64.P4
