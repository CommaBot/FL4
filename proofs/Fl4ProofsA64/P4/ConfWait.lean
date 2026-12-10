/-
P4 (DESIGN.md §9), confidentiality **C3e, Wait/Poll: the first slice** (l4v `receive_signal_reads_respects`).

Covered: `receiveSignal` **Poll** (`isBlocking = false`) on a notification that is not active: the thread's badge register is set to
`0` (`doNbrecvFailedTransfer`), nothing else changes. `ReadsRespects` holds whether or not the thread is observed: when it is, the
TCB is equal in both runs and the same TCB is written; when it is not, the two TCBs may differ and no equivalence reads them.

Not covered here (next slices of C3e): the active receive (badge transfer, `maybeDonateSc`, refill check), the blocking receive
(`setThreadState`, the priority-ordered append to the queue, `maybeReturnSc`). Their outcome lemmas exist in P3
(`receiveSignalBlocked_eq`, `receive_signal_active`); what is missing is the confidentiality side: the queue members' priorities are
observed when the notification is (they are blocked on it: `reads` closure `epReceivers`).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSignal
import Fl4ProofsA64.P4.ConfStep

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] [ExtView Z]

/-- The TCB at `p` mapped by `f` (a TCB-valued object function of the state, for `writeStep_equiv`). -/
def tcbMapObj (f : Tcb → Tcb) (p : ObjRef) (s : State Z) : KernelObject := .tcb (f (Option.getD (tcbOf s p) default))

theorem tcbMapObj_nonArch (f : Tcb → Tcb) (p : ObjRef) (s : State Z) : NonArch (tcbMapObj f p s) := NonArch.tcb _

/-- Observed ⇒ the same object in both runs. -/
theorem tcbMapObj_obs {aag : PASA L} {l : L} {f : Tcb → Tcb} {p : ObjRef} {s t : State Z} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (h : aag.canRead p ∨ aag.canAffect l p) : tcbMapObj f p s = tcbMapObj f p t := by
  have e := kheap_eq_of_obs hI hA h
  unfold tcbMapObj tcbOf
  rw [e]

/-- A step `updK s p (tcbMapObj f p s)` keeps both equivalences. -/
theorem tcbMap_step {aag : PASA L} {l : L} (f : Tcb → Tcb) (p : ObjRef) (s t : State Z) (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) :
    ReadsEquiv aag (updK s p (tcbMapObj f p s)) (updK t p (tcbMapObj f p t)) ∧
      AffectsEquiv aag l (updK s p (tcbMapObj f p s)) (updK t p (tcbMapObj f p t)) :=
  writeStep_equiv aag l p (tcbMapObj f p) (tcbMapObj_nonArch f p)
    (fun s t hI hA h => tcbMapObj_obs hI hA h) s t hI hA

/-- Poll precondition: `thread` is a TCB, `n` a notification that is not active. -/
def PollPre (thread n : ObjRef) (σ : State Z) : Prop :=
  (∃ x, σ.kheap thread = some (.tcb x)) ∧ ∃ nt, σ.kheap n = some (.notification nt) ∧ ∀ b, nt.ntfnObj ≠ .activeNtfn b

/-- The one outcome of a Poll. -/
theorem receiveSignal_poll_eq {σ : State Z} {thread n : ObjRef} (b : Badge) (r : CapRights) (h : PollPre thread n σ) :
    ∃ x, σ.kheap thread = some (.tcb x) ∧
      receiveSignal thread (.notificationCap n b r) false σ = ({((), updK σ thread (.tcb (setReg x badge_register 0)))}, False) := by
  obtain ⟨⟨x, hx⟩, nt, hn, hna⟩ := h
  refine ⟨x, hx, ?_⟩
  unfold receiveSignal
  show ((pure n : NonDet (State Z) ObjRef) >>= _) σ = _
  rw [nd_pure_bind']
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hn)]
  obtain ⟨o, bt, sc⟩ := nt
  cases o with
  | activeNtfn b' => exact absurd rfl (hna b')
  | idleNtfn =>
    show (receiveSignalBlocked thread n false) σ = _
    unfold receiveSignalBlocked doNbrecvFailedTransfer
    simp only [Bool.false_eq_true, ↓reduceIte]
    show (asUser thread (setRegister badge_register 0) >>= _) σ = _
    rw [nd_bind_one (asUser_setRegister_eq _ _ hx)]
    rfl
  | waitingNtfn q =>
    show (receiveSignalBlocked thread n false) σ = _
    unfold receiveSignalBlocked doNbrecvFailedTransfer
    simp only [Bool.false_eq_true, ↓reduceIte]
    show (asUser thread (setRegister badge_register 0) >>= _) σ = _
    rw [nd_bind_one (asUser_setRegister_eq _ _ hx)]
    rfl

/-- **`reads_respects` of a Poll** on a non-active notification. -/
theorem receiveSignal_poll_reads_respects (aag : PASA L) (l : L) (thread n : ObjRef) (b : Badge) (r : CapRights) :
    ReadsRespects aag l (PollPre thread n) (receiveSignal thread (.notificationCap n b r) false : SMonad Z Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun s => updK s thread (tcbMapObj (fun x => setReg x badge_register 0) thread s))
    (fun s hs => ?_) (fun s t hI hA _ _ => tcbMap_step _ thread s t hI hA)
  obtain ⟨x, hx, he⟩ := receiveSignal_poll_eq b r hs
  rw [he]
  have : tcbMapObj (fun x => setReg x badge_register 0) thread s = .tcb (setReg x badge_register 0) := by
    unfold tcbMapObj tcbOf; rw [hx]; rfl
  rw [this]

end

end Fl4ProofsA64.P4
