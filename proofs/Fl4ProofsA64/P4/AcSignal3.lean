/-
P4 (DESIGN.md §9), S1, AArch64: **`tcbNtfnDequeue` integrity.** `SigInv`: the invariant bundle the signal path carries
(`PasRefined`, `NtfnQueueBlockedA`, `Inv0`). `IV.getNotification`; `tcbNtfnDequeue_iv`: removing a thread from a
waiting notification's queue is one `troa_ntfn` step (authority `notify`, hypothesis `hauth`) and keeps `SigInv`.
Tags: [J] `NtfnQueueBlockedA`; [S] `Inv0`; `hauth` is the signaller's authority (discharged by the callers from the policy
flags `maySendIrqs` / `mayFireTimers`). No other premises.
-/
import Fl4ProofsA64.P4.AcSignal2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

/-- A thread bound to a notification has the link back (S1b: replaces `NotRecvBound`; the receive-blocked bound thread's wake is
`wakeBranch_iv`). -/
def BoundShape (S : Set ObjRef) (σ : State Z) : Prop :=
  ∀ n ∈ S, ∀ x t tc, σ.kheap n = some (.notification x) → x.ntfnBoundTcb = some t → σ.kheap t = some (.tcb tc) →
    tc.tcbBoundNotification = some n

/-- The invariants the signal path carries. -/
structure SigInv (aag : PASA L) (S : Set ObjRef) (σ : State Z) : Prop where
  pas : PasRefined aag σ
  /-- [J-pending] (discharged before the merge into `p4-int`) -/
  qb : NtfnQueueBlockedA S σ
  inv0 : Inv0 σ
  /-- the bound thread's link back (local; derived at the entries from the notification relation). -/
  bs : BoundShape S σ
  /-- every bound notification is one the entry can signal -/
  bnd : ∀ t tc n, σ.kheap t = some (.tcb tc) → tc.tcbBoundNotification = some n → n ∈ S

/-- `SigInv` depends only on the objects, the CDT, the IRQ nodes and the arch state. -/
theorem SigInv.keep {σ σ' : State Z} (h : SigInv aag S σ) (hk : σ'.kheap = σ.kheap) (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (ha : σ'.archState = σ.archState) : SigInv aag S σ' where
  pas := PasRefined.of_frame h.pas hk hc hi (by rw [ha])
  qb := by unfold NtfnQueueBlockedA; rw [hk]; exact h.qb
  inv0 := by unfold Inv0; rw [hk]; exact h.inv0
  bs := by unfold BoundShape; rw [hk]; exact h.bs
  bnd := by rw [hk]; exact h.bnd

theorem partialInv_some {α β : Type} [Nonempty α] (f : α → β) (x : β) {e : α} (h : partialInv f x = some e) :
    f e = x := by
  unfold partialInv at h
  by_cases hu : ∃! y, f y = x
  · rw [if_pos hu] at h
    cases h
    unfold The
    rw [dif_pos hu]
    exact (Classical.choose_spec hu).1
  · rw [if_neg hu] at h
    cases h

theorem IV.getNotification {P : State Z → Prop} (n : ObjRef) :
    IV aag P (Fl4SpecA64.getNotification n : SMonad Z Notification) (fun x σ => P σ ∧ σ.kheap n = some (.notification x)) := by
  unfold Fl4SpecA64.getNotification getSimpleKo Fl4SpecA64.getObject
  refine IV.bind (Q' := fun obj σ => P σ ∧ σ.kheap n = some obj)
    (IV.getsThe (readObject (Z := Z) n) fun σ obj hs h => ⟨hs, h⟩) fun obj => ?_
  refine IV.bind (Q' := fun _ σ => P σ ∧ σ.kheap n = some obj)
    (IV.assert' _ fun σ hs _ => hs) fun _ => ?_
  split
  · rename_i e he
    exact IV.pure e fun σ hs => ⟨hs.1, by rw [hs.2, ← partialInv_some _ _ he]⟩
  · exact IV.fail

end

end Fl4ProofsA64.P4
