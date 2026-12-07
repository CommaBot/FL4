/-
P4 (DESIGN.md §9), S1, AArch64: **`sendSignal` integrity.** A signal either makes the notification active (idle with no
receive-blocked bound thread, or already active: one `troa_ntfn` step with the signaller's `notify` authority), wakes
the head of its queue (`updateWaitingNtfn_iv`), or wakes the receive-blocked bound thread (`wakeBranch_iv`, S1b: `cancelIpc` of a
thread of another label and one S0 `tcbBoundWake` step). Tags (inside `SigInv`): [S] `Inv0`, [J-pending] `NtfnQueueBlockedA`,
`BoundShape` (derived at the entries); `hauth` is the signaller's authority, discharged by the callers from the policy flags.
No other premises.
-/
import Fl4ProofsA64.P4.AcWake5
import Fl4ProofsA64.P4.AcSignalBound4

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

theorem setActive_iv (hm : aag.mayEditReadyQueues) (n : ObjRef) (badge : Badge) (x : Notification)
    (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy) :
    IV aag (fun σ => SigInv aag S σ ∧ σ.kheap n = some (.notification x))
      (setNotification n (ntfnObjUpdate (fun _ => .activeNtfn badge) x) : SMonad Z Unit)
      (fun _ σ => SigInv aag S σ) := by
  refine IV.setNotification_rule hm n _ fun σ y hs hk => ?_
  have e : y = x := by
    have := hs.2.symm.trans hk
    simp only [Option.some.injEq, KernelObject.notification.injEq] at this
    exact this.symm
  subst e
  refine ⟨Relation.ReflTransGen.single (IntegrityAtomic.ntfn _ _ .notify aag.subject (by simp) rfl hauth), ?_⟩
  have nt : ∀ v ko, Function.update σ.kheap n (some (.notification (ntfnObjUpdate (fun _ => .activeNtfn badge) y))) v =
      some ko → (∀ z, ko ≠ .notification z) → σ.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = n
    · subst hx; rw [Function.update_self] at hv; cases hv; exact absurd rfl (hn _)
    · rw [Function.update_of_ne hx] at hv; exact hv
  refine ⟨PasRefined.of_ntfnUpdate hs.1.pas hk rfl rfl rfl rfl rfl, ?_, ?_, ?_, ?_⟩
  · intro m z q hmS hmz hz t ht
    by_cases hx : m = n
    · subst hx
      simp only [Function.update_self, Option.some.injEq, KernelObject.notification.injEq] at hmz
      subst hmz
      cases hz
    · change Function.update _ _ _ m = _ at hmz
      rw [Function.update_of_ne hx] at hmz
      obtain ⟨tc, htc, hts⟩ := hs.1.qb m z q hmS hmz hz t ht
      refine ⟨tc, ?_, hts⟩
      have hne : t ≠ n := by
        intro e; rw [e, hk] at htc; cases htc
      show Function.update _ _ _ t = _
      rw [Function.update_of_ne hne]; exact htc
  · intro p u hp
    exact hs.1.inv0 p u (nt p _ hp (by simp))
  · intro m hmS z tp tc hmz hb htc
    have htc' := nt tp _ htc (by simp)
    by_cases hx : m = n
    · subst hx
      simp only [Function.update_self, Option.some.injEq, KernelObject.notification.injEq] at hmz
      subst hmz
      exact hs.1.bs m hmS y tp tc hk hb htc'
    · change Function.update _ _ _ m = _ at hmz
      rw [Function.update_of_ne hx] at hmz
      exact hs.1.bs m hmS z tp tc hmz hb htc'
  · intro tp tc n2 htc hb
    exact hs.1.bnd tp tc n2 (nt tp _ htc (by simp)) hb

theorem sendSignal_iv (hm : aag.mayEditReadyQueues) (n : ObjRef) (badge : Badge)
    (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy) (hnS : n ∈ S) :
    IV aag (fun σ => SigInv aag S σ) (sendSignal n badge : SMonad Z Unit) (fun _ σ => SigInv aag S σ) := by
  unfold sendSignal
  refine IV.bind (Q' := fun x σ => SigInv aag S σ ∧ σ.kheap n = some (.notification x))
    (IV.getNotification n) fun x => ?_
  cases hobj : x.ntfnObj with
  | idleNtfn =>
    cases hbound : x.ntfnBoundTcb with
    | none =>
      dsimp only
      exact IV.conseq (setActive_iv hm n badge x hauth) (fun σ hs => hs) fun _ _ h => h
    | some t =>
      dsimp only
      refine IV.bind (Q' := fun st σ => (SigInv aag S σ ∧ σ.kheap n = some (.notification x)) ∧
          ∃ tc, σ.kheap t = some (.tcb tc) ∧ st = tc.tcbState) ?_ fun st => ?_
      · unfold getThreadState threadGet
        refine IV.bind (Q' := fun tc σ => (SigInv aag S σ ∧ σ.kheap n = some (.notification x)) ∧
            σ.kheap t = some (.tcb tc))
          (IV.getsThe (getTcb t) fun σ tc hs h => ⟨hs, getTcb_eq.mp h⟩) fun tc => ?_
        exact IV.pure _ fun σ hs => ⟨hs.1, tc, hs.2, rfl⟩
      · refine IV.ite' _ _ (fun hr => fun σ hs y hy => ?_) fun _ => ?_
        · obtain ⟨⟨hI, hx⟩, tc, htc, hst⟩ := hs
          rw [hst] at hr
          exact wakeBranch_iv hm n t badge hauth hnS hI hx hbound htc hr hy
        · exact IV.conseq (setActive_iv hm n badge x hauth) (fun σ hs => hs.1) fun _ _ h => h
  | waitingNtfn queue =>
    cases hbound : x.ntfnBoundTcb <;> dsimp only <;>
      exact IV.conseq (updateWaitingNtfn_iv hm n queue badge hauth hnS)
        (fun σ hs => ⟨hs.1, x, queue, hs.2, hobj⟩) fun _ _ h => h
  | activeNtfn b =>
    cases hbound : x.ntfnBoundTcb <;> dsimp only <;>
      exact IV.conseq (setActive_iv hm n _ x hauth) (fun σ hs => hs) fun _ _ h => h

end

end Fl4ProofsA64.P4
