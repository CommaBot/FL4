/-
P4 (DESIGN.md §9), S1, AArch64: **`tcbNtfnDequeue` integrity.** Removing a thread from a waiting notification's queue is
one `troa_ntfn` step (authority `notify`: hypothesis `hauth`, the signaller's authority, discharged by the callers from
the policy flags `maySendIrqs` / `mayFireTimers`) and keeps `SigInv`; the dequeued thread's TCB is untouched and still
blocked on the notification ([J] `NtfnQueueBlockedA`). No other premises.
-/
import Fl4ProofsA64.P4.AcSignal3

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

/-- No waiting notification queues `d`. -/
def NotQueued (S : Set ObjRef) (d : ObjRef) (σ : State Z) : Prop :=
  ∀ m y q2, m ∈ S → σ.kheap m = some (.notification y) → y.ntfnObj = .waitingNtfn q2 → d ∉ q2

/-- The notification state after a dequeue. -/
def deqObj (q' : List ObjRef) : Ntfn :=
  match q' with
  | [] => Ntfn.idleNtfn
  | _ => Ntfn.waitingNtfn q'

theorem deqObj_waiting {q' q2 : List ObjRef} (h : deqObj q' = Ntfn.waitingNtfn q2) : q2 = q' := by
  cases q' <;> simp [deqObj] at h <;> exact h.symm

/-- Replacing a notification by a notification leaves every TCB alone. -/
theorem tcb_iff_of_ntfn_update {σ σ' : State Z} {n : ObjRef} {x nt : Notification}
    (hold : σ.kheap n = some (.notification x))
    (hk : σ'.kheap = Function.update σ.kheap n (some (.notification nt))) (t : ObjRef) (tc : Tcb) :
    σ'.kheap t = some (.tcb tc) ↔ σ.kheap t = some (.tcb tc) := by
  by_cases hx : t = n
  · subst hx; rw [hk, Function.update_self, hold]; simp
  · rw [hk, Function.update_of_ne hx]

theorem tcbNtfnDequeue_iv (hm : aag.mayEditReadyQueues) (d n : ObjRef)
    (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy) (hnS : n ∈ S) :
    IV aag (fun σ => SigInv aag S σ ∧ ∃ x q, σ.kheap n = some (.notification x) ∧ x.ntfnObj = .waitingNtfn q)
      (tcbNtfnDequeue d n : SMonad Z Unit)
      (fun _ σ' => SigInv aag S σ' ∧ (∃ tc, σ'.kheap d = some (.tcb tc) ∧ tc.tcbState = .blockedOnNotification n) ∧
        NotQueued S d σ') := by
  unfold tcbNtfnDequeue
  refine IV.bind (IV.getNotification n) fun x => ?_
  refine IV.bind (Q' := fun q σ => ((SigInv aag S σ ∧ ∃ x q, σ.kheap n = some (.notification x) ∧
      x.ntfnObj = .waitingNtfn q) ∧ σ.kheap n = some (.notification x)) ∧ q = ntfnQueueOf x)
    (IV.pure _ fun σ hs => ⟨hs, rfl⟩) fun q => ?_
  refine IV.bind (Q' := fun _ σ => (((SigInv aag S σ ∧ ∃ x q, σ.kheap n = some (.notification x) ∧
      x.ntfnObj = .waitingNtfn q) ∧ σ.kheap n = some (.notification x)) ∧ q = ntfnQueueOf x) ∧ d ∈ q)
    (IV.assert' _ fun σ hs hc => ⟨hs, hc⟩) fun _ => ?_
  refine IV.bind (Q' := fun q' σ => ((((SigInv aag S σ ∧ ∃ x q, σ.kheap n = some (.notification x) ∧
      x.ntfnObj = .waitingNtfn q) ∧ σ.kheap n = some (.notification x)) ∧ q = ntfnQueueOf x) ∧ d ∈ q) ∧
      q' = removeAll d q) (IV.pure _ fun σ hs => ⟨hs, rfl⟩) fun q' => ?_
  refine IV.bind (Q' := fun nt σ => (((((SigInv aag S σ ∧ ∃ x q, σ.kheap n = some (.notification x) ∧
      x.ntfnObj = .waitingNtfn q) ∧ σ.kheap n = some (.notification x)) ∧ q = ntfnQueueOf x) ∧ d ∈ q) ∧
      q' = removeAll d q) ∧ nt = ntfnObjUpdate (fun _ => deqObj q') x) (IV.pure _ fun σ hs => ⟨hs, rfl⟩) fun nt => ?_
  refine IV.setNotification_rule hm n nt ?_
  rintro σ x' ⟨⟨⟨⟨⟨⟨hI, x0, q0, hx0, hq0⟩, hxk⟩, hq⟩, hd⟩, hq'⟩, hnt⟩ hk'
  have hxx : x = x0 := by
    rw [hx0] at hxk; simpa using hxk.symm
  subst hxx
  have hx'x : x' = x := by rw [hk'] at hxk; simpa using hxk
  subst hx'x
  have hq0' : ntfnQueueOf x' = q0 := by simp [ntfnQueueOf, hq0, Ntfn.ntfnQueue]
  subst hnt
  refine ⟨Relation.ReflTransGen.single (IntegrityAtomic.ntfn x' _ .notify aag.subject (by simp) rfl hauth), ?_⟩
  have hdq : d ∈ q0 := by rw [← hq0', ← hq]; exact hd
  obtain ⟨tc, htc, hts⟩ := hI.qb n x' q0 hnS hk' hq0 d hdq
  have hiff := tcb_iff_of_ntfn_update (σ' := { σ with kheap := Function.update σ.kheap n (some (.notification (ntfnObjUpdate (fun _ => deqObj q') x'))) }) hk' rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨tc, (hiff d tc).mpr htc, hts⟩, ?_⟩
  · exact PasRefined.of_ntfnUpdate hI.pas hk' rfl rfl rfl rfl rfl
  · intro m y q2 hmS hm2 hy t ht
    by_cases hx : m = n
    · subst hx
      simp only [Function.update_self, Option.some.injEq, KernelObject.notification.injEq] at hm2
      subst hm2
      have hq2 : q2 = q' := deqObj_waiting (by simpa [ntfnObjUpdate] using hy)
      have e : q2 = removeAll d q0 := by rw [hq2, hq', hq, hq0']
      rw [e] at ht
      have h0 : t ∈ q0 := (List.mem_filter.mp ht).1
      obtain ⟨tc2, htc2, hts2⟩ := hI.qb m x' q0 hmS hk' hq0 t h0
      exact ⟨tc2, (hiff t tc2).mpr htc2, hts2⟩
    · simp only [Function.update_of_ne hx] at hm2
      obtain ⟨tc2, htc2, hts2⟩ := hI.qb m y q2 hmS hm2 hy t ht
      exact ⟨tc2, (hiff t tc2).mpr htc2, hts2⟩
  · intro p t ht
    exact hI.inv0 p t ((hiff p t).mp ht)
  · intro m hmS y tp tc2 hm2 hb htc2
    by_cases hx : m = n
    · subst hx
      simp only [Function.update_self, Option.some.injEq, KernelObject.notification.injEq] at hm2
      subst hm2
      exact hI.bs m hmS x' tp tc2 hk' hb ((hiff tp tc2).mp htc2)
    · simp only [Function.update_of_ne hx] at hm2
      exact hI.bs m hmS y tp tc2 hm2 hb ((hiff tp tc2).mp htc2)
  · intro tp tc2 n2 htc2 hb
    exact hI.bnd tp tc2 n2 ((hiff tp tc2).mp htc2) hb
  · intro m y q2 hmS hm2 hy hdq2
    by_cases hx : m = n
    · subst hx
      simp only [Function.update_self, Option.some.injEq, KernelObject.notification.injEq] at hm2
      subst hm2
      have hq2 : q2 = q' := deqObj_waiting (by simpa [ntfnObjUpdate] using hy)
      have e : q2 = removeAll d q0 := by rw [hq2, hq', hq, hq0']
      rw [e] at hdq2
      have h2 := (List.mem_filter.mp hdq2).2
      simp at h2
    · simp only [Function.update_of_ne hx] at hm2
      obtain ⟨tc2, htc2, hts2⟩ := hI.qb m y q2 hmS hm2 hy d hdq2
      rw [htc] at htc2
      cases htc2
      rw [hts] at hts2
      simp at hts2
      exact hx hts2.symm

end

end Fl4ProofsA64.P4
