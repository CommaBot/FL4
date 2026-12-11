/-
P4 (DESIGN.md §9), confidentiality **C4, `invoke_domain` for `setDomain`** (l4v `set_domain_reads_respects`).

`setDomain tptr newDom` dequeues the target from its ready queue, rewrites its domain, re-enqueues it in the new domain's queue if it is schedulable, and reschedules if it is the running thread. For a target of the
subject's own label (`canRead tptr`) its TCB is the same in both runs, hence its old domain and priority; the queue writes are `rqMap_equiv` (the same function on one queue: an observed domain has equal queues, an unobserved one
may differ), the TCB write is `write_same`, `schedulable` agrees (the TCB, its scheduling context, readable by the `schedBind` edge, and the release queue are equal), and the reschedule is `rescheduleRequired_eq`
under **[S] `NoSwitch`**. This module proves `setDomain_rr`; `invokeDomainSet` itself (with `archPrepareSetDomain`, an arch step, C6) remains in `hW` in `ConfInvTop.lean`. No `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvDomain
import Fl4ProofsA64.P3.NtfnSpecA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- **`schedulable` of a readable target agrees in two related states** (the TCB equal, its scheduling context readable, the release queue's membership equal). -/
theorem schedulable_agree {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {tptr : ObjRef} {x : Tcb}
    (hrd : aag.canRead tptr) (hs : s.kheap tptr = some (.tcb x)) (ht : t.kheap tptr = some (.tcb x))
    (hsc : ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) : schedulable tptr s = schedulable tptr t := by
  have hm := releaseQueue_mem_equiv hI hrd
  unfold schedulable
  apply decide_eq_decide.mpr
  cases hx : x.tcbSchedContext with
  | none => simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, hs, ht, hx, hm]
  | some sc =>
    have e := kheap_eq_of_obs hI hA (Or.inl (hsc sc hx))
    simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4SpecA64.tcbOf, Fl4SpecA64.scOf, hs, ht, hx, hm, e]

/-- The last step of `setDomain`: `when (tptr = cur) rescheduleRequired`, with the same `cur` in both runs. -/
theorem whenResched_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : NoSwitch s) (ht : NoSwitch t)
    (c tptr : ObjRef) {x y : Unit × State DetExt} (hx : x ∈ ((NonDet.when (tptr = c) rescheduleRequired : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((NonDet.when (tptr = c) rescheduleRequired : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  rcases when_memS hx with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memS hy with ⟨hc', hm'⟩ | ⟨hc', e'⟩
  · rw [rescheduleRequired_eq hs] at hm
    rw [rescheduleRequired_eq ht] at hm'
    rw [Set.mem_singleton_iff.mp hm, Set.mem_singleton_iff.mp hm']
    exact ⟨hI.schedUpd_same _, hA.schedUpd_any _ _⟩
  · exact absurd hc hc'
  · exact absurd hc' hc
  · rw [e, e']; exact ⟨hI, hA⟩

/-- The part of `setDomain` after the dequeue. -/
def sdTail (tptr : ObjRef) (newDom : Domain) (c : ObjRef) : SMonad DetExt Unit := do
  threadSetDomain tptr newDom
  let sched ← NonDet.gets (schedulable tptr)
  NonDet.when sched <| tcbSchedAction tcbSchedEnqueue tptr
  NonDet.when (tptr = c) rescheduleRequired

/-- **The part of `setDomain` after the dequeue.** -/
theorem setDomainTail_rr (aag : PASA L) (l : L) {σ τ : State DetExt} (hI : ReadsEquiv aag σ τ) (hA : AffectsEquiv aag l σ τ) {tptr : ObjRef}
    {newDom : Domain} {x0 : Tcb} (hrd : aag.canRead tptr) (hσ : σ.kheap tptr = some (.tcb x0)) (hτ : τ.kheap tptr = some (.tcb x0))
    (hsc : ∀ sc, x0.tcbSchedContext = some sc → aag.canRead sc) (hns : NoSwitch σ) (hnt : NoSwitch τ) (c : ObjRef) {x y : Unit × State DetExt}
    (hx : x ∈ ((sdTail tptr newDom c : SMonad DetExt Unit) σ).1)
    (hy : y ∈ ((sdTail tptr newDom c : SMonad DetExt Unit) τ).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold sdTail at hx hy
  obtain ⟨⟨u3, s3⟩, hy3, h3⟩ := bind_mem hx
  obtain ⟨⟨v3, t3⟩, hz3, g3⟩ := bind_mem hy
  unfold threadSetDomain at hy3 hz3
  rw [threadSet_eq _ hσ] at hy3
  rw [threadSet_eq _ hτ] at hz3
  have e3 := (Prod.mk.inj (show (u3, s3) = _ from hy3)).2
  have f3 := (Prod.mk.inj (show (v3, t3) = _ from hz3)).2
  subst e3 f3
  have hI3 : ReadsEquiv aag (updK σ tptr (.tcb { x0 with tcbDomain := newDom })) (updK τ tptr (.tcb { x0 with tcbDomain := newDom })) :=
    hI.write_same tptr (NonArch.tcb _)
  have hA3 : AffectsEquiv aag l (updK σ tptr (.tcb { x0 with tcbDomain := newDom })) (updK τ tptr (.tcb { x0 with tcbDomain := newDom })) :=
    hA.write_same tptr (NonArch.tcb _)
  have hk3 : (updK σ tptr (.tcb { x0 with tcbDomain := newDom })).kheap tptr = some (.tcb { x0 with tcbDomain := newDom }) := by simp [updK]
  have hk3' : (updK τ tptr (.tcb { x0 with tcbDomain := newDom })).kheap tptr = some (.tcb { x0 with tcbDomain := newDom }) := by simp [updK]
  have hag := schedulable_agree hI3 hA3 hrd hk3 hk3' hsc
  obtain ⟨⟨b, s4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨⟨b', t4⟩, hz4, g4⟩ := bind_mem g3
  have e4 : (b, s4) = (schedulable tptr (updK σ tptr (.tcb { x0 with tcbDomain := newDom })), updK σ tptr (.tcb { x0 with tcbDomain := newDom })) := hy4
  have f4 : (b', t4) = (schedulable tptr (updK τ tptr (.tcb { x0 with tcbDomain := newDom })), updK τ tptr (.tcb { x0 with tcbDomain := newDom })) := hz4
  obtain ⟨eb, es4⟩ := Prod.mk.inj e4
  obtain ⟨fb, ft4⟩ := Prod.mk.inj f4
  subst es4 ft4
  have hbb : b = b' := by rw [eb, fb, hag]
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨⟨v5, t5⟩, hz5, g5⟩ := bind_mem g4
  obtain ⟨hI5, hA5, hs5, ht5⟩ : ReadsEquiv aag s5 t5 ∧ AffectsEquiv aag l s5 t5 ∧ NoSwitch s5 ∧ NoSwitch t5 := by
    rcases when_memS hy5 with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memS hz5 with ⟨hc', hm'⟩ | ⟨hc', e'⟩
    · rw [tcbSchedAction_eq _ hk3] at hm
      rw [tcbSchedAction_eq _ hk3'] at hm'
      rw [(Prod.mk.inj (show (u5, s5) = _ from hm)).2, (Prod.mk.inj (show (v5, t5) = _ from hm')).2]
      exact ⟨(rqMap_equiv hI3 hA3 _ _ _).1, (rqMap_equiv hI3 hA3 _ _ _).2, hns, hnt⟩
    · exact absurd (show b' = true by rw [← hbb]; exact hc) hc'
    · exact absurd (show b = true by rw [hbb]; exact hc') hc
    · rw [(Prod.mk.inj e).2, (Prod.mk.inj e').2]; exact ⟨hI3, hA3, hns, hnt⟩
  exact whenResched_rr aag l hI5 hA5 hs5 ht5 c tptr h5 g5

/-- **`setDomain` of a readable target respects the equivalence.** -/
theorem setDomain_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {tptr : ObjRef} {newDom : Domain}
    {x0 : Tcb} (hrd : aag.canRead tptr) (hs : s.kheap tptr = some (.tcb x0)) (hsc : ∀ sc, x0.tcbSchedContext = some sc → aag.canRead sc)
    (hns : NoSwitch s) (hnt : NoSwitch t) {x y : Unit × State DetExt} (hx : x ∈ ((setDomain tptr newDom : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((setDomain tptr newDom : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have ht : t.kheap tptr = some (.tcb x0) := by
    have e := kheap_eq_of_obs hI hA (Or.inl hrd)
    rw [← e]; exact hs
  unfold setDomain at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  have e1 : y1 = (s.curThread, s) := hy1
  have f1 : z1 = (t.curThread, t) := hz1
  subst e1 f1
  have hcur : t.curThread = s.curThread := hI.curThread.symm
  -- the dequeue
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨⟨v2, t2⟩, hz2, g2⟩ := bind_mem g1
  rw [tcbSchedAction_eq _ hs] at hy2
  rw [tcbSchedAction_eq _ ht] at hz2
  have e2 : (u2, s2) = ((), rqMap s x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr)) := hy2
  have f2 : (v2, t2) = ((), rqMap t x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr)) := hz2
  obtain ⟨-, es2⟩ := Prod.mk.inj e2
  obtain ⟨-, et2⟩ := Prod.mk.inj f2
  subst es2 et2
  obtain ⟨hI2, hA2⟩ := rqMap_equiv hI hA x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr)
  have h3' : x ∈ ((sdTail tptr newDom s.curThread : SMonad DetExt Unit) (rqMap s x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr))).1 := h2
  have g3'' : y ∈ ((sdTail tptr newDom t.curThread : SMonad DetExt Unit) (rqMap t x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr))).1 := g2
  rw [hcur] at g3''
  have g3' := g3''
  exact setDomainTail_rr aag l hI2 hA2 hrd hs ht hsc hns hnt s.curThread h3' g3'

end

end Fl4ProofsA64.P4
