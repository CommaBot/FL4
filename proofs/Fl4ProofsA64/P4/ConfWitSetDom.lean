/-
P4 (DESIGN.md §9), confidentiality **W6 at `DetExt`**: `setDomain` of the subject's thread, in two runs that differ in the hidden notification `0` (E2's `setDomain_rr`).
The states are `emb (jS (fBase o))` with the current thread moved off the target and the scheduler action `resumeCurThread` (`sw`), so `NoSwitch` holds.
The new domain is the thread's own (`tcbDomain`), so the heap is unchanged; the run still dequeues and re-enqueues. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitPol
import Fl4ProofsA64.P4.ConfInvSetDomain
import Fl4ProofsA64.P4.ConfWitVar

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- No pending switch (the scheduler action is `resumeCurThread`). -/
def sw (σ : State DetExt) : State DetExt := schedUpd σ .resumeCurThread

theorem noSwitch_sw (σ : State DetExt) : NoSwitch (sw σ) := fun _ h => nomatch h

theorem ReadsEquiv.sw {aag : PASA ExL} {s t : State DetExt} (h : ReadsEquiv aag s t) : ReadsEquiv aag (sw s) (sw t) := h.schedUpd_same _

theorem AffectsEquiv.sw {aag : PASA ExL} {l : ExL} {s t : State DetExt} (h : AffectsEquiv aag l s t) : AffectsEquiv aag l (sw s) (sw t) :=
  h.schedUpd_any _ _

/-- The parts of a state a witness checks (`WitSt`). -/
def SameShape (a b : State DetExt) : Prop := a.kheap = b.kheap ∧ a.cdt = b.cdt ∧ a.interruptIrqNode = b.interruptIrqNode ∧ a.archState = b.archState

theorem SameShape.trans {a b c : State DetExt} (h : SameShape a b) (h' : SameShape b c) : SameShape a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem reschedW_out {σ : State DetExt} (hn : NoSwitch σ) (c tptr : ObjRef) :
    ∃ σ', ((), σ') ∈ ((NonDet.when (tptr = c) rescheduleRequired : SMonad DetExt Unit) σ).1 ∧ SameShape σ' σ := by
  by_cases hc : tptr = c
  · refine ⟨schedUpd σ .chooseNewThread, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
    unfold NonDet.when; rw [if_pos hc, rescheduleRequired_eq hn]; exact Set.mem_singleton _
  · refine ⟨σ, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
    unfold NonDet.when; rw [if_neg hc]; exact Set.mem_singleton _

theorem sched_out {σ : State DetExt} {tptr : ObjRef} {y : Tcb} (hk : σ.kheap tptr = some (.tcb y)) (hn : NoSwitch σ) :
    ∃ σ3 : State DetExt, ((), σ3) ∈ ((NonDet.when (schedulable tptr σ = true) (tcbSchedAction tcbSchedEnqueue tptr) : SMonad DetExt Unit) σ).1 ∧
      SameShape σ3 σ ∧ NoSwitch σ3 := by
  by_cases hs : schedulable tptr σ = true
  · refine ⟨rqMap σ y.tcbDomain y.tcbPriority (tcbSchedEnqueue tptr), ?_, ⟨rfl, rfl, rfl, rfl⟩, hn⟩
    unfold NonDet.when; rw [if_pos hs, tcbSchedAction_eq _ hk]; exact Set.mem_singleton _
  · refine ⟨σ, ?_, ⟨rfl, rfl, rfl, rfl⟩, hn⟩
    unfold NonDet.when; rw [if_neg hs]; exact Set.mem_singleton _

theorem setDomain_out {σ : State DetExt} {tptr : ObjRef} {x0 : Tcb} (hk : σ.kheap tptr = some (.tcb x0)) (hn : NoSwitch σ) :
    ∃ σ' : State DetExt, ((), σ') ∈ ((setDomain tptr x0.tcbDomain : SMonad DetExt Unit) σ).1 ∧ SameShape σ' σ := by
  have hk1 : (rqMap σ x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr)).kheap tptr = some (.tcb x0) := by
    simpa [rqMap, rqUpd] using hk
  have hn1 : NoSwitch (rqMap σ x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr)) := hn
  have e : ({ x0 with tcbDomain := x0.tcbDomain } : Tcb) = x0 := by cases x0; rfl
  have hsame : SameShape (updK (rqMap σ x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr)) tptr (.tcb x0)) σ := by
    refine ⟨?_, rfl, rfl, rfl⟩
    funext q
    by_cases hq : q = tptr
    · subst hq; simp [updK, rqMap, rqUpd, hk]
    · simp [updK, rqMap, rqUpd, hq]
  unfold setDomain
  rw [nd_gets_bind, nd_bind_one (tcbSchedAction_eq _ hk)]
  unfold threadSetDomain
  rw [nd_bind_one (threadSet_eq _ hk1), nd_gets_bind]
  rw [e]
  have hk3 : (updK (rqMap σ x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr)) tptr (.tcb x0)).kheap tptr = some (.tcb x0) := by
    simp [updK]
  obtain ⟨σ3, h3, s3, n3⟩ := sched_out (σ := updK (rqMap σ x0.tcbDomain x0.tcbPriority (tcbSchedDequeue tptr)) tptr (.tcb x0))
    (y := x0) hk3 hn1
  obtain ⟨σ4, h4, s4⟩ := reschedW_out n3 σ.curThread tptr
  exact ⟨σ4, ⟨((), σ3), h3, h4⟩, s4.trans (s3.trans hsame)⟩

theorem witSt_trunc {σ : State DetExt} {s0 : State Unit} (h : SameShape σ (emb s0)) (S : WitSt s0) : WitSt (trunc σ) where
  cdt := fun x => (congrFun h.2.1 x).trans (S.cdt x)
  irq := fun i => (congrFun h.2.2.1 i).trans (S.irq i)
  asid := fun a => (congrArg (fun st => st.armAsidTable a) h.2.2.2).trans (S.asid a)
  shape := fun p ko hk => S.shape p ko (by rw [← show (emb s0).kheap p = s0.kheap p from rfl, ← congrFun h.1 p]; exact hk)

/-- The pair member: the family state with no pending switch. -/
def dS (o : Notification) : State DetExt := sw (emb (jS (fBase o)))

theorem dS_shape (o : Notification) : SameShape (dS o) (emb (jS (fBase o))) := ⟨rfl, rfl, rfl, rfl⟩

theorem dS_refined {o : Notification} (ho : o = nIdle ∨ o = nAct) : PasRefined (wAag gD ExL.lo) (dS o) :=
  pasRefined_trunc.1 (wit_refinedD (witSt_trunc (dS_shape o) (jS_witSt (fBase_ok o (ntfn_ok ho)))))

theorem dS_k0 (o : Notification) : (dS o).kheap 0 = some (.notification o) := by simp [dS, sw, schedUpd, emb, jS_kheap, jK, fBase]

theorem dS_k1 (o : Notification) : (dS o).kheap 1 = some (.tcb (tcbF .running none)) := by simp [dS, sw, schedUpd, emb, jS_kheap, jK, fBase]

/-- **W6 at `DetExt`** (diagonal policy `gD`, `PolicyWfNI`): `setDomain` of the subject's thread `1`, in two runs that differ in the hidden notification `0` (E2's `setDomain_rr`). -/
theorem setDomain_witness :
    PasRefined (wAag gD ExL.lo) (dS nIdle) ∧ PasRefined (wAag gD ExL.lo) (dS nAct) ∧
    ReadsEquiv (wAag gD ExL.lo) (dS nIdle) (dS nAct) ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo (dS nIdle) (dS nAct) ∧ dS nIdle ≠ dS nAct ∧
    ∃ s' t' : State DetExt, ((), s') ∈ ((setDomain 1 (tcbF .running none).tcbDomain : SMonad DetExt Unit) (dS nIdle)).1 ∧
      ((), t') ∈ ((setDomain 1 (tcbF .running none).tcbDomain : SMonad DetExt Unit) (dS nAct)).1 ∧
      PasRefined (wAag gD ExL.lo) s' ∧ PasRefined (wAag gD ExL.lo) t' ∧ ReadsEquiv (wAag gD ExL.lo) s' t' ∧
      AffectsEquiv (wAag gD ExL.lo) ExL.lo s' t' ∧ s' ≠ t' := by
  obtain ⟨hR, hA, hne⟩ := jS_pair_gen (wAag gD ExL.lo) ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  have hRs : ReadsEquiv (wAag gD ExL.lo) (dS nIdle) (dS nAct) := (ReadsEquiv.emb hR).sw
  have hAs : AffectsEquiv (wAag gD ExL.lo) ExL.lo (dS nIdle) (dS nAct) := (AffectsEquiv.emb hA).sw
  obtain ⟨s', hs', ss⟩ := setDomain_out (σ := dS nIdle) (dS_k1 nIdle) (noSwitch_sw _)
  obtain ⟨t', ht', st⟩ := setDomain_out (σ := dS nAct) (dS_k1 nAct) (noSwitch_sw _)
  have hrd : (wAag gD ExL.lo).canRead 1 := canRead_of_owned (by simp [wAag])
  have rr := setDomain_rr (wAag gD ExL.lo) ExL.lo hRs hAs (tptr := 1) (newDom := (tcbF .running none).tcbDomain) (x0 := tcbF .running none) hrd
    (dS_k1 nIdle) (fun sc h => by simp [tcbF, defaultTcb] at h) (noSwitch_sw _) (noSwitch_sw _) hs' ht'
  refine ⟨dS_refined (Or.inl rfl), dS_refined (Or.inr rfl), hRs, hAs, fun h => by
      have := congrArg (fun σ : State DetExt => σ.kheap 0) h
      simp only [dS_k0] at this
      exact pair_ne (by simpa using this), s', t', hs', ht', ?_, ?_, rr.1, rr.2, ?_⟩
  · exact pasRefined_trunc.1 (wit_refinedD (witSt_trunc (ss.trans (dS_shape nIdle)) (jS_witSt (fBase_ok nIdle (ntfn_ok (Or.inl rfl))))))
  · exact pasRefined_trunc.1 (wit_refinedD (witSt_trunc (st.trans (dS_shape nAct)) (jS_witSt (fBase_ok nAct (ntfn_ok (Or.inr rfl))))))
  · intro h
    have e0 := congrFun ss.1 0
    have f0 := congrFun st.1 0
    rw [dS_k0] at e0 f0
    have := congrArg (fun σ : State DetExt => σ.kheap 0) h
    simp only [e0, f0] at this
    exact pair_ne (by simpa using this)

end

end Fl4ProofsA64.P4
