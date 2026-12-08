/-
P4 (DESIGN.md §9), confidentiality **C4 witness W4: TCB `setPriority` and `readRegisters`** (execution side `ConfInvTcbSched`, `ConfInvTcbRegs`; one-label policy).

The states are `wsT o`: the family `jS (fBase o)` with the subject's thread `1` current and the scheduler action `resumeCurThread` (`NoSwitch`), the runs differing in the hidden
notification `0`. `setPriority 1 prio` takes the current-thread branch (dequeue from `(d, p)`, new priority, enqueue at `(d, prio)`, `rescheduleRequired`): one outcome `spStep`
(`setPriority_out`), both outcomes `PasRefined`, `ReadsEquiv`, `AffectsEquiv` (`setPriority_rr`) and different. `readRegisters 1 false n` has the state unchanged
(`readRegisters_out`). The decoded invocation is given as `performInvocation` receives it (declared as for W1). No premises.
-/
import Fl4ProofsA64.P4.ConfTcbBaseD
import Fl4ProofsA64.P4.ConfInvTcbSched
import Fl4ProofsA64.P4.ConfWitCNode
import Fl4ProofsA64.P4.ConfWitFaultReply

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

def wsT (o : Notification) : State DetExt := schedUpd (curUpd (jS (fBase o)) 1) .resumeCurThread

theorem wS_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (wsT o) :=
  (jS_witSt (fBase_ok o (ntfn_ok ho))).of_eq rfl rfl rfl rfl

theorem wsT_k1 (o : Notification) : (wsT o).kheap 1 = some (.tcb (tcbF .running none)) := by
  show (jK (fBase o)) 1 = _
  simp [jK, fBase]

theorem wsT_ns (o : Notification) : NoSwitch (wsT o) := fun p h => by cases h

theorem spStep_other (σ : State DetExt) (t : ObjRef) (x : Tcb) (prio : Priority) :
    (spStep σ t x prio).kheap = Function.update σ.kheap t (some (.tcb { x with tcbPriority := prio })) ∧
      (spStep σ t x prio).cdt = σ.cdt ∧ (spStep σ t x prio).interruptIrqNode = σ.interruptIrqNode ∧
      (spStep σ t x prio).archState.armAsidTable = σ.archState.armAsidTable := by
  unfold spStep
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem spStep_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) (prio : Priority) :
    WitSt (spStep (wsT o) 1 (tcbF .running none) prio) := by
  have S := wS_witSt o ho
  obtain ⟨hk, hc, hi, ha⟩ := spStep_other (wsT o) 1 (tcbF .running none) prio
  have wr : WitTcb (tcbF .running none) := wt_run (fun _ h => nomatch h)
  have w : WitTcb { tcbF .running none with tcbPriority := prio } :=
    ⟨wr.c1, wr.c2, wr.c3, wr.c4, wr.c5, wr.c6, wr.c7, wr.sc, wr.vcpu, wr.run, wr.dom, wr.st, wr.rr, wr.bn, wr.buf⟩
  exact (S.upd 1 (Or.inr (Or.inl ⟨_, rfl, by decide, w⟩))).of_eq (σ' := spStep (wsT o) 1 (tcbF .running none) prio) hk hc hi ha

theorem spStep_k0 (o : Notification) (prio : Priority) : (spStep (wsT o) 1 (tcbF .running none) prio).kheap 0 = some (.notification o) := by
  rw [(spStep_other (wsT o) 1 (tcbF .running none) prio).1, Function.update_of_ne (by decide)]
  show (jK (fBase o)) 0 = _
  simp [jK, fBase]

/-- **W4**: `setPriority` of the subject's current thread, in two runs differing in the hidden notification. -/
theorem priority_witness (prio : Priority) :
    PasRefined (wAag gF ExL.lo) (wsT nIdle) ∧ PasRefined (wAag gF ExL.lo) (wsT nAct) ∧
    ReadsEquiv (wAag gF ExL.lo) (wsT nIdle) (wsT nAct) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (wsT nIdle) (wsT nAct) ∧ wsT nIdle ≠ wsT nAct ∧
    setPriority (Z := DetExt) 1 prio (wsT nIdle) = ({((), spStep (wsT nIdle) 1 (tcbF .running none) prio)}, False) ∧
    setPriority (Z := DetExt) 1 prio (wsT nAct) = ({((), spStep (wsT nAct) 1 (tcbF .running none) prio)}, False) ∧
    PasRefined (wAag gF ExL.lo) (spStep (wsT nIdle) 1 (tcbF .running none) prio) ∧
    PasRefined (wAag gF ExL.lo) (spStep (wsT nAct) 1 (tcbF .running none) prio) ∧
    ReadsEquiv (wAag gF ExL.lo) (spStep (wsT nIdle) 1 (tcbF .running none) prio) (spStep (wsT nAct) 1 (tcbF .running none) prio) ∧
    AffectsEquiv (wAag gF ExL.lo) ExL.lo (spStep (wsT nIdle) 1 (tcbF .running none) prio) (spStep (wsT nAct) 1 (tcbF .running none) prio) ∧
    spStep (wsT nIdle) 1 (tcbF .running none) prio ≠ spStep (wsT nAct) 1 (tcbF .running none) prio := by
  obtain ⟨hR, hA, hne⟩ := jS_pair (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  have D1 := (hR.curUpd_same 1).schedUpd_same .resumeCurThread
  have D2 := (hA.curUpd_same 1).schedUpd_any .resumeCurThread .resumeCurThread
  have rr := setPriority_rr (wAag gF ExL.lo) ExL.lo D1 D2 (wit_refined (wS_witSt nIdle (Or.inl rfl))) (tid := 1) (lo_owned (by decide))
    (wsT_k1 nIdle) (wsT_k1 nAct) prio
  refine ⟨wit_refined (wS_witSt nIdle (Or.inl rfl)), wit_refined (wS_witSt nAct (Or.inr rfl)), D1, D2, ?_,
    setPriority_out (wsT_k1 nIdle) (by decide) (wsT_ns nIdle), setPriority_out (wsT_k1 nAct) (by decide) (wsT_ns nAct),
    wit_refined (spStep_witSt nIdle (Or.inl rfl) prio), wit_refined (spStep_witSt nAct (Or.inr rfl) prio), rr.1, rr.2, ?_⟩
  · intro h
    have := congrArg (fun σ : State DetExt => σ.kheap 0) h
    simp only [wsT, schedUpd, curUpd, jS_kheap, jK, fBase] at this
    exact pair_ne (by simpa using this)
  · intro h
    have := congrArg (fun σ : State DetExt => σ.kheap 0) h
    simp only [spStep_k0] at this
    exact pair_ne (by simpa using this)

end

end Fl4ProofsA64.P4
