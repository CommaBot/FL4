/-
P4 (DESIGN.md §9), confidentiality **C4 witness W4: TCB `setPriority` and `readRegisters`** (execution side `ConfInvTcbSched`, `ConfInvTcbRegs`; one-label policy).

The states are `wsT o`: the family `jS (fBase o)` with the subject's thread `1` current and the scheduler action `resumeCurThread` (`NoSwitch`), the runs differing in the hidden
notification `0`. `setPriority 1 prio` takes the current-thread branch (dequeue from `(d, p)`, new priority, enqueue at `(d, prio)`, `rescheduleRequired`): one outcome `spStep`
(`setPriority_out`), both outcomes `PasRefined`, `ReadsEquiv`, `AffectsEquiv` (`setPriority_rr`) and different. `readRegisters 1 false n` has the state unchanged
(`readRegisters_out`). The decoded invocation is given as `performInvocation` receives it (declared as for W1). No premises.
-/
import Fl4ProofsA64.P4.ConfInvTcbSched
import Fl4ProofsA64.P4.ConfWitEmb
import Fl4ProofsA64.P4.ConfWitCNode
import Fl4ProofsA64.P4.ConfWitFaultReply

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

def wsT (o : Notification) : State Unit := schedUpd (curUpd (jS (fBase o)) 1) .resumeCurThread

theorem wS_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (wsT o) :=
  (jS_witSt (fBase_ok o (ntfn_ok ho))).of_eq rfl rfl rfl rfl

theorem wsT_k1 (o : Notification) : (wsT o).kheap 1 = some (.tcb (tcbF .running none)) := by
  show (jK (fBase o)) 1 = _
  simp [jK, fBase]

theorem wsT_ns (o : Notification) : NoSwitch (wsT o) := fun p h => by cases h

/-- `ConfInvTcbSched.spStep` at `Unit` (the witness states are `Unit` states, embedded by `emb`). -/
def spStepU (σ : State Unit) (t : ObjRef) (x : Tcb) (prio : Priority) : State Unit :=
  if t ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ t = σ.curThread then
    schedUpd (rqMap (updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t (.tcb { x with tcbPriority := prio }))
      x.tcbDomain prio (tcbSchedEnqueue t)) .chooseNewThread
  else updK σ t (.tcb { x with tcbPriority := prio })

theorem trunc_rqMap (s : State DetExt) (d : Domain) (p : Priority) (f : ReadyQueue → ReadyQueue) :
    trunc (rqMap s d p f) = rqMap (trunc s) d p f := by
  unfold rqMap; rw [rqUpd_eq, rqUpd_eq]; rfl

theorem trunc_updK (s : State DetExt) (p : ObjRef) (o : KernelObject) : trunc (updK s p o) = updK (trunc s) p o := rfl

theorem trunc_schedUpd (s : State DetExt) (a : SchedulerAction) : trunc (schedUpd s a) = schedUpd (trunc s) a := rfl

theorem trunc_spStep (σ : State Unit) (t : ObjRef) (x : Tcb) (prio : Priority) : trunc (spStep (emb σ) t x prio) = spStepU σ t x prio := by
  unfold spStep spStepU
  by_cases h : t ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ t = σ.curThread
  · rw [if_pos h, if_pos (show t ∈ (emb σ).readyQueues x.tcbDomain x.tcbPriority ∨ t = (emb σ).curThread from h)]
    rw [trunc_schedUpd, trunc_rqMap, trunc_updK, trunc_rqMap, trunc_emb]
  · rw [if_neg h, if_neg (show ¬(t ∈ (emb σ).readyQueues x.tcbDomain x.tcbPriority ∨ t = (emb σ).curThread) from h)]
    rw [trunc_updK, trunc_emb]

theorem spStepU_other (σ : State Unit) (t : ObjRef) (x : Tcb) (prio : Priority) :
    (spStepU σ t x prio).kheap = Function.update σ.kheap t (some (.tcb { x with tcbPriority := prio })) ∧
      (spStepU σ t x prio).cdt = σ.cdt ∧ (spStepU σ t x prio).interruptIrqNode = σ.interruptIrqNode ∧
      (spStepU σ t x prio).archState.armAsidTable = σ.archState.armAsidTable := by
  unfold spStepU
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem spStepU_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) (prio : Priority) :
    WitSt (spStepU (wsT o) 1 (tcbF .running none) prio) := by
  have S := wS_witSt o ho
  obtain ⟨hk, hc, hi, ha⟩ := spStepU_other (wsT o) 1 (tcbF .running none) prio
  have wr : WitTcb (tcbF .running none) := wt_run (fun _ h => nomatch h)
  have w : WitTcb { tcbF .running none with tcbPriority := prio } :=
    ⟨wr.c1, wr.c2, wr.c3, wr.c4, wr.c5, wr.c6, wr.c7, wr.sc, wr.vcpu, wr.run, wr.dom, wr.st, wr.rr, wr.bn, wr.buf⟩
  exact (S.upd 1 (Or.inr (Or.inl ⟨_, rfl, by decide, w⟩))).of_eq (σ' := spStepU (wsT o) 1 (tcbF .running none) prio) hk hc hi ha

theorem spStepU_k0 (o : Notification) (prio : Priority) : (spStepU (wsT o) 1 (tcbF .running none) prio).kheap 0 = some (.notification o) := by
  rw [(spStepU_other (wsT o) 1 (tcbF .running none) prio).1, Function.update_of_ne (by decide)]
  show (jK (fBase o)) 0 = _
  simp [jK, fBase]

/-- **W4 at `DetExt`**: `setPriority` of the subject's current thread, in two runs differing in the hidden notification (the `Unit` witness states embedded by `emb`; E2-side `setPriority_rr`). -/
theorem priority_witness (prio : Priority) :
    PasRefined (wAag gF ExL.lo) (emb (wsT nIdle)) ∧ PasRefined (wAag gF ExL.lo) (emb (wsT nAct)) ∧
    ReadsEquiv (wAag gF ExL.lo) (emb (wsT nIdle)) (emb (wsT nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wsT nIdle)) (emb (wsT nAct)) ∧
    emb (wsT nIdle) ≠ emb (wsT nAct) ∧
    setPriority (Z := DetExt) 1 prio (emb (wsT nIdle)) = ({((), spStep (emb (wsT nIdle)) 1 (tcbF .running none) prio)}, False) ∧
    setPriority (Z := DetExt) 1 prio (emb (wsT nAct)) = ({((), spStep (emb (wsT nAct)) 1 (tcbF .running none) prio)}, False) ∧
    PasRefined (wAag gF ExL.lo) (spStep (emb (wsT nIdle)) 1 (tcbF .running none) prio) ∧
    PasRefined (wAag gF ExL.lo) (spStep (emb (wsT nAct)) 1 (tcbF .running none) prio) ∧
    ReadsEquiv (wAag gF ExL.lo) (spStep (emb (wsT nIdle)) 1 (tcbF .running none) prio) (spStep (emb (wsT nAct)) 1 (tcbF .running none) prio) ∧
    AffectsEquiv (wAag gF ExL.lo) ExL.lo (spStep (emb (wsT nIdle)) 1 (tcbF .running none) prio) (spStep (emb (wsT nAct)) 1 (tcbF .running none) prio) ∧
    spStep (emb (wsT nIdle)) 1 (tcbF .running none) prio ≠ spStep (emb (wsT nAct)) 1 (tcbF .running none) prio := by
  obtain ⟨hR, hA, hne⟩ := jS_pair (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  have D1 := ReadsEquiv.emb ((hR.curUpd_same 1).schedUpd_same .resumeCurThread)
  have D2 := AffectsEquiv.emb ((hA.curUpd_same 1).schedUpd_any .resumeCurThread .resumeCurThread)
  have hpI : PasRefined (wAag gF ExL.lo) (emb (wsT nIdle)) := pasRefined_emb.2 (wit_refined (wS_witSt nIdle (Or.inl rfl)))
  have hpA : PasRefined (wAag gF ExL.lo) (emb (wsT nAct)) := pasRefined_emb.2 (wit_refined (wS_witSt nAct (Or.inr rfl)))
  have rr := setPriority_rr (wAag gF ExL.lo) ExL.lo D1 D2 hpI (tid := 1) (lo_owned (by decide))
    (wsT_k1 nIdle) (wsT_k1 nAct) prio
  refine ⟨hpI, hpA, D1, D2, ?_,
    setPriority_out (wsT_k1 nIdle) (by decide) (wsT_ns nIdle), setPriority_out (wsT_k1 nAct) (by decide) (wsT_ns nAct),
    pasRefined_trunc.1 (by rw [trunc_spStep]; exact wit_refined (spStepU_witSt nIdle (Or.inl rfl) prio)),
    pasRefined_trunc.1 (by rw [trunc_spStep]; exact wit_refined (spStepU_witSt nAct (Or.inr rfl) prio)), rr.1, rr.2, ?_⟩
  · intro h
    have := congrArg (fun σ : State DetExt => σ.kheap 0) h
    have h0 : ∀ o, (emb (wsT o)).kheap 0 = some (.notification o) := fun o => by
      simp only [wsT, schedUpd, curUpd, jS_kheap, jK, fBase, emb]; simp
    simp only [h0] at this
    exact pair_ne (by simpa using this)
  · intro h
    have := congrArg (fun σ : State DetExt => σ.kheap 0) h
    have h0 : ∀ o, (spStep (emb (wsT o)) 1 (tcbF .running none) prio).kheap 0 = some (.notification o) := fun o => by
      have := congrArg (fun σ : State Unit => σ.kheap 0) (trunc_spStep (wsT o) 1 (tcbF .running none) prio)
      exact (this.trans (spStepU_k0 o prio))
    simp only [h0] at this
    exact pair_ne (by simpa using this)

end

end Fl4ProofsA64.P4
