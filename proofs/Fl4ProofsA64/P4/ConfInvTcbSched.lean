/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `setPriority`** (`invokeTcb`'s `threadControlSched`, l4v `set_priority_reads_respects`), for a **runnable target**.

`setPriority t prio` of a runnable thread: when it is in its ready queue or is the current thread, dequeue it from `(d, p)`, set the priority, enqueue it at `(d, prio)`
and `rescheduleRequired`; otherwise only set the priority. One outcome (`setPriority_out`: `spStep`). The target is the subject's (a thread cap confers `control`, which stays in one
label) and so are its domain's queues (`PasRefined.domMap`: the thread's label is one of the domain's labels), hence the queue is equal in two related runs, the branch is the same,
and every write is a function of equal data (`rqMap_equiv`, `write2_equiv`).

**Scope [S]**: `NoSwitch` (removed by C5); a **non-runnable** target (`reorderEp` / `reorderNtfn` of the queue it waits in) is not covered. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTcbBaseD
import Fl4ProofsA64.P4.ConfInvTcbRegs

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The state after `setPriority t prio` of a runnable thread. -/
def spStep (σ : State DetExt) (t : ObjRef) (x : Tcb) (prio : Priority) : State DetExt :=
  if t ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ t = σ.curThread then
    schedUpd (rqMap (updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t (.tcb { x with tcbPriority := prio }))
      x.tcbDomain prio (tcbSchedEnqueue t)) .chooseNewThread
  else updK σ t (.tcb { x with tcbPriority := prio })

theorem setPriority_out {σ : State DetExt} {t : ObjRef} {x : Tcb} {prio : Priority} (hk : σ.kheap t = some (.tcb x))
    (hr : runnable x.tcbState) (hs : NoSwitch σ) :
    setPriority (Z := DetExt) t prio σ = ({((), spStep σ t x prio)}, False) := by
  unfold setPriority
  rw [nd_bind_one (getThreadState_eq hk), if_pos hr]
  rw [nd_bind_one (threadGet_eq _ hk), nd_bind_one (threadGet_eq _ hk)]
  have g : getTcbQueue (Z := DetExt) x.tcbDomain x.tcbPriority σ = ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) := by
    unfold getTcbQueue; rw [nd_gets_bind]; rfl
  rw [nd_bind_one g, nd_gets_bind]
  unfold spStep
  by_cases h : t ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ t = σ.curThread
  · rw [if_pos h, if_pos h]
    have k1 : (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)).kheap t = some (.tcb x) := hk
    rw [nd_bind_one (tcbSchedAction_eq _ hk)]
    rw [nd_bind_one (show threadSetPriority (Z := DetExt) t prio (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) =
      ({((), updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t (.tcb { x with tcbPriority := prio }))}, False) from
      threadSet_eq (fun tcb => { tcb with tcbPriority := prio }) k1)]
    have k2 : (updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t (.tcb { x with tcbPriority := prio })).kheap t =
        some (.tcb { x with tcbPriority := prio }) := by rw [updK_kheap, Function.update_self]
    rw [nd_bind_one (tcbSchedAction_eq _ k2)]
    exact rescheduleRequired_eq (fun p => hs p)
  · rw [if_neg h, if_neg h]
    exact threadSet_eq (fun tcb => { tcb with tcbPriority := prio }) hk


/-- **`setPriority` respects reads** for a runnable target of the subject's label (`PasRefined` in both runs: the target's domain is one of the subject's). -/
theorem setPriority_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hps : PasRefined aag s) {tid : ObjRef} (hown : aag.objAbs tid = aag.subject) {xs xt : Tcb} (hks : s.kheap tid = some (.tcb xs))
    (hkt : t.kheap tid = some (.tcb xt)) (prio : Priority) :
    ReadsEquiv aag (spStep s tid xs prio) (spStep t tid xt prio) ∧ AffectsEquiv aag l (spStep s tid xs prio) (spStep t tid xt prio) := by
  have e := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown) : aag.canRead tid ∨ aag.canAffect l tid)
  rw [hks, hkt] at e
  obtain rfl : xs = xt := by simpa using e
  have hd : aag.canReadDomain xs.tcbDomain := ⟨aag.objAbs tid, hps.domMap tid xs hks, by
    show SubjectReads aag.policy aag.subject (aag.objAbs tid)
    rw [hown]; exact SubjectReads.lrefl⟩
  have hq : s.readyQueues xs.tcbDomain xs.tcbPriority = t.readyQueues xs.tcbDomain xs.tcbPriority := by
    obtain ⟨l', hm, hr⟩ := hd
    have hqd : s.readyQueues xs.tcbDomain = t.readyQueues xs.tcbDomain := (hI.states l' hr).readyQueues xs.tcbDomain ⟨l', hm, rfl⟩
    exact congrFun hqd xs.tcbPriority
  unfold spStep
  rw [← hq, ← hI.curThread]
  by_cases h : tid ∈ s.readyQueues xs.tcbDomain xs.tcbPriority ∨ tid = s.curThread
  · rw [if_pos h, if_pos h]
    have R1 := rqMap_equiv hI hA xs.tcbDomain xs.tcbPriority (tcbSchedDequeue tid)
    have W := write2_equiv R1.1 R1.2 tid (NonArch.tcb { xs with tcbPriority := prio }) (NonArch.tcb { xs with tcbPriority := prio }) (fun _ => rfl)
    have R2 := rqMap_equiv W.1 W.2 xs.tcbDomain prio (tcbSchedEnqueue tid)
    exact ⟨R2.1.schedUpd_same _, R2.2.schedUpd_any _ _⟩
  · rw [if_neg h, if_neg h]
    exact write2_equiv hI hA tid (NonArch.tcb { xs with tcbPriority := prio }) (NonArch.tcb { xs with tcbPriority := prio }) (fun _ => rfl)


/-! ### `setMCPriority` -/

theorem setMcpriority_out {σ : State DetExt} {t : ObjRef} {x : Tcb} {mcp : Priority} (hk : σ.kheap t = some (.tcb x)) :
    setMcpriority (Z := DetExt) t mcp σ = ({((), updK σ t (.tcb { x with tcbMcpriority := mcp }))}, False) :=
  threadSet_eq (fun tcb => { tcb with tcbMcpriority := mcp }) hk

theorem setMcpriority_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {tid : ObjRef} (hown : aag.objAbs tid = aag.subject) {xs xt : Tcb} (hks : s.kheap tid = some (.tcb xs))
    (hkt : t.kheap tid = some (.tcb xt)) (mcp : Priority) :
    ReadsEquiv aag (updK s tid (.tcb { xs with tcbMcpriority := mcp })) (updK t tid (.tcb { xt with tcbMcpriority := mcp })) ∧
      AffectsEquiv aag l (updK s tid (.tcb { xs with tcbMcpriority := mcp })) (updK t tid (.tcb { xt with tcbMcpriority := mcp })) := by
  have e := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown) : aag.canRead tid ∨ aag.canAffect l tid)
  rw [hks, hkt] at e
  obtain rfl : xs = xt := by simpa using e
  exact write2_equiv hI hA tid (NonArch.tcb _) (NonArch.tcb _) (fun _ => rfl)

end

end Fl4ProofsA64.P4
