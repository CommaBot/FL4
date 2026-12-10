/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 TCB, `setMCPriority` and `setPriority`** (l4v `set_mcpriority_reads_respects`,
`set_priority_reads_respects`; port of the A64 `ConfInvTcbSched`, with a pending switch allowed).

The target is a readable thread, so its TCB is equal in both runs; its domain is one the subject reads (`hm`, `PasRefined.domMap`), so the
ready queue it is in is equal too and both runs take the same branch.
Scope, all [S]: `setPriority` of a **runnable** target (`reorderEp` / `reorderNtfn` of the queue a blocked thread waits in are not covered);
`RschPre` (readable pending switch target and its context), asked where the thread is queued or current. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfTcbBaseX
import Fl4Proofs.P4.ConfSchedOpsX
import Fl4Proofs.P4.ConfTopTimeX
import Fl4Proofs.P4.ConfFinAuxX
import Fl4Proofs.P4.ConfIpcBlockX1
import Fl4Proofs.P3.NtfnSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **`setMCPriority`**: one field of the target's TCB. -/
theorem setMcpriority_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (tid : ObjRef) (mcp : Priority) : ERun aag l (setMcpriority tid mcp : SMonad DetExt Unit) s t := fun x hx y hy => by
  have r := xfx_tcb_rr hI hA (f := fun tcb => { tcb with tcbMcpriority := mcp }) (p := tid) hx hy
  exact ⟨rfl, r.1, r.2⟩

/-- The writes of `setPriority` before it reschedules. -/
def xts_w (σ : State DetExt) (tid : ObjRef) (x : Tcb) (prio : Priority) : State DetExt :=
  rqMap (updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue tid)) tid (.tcb { x with tcbPriority := prio }))
    x.tcbDomain prio (tcbSchedEnqueue tid)

theorem xts_run {σ : State DetExt} {tid : ObjRef} {x : Tcb} {prio : Priority} (hk : σ.kheap tid = some (.tcb x))
    (hr : runnable x.tcbState) :
    setPriority (Z := DetExt) tid prio σ =
      if tid ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ tid = σ.curThread then rescheduleRequired (xts_w σ tid x prio)
      else ({((), updK σ tid (.tcb { x with tcbPriority := prio }))}, False) := by
  unfold setPriority
  rw [nd_bind_one (getThreadState_eq hk), if_pos hr]
  rw [nd_bind_one (threadGet_eq _ hk), nd_bind_one (threadGet_eq _ hk)]
  have g : getTcbQueue (Z := DetExt) x.tcbDomain x.tcbPriority σ = ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) := by
    unfold getTcbQueue; rw [nd_gets_bind]; rfl
  rw [nd_bind_one g, nd_gets_bind]
  by_cases h : tid ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ tid = σ.curThread
  · rw [if_pos h, if_pos h]
    have k1 : (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue tid)).kheap tid = some (.tcb x) := hk
    rw [nd_bind_one (tcbSchedAction_eqZ _ hk)]
    rw [nd_bind_one (show threadSetPriority (Z := DetExt) tid prio (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue tid)) =
      ({((), updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue tid)) tid (.tcb { x with tcbPriority := prio }))}, False) from
      threadSet_eq (fun tcb => { tcb with tcbPriority := prio }) k1)]
    have k2 : (updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue tid)) tid (.tcb { x with tcbPriority := prio })).kheap tid =
        some (.tcb { x with tcbPriority := prio }) := Function.update_self ..
    rw [nd_bind_one (tcbSchedAction_eqZ _ k2)]
    rfl
  · rw [if_neg h, if_neg h]
    exact threadSet_eq (fun tcb => { tcb with tcbPriority := prio }) hk

/-- A priority write keeps what `rescheduleRequired` asks for. -/
theorem xts_rsch {aag : PASX L} {σ : State DetExt} {tid : ObjRef} {x : Tcb} {prio : Priority} (h : RschPre aag σ)
    (hk : σ.kheap tid = some (.tcb x)) : RschPre aag (xts_w σ tid x prio) := by
  refine ⟨h.sw, fun q y sc ha hq hs => ?_⟩
  change Function.update σ.kheap tid (some (.tcb { x with tcbPriority := prio })) q = some (.tcb y) at hq
  by_cases e : q = tid
  · subst e
    rw [Function.update_self] at hq
    cases hq
    exact h.sc q x sc ha hk hs
  · rw [Function.update_of_ne e] at hq
    exact h.sc q y sc ha hq hs

/-- **`setPriority`** of a runnable target. -/
theorem setPriority_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tid : ObjRef} (ht : aag.canRead tid) {x : Tcb} (hk : s.kheap tid = some (.tcb x)) (hm : aag.objAbs tid ∈ aag.domainAbs x.tcbDomain)
    (hr : runnable x.tcbState) (hs : RschPre aag s) (prio : Priority) :
    ERun aag l (setPriority tid prio : SMonad DetExt Unit) s t := fun a ha b hb => by
  have hk' : t.kheap tid = some (.tcb x) := (xcl_kheap hI hA (Or.inl ht)).symm.trans hk
  have hq : s.readyQueues x.tcbDomain x.tcbPriority = t.readyQueues x.tcbDomain x.tcbPriority := by
    have hq := (hI.states _ ht).readyQueues x.tcbDomain ⟨_, hm, rfl⟩
    exact congrFun hq x.tcbPriority
  rw [xts_run hk hr] at ha
  rw [xts_run hk' hr, ← hq, ← hI.curThread] at hb
  by_cases h : tid ∈ s.readyQueues x.tcbDomain x.tcbPriority ∨ tid = s.curThread
  · rw [if_pos h] at ha hb
    have R1 := rqMap_readsX hI hA x.tcbDomain x.tcbPriority (tcbSchedDequeue tid)
    have W := xbl_write2 R1.1 R1.2 tid (a := .tcb { x with tcbPriority := prio }) (b := .tcb { x with tcbPriority := prio })
      trivial trivial (fun _ => rfl)
    have R2 := rqMap_readsX W.1 W.2 x.tcbDomain prio (tcbSchedEnqueue tid)
    exact resched_rr R2.1 R2.2 (xts_rsch hs hk) a ha b hb
  · rw [if_neg h] at ha hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    exact ⟨rfl, xbl_write2 hI hA tid trivial trivial (fun _ => rfl)⟩

end

end Fl4Proofs.P4
