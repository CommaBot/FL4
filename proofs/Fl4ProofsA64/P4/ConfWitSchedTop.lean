/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witness for `perf_tcb_sched_none`** (`ConfInvTcbSchedTop`: `threadControlSched` without a fault handler) at `DetExt`, one-label policy `wAag gF ExL.lo`.

The states are `ConfWitScArm.wbS` (the subject's running thread `1` current, `NoSwitch`, the unbound context `7`, hidden notification `0` differing between the runs). The invocation sets the maximum priority,
sets the priority and binds the context `7`, so all three stages run. `SchedPre` (all [S]/[P] scope facts) holds in both runs, the invocation has its outcome in both, and the outcomes are equal in value,
`ReadsEquiv` / `AffectsEquiv` (`perf_tcb_sched_none`) and **differ** (hidden notification `0`). No premises.
-/
import Fl4ProofsA64.P4.ConfWitScArm
import Fl4ProofsA64.P4.ConfInvTcbSchedTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem bindE_oneW {α β : Type} {m : PMonad DetExt α} {f : α → PMonad DetExt β} {σ s' : State DetExt} {a : α}
    (h : m σ = ({(Except.ok a, s')}, False)) : (m >>= f) σ = f a s' :=
  (nd_bind_one (σ := State DetExt) (m := m) h (ExceptT.bindCont f)).trans rfl

theorem liftE_bind_oneW {α β : Type} {m : SMonad DetExt α} {f : α → PMonad DetExt β} {σ s' : State DetExt} {a : α}
    (h : m σ = ({(a, s')}, False)) : ((NonDetE.liftE m : PMonad DetExt α) >>= f) σ = f a s' :=
  bindE_oneW ((nd_bind_one h (fun x => (Pure.pure (Except.ok x) : NonDet (State DetExt) (Except PreemptError α)))).trans rfl)

/-- The thread after `setMcpriority 5`. -/
def tsX1 : Tcb := { tcbF .running none with tcbMcpriority := 5 }
/-- The thread after `setPriority 7`. -/
def tsX2 : Tcb := { tsX1 with tcbPriority := 7 }

def tsS1 (o : Notification) : State DetExt := updK (emb (wbS o)) 1 (.tcb tsX1)
def tsS2 (o : Notification) : State DetExt := spStep (tsS1 o) 1 tsX1 7
def tsS3 (o : Notification) : State DetExt := scbStep (tsS2 o) 7 1 scBw 0 tsX2

def tsInv : TcbInvocation := .threadControlSched 1 (1, []) none (some (5, 0)) (some (7, 0)) (some (some 7))

section
variable (o : Notification)

theorem tsS1_k1 : (tsS1 o).kheap 1 = some (.tcb tsX1) := by simp [tsS1, updK]

theorem tsS1_same : SameSc 1 (emb (wbS o)) (tsS1 o) := mcp_same (wbS_k1 o) 5

theorem tsS2_same : SameSc 1 (tsS1 o) (tsS2 o) := prio_same (tsS1_k1 o) 7

theorem tsS2_k1 : (tsS2 o).kheap 1 = some (.tcb tsX2) := by
  unfold tsS2 spStep
  split_ifs <;> simp [schedUpd, rqMap, rqUpd, updK, tsX2]

theorem tsS2_k7 : (tsS2 o).kheap 7 = some (.schedContext scBw 0) := by
  rw [(tsS2_same o).1 7 (by decide), (tsS1_same o).1 7 (by decide), wbS_k7]

theorem tsS2_ns : NoSwitch (tsS2 o) := (tsS2_same o).2.2.2 ((tsS1_same o).2.2.2 (wbS_ns o))

theorem tsS3_k0 : (tsS3 o).kheap 0 = some (.notification o) := by
  unfold tsS3
  rw [scbStep_k0 _ _ _ _ (by decide) (by decide), (tsS2_same o).1 0 (by decide), (tsS1_same o).1 0 (by decide), wbS_k0]

theorem ts_out : (invokeTcb (Z := DetExt) tsInv) (emb (wbS o)) = ({(Except.ok [], tsS3 o)}, False) := by
  have h1 : (setMcpriority (Z := DetExt) 1 5) (emb (wbS o)) = ({((), tsS1 o)}, False) := setMcpriority_out (wbS_k1 o)
  have h2 : (setPriority (Z := DetExt) 1 7) (tsS1 o) = ({((), tsS2 o)}, False) :=
    setPriority_out (tsS1_k1 o) (by rfl) ((tsS1_same o).2.2.2 (wbS_ns o))
  have h3 : (schedContextBindTcb (Z := DetExt) 7 1) (tsS2 o) = ({((), tsS3 o)}, False) :=
    schedContextBindTcb_eq (tsS2_k1 o) (tsS2_k7 o) rfl rfl scBw_ne (scBw_refill (tsS2 o).curTime).1 (scBw_refill (tsS2 o).curTime).2 (tsS2_ns o)
  unfold tsInv invokeTcb
  refine (bindE_oneW (a := ()) (s' := emb (wbS o)) rfl).trans ?_
  exact (liftE_bind_oneW h1).trans ((liftE_bind_oneW h2).trans ((liftE_bind_oneW h3).trans rfl))

end

theorem sched_none_witness (block call canDonate : Bool) :
    PasRefined (wAag gF ExL.lo) (emb (wbS nIdle)) ∧ PasRefined (wAag gF ExL.lo) (emb (wbS nAct)) ∧
    ReadsEquiv (wAag gF ExL.lo) (emb (wbS nIdle)) (emb (wbS nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wbS nIdle)) (emb (wbS nAct)) ∧
    SchedPre (wAag gF ExL.lo) 1 (some (7, 0)) (some (some 7)) (emb (wbS nIdle)) ∧ SchedPre (wAag gF ExL.lo) 1 (some (7, 0)) (some (some 7)) (emb (wbS nAct)) ∧
    ∃ x y, x ∈ ((performInvocation block call canDonate (.invokeTCB tsInv) : PMonad DetExt (List Data)) (emb (wbS nIdle))).1 ∧
      y ∈ ((performInvocation block call canDonate (.invokeTCB tsInv) : PMonad DetExt (List Data)) (emb (wbS nAct))).1 ∧
      x.1 = y.1 ∧ ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨R, A⟩ := wbS_equiv
  have P : ∀ o, o = nIdle ∨ o = nAct → PasRefined (wAag gF ExL.lo) (emb (wbS o)) := fun o ho => pasRefined_emb.2 (wit_refined (wbS_witSt o ho))
  have pre : ∀ o, o = nIdle ∨ o = nAct → SchedPre (wAag gF ExL.lo) 1 (some (7, 0)) (some (some 7)) (emb (wbS o)) := fun o ho =>
    ⟨⟨_, wbS_k1 o, fun _ => ⟨by rfl, wbS_ns o, P o ho⟩⟩, lo_read (by decide),
      ⟨_, scBw, 0, wbS_k1 o, wbS_k7 o, rfl, rfl, scBw_ne, (scBw_refill (emb (wbS o)).curTime).1, (scBw_refill (emb (wbS o)).curTime).2, wbS_ns o⟩⟩
  have mem : ∀ o, (Except.ok [], tsS3 o) ∈ ((performInvocation block call canDonate (.invokeTCB tsInv) : PMonad DetExt (List Data)) (emb (wbS o))).1 :=
    fun o => by
      show _ ∈ ((invokeTcb (Z := DetExt) tsInv) (emb (wbS o))).1
      rw [ts_out o]; exact Set.mem_singleton _
  have rr := perf_tcb_sched_none (wAag gF ExL.lo) ExL.lo block call canDonate (target := 1) (slot := (1, [])) (mcp := some (5, 0)) (prio := some (7, 0))
    (sc := some (some 7)) (lo_owned (by decide)) (lo_read (by decide)) _ _ R A (pre _ (Or.inl rfl)) (pre _ (Or.inr rfl)) _ (mem nIdle) _ (mem nAct)
  refine ⟨P _ (Or.inl rfl), P _ (Or.inr rfl), R, A, pre _ (Or.inl rfl), pre _ (Or.inr rfl), _, _, mem nIdle, mem nAct, rr.1, rr.2.1, rr.2.2, ?_⟩
  intro h
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [tsS3_k0] at this
  exact pair_ne (by simpa using this)

end

end Fl4ProofsA64.P4
