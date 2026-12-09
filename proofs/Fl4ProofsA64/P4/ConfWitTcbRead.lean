/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for `perf_tcb_read` and `perf_tcb_ntfn`** (`ConfInvTcbTop`) at `DetExt`, one-label policy `wAag gF ExL.lo`.

States `emb (wsT o)` (`ConfWitTcbTop`: the subject's running thread `1`, hidden notification `0` differing between the runs). The arm's precondition holds in both runs, the invocation has its outcome in both,
the outcomes are related by the arm's theorem and **differ** (hidden notification `0`). Both arms leave these states unchanged: `readRegisters` reads thread `1`; `notificationControl` is the unbind of a thread
with no bound notification (the bind case of `perf_tcb_ntfn` is not witnessed here). No premises.
-/
import Fl4ProofsA64.P4.ConfWitSchedTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem wsT_kD1 (o : Notification) : (emb (wsT o)).kheap 1 = some (.tcb (tcbF .running none)) := wsT_k1 o

theorem read_witness (block call canDonate : Bool) (n : Word) (ar : ArchCopyRegisterSets) :
    ReadsEquiv (wAag gF ExL.lo) (emb (wsT nIdle)) (emb (wsT nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wsT nIdle)) (emb (wsT nAct)) ∧
    ∃ x y, x ∈ ((performInvocation block call canDonate (.invokeTCB (.readRegisters 1 false n ar)) : PMonad DetExt (List Data)) (emb (wsT nIdle))).1 ∧
      y ∈ ((performInvocation block call canDonate (.invokeTCB (.readRegisters 1 false n ar)) : PMonad DetExt (List Data)) (emb (wsT nAct))).1 ∧
      x.1 = y.1 ∧ ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨R, A⟩ := wsT_pairD
  have mem : ∀ o, (Except.ok (((frame_registers ++ gp_registers).take (unat n)).map (archTcbContextGet (tcbF .running none).tcbArch).userRegs), emb (wsT o)) ∈
      ((performInvocation block call canDonate (.invokeTCB (.readRegisters 1 false n ar)) : PMonad DetExt (List Data)) (emb (wsT o))).1 := fun o => by
    show _ ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.readRegisters 1 false n ar)) (emb (wsT o))).1
    rw [readRegisters_out (wsT_kD1 o)]; exact Set.mem_singleton _
  have rr := perf_tcb_read (wAag gF ExL.lo) ExL.lo block call canDonate (t := 1) n ar (lo_owned (by decide)) _ _ R A
    ⟨_, wsT_kD1 nIdle⟩ ⟨_, wsT_kD1 nAct⟩ _ (mem nIdle) _ (mem nAct)
  exact ⟨R, A, _, _, mem nIdle, mem nAct, rr.1, rr.2.1, rr.2.2, wsT_neD⟩

theorem ntfn_unbind_witness (block call canDonate : Bool) :
    ReadsEquiv (wAag gF ExL.lo) (emb (wsT nIdle)) (emb (wsT nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wsT nIdle)) (emb (wsT nAct)) ∧
    ∃ x y, x ∈ ((performInvocation block call canDonate (.invokeTCB (.notificationControl 1 none)) : PMonad DetExt (List Data)) (emb (wsT nIdle))).1 ∧
      y ∈ ((performInvocation block call canDonate (.invokeTCB (.notificationControl 1 none)) : PMonad DetExt (List Data)) (emb (wsT nAct))).1 ∧
      x.1 = y.1 ∧ ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨R, A⟩ := wsT_pairD
  have u : ∀ o, (unbindNotification (Z := DetExt) 1) (emb (wsT o)) = ({((), emb (wsT o))}, False) := fun o => by
    unfold unbindNotification getTcbObjRef
    exact (nd_bind_one (threadGet_eq _ (wsT_kD1 o)) _).trans rfl
  have mem : ∀ o, (Except.ok [], emb (wsT o)) ∈
      ((performInvocation block call canDonate (.invokeTCB (.notificationControl 1 none)) : PMonad DetExt (List Data)) (emb (wsT o))).1 := fun o => by
    show _ ∈ ((NonDetE.liftE (do unbindNotification (Z := DetExt) 1; return ([] : List Data)) : PMonad DetExt (List Data)) (emb (wsT o))).1
    have h : (do unbindNotification (Z := DetExt) 1; return ([] : List Data)) (emb (wsT o)) = ({([], emb (wsT o))}, False) :=
      (nd_bind_one (u o) _).trans rfl
    have h' : (NonDetE.liftE (do unbindNotification (Z := DetExt) 1; return ([] : List Data)) : PMonad DetExt (List Data)) (emb (wsT o)) =
        ({(Except.ok [], emb (wsT o))}, False) :=
      (nd_bind_one h (fun x => (Pure.pure (Except.ok x) : NonDet (State DetExt) (Except Unit (List Data))))).trans rfl
    rw [h']; exact Set.mem_singleton _
  have rr := perf_tcb_ntfn (wAag gF ExL.lo) ExL.lo block call canDonate (t := 1) (lo_owned (by decide)) none _ _ R A trivial trivial
    _ (mem nIdle) _ (mem nAct)
  exact ⟨R, A, _, _, mem nIdle, mem nAct, rr.1, rr.2.1, rr.2.2, wsT_neD⟩

end

end Fl4ProofsA64.P4
