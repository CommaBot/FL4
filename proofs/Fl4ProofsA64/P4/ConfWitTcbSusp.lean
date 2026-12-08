/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for `perf_tcb_suspend` and `perf_tcb_resume`** (`ConfInvTcbTop`) at `DetExt`, one-label policy `wAag gF ExL.lo`.

States `emb (wsT o)` (hidden notification `0` differing between the runs). `suspend` is run on the subject's running current thread `1`, `resume` on its inactive thread `5`; neither is blocked, so `CancelPre`
is its last case and `cancelIpc` only clears the fault (the blocked classes are not witnessed here). `SuspStart` / `RestStart`, their [P] part included, hold in both runs, the invocation has its outcome in both,
and the outcomes are related by the arm's theorem and **differ** (hidden notification `0`). No premises.
-/
import Fl4ProofsA64.P4.ConfWitTcbRead

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem liftRet_memW {n : SMonad DetExt Unit} {σ τ : State DetExt} (h : n σ = ({((), τ)}, False)) :
    (Except.ok [], τ) ∈ ((NonDetE.liftE (do n; return ([] : List Data)) : PMonad DetExt (List Data)) σ).1 := by
  have h1 : (do n; return ([] : List Data)) σ = ({([], τ)}, False) := (nd_bind_one h _).trans rfl
  have h2 : (NonDetE.liftE (do n; return ([] : List Data)) : PMonad DetExt (List Data)) σ = ({(Except.ok [], τ)}, False) :=
    (nd_bind_one h1 (fun x => (Pure.pure (Except.ok x) : NonDet (State DetExt) (Except Unit (List Data))))).trans rfl
  rw [h2]; exact Set.mem_singleton _

theorem wsT_kD5 (o : Notification) : (emb (wsT o)).kheap 5 = some (.tcb (tcbF .inactive none)) := wsT_k5 o

/-- The state after `cancelIpc` on a thread that is not blocked. -/
def cnS (o : Notification) (t : ObjRef) (x : Tcb) : State DetExt := updK (emb (wsT o)) t (.tcb { x with tcbFault := none })

theorem cnS_k (o : Notification) (t : ObjRef) (x : Tcb) : (cnS o t x).kheap t = some (.tcb { x with tcbFault := none }) := by simp [cnS, updK]

def suS (o : Notification) : State DetExt :=
  blockStep (susMid (cnS o 1 (tcbF .running none)) 1 { tcbF .running none with tcbFault := none }) 1 (xa { tcbF .running none with tcbFault := none }) .inactive

def reS (o : Notification) : State DetExt := blockStep (cnS o 5 (tcbF .inactive none)) 5 { tcbF .inactive none with tcbFault := none } .restart

theorem suS_k0 (o : Notification) : (suS o).kheap 0 = some (.notification o) := by
  unfold suS cnS
  rw [blockStep_kheap, Function.update_of_ne (by decide), susMid_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide), emb_wsT_k0]

theorem reS_k0 (o : Notification) : (reS o).kheap 0 = some (.notification o) := by
  unfold reS cnS
  rw [blockStep_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide), emb_wsT_k0]

theorem su_cancel (o : Notification) : (cancelIpc (Z := DetExt) 1) (emb (wsT o)) = ({((), cnS o 1 (tcbF .running none))}, False) :=
  cancelIpc_other_eq (wsT_kD1 o) rfl

theorem re_cancel (o : Notification) : (cancelIpc (Z := DetExt) 5) (emb (wsT o)) = ({((), cnS o 5 (tcbF .inactive none))}, False) :=
  cancelIpc_other_eq (wsT_kD5 o) rfl

theorem su_start (o : Notification) : SuspStart (wAag gF ExL.lo) 1 (emb (wsT o)) := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, wsT_kD1 o, rfl⟩))), fun r hr => ?_⟩
  rw [su_cancel] at hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  exact ⟨_, cnS_k o 1 _, Or.inl rfl⟩

theorem re_start (o : Notification) : RestStart (wAag gF ExL.lo) 5 (emb (wsT o)) := by
  refine ⟨_, wsT_kD5 o, fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, wsT_kD5 o, rfl⟩))), fun r hr => ?_⟩⟩
  rw [re_cancel] at hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  exact ⟨_, cnS_k o 5 _, rfl, Or.inl rfl⟩

theorem su_out (o : Notification) : (suspend (Z := DetExt) 1) (emb (wsT o)) = ({((), suS o)}, False) := by
  rw [suspend_eq, nd_bind_one (su_cancel o), suspRest_none (cnS_k o 1 _) rfl]
  rfl

theorem re_out (o : Notification) : (restart (Z := DetExt) 5) (emb (wsT o)) = ({((), reS o)}, False) := by
  rw [restart_eq, nd_bind_one (getThreadState_eq (wsT_kD5 o)), nd_bind_one (getTcbObjRef_eq (wsT_kD5 o))]
  have c : ¬runnable (tcbF .inactive none).tcbState = true ∧ ¬idle (tcbF .inactive none).tcbState := by
    constructor <;> simp [tcbF, runnable, idle]
  unfold NonDet.when
  rw [if_pos c, nd_bind_one (re_cancel o), show (tcbF .inactive none).tcbSchedContext = none from rfl, restRest_none (cnS_k o 5 _) rfl]
  rfl

theorem suspend_witness (block call canDonate : Bool) :
    ReadsEquiv (wAag gF ExL.lo) (emb (wsT nIdle)) (emb (wsT nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wsT nIdle)) (emb (wsT nAct)) ∧
    SuspStart (wAag gF ExL.lo) 1 (emb (wsT nIdle)) ∧ SuspStart (wAag gF ExL.lo) 1 (emb (wsT nAct)) ∧
    ∃ x y, x ∈ ((performInvocation block call canDonate (.invokeTCB (.suspend 1)) : PMonad DetExt (List Data)) (emb (wsT nIdle))).1 ∧
      y ∈ ((performInvocation block call canDonate (.invokeTCB (.suspend 1)) : PMonad DetExt (List Data)) (emb (wsT nAct))).1 ∧
      x.1 = y.1 ∧ ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨R, A⟩ := wsT_pairD
  have mem : ∀ o, (Except.ok [], suS o) ∈ ((performInvocation block call canDonate (.invokeTCB (.suspend 1)) : PMonad DetExt (List Data)) (emb (wsT o))).1 :=
    fun o => liftRet_memW (su_out o)
  have rr := perf_tcb_suspend (wAag gF ExL.lo) ExL.lo block call canDonate (t := 1) (lo_read (by decide)) _ _ R A (su_start nIdle) (su_start nAct)
    _ (mem nIdle) _ (mem nAct)
  refine ⟨R, A, su_start nIdle, su_start nAct, _, _, mem nIdle, mem nAct, rr.1, rr.2.1, rr.2.2, fun h => ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [suS_k0] at this
  exact pair_ne (by simpa using this)

theorem resume_witness (block call canDonate : Bool) :
    ReadsEquiv (wAag gF ExL.lo) (emb (wsT nIdle)) (emb (wsT nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wsT nIdle)) (emb (wsT nAct)) ∧
    RestStart (wAag gF ExL.lo) 5 (emb (wsT nIdle)) ∧ RestStart (wAag gF ExL.lo) 5 (emb (wsT nAct)) ∧
    ∃ x y, x ∈ ((performInvocation block call canDonate (.invokeTCB (.resume 5)) : PMonad DetExt (List Data)) (emb (wsT nIdle))).1 ∧
      y ∈ ((performInvocation block call canDonate (.invokeTCB (.resume 5)) : PMonad DetExt (List Data)) (emb (wsT nAct))).1 ∧
      x.1 = y.1 ∧ ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨R, A⟩ := wsT_pairD
  have mem : ∀ o, (Except.ok [], reS o) ∈ ((performInvocation block call canDonate (.invokeTCB (.resume 5)) : PMonad DetExt (List Data)) (emb (wsT o))).1 :=
    fun o => liftRet_memW (re_out o)
  have rr := perf_tcb_resume (wAag gF ExL.lo) ExL.lo block call canDonate (t := 5) (lo_read (by decide)) _ _ R A (re_start nIdle) (re_start nAct)
    _ (mem nIdle) _ (mem nAct)
  refine ⟨R, A, re_start nIdle, re_start nAct, _, _, mem nIdle, mem nAct, rr.1, rr.2.1, rr.2.2, fun h => ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [reS_k0] at this
  exact pair_ne (by simpa using this)

end

end Fl4ProofsA64.P4
