/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4 TCB, the witness for `writeRegisters` resuming the current thread**, on the world of
`ConfWitTcbX` (current thread `xwp_t1`, running; the two worlds differ at the hidden thread). `invokeTcb (writeRegisters xwp_t1 true [] …)`
writes the restart PC into the next PC, `restart` of the running current thread does nothing (`xc4w_restart_nop`) and, the target being
current, the scheduler is told to reschedule. Entry and exit `PasRefined`, runs on both sides, results equal, exits related and different.
Not covered: `copyRegisters` resuming (the restart of a thread that is not running), values to write. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitTcbX
import Fl4Proofs.P4.ConfC4TcbAllX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwc4t_ctx : UserContext :=
  ⟨(archTcbContextGet xwtcb_tcb1.tcbArch).userFpuState,
    Function.update (archTcbContextGet xwtcb_tcb1.tcbArch).userRegs .nextIP ((archTcbContextGet xwtcb_tcb1.tcbArch).userRegs .faultIP)⟩
def xwc4t_tcb : Tcb := { xwtcb_tcb1 with tcbArch := archTcbContextSet xwc4t_ctx xwtcb_tcb1.tcbArch }
def xwc4t_T (q : Priority) : State DetExt :=
  { updHeap (xwtcb_S q) xwp_t1 (.tcb xwc4t_tcb) with schedulerAction := .chooseNewThread }

theorem xwc4t_zw {α β : Type} (f : α → β → NonDet UserContext Unit) (l : List α) :
    NonDet.zipWithM f l ([] : List β) = NonDet.pure [] := by
  cases l <;> rfl

theorem xwc4t_run (q : Priority) : (Except.ok [], xwc4t_T q) ∈
    ((invokeTcb (.writeRegisters xwp_t1 true [] ArchDefaultExtraRegisters) : PMonad DetExt (List Data)) (xwtcb_S q)).1 := by
  have h1 : (xwtcb_S q).kheap xwp_t1 = some (.tcb xwtcb_tcb1) := rfl
  unfold invokeTcb
  refine ⟨([], xwc4t_T q), ?_, rfl⟩
  refine bind_ex (xwp_t1, xwtcb_S q) rfl ?_
  refine bind_ex (false, xwtcb_S q) rfl ?_
  refine bind_ex ((), updHeap (xwtcb_S q) xwp_t1 (.tcb xwc4t_tcb)) ?_ ?_
  · unfold asUser
    refine bind_ex (xwtcb_tcb1, xwtcb_S q) ?_ (bind_ex (_, _) rfl ?_)
    · unfold NonDet.getsThe getTcb readObject
      rw [h1]; rfl
    refine bind_ex (((), xwc4t_ctx), xwtcb_S q) ?_ ?_
    · refine ⟨?_, rfl⟩
      refine bind_ex (([] : List Unit), _) (by rw [xwc4t_zw]; rfl) (bind_ex (_, _) rfl ?_)
      exact rfl
    refine bind_ex (xwc4t_tcb, xwtcb_S q) rfl (bind_ex (_, _) (setObject_mk h1 rfl) rfl)
  refine bind_ex ((), updHeap (xwtcb_S q) xwp_t1 (.tcb xwc4t_tcb)) ?_ (bind_ex ((), updHeap (xwtcb_S q) xwp_t1 (.tcb xwc4t_tcb)) ?_
    (bind_ex ((), xwc4t_T q) ?_ rfl))
  · unfold archPostModifyRegisters NonDet.when
    rw [if_neg (by simp)]
    exact rfl
  · unfold NonDet.when
    rw [if_pos rfl]
    rw [xc4w_restart_nop (d := xwp_t1) ⟨xwc4t_tcb, by simp [updHeap], by simp [xwc4t_tcb, xwtcb_tcb1, xww_tcb, defaultTcb, runnable]⟩]
    exact Set.mem_singleton _
  · unfold NonDet.when
    rw [if_pos rfl]
    unfold rescheduleRequired
    refine bind_ex (SchedulerAction.resumeCurThread, _) rfl ?_
    dsimp only
    first | exact rfl | exact bind_ex (_, _) rfl rfl

theorem xwc4t_refined (q : Priority) : PasRefined wAagSX (xwc4t_T q) := by
  obtain ⟨a1, a2, a3, -, -⟩ := xwtcb_lo
  have ok1 : xws_Ok xwp_t1 (.tcb xwc4t_tcb) := by
    refine ⟨by simp [xww_ObjL, xwc4t_tcb, xwtcb_tcb1, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3],
      fun i c e => ?_⟩
    have : c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwc4t_tcb, xwtcb_tcb1, xww_tcb, defaultTcb] at e
      split_ifs at e <;> simp_all
    subst this
    exact xws_null _
  have p : PasRefined wAagSX (updHeap (xwtcb_S q) xwp_t1 (.tcb xwc4t_tcb)) :=
    xws_refined (xwtcb_upd (fun _ _ h => xwtcb_ok h) ok1) rfl rfl rfl
  exact PasRefined.of_same p rfl rfl rfl rfl

/-- **The `writeRegisters` witness, resuming the current thread.** -/
theorem xwc4t_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwtcb_S 0) ∧ PasRefined wAagSX (xwtcb_S 1) ∧
    xwtcb_S 0 ≠ xwtcb_S 1 ∧ RschPre wAagSX (xwtcb_S 0) ∧
    ∃ x y, x ∈ ((invokeTcb (.writeRegisters xwp_t1 true [] ArchDefaultExtraRegisters) : PMonad DetExt (List Data)) (xwtcb_S 0)).1 ∧
      y ∈ ((invokeTcb (.writeRegisters xwp_t1 true [] ArchDefaultExtraRegisters) : PMonad DetExt (List Data)) (xwtcb_S 1)).1 ∧
      x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have j := xwtcb_joint
  have pre : RschPre wAagSX (xwtcb_S 0) := ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  have hx := xwc4t_run 0
  have hy := xwc4t_run 1
  have r := writeRegisters_resume_cur_rr j.2.2.1 j.2.2.2.1 (xwp_read (p := xwp_t1) (by decide)) [] ArchDefaultExtraRegisters
    (x := xwtcb_tcb1) rfl (by simp [xwtcb_tcb1, xww_tcb, defaultTcb, runnable]) pre _ hx _ hy
  exact ⟨xwp_wfNI, j.1, j.2.1, j.2.2.2.2.2.2, pre, _, _, hx, hy, r.1, r.2.1, r.2.2, xwc4t_refined 0,
    xwc4t_refined 1, xwtcb_ne rfl rfl⟩

end

end Fl4Proofs.P4
