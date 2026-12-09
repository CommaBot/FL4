/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4 TCB, the witness for `copyRegisters` resuming the target**, on the exits of the `suspend`
witness of `ConfWitTcb2X`: `invokeTcb (copyRegisters xwtcb_t3 xwp_t1 false true false false …)` restarts the suspended thread `xwtcb_t3`
(`cancelIpc`, the `restart` state; the same run as the `resume` witness) and, it not being the current thread, writes its error register.
Entry and exit `PasRefined`, runs on both sides, results equal, exits related and different, `copyRegisters_resume_rr` with its premises
discharged. Not covered: copying registers (`frame`, `integer`), a thread with a context. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitTcb2X
import Fl4Proofs.P4.ConfC4CopyResumeX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwc4t_z : Tcb := { cx_x1 xwtcbb_z with tcbState := .restart }
def xwc4t_zc : UserContext :=
  ⟨(archTcbContextGet xwc4t_z.tcbArch).userFpuState, Function.update (archTcbContextGet xwc4t_z.tcbArch).userRegs .errorRegister 0⟩
def xwc4t_z' : Tcb := { xwc4t_z with tcbArch := archTcbContextSet xwc4t_zc xwc4t_z.tcbArch }
def xwc4t_W (q : Priority) : State DetExt := updHeap (xwtcbb_Y q) xwtcb_t3 (.tcb xwc4t_z')

theorem xwc4t_Yk (q : Priority) : (xwtcbb_Y q).kheap xwtcb_t3 = some (.tcb xwc4t_z) := by
  rw [xwtcbb_Yheap]; simp [xwtcbb_E, updHeap, xwc4t_z]

theorem xwc4t_Wheap (q : Priority) : (xwc4t_W q).kheap = (xwtcbb_E q xwc4t_z').kheap := by
  have h := xwtcbb_Yheap q
  show Function.update (xwtcbb_Y q).kheap _ _ = _
  rw [h]
  exact Function.update_idem ..

theorem xwc4t_cur (q : Priority) : (xwtcbb_Y q).curThread = xwp_t1 := by
  unfold xwtcbb_Y xtrs_st stsAct xwtcbb_X xbl_blockStep
  split_ifs <;> rfl

theorem xwc4t_restart (q : Priority) : (restart xwtcb_t3 : SMonad DetExt Unit) (xwtcbb_X q) = ({((), xwtcbb_Y q)}, False) := by
  have k := xwtcbb_Xk q
  have k' : (updK (xwtcbb_X q) xwtcb_t3 (.tcb (cx_x1 xwtcbb_z))).kheap xwtcb_t3 = some (.tcb (cx_x1 xwtcbb_z)) := by
    rw [updK_kheap, Function.update_self]
  have ns : schedulable xwtcb_t3 (xwtcbb_Y q) = false := by
    have e : (xwtcbb_Y q).kheap xwtcb_t3 = some (.tcb { cx_x1 xwtcbb_z with tcbState := .restart }) := by
      rw [xwtcbb_Yheap]; simp [xwtcbb_E, updHeap]
    have c : xwtcbb_z.tcbSchedContext = none := rfl
    simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4Spec.tcbOf, Fl4Spec.scOf, e, c]
  unfold restart
  rw [nd_bind_one (getThreadState_eq k), nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext xwtcb_t3 (xwtcbb_X q) =
    ({(none, xwtcbb_X q)}, False) from threadGet_eq _ k)]
  unfold NonDet.when
  rw [if_pos (show ¬runnable xwtcbb_z.tcbState ∧ ¬idle xwtcbb_z.tcbState by constructor <;> decide),
    nd_bind_one (cx_cancel_other k rfl), xtrs_tail_run (scOpt := none) k' (fun _ h => by cases h)]
  show (testPossibleSwitchTo xwtcb_t3 : SMonad DetExt Unit) (xwtcbb_Y q) = _
  unfold testPossibleSwitchTo
  rw [nd_gets_bind, ns]
  rfl

theorem xwc4t_cpRun (q : Priority) : (Except.ok [], xwc4t_W q) ∈
    ((invokeTcb (.copyRegisters xwtcb_t3 xwp_t1 false true false false ArchDefaultExtraRegisters) : PMonad DetExt (List Data))
      (xwtcbb_X q)).1 := by
  have hk := xwc4t_Yk q
  have ne : xwtcb_t3 ≠ (xwtcbb_Y q).curThread := by rw [xwc4t_cur]; decide
  unfold invokeTcb
  refine ⟨([], xwc4t_W q), ?_, rfl⟩
  refine bind_ex ((), xwtcbb_X q) (xc4c_wf _ _) ?_
  refine bind_ex ((), xwtcbb_Y q) (by unfold NonDet.when; rw [if_pos rfl, xwc4t_restart]; rfl) ?_
  refine bind_ex (false, xwtcbb_Y q) rfl ?_
  refine bind_ex ((), xwtcbb_Y q) (xc4c_wf _ _) ?_
  refine bind_ex ((), xwtcbb_Y q) (xc4c_wf _ _) ?_
  refine bind_ex ((xwtcbb_Y q).curThread, xwtcbb_Y q) rfl ?_
  refine bind_ex ((), xwc4t_W q) ?_ (bind_ex ((), xwc4t_W q) ?_ rfl)
  · unfold archPostModifyRegisters NonDet.when
    rw [if_pos ne]
    unfold asUser
    refine bind_ex (xwc4t_z, xwtcbb_Y q) ?_ (bind_ex (_, _) rfl ?_)
    · unfold NonDet.getsThe getTcb readObject
      rw [hk]; rfl
    refine bind_ex (((), xwc4t_zc), xwtcbb_Y q) ⟨rfl, rfl⟩ ?_
    exact bind_ex (xwc4t_z', xwtcbb_Y q) rfl (bind_ex (_, _) (setObject_mk hk rfl) rfl)
  · unfold NonDet.when
    rw [if_neg (show ¬ (xwtcb_t3 = ((xwtcbb_Y q).curThread, xwtcbb_Y q).1) from ne)]
    exact rfl

theorem xwc4t_cpRefined (q : Priority) : PasRefined wAagSX (xwc4t_W q) := by
  have p : PasRefined wAagSX (xwtcbb_E q xwc4t_z') :=
    xwtcbb_refined q rfl rfl rfl rfl (xwtcbb_caps fun _ => rfl) (fun _ _ _ h => by cases h)
  refine PasRefined.of_same p (xwc4t_Wheap q) ?_ ?_ ?_ <;>
    (unfold xwc4t_W xwtcbb_E xwtcbb_Y xtrs_st stsAct xwtcbb_X xbl_blockStep updHeap; split_ifs <;> rfl)

theorem xwc4t_rschX (q : Priority) : RschPre wAagSX (xwtcbb_X q) := by
  have a : (xwtcbb_X q).schedulerAction = .resumeCurThread := by
    unfold xwtcbb_X xbl_blockStep
    rw [if_neg (fun h => absurd h.1 (show xwtcb_t3 ≠ xwp_t1 by decide))]
    rfl
  exact ⟨fun _ h => (by rw [a] at h; cases h), fun _ _ _ h => (by rw [a] at h; cases h)⟩

/-- **The `copyRegisters` witness, resuming a suspended thread.** -/
theorem xwc4t_copy_witness :
    xwtcbb_Runs (invokeTcb (.copyRegisters xwtcb_t3 xwp_t1 false true false false ArchDefaultExtraRegisters))
      (xwtcbb_X 0) (xwtcbb_X 1) (xwc4t_W 0) (xwc4t_W 1) := by
  obtain ⟨-, -, -, -, -, -, I, A, -, -, -⟩ := xwtcbb_suspend_witness
  have h := copyRegisters_resume_rr I A (xwp_read (p := xwtcb_t3) (by decide)) (xwp_read (p := xwp_t1) (by decide)) false false
    ArchDefaultExtraRegisters (xwc4t_rschX 0) (xwtcbb_resPre 0) (xwtcbb_resPre 1)
  refine xwtcbb_runs h (xwc4t_cpRun 0) (xwc4t_cpRun 1) (xwc4t_cpRefined 0) (xwc4t_cpRefined 1) (xwtcb_ne ?_ ?_) <;>
    (rw [xwc4t_Wheap]; rfl)

end

end Fl4Proofs.P4
