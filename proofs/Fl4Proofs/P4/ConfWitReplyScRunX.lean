/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the SC-returning Reply witness, part 3: premises, runs and gates**. For the
plain Reply (`xwrs_plain`) and for a cap fault (`xwrs_fault`): the premises of `xrsc_reply_plain_rr` / `xrsc_reply_fault_rr`
hold, both runs of `doReplyTransfer` exist and end with a switch to the caller pending, and the exits are `PasRefined`,
related and different. Not exercised: the returned context has `scTcb = none`, so no donation back from a holding thread; the `postpone` tail does
not run. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfReplyScX2
import Fl4Proofs.P4.ConfIpcBufSlotX
import Fl4Proofs.P4.ConfWitReplyScTailX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-! ### The plain Reply -/

theorem xwrs_nop (f : Option Fault) (q : Priority) :
    ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) (xwrs_x f).tcbSchedContext (xwrs_3 f q) = ({((), xwrs_3 f q)}, False) := by
  show ifCondRefillUnblockCheck (Z := DetExt) (some xwrs_sc) (some false) (some false) (xwrs_3 f q) = _
  unfold ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  rw [nd_bind_one (xsc_getScG (xwrs_k3s f q)), nd_gets_bind, nd_pure_bind']
  unfold NonDet.when
  rw [if_neg (fun k => Bool.false_ne_true k.1)]
  rfl

theorem xwrs_pre (f : Option Fault) (q : Priority) : XfrPre wAagSX xwrs_d xwrs_r (xwrs_S f q) := by
  have act : (xwrs_S f q).schedulerAction = .resumeCurThread := rfl
  refine ⟨_, _, xwrs_kd f q, rfl, xwrs_kr f q, rfl, Or.inr ⟨xwrs_sc, xwrs_scv, 0, xwrs_withReply f q, xwrs_ks f q, ?_, ?_, ?_⟩⟩
  · rw [if_pos (show the xwrs_scv.scReplies.head? = xwrs_r from rfl)]
    rfl
  · intro _ r' rs h
    exact nomatch h
  · intro _ _
    exact ⟨fun p h => (by rw [act] at h; cases h), fun p _ _ h _ _ => (by rw [act] at h; cases h), fun f h => nomatch h⟩

theorem xwrs_kp3 (f : Option Fault) (q : Priority) :
    (xwrs_3 f q).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by
  rw [xwrs_k3 f q (by decide) (by decide) (by decide)]
  exact xwrs_kp f q

theorem xwrs_dc (f : Option Fault) (q : Priority) : xwrs_d ≠ (xwrs_3 f q).curThread := by
  rw [(xwrs_cur f q).1]
  decide

/-- The caller's TCB after the register transfer and `running`. -/
def xwrs_zp : Tcb := { xferTcb (xwrs_x none) (xww_tcb xwp_loD xwp_n1 xwp_s1 0) 0 with tcbState := .running }

theorem xwrs_xferArch (xr xs : Tcb) (badge : Badge) : ∃ A, xferTcb xr xs badge = { xr with tcbArch := A } := by
  have h := xbs_copyRegs_arch xs.tcbArch.tcbContext.userRegs
    (msg_registers.take (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength)) xr
  generalize hc : copyRegsTcb xr xs.tcbArch.tcbContext.userRegs
    (msg_registers.take (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength)) = c at h
  refine ⟨(xferTcb xr xs badge).tcbArch, ?_⟩
  unfold xferTcb
  dsimp only
  rw [hc, h]
  rfl

theorem xwrs_zpArch : ∃ A, xwrs_zp = { xwrs_x none with tcbArch := A, tcbState := .running } := by
  obtain ⟨A, e⟩ := xwrs_xferArch (xwrs_x none) (xww_tcb xwp_loD xwp_n1 xwp_s1 0) 0
  exact ⟨A, by rw [xwrs_zp, e]⟩

theorem xwrs_zpOk : XwrsZ xwrs_zp ∧ xwrs_zp.tcbTimeoutHandler = .nullCap := by
  obtain ⟨A, e⟩ := xwrs_zpArch
  rw [e]
  exact ⟨⟨rfl, rfl, rfl, rfl, (fun _ _ _ h => nomatch h), rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, rfl⟩

theorem xwrs_reg (q : Priority) : xix_RegsPre xwp_t1 xwrs_d false (xwrs_3 none q) :=
  ⟨by decide, _, _, xwrs_kp3 none q, xwrs_k3d none q, rfl, rfl, Or.inl rfl⟩

theorem xwrs_xfer (q : Priority) : doIpcTransfer (Z := DetExt) xwp_t1 none 0 false xwrs_d (xwrs_3 none q) =
    ({((), updK (xwrs_3 none q) xwrs_d (.tcb (xferTcb (xwrs_x none) (xww_tcb xwp_loD xwp_n1 xwp_s1 0) 0)))}, False) := by
  obtain ⟨xs, xr, hks, hkr, hx⟩ := xix_regs_eq (σ := xwrs_3 none q) none 0 false (xwrs_reg q)
  have e1 : xr = xwrs_x none := KernelObject.tcb.inj (Option.some.inj (hkr.symm.trans (xwrs_k3d none q)))
  have e2 : xs = xww_tcb xwp_loD xwp_n1 xwp_s1 0 := KernelObject.tcb.inj (Option.some.inj (hks.symm.trans (xwrs_kp3 none q)))
  rw [hx, e1, e2]

theorem xwrs_sts (q : Priority) : setThreadState (Z := DetExt) xwrs_d .running
    (updK (xwrs_3 none q) xwrs_d (.tcb (xferTcb (xwrs_x none) (xww_tcb xwp_loD xwp_n1 xwp_s1 0) 0))) =
    ({((), xwrs_T none q xwrs_zp)}, False) := by
  rw [setThreadState_eq _ (x := xferTcb (xwrs_x none) (xww_tcb xwp_loD xwp_n1 xwp_s1 0) 0) (by rw [updK_kheap, Function.update_self])]
  unfold stsAct
  rw [if_neg (fun k => xwrs_dc none q k.1)]
  unfold xwrs_T xwrs_zp updK
  simp only [Function.update_idem]

theorem xwrs_headP (q : Priority) : XrscPlain wAagSX ExL.lo xwp_t1 xwrs_r xwrs_d false (xwrs_S none q) := by
  refine { pas := xwrs_pas none q, pre := xwrs_pre none q, mid := fun a ha => ?_ }
  rw [xwrs_remove] at ha
  rw [show a = ((), xwrs_3 none q) from Set.mem_singleton_iff.mp ha]
  refine ⟨xwrs_x none, xwrs_k3d none q, rfl, fun sc h => ?_, fun b hb => ?_⟩
  · rw [← Option.some.inj (show some xwrs_sc = some sc from h)]
    exact xwp_read (by decide)
  rw [xwrs_nop] at hb
  rw [show b = ((), xwrs_3 none q) from Set.mem_singleton_iff.mp hb]
  refine ⟨⟨_, xwrs_k3d none q, rfl⟩, xwrs_reg q, fun c hc => ?_⟩
  rw [xwrs_xfer] at hc
  rw [Set.mem_singleton_iff.mp hc]
  refine ⟨⟨_, by rw [updK_kheap, Function.update_self]⟩, xwrs_dc none q, fun e he => ?_⟩
  rw [xwrs_sts] at he
  rw [Set.mem_singleton_iff.mp he]
  exact xwrs_tail none q xwrs_zpOk.1 xwrs_zpOk.2

theorem xwrs_runP (q : Priority) : doReplyTransfer (Z := DetExt) xwp_t1 xwrs_r false (xwrs_S none q) =
    ({((), { xwrs_T none q xwrs_zp with schedulerAction := .switchThread xwrs_d })}, False) := by
  unfold doReplyTransfer
  rw [nd_bind_one (getReplyTcb_eq (xwrs_kr none q))]
  show (NonDet.maybeM _ (some xwrs_d)) (xwrs_S none q) = _
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getThreadState_eq (xwrs_kd none q))]
  show _ = _
  dsimp only [xwrs_tcb]
  rw [nd_bind_one (xsc_assert rfl _), nd_bind_one (xwrs_remove none q), nd_bind_one (xsc_getTcbObjRef (xwrs_k3d none q) _),
    nd_bind_one (xwrs_nop none q), nd_bind_one (threadGet_eq Tcb.tcbFault (xwrs_k3d none q))]
  show _ = _
  dsimp only [xwrs_x, xwrs_tcb, tcbSchedContextUpdate]
  rw [nd_bind_one (xwrs_xfer q), nd_bind_one (xwrs_sts q)]
  exact xwrs_tailRun none q xwrs_zpOk.1 none

/-! ### The fault Reply -/

def xwrs_flt : Fault := .capFault 0 false (.invalidRoot)

def xwrs_zf : Tcb := xrfNew xwrs_flt (xww_tcb xwp_loD xwp_n1 xwp_s1 0) (xwrs_x (some xwrs_flt)) (fun _ => 0)

theorem xwrs_zfOk : XwrsZ xwrs_zf ∧ xwrs_zf.tcbTimeoutHandler = .nullCap :=
  ⟨⟨rfl, rfl, rfl, rfl, (fun _ _ _ h => nomatch h), rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, rfl⟩

theorem xwrs_headF (q : Priority) : XrscFault wAagSX ExL.lo xwp_t1 xwrs_r xwrs_d xwrs_flt (xwrs_S (some xwrs_flt) q) := by
  refine { pas := xwrs_pas _ q, pre := xwrs_pre _ q, mid := fun a ha => ?_ }
  rw [xwrs_remove] at ha
  rw [show a = ((), xwrs_3 (some xwrs_flt) q) from Set.mem_singleton_iff.mp ha]
  refine ⟨xwrs_x _, xwrs_k3d _ q, fun sc h => ?_, fun b hb => ?_⟩
  · rw [← Option.some.inj (show some xwrs_sc = some sc from h)]
    exact xwp_read (by decide)
  rw [xwrs_nop] at hb
  rw [show b = ((), xwrs_3 (some xwrs_flt) q) from Set.mem_singleton_iff.mp hb]
  exact ⟨_, _, xwrs_kp3 _ q, xwrs_k3d _ q, rfl, rfl, xwrs_dc _ q, xwrs_tail _ q xwrs_zfOk.1 xwrs_zfOk.2⟩

theorem xwrs_runF (q : Priority) : doReplyTransfer (Z := DetExt) xwp_t1 xwrs_r false (xwrs_S (some xwrs_flt) q) =
    ({((), { xwrs_T (some xwrs_flt) q xwrs_zf with schedulerAction := .switchThread xwrs_d })}, False) := by
  unfold doReplyTransfer
  rw [nd_bind_one (getReplyTcb_eq (xwrs_kr _ q))]
  show (NonDet.maybeM _ (some xwrs_d)) (xwrs_S (some xwrs_flt) q) = _
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getThreadState_eq (xwrs_kd _ q))]
  show _ = _
  dsimp only [xwrs_tcb]
  rw [nd_bind_one (xsc_assert rfl _), nd_bind_one (xwrs_remove _ q), nd_bind_one (xsc_getTcbObjRef (xwrs_k3d _ q) _),
    nd_bind_one (xwrs_nop _ q), nd_bind_one (threadGet_eq Tcb.tcbFault (xwrs_k3d _ q))]
  show _ = _
  dsimp only [xwrs_x, xwrs_tcb, tcbSchedContextUpdate]
  refine (xrsc_fault_steps (xwrs_kp3 _ q) (xwrs_k3d _ q) rfl (xwrs_dc _ q) (xrscTail xwrs_d (some xwrs_flt))).trans ?_
  exact xwrs_tailRun _ q xwrs_zfOk.1 _

/-! ### The gate -/

theorem xwrs_exit (f : Option Fault) {z : Tcb} (h : XwrsZ z) :
    PasRefined wAagSX { xwrs_T f 0 z with schedulerAction := .switchThread xwrs_d } ∧
    PasRefined wAagSX { xwrs_T f 1 z with schedulerAction := .switchThread xwrs_d } ∧
    ({ xwrs_T f 0 z with schedulerAction := .switchThread xwrs_d } : State DetExt) ≠
      { xwrs_T f 1 z with schedulerAction := .switchThread xwrs_d } := by
  have pas : ∀ q, PasRefined wAagSX { xwrs_T f q z with schedulerAction := .switchThread xwrs_d } := fun q => by
    have a : PasRefined wAagSX (xwrs_T f q z) := by
      refine xws_refined (fun _ _ k => xwrs_Tok f q h k) ?_ ?_ ?_ <;>
        (unfold xwrs_T xwrs_3 xbl_blockStep
         split_ifs <;> rfl)
    exact PasRefined.of_same a rfl rfl rfl rfl
  refine ⟨pas 0, pas 1, fun e => ?_⟩
  have k : ∀ q, (xwrs_T f q z).kheap xwp_t2 = (xwrs_S f q).kheap xwp_t2 := fun q => by
    rw [xwrs_T, updK_kheap, Function.update_of_ne (show xwp_t2 ≠ xwrs_d by decide),
      xwrs_k3 f q (by decide) (by decide) (by decide)]
  let g : Option KernelObject → Priority := fun o => match o with | some (.tcb t) => t.tcbPriority | _ => 0
  have h2 := congrArg (fun s : State DetExt => g (s.kheap xwp_t2)) e
  change g ((xwrs_T f 0 z).kheap xwp_t2) = g ((xwrs_T f 1 z).kheap xwp_t2) at h2
  rw [k, k] at h2
  have ne : (0 : Priority) ≠ 1 := by decide
  exact ne h2

/-- **The plain Reply gate.** -/
theorem xwrs_plain : PolicyWfNI wAagSX ∧ xwe_Joint (xwrs_S none 0) (xwrs_S none 1) ∧ ∃ a b : State DetExt,
    doReplyTransfer (Z := DetExt) xwp_t1 xwrs_r false (xwrs_S none 0) = ({((), a)}, False) ∧
    doReplyTransfer (Z := DetExt) xwp_t1 xwrs_r false (xwrs_S none 1) = ({((), b)}, False) ∧
    PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b ∧ ReadsEquivX wAagSX a b ∧ AffectsEquivX wAagSX ExL.lo a b := by
  obtain ⟨-, -, hI, hA, -⟩ := xwrs_joint none
  obtain ⟨p0, p1, ne⟩ := xwrs_exit none xwrs_zpOk.1
  have h := xrsc_reply_plain_rr wAagSX ExL.lo xwp_t1 xwrs_r xwrs_d false (xwp_read (by decide)) (xwp_read (by decide))
    _ _ hI hA (xwrs_headP 0) (xwrs_headP 1) _ (by rw [xwrs_runP]; rfl) _ (by rw [xwrs_runP]; rfl)
  exact ⟨xwp_wfNI, xwrs_joint none, _, _, xwrs_runP 0, xwrs_runP 1, p0, p1, ne, h.2⟩

/-- **The fault Reply gate.** -/
theorem xwrs_fault : xwe_Joint (xwrs_S (some xwrs_flt) 0) (xwrs_S (some xwrs_flt) 1) ∧ ∃ a b : State DetExt,
    doReplyTransfer (Z := DetExt) xwp_t1 xwrs_r false (xwrs_S (some xwrs_flt) 0) = ({((), a)}, False) ∧
    doReplyTransfer (Z := DetExt) xwp_t1 xwrs_r false (xwrs_S (some xwrs_flt) 1) = ({((), b)}, False) ∧
    PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b ∧ ReadsEquivX wAagSX a b ∧ AffectsEquivX wAagSX ExL.lo a b := by
  obtain ⟨-, -, hI, hA, -⟩ := xwrs_joint (some xwrs_flt)
  obtain ⟨p0, p1, ne⟩ := xwrs_exit (some xwrs_flt) xwrs_zfOk.1
  have h := xrsc_reply_fault_rr wAagSX ExL.lo xwp_t1 xwrs_r xwrs_d xwrs_flt false (xwp_read (by decide)) (xwp_read (by decide))
    _ _ hI hA (xwrs_headF 0) (xwrs_headF 1) _ (by rw [xwrs_runF]; rfl) _ (by rw [xwrs_runF]; rfl)
  exact ⟨xwrs_joint _, _, _, xwrs_runF 0, xwrs_runF 1, p0, p1, ne, h.2⟩

end

end Fl4Proofs.P4
