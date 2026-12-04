import Fl4Proofs.P3.VmEntryS3Decode
import Fl4Proofs.P3.XTopJointTcb

/-! The selected native TCB Suspend proof at the VM/EPT relation. -/

open Aeneas Aeneas.Std Result
namespace Fl4Proofs.P3
open Classical fl4_core Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {MR : A → Fl4Spec.MachineState → Prop}
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64}
variable {Lst : U64 → List U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 6000000 in
/-- Suspend the TCB named by the actual invocation. [J] SpecGlob supplies
that the selected Thread cap cannot refer to the idle TCB. The shared
blocked IPC and scheduler steps preserve the VM data and match the
change to inactive, including when the target had been running a VM. -/
theorem VmEptState.selectedThreadSuspendS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hsg : SpecGlob σ)
    {ct cptr len buf p : U64}
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Thread p) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.TCBSuspend len (cslotAddr sl) (.Thread p)
      blk call don false buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV false fl4_abi.label.TCBSuspend.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) s res ⦄ := by
  have B := J.1.1
  have hp := B.thT p (B.xtop.rel.2.1.2.1.abs q.absSlot q.capAt)
  have hid : p.bv ≠ σ.idleThread := by
    intro e
    obtain ⟨c, ac, hc, hca, hg⟩ := B.xtop.rel.2.1.1.abs_cap q.absSlot
    rw [q.capAt] at hc
    cases eq_of_ok_eq hc
    rw [hca.abs] at hg
    have hcap := (getCap_set_iff σ sl.1 sl.2 _).1 (congrArg Prod.fst hg)
    apply hsg.idle sl.1 sl.2 _ hcap (by simp [IsPageCap, absCap])
    rw [← e]
    simp [absCap, Fl4Spec.objRefs]
  have hstall := P1.stall_none (L := L) arI s a p (B.selectedThreadLocal q)
  obtain ⟨hcur, x, hk, hr⟩ := B.curRunnable hni q.current
  obtain ⟨s1, σ1, hst, hσ1, hs1, Ac1, Lst1, D1, B1, F1⟩ := B.restartRunJ q.current hk hr
  have hrestart : tcb.restart_caller st s = ok s1 := by
    simp [tcb.restart_caller, q.current, bind_ok, hs1]
  have hid1 : p.bv ≠ σ1.idleThread := by
    rw [hσ1]
    unfold Notif.stsAct
    split <;> exact hid
  have hns : Vs.NoSwitch σ1 := by
    rw [hσ1]
    exact SVK.noSwitch_sts (fun _ e => by rw [hni.2] at e; cases e) _ _
  have J1 := J.ofNat (V' := Z.vs) B1 F1
  have hlbl : Fl4Spec.genInvocationType fl4_abi.label.TCBSuspend.bv = .tcbSuspend := by
    rw [tcb_in _ (by rw [lbl_tcbSuspend_val]; decide) (by rw [lbl_tcbSuspend_val]; decide)]
    simp [tcbLabelOf]
  have hdec : (specDec false fl4_abi.label.TCBSuspend.bv args (Fl4Spec.toBl cptr.bv) sl
      (.Thread p) exs buffer).run σ = ({(.ok (.invokeTCB (.suspend p.bv)), σ)}, False) := by
    show (Fl4Spec.fl4DecodeTcbInvocation (Z := Unit) fl4_abi.label.TCBSuspend.bv args
      (.threadCap p.bv) sl exs buffer).run σ = _
    rw [fl4DecodeTcb_spec (by rw [hlbl]; decide) (by rw [hlbl]; decide)]
    apply run_liftME_ok
    unfold Fl4Spec.decodeTcbInvocation
    rw [hlbl]
    rfl
  have hdecV : (specDecV false fl4_abi.label.TCBSuspend.bv args (Fl4Spec.toBl cptr.bv) sl
      (.Thread p) exs buffer).run σ = ({(.ok (.base (.invokeTCB (.suspend p.bv))), σ)}, False) := by
    unfold specDecV
    rw [Fl4Spec.fl4DecodeInvocationV_base false _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute, dataToNat_bv, Fl4Spec.fl4SetEptRootLabel])]
    exact run_liftME_ok hdec
  unfold syscall.decode_invocation
  rw [q.current]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [decode_suspend_eq arI s a p _ hstall, hrestart]
  simp only [bind_ok]
  refine WP.spec_bind (JAtZB.suspendJD (jCancelB_send arI) (jCancelB_ntfn arI)
    (jCancelB_recv arI) (jCancelB_reply arI) B1 hp (fun u e => (hns u e).elim) hid1) ?_
  rintro ⟨s2, a2⟩ ⟨-, σ2, hSus, V2, Ac2, Lst2, B2, F2⟩
  refine (WP.spec_ok _).2 (Or.inr ⟨_, DecOut.of_eq hdecV, σ1, hst, (.ok [], σ2), ?_,
    Or.inl ⟨rfl, rfl, (J1.ofNat B2 F2).anyX arI⟩⟩)
  show ((.ok [], σ2) : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
    ((Fl4Spec.NonDetE.liftE (do Fl4Spec.suspend p.bv; return ([] : List Fl4Spec.Data))).run σ1).1
  exact mem_liftE (x := ([], σ2)) (mem_bind_nd (x := ((), σ2)) (mem_of_single hSus) rfl)

end
end Fl4Proofs.P3
