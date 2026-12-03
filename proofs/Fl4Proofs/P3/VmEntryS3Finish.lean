import Fl4Proofs.P3.VmKEntryX
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.VmEntryS3Oracle
import Fl4Proofs.P3.ArchSwThr
import Fl4Proofs.P3.ArchSwIdle
import Fl4Proofs.P3.ScFpuNd
import Fl4Proofs.P3.VmDelFinSpec
import Fl4Proofs.P3.SpecInvFoG4
import Fl4Proofs.P3.SpecInvSgI4

/-!
The x86 VM entry finish uses the native architecture switch and domain
producers with the VM-aware state relation.

* [J] `DomListOK`, `FpuOwnOK` and `IdleVt` are the native finish
  invariants. The leaves here use their individual propositions.
* [J] `VmOrc` relates a pair of signal oracles to the current matched state.
* [P] `FpuImplDet` and `FpuWriteDet` supply the native architecture switch
  and architecture nondeterminism facts. The remaining clock, IRQ and
  VMEnter platform assumptions match the respective Stage-2 entries.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Fl4Proofs.P1 Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Sched Fl4Proofs.P3.Ipc

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
  {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
  {MR : A → Fl4Spec.MachineState → Prop}
  {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
  {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
  {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- Assemble the finish facts at a matched state. [J] the domain list, FPU
owner, idle vtable and local oracle agreement. [P] architecture totality and
the determinate FPU operations. -/
theorem JAtZB.kfinVE_ofFacts
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) :
    KFinVE (L := L) arI on rc Z H Cs s σ := by
  have hD : DomRel (L.mem s) (L.ksb s) σ := J.xtop.rel.2.2.2.1
  have hNd : NdOK (L := L) s σ := by
    refine ⟨hD, hDom, ?_⟩
    rw [hD.2.2.2, hDom.idx0 hD.1]; rfl
  exact ⟨Or.inr hNd, hO, ⟨archSwFT_of hFpu hFW hAT, archSwFI_of hAT⟩,
    archNdF_of hFpu, hFo, hIdle⟩

section Spec

open Fl4Spec Classical

private theorem nkc_releaseInsert (t : ObjRef) (qs : List ObjRef) : NKC (readyTimesAppend (Z := Unit) t qs) := by
  have hRead (p : ObjRef) : NKC (NonDet.getsThe (readTcbReadyTime (Z := Unit) p)) := nkc_getsThe _
  have hMap (l : List ObjRef) : NKC (NonDet.mapM (fun p => NonDet.getsThe (readTcbReadyTime (Z := Unit) p)) l) := by
    induction l with
    | nil => exact nkc_pure _
    | cons p ps ih => exact nkc_bind (hRead p) fun _ => nkc_bind ih fun _ => nkc_pure _
  unfold readyTimesAppend orderedInsert
  exact nkc_bind (hRead t) fun _ => nkc_bind (hMap qs) fun _ =>
    nkc_bind (nkc_pure _) fun _ => nkc_bind (nkc_pure _) fun _ => nkc_pure _

private theorem nkc_resumeDonated (sc : ObjRef) : NKC (schedContextResume (Z := Unit) sc) := by
  unfold schedContextResume getScRefillReady getScRefillSufficient getTcbQueue postpone tcbReleaseEnqueue setReleaseQueue
  repeat (first | exact nkc_releaseInsert _ _ | nkc_step)

private theorem nkc_maybeDonateScS3 (t n : ObjRef) : NKC (maybeDonateSc (Z := Unit) t n) := by
  unfold maybeDonateSc
  repeat (first | exact nkc_getSkObjRef _ _ _ | exact nkc_schedContextDonate _ _ | exact nkc_resumeDonated _ | nkc_step)

private theorem nkc_waitingSignal (n : ObjRef) (q : List ObjRef) (b : Badge) :
    NKC (updateWaitingNtfn (Z := Unit) n q b) := by
  unfold updateWaitingNtfn
  repeat first
    | exact nkc_tcbNtfnDequeue _ _ | exact nkc_setThreadState _ _ | exact nkc_asUser _ _
    | exact nkc_maybeDonateScS3 _ _ | exact nkc_possibleSwitchTo _ | exact nkc_ifCondRefillUnblockCheck _ _ _
    | nkc_step

private theorem nkc_sendSignalS3 (n : ObjRef) (b : Badge) : NKC (sendSignal (Z := Unit) n b) := by
  unfold sendSignal getThreadState
  repeat first
    | exact nkc_waitingSignal _ _ _ | exact nkc_cancelIpc _ | exact nkc_setThreadState _ _
    | exact nkc_asUser _ _ | exact nkc_maybeDonateScS3 _ _ | exact nkc_possibleSwitchTo _
    | exact nkc_ifCondRefillUnblockCheck _ _ _ | nkc_step

set_option maxHeartbeats 4000000 in
private theorem nkc_sendSignalVFS3 (on rc : ObjRef → Bool) (n : ObjRef) (b : Badge) :
    NKC (sendSignalVF (Z := Unit) on rc n b) := by
  unfold sendSignalVF getThreadState getScActive vmSignalCompletes getTcbVcpu vmFullReply
  repeat first
    | exact nkc_sendSignalS3 _ _ | exact nkc_vmReportF _ _ | exact nkc_maybeDonateScS3 _ _
    | exact nkc_possibleSwitchTo _ | exact nkc_getSkObjRef _ _ _ | exact nkc_refillUnblockCheck _
    | exact nkc_getVcpuV _ | exact nkc_asUser _ _ | nkc_step

private theorem savedIrqFrames (on rc : ObjRef → Bool) (i : Irq) {σ : State Unit} {z : Unit × State Unit}
    (hz : z ∈ (handleSavedIrqVF (Z := Unit) on rc i σ).1) :
    z.2.domainList = σ.domainList ∧ z.2.domainStartIndex = σ.domainStartIndex ∧
      owF z.2 = owF σ ∧ z.2.idleThread = σ.idleThread ∧ CKeep σ z.2 := by
  have hd : DK (handleInterruptVF (Z := Unit) on rc i) := by
    rw [handleInterruptVF_hiS]
    unfold hiS getIrqState getIrqSlot archMaskIrqSignal handleReservedIrq
    dk_auto
  unfold handleSavedIrqVF at hz
  split at hz
  · have ho := crk_doMachineOp (do maskInterrupt true i; ackInterrupt i) σ z hz
    exact ⟨(dk_doMachineOp _).dom hz |>.1, (dk_doMachineOp _).dom hz |>.2,
      owk_doMachineOp _ σ z hz, congrArg (fun q => q.2.2.2.1) ho,
      nkc_doMachineOp _ σ z hz⟩
  · have ho : OWK (handleInterruptVF (Z := Unit) on rc i) := by
      rw [handleInterruptVF_hiS]
      unfold hiS getIrqState getIrqSlot archMaskIrqSignal handleReservedIrq
      owk_auto
      all_goals first | exact owk_sendSignalVF _ _ _ _ | exact owk_getCap _
    have hc : CRK (handleInterruptVF (Z := Unit) on rc i) := by
      rw [handleInterruptVF_hiS]
      unfold hiS getIrqState getIrqSlot archMaskIrqSignal handleReservedIrq
      crk_auto
      all_goals first | exact crk_sendSignalVF _ _ _ _ | exact crk_getCap _
    have hk : NKC (handleInterruptVF (Z := Unit) on rc i) := by
      rw [handleInterruptVF_hiS]
      unfold hiS getIrqState getIrqSlot archMaskIrqSignal handleReservedIrq
      repeat (first | exact nkc_sendSignalVFS3 _ _ _ _ | exact nkc_getCap _ | exact nkc_doMachineOp _ | nkc_step)
    exact ⟨(hd.dom hz).1, (hd.dom hz).2, ho σ z hz, congrArg (fun q => q.2.2.2.1) (hc σ z hz), hk σ z hz⟩

private theorem IdleVt.ofCKeep {σ σ' : State Unit} (h : IdleVt σ)
    (hi : σ'.idleThread = σ.idleThread) (hk : CKeep σ σ') : IdleVt σ' := by
  obtain ⟨x, hx, hv⟩ := h
  obtain ⟨y, hy, hmap⟩ := hk.tc σ.idleThread x hx
  have hvtab := congrFun hmap (tcbCnodeIndex 1)
  rw [tcbCnodeMap_one, tcbCnodeMap_one] at hvtab
  exact ⟨y, by rw [hi]; exact hy, fun p asid => by rw [Option.some.inj hvtab]; exact hv p asid⟩

private theorem FpuOwnOK.ofCKeep {σ σ' : State Unit} (h : FpuOwnOK σ)
    (ho : σ'.archState.x64CurrentFpuOwner = σ.archState.x64CurrentFpuOwner) (hk : CKeep σ σ') : FpuOwnOK σ' := by
  intro o he
  rw [ho] at he
  obtain ⟨x, hx⟩ := h o he
  obtain ⟨y, hy, -⟩ := hk.tc o x hx
  exact ⟨y, hy⟩

/-- A delivered saved vector preserves the three abstract finish invariants.
[J] The domain list, FPU owner, and idle vtable at the saved-vector prefix. -/
theorem savedIrqFinishInvariants (on rc : ObjRef → Bool) (i : Irq) {σ : State Unit} {z : Unit × State Unit}
    (hz : z ∈ (handleSavedIrqVF (Z := Unit) on rc i σ).1)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ) :
    DomListOK z.2 ∧ FpuOwnOK z.2 ∧ IdleVt z.2 := by
  obtain ⟨hdl, hds, how, hi, hk⟩ := savedIrqFrames on rc i hz
  have hidx : z.2.domainIndex = σ.domainIndex := congrArg Prod.snd how
  exact ⟨SInvDom.domListOK_of_dlV (by unfold SInvDom.dlV; rw [hdl, hds, hidx]) hDom,
    FpuOwnOK.ofCKeep hFo (congrArg Prod.fst how) hk, IdleVt.ofCKeep hIdle hi hk⟩

set_option maxHeartbeats 4000000 in
private theorem nkc_vmCheckS3 (t : ObjRef) : NKC (vmCheckF (Z := Unit) t) := by
  unfold vmCheckF getThreadState getTcbVcpu
  repeat' first
    | exact nkc_getVcpuV _ | exact nkc_vmReportF _ _ | exact nkc_possibleSwitchTo _
    | nkc_step | dsimp only [letFun] | unfold NonDet.when

open SInvDom in
set_option maxHeartbeats 4000000 in
private theorem checkTimestampFinishInvariants (hnd : numDomains = 1) {σ σ' : State Unit}
    (h : specCheckAfterTimestamp σ = ({((), σ')}, False))
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ) :
    DomListOK σ' ∧ FpuOwnOK σ' ∧ IdleVt σ' := by
  let σt : State Unit := { σ with
    curTime := gctVal σ.machineState
    consumedTime := σ.consumedTime + (gctVal σ.machineState - σ.curTime)
    machineState := gctState σ.machineState }
  have htime : updateTimeStamp (Z := Unit) σ = ({((), σt)}, False) :=
    updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq σ.machineState))
  unfold specCheckAfterTimestamp at h
  rw [Notif.nd_bind_one htime, nd_gets_bind] at h
  change vmCheckF σ.curThread σt = _ at h
  have hm : ((), σ') ∈ (vmCheckF σ.curThread σt).1 := by rw [h]; exact Set.mem_singleton _
  have hd : DL (vmCheckF (Z := Unit) σ.curThread) := by
    unfold vmCheckF
    dl_auto
    all_goals (unfold NonDet.when; split <;> dl_auto)
  have ho : OWK (vmCheckF (Z := Unit) σ.curThread) := by
    unfold vmCheckF vmReportF getTcbVcpu vcpuUpdate setVcpu getVcpu vmFullReply vmFaultIpNext
    owk_auto
    all_goals (unfold NonDet.when; split <;> owk_auto)
  have hc : CRK (vmCheckF (Z := Unit) σ.curThread) := by
    unfold vmCheckF vmReportF getTcbVcpu vcpuUpdate setVcpu getVcpu vmFullReply vmFaultIpNext
    crk_auto
    all_goals (unfold NonDet.when; split <;> crk_auto)
  have hk := nkc_vmCheckS3 σ.curThread σt _ hm
  have he : σ'.archState.x64CurrentFpuOwner = σt.archState.x64CurrentFpuOwner := congrArg Prod.fst (ho σt _ hm)
  have hi : σ'.idleThread = σt.idleThread := congrArg (fun q => q.2.2.2.1) (hc σt _ hm)
  have hDomT : DomListOK σt := domListOK_of_dlV (σ := σ) (σ' := σt) rfl hDom
  have hFoT : FpuOwnOK σt := by simpa only [FpuOwnOK, σt] using hFo
  have hIdleT : IdleVt σt := by simpa only [IdleVt, σt] using hIdle
  exact ⟨domListOK_of_dlV (hd σt _ hm) hDomT, FpuOwnOK.ofCKeep hFoT he hk, IdleVt.ofCKeep hIdleT hi hk⟩

open SInvDom in
set_option maxHeartbeats 4000000 in
private theorem checkBudgetFinishInvariants {σ : State Unit} {z : Bool × State Unit}
    (h : z ∈ (checkBudget (Z := Unit) σ).1) (hd : DomListOK σ) (hf : FpuOwnOK σ) :
    DomListOK z.2 ∧ FpuOwnOK z.2 ∧ z.2.idleThread = σ.idleThread := by
  have hdl : DL (checkBudget (Z := Unit)) := by dl_auto
  obtain ⟨he, hf'⟩ := SInvF.oi_checkBudget σ ⟨rfl, hf⟩ z h
  exact ⟨domListOK_of_dlV (hdl σ z h) hd, fun o ho => hf' o (he.symm.trans ho),
    SInvG.idk_checkBudget σ rfl z h⟩

/-- The timestamp and restart-aware budget guard keep the abstract finish
data used with the guard's concrete slot frame. [J] The domain list and FPU
owner at the start of the guard. -/
theorem specBudgetFinishInvariants {σ : State Unit} {z : Bool × State Unit}
    (hz : z ∈ (specBudget σ).1) (hd : DomListOK σ) (hf : FpuOwnOK σ) :
    DomListOK z.2 ∧ FpuOwnOK z.2 ∧ z.2.idleThread = σ.idleThread := by
  obtain ⟨u, hu, hb⟩ := mem_bind_elim hz
  have ed := (SInvDom.dl_checkBudgetRestart u.2 z hb).trans (SInvDom.dl_updateTimeStamp σ u hu)
  have hfo := SInvF.oi_updateTimeStamp σ ⟨rfl, hf⟩ u hu
  obtain ⟨he, hf'⟩ := SInvF.oi_checkBudgetRestart u.2 hfo z hb
  have hi : u.2.idleThread = σ.idleThread := SInvG.idk_updateTimeStamp σ rfl u hu
  have hj := SInvG.idk_checkBudgetRestart u.2 hi z hb
  exact ⟨SInvDom.domListOK_of_dlV ed hd, fun o ho => hf' o (he.symm.trans ho), hj⟩

private theorem nkc_completeSignalS3 (n t : ObjRef) : NKC (completeSignal (Z := Unit) n t) := by
  unfold completeSignal
  repeat' first
    | exact nkc_asUser _ _ | exact nkc_maybeDonateScS3 _ _ | exact nkc_getSkObjRef _ _ _
    | exact nkc_refillUnblockCheck _ | nkc_step | dsimp only [letFun]

set_option maxHeartbeats 4000000 in
private theorem nkc_vmEnterS3 (t : ObjRef) : NKC (vmEnterF (Z := Unit) t) := by
  unfold vmEnterF getTcbVcpu vmFullReply
  repeat' first
    | exact nkc_asUser _ _ | exact nkc_vcpuUpdateV _ _ | exact nkc_vmReportF _ _
    | exact nkc_completeSignalS3 _ _ | exact nkc_setThreadState _ _ | nkc_step | dsimp only [letFun]

open SInvDom in
set_option maxHeartbeats 4000000 in
/-- VMEnter preserves the abstract finish invariants and creates no TCB.
Its transition into `runningVM` is covered without a native-only premise.
[J] The domain list, FPU owner and idle vtable before VMEnter. -/
theorem vmEnterFinishInvariants (t : ObjRef) {σ : State Unit} {z : Unit × State Unit}
    (hm : z ∈ (vmEnterF (Z := Unit) t σ).1)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ) :
    DomListOK z.2 ∧ FpuOwnOK z.2 ∧ IdleVt z.2 ∧ KSub σ z.2 := by
  have hd : DL (vmEnterF (Z := Unit) t) := by unfold vmEnterF; dl_auto
  have ho : OWK (vmEnterF (Z := Unit) t) := by
    unfold vmEnterF completeSignal vmReportF getTcbVcpu vcpuUpdate setVcpu vmFullReply vmFaultIpNext getVcpu
    owk_auto
  have hc : CRK (vmEnterF (Z := Unit) t) := by
    unfold vmEnterF completeSignal vmReportF getTcbVcpu vcpuUpdate setVcpu vmFullReply vmFaultIpNext getVcpu
    crk_auto
  have hk := nkc_vmEnterS3 t σ _ hm
  have he : z.2.archState.x64CurrentFpuOwner = σ.archState.x64CurrentFpuOwner := congrArg Prod.fst (ho σ _ hm)
  have hi : z.2.idleThread = σ.idleThread := congrArg (fun q => q.2.2.2.1) (hc σ _ hm)
  exact ⟨domListOK_of_dlV (hd σ _ hm) hDom, FpuOwnOK.ofCKeep hFo he hk, IdleVt.ofCKeep hIdle hi hk, hk.ks⟩

end Spec

open Fl4Spec in
private theorem savedMaskAck (σ : State Unit) (i : Irq) :
    doMachineOp (Z := Unit) (do maskInterrupt true i; ackInterrupt i) σ =
      ({((), maskMs σ i true)}, False) := by
  apply doMachineOp_single
  unfold maskInterrupt ackInterrupt
  rw [Notif.nd_bind_one (by rfl)]
  rfl

set_option maxHeartbeats 4000000 in
/-- Keep the concrete signal-oracle agreement in the paired outcome of the
saved-vector delivery. The inactive line only masks and acknowledges, so its
store and the heap read by the oracle are unchanged.
[J] `VmOrc` and the machine relation hold before delivery.
[P] The native saved-IRQ platform facts. [S] The saved vector is non-IPI. -/
theorem VmEptState.handleSavedIrqOrcS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hM : MachPlat arI MR) (hMK : MRKeep arI MR) (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) (hMR : MR a σ.machineState)
    (w : U64) (i : Fl4Spec.Irq) (hs : SavedIrqScope w i) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleSavedIrqVF (Z := Unit) on rc i σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧ VmOrc st on rc r.1 z.2 ∧ MR r.2 z.2.machineState ⦄ := by
  obtain ⟨hwi, h126, h127⟩ := hs
  have hwide := setWidth8_eq hwi
  have h256 : w.val < 256 := by rw [hwi]; exact i.isLt
  have hwne126 : w.val ≠ 126 := fun e => h126 (BitVec.eq_of_toNat_eq (hwi.symm.trans e))
  have hwne127 : w.val ≠ 127 := fun e => h127 (BitVec.eq_of_toNat_eq (hwi.symm.trans e))
  by_cases hin : i ≤ Fl4Spec.maxIRQ ∧ σ.interruptStates i = .irqInactive
  · obtain ⟨hle, hst⟩ := hin
    have hn := BitVec.le_def.1 hle
    change i.toNat ≤ 125 at hn
    have hlow : ¬ w > 127#u64 := by scalar_tac
    have h128 : w.val < 128 := by omega
    have B := J.1.1
    have hR : IrqRel (L.mem s) (L.ksb s) σ := B.xtop.fin.1.1.2.2.2.1
    have heSt := hR.st w h128
    have hei : (BitVec.ofNat 8 w.val : Fl4Spec.Irq) = i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hwi, Nat.mod_eq_of_lt i.isLt]
    rw [hei, hst] at heSt
    have hz := (irqSt_inactive _).1 heSt.symm
    unfold interrupt.handle_interrupt
    rw [irq_max_eq, bind_ok, if_neg hlow, irq_state_eq', bind_ok, hz]
    have hn1 : (0#u64 : U64) ≠ 1#u64 := by decide
    have hn2 : (0#u64 : U64) ≠ 2#u64 := by decide
    have hn3 : (0#u64 : U64) ≠ 3#u64 := by decide
    simp only [irqSig_eq, irqTimer_eq, irqIpi_eq, irqInactive_eq, if_neg hn1, if_neg hn2, if_neg hn3,
      if_pos rfl, bind_ok, uncurry_apply_pair]
    obtain ⟨a1, he, hm⟩ := P1.spec_ex_fd (hM.mask a w true σ.machineState hMR h256)
    rw [hwide] at hm
    have ha1 := hARI.mask _ _ _ B.ar (Or.inr (Or.inl ⟨w, true, he⟩))
    rw [he]
    simp only [if_true, bind_ok, uncurry_apply_pair]
    refine WP.spec_bind (WP.spec_and (hIA.ackAR a1 w _ ha1) (hM.ack a1 w _ hm)) ?_
    intro a2 ha2
    obtain ⟨Lst2, B2, F2⟩ := B.msArJ (maskMs σ i true).machineState a2 rfl (fun _ => ha2.1)
    have hmem : ((), maskMs σ i true) ∈ (Fl4Spec.handleSavedIrqVF (Z := Unit) on rc i σ).1 := by
      rw [Fl4Spec.handleSavedIrqVF_inactive on rc i σ hle hst, savedMaskAck]
      exact Set.mem_singleton _
    exact (WP.spec_ok _).2 ⟨_, hmem, (J.ofNat (V' := Z.vs) B2 F2).anyX arI, hO, ha2.2⟩
  · have h : i > Fl4Spec.maxIRQ ∨ σ.interruptStates i ≠ .irqInactive := by
      by_cases hi : i > Fl4Spec.maxIRQ
      · exact Or.inl hi
      · exact Or.inr fun hst => hin ⟨BitVec.not_lt.1 hi, hst⟩
    rw [Fl4Spec.handleSavedIrqVF_eq on rc i σ h]
    refine WP.spec_mono (J.handleIrqVFk hARI hAT hVA hARI.toARKeep hPA.minBudget
      hO hMR w i hwi hwne126 hwne127
      (fun a1 c ha => hIA.ackAR a1 w c ha)
      (fun a0 a1 σ0 hm he => ?_) (fun a1 ms hm => hM.ack a1 w ms hm)
      (msig_sendSignalVF hAT hM hMK on rc)) ?_
    · have hm1 := hM.mask a0 w true σ0.machineState hm h256
      rw [he, WP.spec_ok, hwide] at hm1
      exact hm1
    · rintro res (⟨hst, hfail⟩ | ⟨z, hz, ⟨⟨V1, Ac1, Lst1, D1, J1⟩, hOrc⟩, hm⟩)
      · have hgt := h.resolve_right (fun hne => hne hst)
        rw [Fl4Spec.handleInterruptVF, if_pos hgt, savedMaskAck] at hfail
        exact hfail.elim
      · exact ⟨z, hz, J1.anyX arI, hOrc, hm⟩

private theorem VmEptState.savedIrqPrefixS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hM : MachPlat arI MR) (hMK : MRKeep arI MR) (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) (hMR : MR a σ.machineState)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    {w : U64} {irq : Option Fl4Spec.Irq} (hw : SavedIrqAt w irq) :
    (if w != syscall.NO_IRQ then interrupt.handle_interrupt st arI s a w else ok (s, a)) ⦃ r =>
      ∃ z ∈ (Fl4Spec.NonDet.maybeM (Fl4Spec.handleSavedIrqVF (Z := Unit) on rc) irq σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧ VmOrc st on rc r.1 z.2 ∧
        DomListOK z.2 ∧ FpuOwnOK z.2 ∧ IdleVt z.2 ⦄ := by
  cases irq with
  | none =>
    change w = syscall.NO_IRQ at hw
    subst w
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨((), σ), Set.mem_singleton _, J.anyX arI, hO, hDom, hFo, hIdle⟩
  | some i =>
    have hne : w ≠ syscall.NO_IRQ := by
      intro he
      have hlt := i.isLt
      have hwi : w.val = i.toNat := hw.1
      rw [he] at hwi
      unfold syscall.NO_IRQ at hwi
      change 18446744073709551615 = i.toNat at hwi
      omega
    have hb : (w != syscall.NO_IRQ) = true := by simpa using hne
    rw [hb, if_pos rfl]
    refine WP.spec_mono (J.handleSavedIrqOrcS3 hARI hAT hVA hM hMK hIA hPA hO hMR w i hw) ?_
    rintro r ⟨z, hz, hv, hOrc, _⟩
    exact ⟨z, hz, hv, hOrc, savedIrqFinishInvariants on rc i hz hDom hFo hIdle⟩

set_option maxHeartbeats 4000000 in
/-- Stalled guest exit with an optional saved vector. The finish receives
the invariants at the paired delivery outcome and the concrete entry
oracle pair is carried through it.
[J] The domain list, FPU owner, idle vtable and machine relation at entry.
[P] The native FPU, scheduler and IRQ platform facts.
[S] Saved IRQs exclude the cross-core IPI lines, as in Stage 2. -/
theorem VmEptState.vcpuExitStalledS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hM : MachPlat arI MR) (hMK : MRKeep arI MR) (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR)
    (hDL : SetDlDet) (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hMR : MR a σ.machineState) (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    {w : U64} {irq : Option Fl4Spec.Irq} (hw : SavedIrqAt w irq) :
    syscall.handle_vcpu_exit st arI s a w true ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4VcpuExitSavedVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) irq true σ).1 ∧
        VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  have hO : VmOrc st (v3OnCore st s) (v3RemCur st s) s σ := fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  have hstalled : Fl4Spec.vcpuExitPrefixVF (Z := Unit) true σ = ({((), σ)}, False) := by
    simp [Fl4Spec.vcpuExitPrefixVF, Fl4Spec.NonDet.unless, Fl4Spec.NonDet.when] <;> rfl
  unfold syscall.handle_vcpu_exit
  simp only [if_true, bind_ok, uncurry_apply_pair]
  refine WP.spec_bind (J.savedIrqPrefixS3 hARI hAT hVA hM hMK hIA hPA hO hMR hDom hFo hIdle hw) ?_
  rintro ⟨s', a'⟩ ⟨z, hz, hVE, hOrc, hDom', hFo', hIdle'⟩
  obtain ⟨V', X', XL', Z', H', Cs', Ac', Lst', D', _, J'⟩ := hVE
  have F := J'.1.1.kfinVE_ofFacts hAT hFpu hFW hDom' hFo' hIdle' hOrc
  refine WP.spec_mono (J'.finishVF hAT hVA hARI.toARKeep hPA.minBudget F.orc F.hd hnd
    (sniHyp_of hAT hDL) (sendHyp_of hAT) hT hRef F.arch F.archNd F.fo F.idle hmax htu) ?_
  rintro r ⟨σ', hmem, _, _, _, _, J''⟩
  refine ⟨σ', ?_, J''.anyX arI⟩
  unfold Fl4Spec.fl4VcpuExitSavedVF
  rw [Notif.nd_bind_one hstalled]
  exact mem_bind_nd hz hmem

private theorem handleVcpuExitEqS3 (s : S) (a : A) (w : U64) (stalled : Bool) :
    syscall.handle_vcpu_exit st arI s a w stalled =
      (do let r ← vcpuExitFront (st := st) arI s a w stalled; syscall.finish st arI r.1 r.2) := by
  unfold syscall.handle_vcpu_exit vcpuExitFront
  simp only [Std.bind_assoc]
  congr 1

set_option maxHeartbeats 4000000 in
/-- Unstalled guest exit through the timestamp, VCPU check, budget charge
and optional saved vector. The charge's slot frame transports the idle
vtable to the saved-vector state. Entry oracles agree after the check and
charge by the matched scheduler relations and the native running-VM frame.
The IRQ proof carries them through delivery.
[J] The native time, refill, current-thread and finish invariants and the
machine relation at entry. [P] The native clock, FPU, scheduler and IRQ
platform facts. [S] Saved IRQs exclude the cross-core IPI lines. -/
theorem VmEptState.vcpuExitUnstalledS3 [P1.PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hM : MachPlat arI MR) (hMK : MRKeep arI MR) (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR)
    (hDL : SetDlDet) (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hMR : MR a σ.machineState) (hVTime : ValidMachineTime σ) (hOff : OffReady σ)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    {w : U64} {irq : Option Fl4Spec.Irq} (hw : SavedIrqAt w irq) :
    syscall.handle_vcpu_exit st arI s a w false ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4VcpuExitSavedVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) irq false σ).1 ∧
        VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  let on := v3OnCore st s
  let rc := v3RemCur st s
  let saved := Fl4Spec.NonDet.maybeM (Fl4Spec.handleSavedIrqVF (Z := Unit) on rc) irq
  let pre := Fl4Spec.vcpuExitPrefixVF (Z := Unit) false >>= fun _ => saved
  have hpre : pre = (specCheckAfterTimestamp >>= fun _ =>
      (Fl4Spec.checkBudget >>= fun _ => pure ()) >>= fun _ => saved) := by
    dsimp only [pre]
    unfold Fl4Spec.vcpuExitPrefixVF Fl4Spec.NonDet.unless specCheckAfterTimestamp
    simp only [Bool.false_eq_true, ↓reduceIte, Endp.nd_bind_assoc_fun]
  let deliver (p : S × A) : Result (S × A) :=
    if w != syscall.NO_IRQ then interrupt.handle_interrupt st arI p.1 p.2 w else ok p
  let concrete : Result (S × A) := do
    let (s1, a1) ← checkAfterTimestamp st arI s a
    let (_, s2, a2) ← sched.check_budget st arI s1 a1
    deliver (s2, a2)
  have hFront : vcpuExitFront (st := st) arI s a w false = concrete := by
    obtain ⟨⟨s1, a1⟩, hTime, _⟩ := spec_exists (P0.sched.update_timestamp.p0 st arI s a L.total hAT)
    obtain ⟨ct, hCur, _⟩ := spec_exists (P0.sched.cur_thread.p0 st s1 L.total)
    obtain ⟨⟨s2, a2⟩, hCheck, _⟩ := spec_exists (P0.vcpu.check.p0 st arI s1 a1 ct L.total hAT)
    obtain ⟨⟨run, s3, a3⟩, hBudget, _⟩ := spec_exists (P0.sched.check_budget.p0 st arI s2 a2 L.total hAT)
    simp only [vcpuExitFront, Bool.false_eq_true, ↓reduceIte, concrete, checkAfterTimestamp, deliver,
      hTime, hCur, hCheck, hBudget, bind_ok, uncurry_apply_pair]
  have hPrefix : concrete ⦃ r => ∃ x ∈ (pre σ).1,
      VEAnyX (L := L) arI AR r.1 r.2 x.2 ∧ VmOrc st on rc r.1 x.2 ∧
        DomListOK x.2 ∧ FpuOwnOK x.2 ∧ IdleVt x.2 ⦄ := by
    unfold concrete
    refine WP.spec_bind (J.checkTimestampHole hARI.toARKeep hAT hVA hnd hM hni hnq hMR hVTime hOff) ?_
    rintro ⟨s1, a1⟩ ⟨sc, σc, Ac', Lst', σr, hs, Jc, Hh, _, hOrc, hMR1, hOff1, hEntered, hnq1⟩
    have Bc := Jc.1.1
    have hCB := Hh.checkBudgetNat hEntered hOff1 (Or.inr hnq1) hAT hnd hmrt hPA.minBudget hmax htu
    have hCBM := MK.sched_check_budget (s := s1) L.total hAT hMK hMR1
    obtain ⟨hDomR, hFoR, hIdleR⟩ := checkTimestampFinishInvariants hnd hs hDom hFo hIdle
    obtain ⟨ms, t, c, _, hσr⟩ := Hh.spec
    have hIdleC : IdleVt σc := by rw [hσr] at hIdleR; simpa only [IdleVt] using hIdleR
    have hIdlePtr : σr.idleThread = σc.idleThread := by simpa only [hσr]
    refine WP.spec_bind (WP.spec_and hCB hCBM) ?_
    rintro ⟨b, s2, a2⟩ ⟨⟨z, hz, _, V', Ac2, Lst2, D2, B2, F2⟩, hMR2⟩
    have J2 := Jc.ofNat B2 F2
    have hO2 := Bc.vmOrcAcross B2 hOrc F2.fk.1.2.2.1
    have hMF := MachF.mfk_checkBudget σr _ hz
    simp only [MachF.msF, Prod.mk.injEq] at hMF
    obtain ⟨hm1, hm2, hm3, hm4, _⟩ := hMF
    have hMRz : MR a2 z.2.machineState := hM.frame _ _ _ hMR2 hm1 hm2 hm3 hm4
    obtain ⟨hDomZ, hFoZ, hIdZ⟩ := checkBudgetFinishInvariants hz hDomR hFoR
    have hIdleZ := idleVt_ofSlots Bc.xtop Bc.jpl Bc.zH.1 B2.xtop F2.ss (hIdZ.trans hIdlePtr) hIdleC
    change deliver (s2, a2) ⦃ r => _ ⦄
    refine WP.spec_mono (J2.savedIrqPrefixS3 hARI hAT hVA hM hMK hIA hPA hO2 hMRz hDomZ hFoZ hIdleZ hw) ?_
    rintro r ⟨x, hx, hVE, hO, hDom', hFo', hIdle'⟩
    refine ⟨x, ?_, hVE, hO, hDom', hFo', hIdle'⟩
    rw [hpre, Notif.nd_bind_one hs, Endp.nd_bind_assoc_fun]
    refine mem_bind_nd hz ?_
    rw [Notif.nd_pure_bind']
    exact hx
  rw [handleVcpuExitEqS3, hFront]
  refine WP.spec_bind hPrefix ?_
  rintro ⟨s', a'⟩ ⟨z, hz, hVE, hOrc, hDom', hFo', hIdle'⟩
  obtain ⟨V', X', XL', Z', H', Cs', Ac', Lst', D', _, J'⟩ := hVE
  have F := J'.1.1.kfinVE_ofFacts hAT hFpu hFW hDom' hFo' hIdle' hOrc
  refine WP.spec_mono (J'.finishVF hAT hVA hARI.toARKeep hPA.minBudget F.orc F.hd hnd
    (sniHyp_of hAT hDL) (sendHyp_of hAT) hT hRef F.arch F.archNd F.fo F.idle hmax htu) ?_
  rintro r ⟨σ', hmem, _, _, _, _, J''⟩
  refine ⟨σ', ?_, J''.anyX arI⟩
  simpa only [pre, saved, on, rc, Fl4Spec.fl4VcpuExitSavedVF, Endp.nd_bind_assoc_fun] using mem_bind_nd hz hmem

open Fl4Spec in
private theorem memHostIrqEventS3 {on rc : ObjRef → Bool} {σ σ3 : State Unit}
    {z : Bool × State Unit} {y : Unit × State Unit} {i : Irq}
    (hz : z ∈ ((updateTimeStamp (Z := Unit) >>= fun _ => checkBudget) σ).1)
    (hr : doMachineOp (Z := Unit) (getActiveIRQ false) z.2 = ({(some i, σ3)}, False))
    (hy : y ∈ (handleInterruptVF (Z := Unit) on rc i σ3).1) :
    ((.ok (), y.2) : Except Unit Unit × State Unit) ∈ ((fl4HandleEventVF on rc true .interrupt).run σ).1 := by
  obtain ⟨u, hu, hb⟩ := mem_bind_elim hz
  unfold fl4HandleEventVF maybeHandleInterruptVF
  obtain ⟨⟨⟩, σ'⟩ := y
  exact mem_liftE (mem_bind_nd hu (mem_bind_nd hb
    (mem_bind_nd (x := (some i, σ3)) (by rw [hr]; exact Set.mem_singleton _) hy)))

set_option maxHeartbeats 4000000 in
/-- Fresh host IRQ with the finish discharged at the paired state after
the budget and delivery. This keeps the idle-thread budget case and the
entry's concrete signal oracles.
[J] The entry action, ready queues, clock, refill order, masks, domain
list, FPU owner and idle vtable. [P] Native scheduler, FPU and fresh IRQ
platform facts. [S] The native IrqHw line excludes both cross-core IPIs. -/
theorem VmEptState.interruptEntryS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hM : MachPlat arI MR) (hMK : MRKeep arI MR) (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR)
    (hDL : SetDlDet) (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hres : σ.schedulerAction = .resumeCurThread) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hTime : ValidMachineTime σ) (hOff : OffReady σ) (hMask : ValidIrqMasks σ)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    {a' : A} {w : U64} (hw : IrqHw AR MR a a' σ w) :
    syscall.handle_interrupt_entry st arI s a' w ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true .interrupt σ).1 ∧
      VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  obtain ⟨i, hli, hwi⟩ := hw.line
  let on := v3OnCore st s
  let rc := v3RemCur st s
  have hOrc : VmOrc st on rc s σ := fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  obtain ⟨Lst0, B0, F0⟩ := J.1.1.msArJ σ.machineState a' rfl (hw.ar _)
  have J0 := J.ofNat (V' := Z.vs) B0 F0
  let pre := (Fl4Spec.NonDetE.handleE (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc true .interrupt)
    (fun _ => Fl4Spec.withoutPreemption (Fl4Spec.preemptionPathVF on rc))).run
  let concrete : Result (S × A) :=
    Std.bind (Std.bind (sched.update_timestamp st arI s a') (uncurry fun s1 a1 =>
      sched.check_budget st arI s1 a1)) (uncurry fun _ => uncurry fun s2 a2 =>
      interrupt.handle_interrupt st arI s2 a2 w)
  have hPrefix : concrete ⦃ r => ∃ x ∈ (pre σ).1,
      VEAnyX (L := L) arI AR r.1 r.2 x.2 ∧ VmOrc st on rc r.1 x.2 ∧
        DomListOK x.2 ∧ FpuOwnOK x.2 ∧ IdleVt x.2 ⦄ := by
    refine WP.spec_bind (WP.spec_and
      (J0.entryBudgetFrames hOrc (nowAgree_gai hM hw.mr hTime) hOff hres hnq hARI.toARKeep hAT hnd
        hmrt hPA.minBudget hmax htu)
      (ut_cb_mr hM hMK hAT hw.mr s)) ?_
    rintro ⟨b, s2, a2⟩ ⟨⟨z, hz, V2, Ac2, Lst2, D2, J2, F2, hO⟩, hMR2⟩
    obtain ⟨⟨u, σu⟩, hu, hcb⟩ := mem_bind_elim hz
    rw [Sched.updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq σ.machineState))] at hu
    have eu := congrArg Prod.snd (Set.mem_singleton_iff.1 hu)
    dsimp only at eu
    have hms : σu.machineState = gctState σ.machineState := by rw [eu]
    have his : σu.interruptStates = σ.interruptStates := by rw [eu]
    have hdU : DomListOK σu := SInvDom.domListOK_of_dlV (σ := σ) (σ' := σu)
      (by simp only [SInvDom.dlV, eu]) hDom
    have hfU : FpuOwnOK σu := by rw [eu]; simpa only [FpuOwnOK] using hFo
    obtain ⟨hDomZ, hFoZ, hIdZ⟩ := checkBudgetFinishInvariants hcb hdU hfU
    have hIdlePtr : σu.idleThread = σ.idleThread := by rw [eu]
    have hIdleZ := idleVt_ofSlots B0.xtop B0.jpl B0.zH.1 J2.1.1.xtop F2.ss (hIdZ.trans hIdlePtr) hIdle
    have hk := MachF.mfk_checkBudget σu _ hcb
    have huMask : ValidIrqMasks σu := by
      intro j hj
      rw [hms]
      exact hMask j (his ▸ hj)
    have h2Mask := msF_vim huMask hk
    simp only [MachF.msF, Prod.mk.injEq] at hk
    obtain ⟨hm1, hm2, hm3, hm4, -⟩ := hk
    have hl2 : gaiLine false z.2.machineState = some i := by
      rw [gaiLine_congr (ms := σ.machineState) (by rw [hm1, hms]; rfl) (by rw [hm2, hms]; rfl)]
      exact hli
    let σ3 := { z.2 with machineState := gaiState z.2.machineState }
    have hDom3 : DomListOK σ3 := SInvDom.domListOK_of_dlV (σ := z.2) (σ' := σ3) rfl hDomZ
    have hFo3 : FpuOwnOK σ3 := by simpa only [σ3, FpuOwnOK] using hFoZ
    have hIdle3 : IdleVt σ3 := by simpa only [σ3, IdleVt] using hIdleZ
    have hO3 : VmOrc st on rc s2 σ3 := by simpa only [σ3, VmOrc, OrcAg] using hO
    have hRead : Fl4Spec.doMachineOp (Z := Unit) (Fl4Spec.getActiveIRQ false) z.2 = ({(some i, σ3)}, False) := by
      rw [doMachineOp_single (getActiveIRQ_eq false z.2.machineState), hl2]
    have hAct : σ3.interruptStates i ≠ .irqInactive := by
      intro hin
      have := h2Mask i hin
      rw [gaiLine_unmasked hl2] at this
      cases this
    have hMR3 : MR a2 σ3.machineState := hM.frame a2 _ _ hMR2
      (by show z.2.machineState.irqMasks = _; rw [hm1, hms]; rfl)
      (by show z.2.machineState.irqState + 1 = _; rw [hm2, hms]; rfl)
      (by show z.2.machineState.timeState = _; rw [hm3, hms]; rfl)
      (by show z.2.machineState.lastMachineTime = _; rw [hm4, hms]; rfl)
    obtain ⟨Lst3, B3, F3⟩ := J2.1.1.msArJ σ3.machineState a2 rfl id
    have J3 := J2.ofNat (V' := V2) B3 F3
    have hs : SavedIrqScope w i := ⟨hwi,
      fun e => hw.n126 (by simpa [e] using hwi),
      fun e => hw.n127 (by simpa [e] using hwi)⟩
    refine WP.spec_mono (J3.handleSavedIrqOrcS3 hARI hAT hVA hM hMK hIA hPA hO3 hMR3 w i hs) ?_
    rintro r ⟨y, hy, hv, hOrcY, _⟩
    obtain ⟨hDomY, hFoY, hIdleY⟩ := savedIrqFinishInvariants on rc i hy hDom3 hFo3 hIdle3
    rw [Fl4Spec.handleSavedIrqVF_eq on rc i σ3 (Or.inr hAct)] at hy
    exact ⟨(.ok (), y.2), mem_handleE_ok (memHostIrqEventS3 hz hRead hy), hv, hOrcY, hDomY, hFoY, hIdleY⟩
  have hFinish : (do let r ← concrete; syscall.finish st arI r.1 r.2) ⦃ r => ∃ σ',
      ((), σ') ∈ ((pre >>= fun _ => Fl4Spec.fl4KernelExitVF on rc) σ).1 ∧
        VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
    refine WP.spec_bind hPrefix ?_
    rintro ⟨sf, af⟩ ⟨z, hz, hVE, hOrcZ, hDomZ, hFoZ, hIdleZ⟩
    obtain ⟨Vf, Xf, XLf, Zf, Hf, Csf, Acf, Lstf, Df, _, Jf⟩ := hVE
    have F := Jf.1.1.kfinVE_ofFacts hAT hFpu hFW hDomZ hFoZ hIdleZ hOrcZ
    refine WP.spec_mono (Jf.finishVF hAT hVA hARI.toARKeep hPA.minBudget F.orc F.hd hnd
      (sniHyp_of hAT hDL) (sendHyp_of hAT) hT hRef F.arch F.archNd F.fo F.idle hmax htu) ?_
    rintro r ⟨σ', hmem, _, _, _, _, J'⟩
    exact ⟨σ', mem_bind_nd hz hmem, J'.anyX arI⟩
  rw [handle_interrupt_entry_eq]
  obtain ⟨⟨s1, a1⟩, h1, -⟩ := spec_exists (P0.sched.update_timestamp.p0 st arI s a' L.total hAT)
  obtain ⟨⟨b, s2, a2⟩, h2, -⟩ := spec_exists (P0.sched.check_budget.p0 st arI s1 a1 L.total hAT)
  obtain ⟨⟨s3, a3⟩, h3, -⟩ := spec_exists (P0.interrupt.handle_interrupt.p0 st arI s2 a2 w L.total hAT)
  have hce : concrete = ok (s3, a3) := by
    dsimp only [concrete]
    simp only [h1, h2, h3, bind_ok, uncurry_apply_pair]
  simp only [hce, bind_ok, uncurry_apply_pair, pre, on, rc] at hFinish
  simpa only [h1, h2, h3, bind_ok, uncurry_apply_pair, Fl4Spec.fl4CallKernelVF] using hFinish

/-- `enterRunning` uses the same scheduler thread set on both sides of the
transition. Its result therefore agrees with the entry oracle pair even
on the newly created `runningVM` thread. [J] The selected TCB starts running
with a bound VCPU, as in `enterRunning`. -/
theorem VmEptState.enterRunningOrcS3
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x))
    (hr : x.tcbState = .running) (hBound : L.mem s (tVcpuA t) ≠ 0#u64) :
    sched.set_thread_state st s t sched.TS_RUNNING_VM ⦃ r =>
      ∃ σ' Lst', Fl4Spec.setThreadState (Z := Unit) t.bv .runningVM σ = ({((), σ')}, False) ∧
        VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D r a σ' ∧
        VmOrc st (v3OnCore st s) (v3RemCur st s) r σ' ⦄ := by
  refine WP.spec_mono (J.enterRunning ht hk hr hBound) ?_
  rintro s' ⟨σ', Lst', he, J'⟩
  refine ⟨σ', Lst', he, J', J.1.1.vmOrcOfEntry J'.1.1 ?_⟩
  obtain ⟨Q, R, _, hsc⟩ := J.1.1.xtop.fin.1.1.1.lists
  intro p y hky _
  obtain ⟨u, hu, rfl⟩ := J'.1.1.obj.tcb p y hky
  obtain ⟨old, hold, _⟩ := hsc.tcb u hu
  exact ⟨old, hold⟩

open Fl4Spec in
private theorem tcbVcpuOf_eqHeap {before after : State Unit}
    (h : after.kheap = before.kheap) (t : ObjRef) :
    tcbVcpuOf after t = tcbVcpuOf before t := by
  have hat (v : ObjRef) : vcpuAt after v = vcpuAt before v := by
    unfold vcpuAt
    rw [h]
  simp only [tcbVcpuOf, hat]

open Fl4Spec in
set_option maxHeartbeats 4000000 in
private theorem VmEptState.vmEnterGuardedFinishS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hnd : numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR)
    (hDL : SetDlDet) (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    {on rc : ObjRef → Bool} (hOn : ∀ p y, σ.kheap p = some (.tcb y) → on p = true)
    {t : U64} (hcur : σ.curThread = t.bv)
    (hRun : ∀ x, σ.kheap t.bv = some (.tcb x) → x.tcbState = .running)
    (hSel : isVmEnterCall fl4SysVMEnterNum σ = true) :
    (do
      let (run, s', a') ← syscall.budget_ok st arI s a
      let (s2, a2) ← if run then vcpu.enter st arI s' a' t else ok (s', a')
      syscall.finish st arI s2 a2) ⦃ r => ∃ σ',
      ((), σ') ∈ (fl4CallKernelVF (Z := Unit) on rc true (.unknownSyscall fl4SysVMEnterNum) σ).1 ∧
        VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  have hBound : (tcbVcpuOf σ σ.curThread).isSome := (decide_eq_true_eq.mp hSel).2.2
  refine WP.spec_bind (J.budgetFramesV hni hnq hM hMR hVM hOff hARI.toARKeep hAT hnd hmrt hmb hmax htu) ?_
  rintro ⟨run, sb, ab⟩ ⟨σb, hb, Vb, Acb, Lstb, Db, Jb, Fb⟩
  obtain ⟨hdB, hfB, hiB⟩ := specBudgetFinishInvariants hb hDom hFo
  have hivB := idleVt_ofSlots J.1.1.xtop J.1.1.jpl J.1.1.zH.1 Jb.1.1.xtop Fb.ss hiB hIdle
  let body := NonDet.gets (fun z : State Unit => z.curThread) >>= vmEnterF
  have hArm : (if run then vcpu.enter st arI sb ab t else ok (sb, ab)) ⦃ r =>
      ∃ z ∈ (NonDet.when run body σb).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧ DomListOK z.2 ∧ FpuOwnOK z.2 ∧ IdleVt z.2 ∧
        (∀ p y, z.2.kheap p = some (.tcb y) → y.tcbState = .runningVM → on p = true) ⦄ := by
    cases run
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨((), σb), Set.mem_singleton _, Jb.anyX arI, hdB, hfB, hivB, ?_⟩
      intro p y hy hr
      obtain ⟨old, hOld, _⟩ := Fb.fk.1.2.2.1 p y hy hr
      exact hOn p old hOld
    · simp only [↓reduceIte]
      obtain ⟨ek, ect, eid, _, esa, _⟩ := specBudget_true_shape hnd hb
      have hniB : Entered σb := ⟨by rw [ect, eid]; exact hni.1, esa.trans hni.2⟩
      have hcurB : σb.curThread = t.bv := ect.trans hcur
      obtain ⟨hx, xb, hk⟩ := Jb.1.1.curEq (cur_thread_eq (L := L) sb)
      rw [← hx, hcurB] at hk
      have hk0 : σ.kheap t.bv = some (.tcb xb) := ek ▸ hk
      have hv : (tcbVcpuOf σb t.bv).isSome := by
        rw [tcbVcpuOf_eqHeap ek, ← hcur]
        exact hBound
      refine WP.spec_mono (Jb.vcpuEnterStableJ hARI.toARKeep hAT hVA hCap hniB hcurB hk (hRun xb hk0) hv) ?_
      rintro r ⟨σ', Ac', Lst', he, J'⟩
      have hz : ((), σ') ∈ (vmEnterF (Z := Unit) t.bv σb).1 := by rw [he]; exact Set.mem_singleton _
      obtain ⟨hd, hf, hi, _⟩ := vmEnterFinishInvariants t.bv hz hdB hfB hivB
      refine ⟨((), σ'), ?_, J'.anyX arI, hd, hf, hi, ?_⟩
      · simpa only [NonDet.when, body, ite_true, nd_gets_bind, hcurB] using hz
      · intro p y hy _
        obtain ⟨u, hu, rfl⟩ := J'.1.1.obj.tcb p y hy
        obtain ⟨Q, R, _, hsc⟩ := J.1.1.xtop.fin.1.1.1.lists
        obtain ⟨old, hOld, _⟩ := hsc.tcb u hu
        exact hOn u.bv old hOld
  refine WP.spec_bind hArm ?_
  rintro ⟨sf, af⟩ ⟨z, hz, hVE, hd, hf, hi, ho⟩
  obtain ⟨Vf, Xf, XLf, Zf, Hf, Csf, Acf, Lstf, Df, _, Jf⟩ := hVE
  have hO : VmOrc st on rc sf z.2 := by
    intro p y hk hr
    have ep := ho p y hk hr
    exact ⟨ep.trans (Jf.1.1.onCoreTcb hk).symm, fun h => by rw [ep] at h; cases h⟩
  have F := Jf.1.1.kfinVE_ofFacts hAT hFpu hFW hd hf hi hO
  refine WP.spec_mono (Jf.finishVF hAT hVA hARI.toARKeep hmb F.orc F.hd hnd
    (sniHyp_of hAT hDL) (sendHyp_of hAT) hT hRef F.arch F.archNd F.fo F.idle hmax htu) ?_
  rintro r ⟨σ', hmem, _, _, _, _, J'⟩
  refine ⟨σ', ?_, J'.anyX arI⟩
  obtain ⟨u, hu, hbu⟩ := mem_bind_elim hb
  have hz' : ((), z.2) ∈ (NonDet.when run body σb).1 := by obtain ⟨⟨⟩, _⟩ := z; exact hz
  have he : ((.ok (), z.2) : Except Unit Unit × State Unit) ∈
      ((fl4HandleEventVF on rc true (.unknownSyscall fl4SysVMEnterNum)).run σ).1 := by
    rw [vmEnterEventGuard hSel]
    exact mem_liftE (mem_bind_nd hu (mem_bind_nd hbu hz'))
  unfold fl4CallKernelVF
  exact mem_bind_nd (mem_handleE_ok he) hmem

open Fl4Spec in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 4000000 in
/-- The VMEnter syscall with the concrete entry oracle readings and paired
finish facts through both budget verdicts and both VMEnter continuations.
[J] The entry scheduler, clock, refill, idle and FPU invariants and the
machine relation. [P] The native architecture, timing and VM backend
agreements. [S] VMEnter has a bound VCPU, enabled backend and clear trap flag. -/
theorem VmEptState.vmEnterEntryS3
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hnd : numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hRun : ∀ ct, sched.cur_thread st s = ok ct → ZvCtRun σ ct)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    (hCode : ∀ i, arI.virtualization a = ok i → i.val = virtKind.code)
    (hFlag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (hEnter : ∀ x ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1,
      isVmEnterCall fl4SysVMEnterNum x.2 = true) :
    syscall.handle_syscall st arI s a fl4_abi.syscall.SysVMEnter ⦃ r => ∃ σ',
      FaultIpOutVF (v3OnCore st s) (v3RemCur st s) (.unknownSyscall fl4SysVMEnterNum) σ σ' ∧ VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  let on := v3OnCore st s
  let rc := v3RemCur st s
  have hct := cur_thread_eq (L := L) s
  generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = t at hct
  obtain ⟨x, hk, hcur, V', J0⟩ := J.faultIPEntry hct
  let val := core.num.U64.wrapping_sub (L.mem s (Endp.regA t layout.reg.NEXT_IP)) 2#u64
  let s0 := L.wr s (Endp.regA t layout.reg.FAULT_IP) val
  let σ0 := faultIPSt σ σ.curThread x
  have hF : ((), σ0) ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1 := by
    rw [fl4SyscallFaultIP_eq hk]
    exact Set.mem_singleton _
  have hSel : isVmEnterCall fl4SysVMEnterNum σ0 = true := hEnter ((), σ0) hF
  have hGuards := decide_eq_true_eq.mp hSel
  have hBack := hGuards.2.1
  have hBoundSpec : (tcbVcpuOf σ0 t.bv).isSome = true := by
    have he : σ0.curThread = t.bv := hcur
    rw [← he]
    exact hGuards.2.2
  have hct0 : sched.cur_thread st s0 = ok t := by
    have h := J0.1.1.xtop.fin.1.1.1.lists
    obtain ⟨ct', hct', _⟩ := spec_exists (sched.cur_thread.spec' (L := L) s0)
    have eq := (J0.1.1.curEq hct').1
    have et : ct' = t := VirtSanEq.u64_ext (eq.symm.trans hcur)
    simpa only [et] using hct'
  have ht0 := J0.1.1.thTcb (TopSR.cur_mem J0.1.1.xtop.fin.1 hcur.symm)
  obtain ⟨i, hi, eI⟩ := spec_exists (virtualizationGuard (arI := arI) hAT hCode)
  obtain ⟨v, hv, eV⟩ := spec_exists (J0.toB.boundIff ht0)
  have hi0 : i ≠ 0#u64 := fun e => hBack (eI.1 e)
  have hv0 : v ≠ 0#u64 := by
    intro e
    rw [eV.1 e] at hBoundSpec
    cases hBoundSpec
  have hOff0 := SInvR.G4.offReady_faultIPSt (t := σ.curThread) (x := x) hOff
  have hBud := J0.budgetVX hni hnq hM hMR hVM hOff0 hARI.toARKeep hAT hnd hmrt hmb hmax htu
  have hkF := (show NKC (fl4SyscallFaultIP (Z := Unit) σ.curThread) from nkc_asUser _ _) σ _ hF
  have hDom0 : DomListOK σ0 := SInvDom.domListOK_of_dlV (σ := σ) (σ' := σ0) rfl hDom
  have hFo0 : FpuOwnOK σ0 := FpuOwnOK.ofCKeep hFo rfl hkF
  have hIdle0 : IdleVt σ0 := IdleVt.ofCKeep hIdle rfl hkF
  have hOn : ∀ p y, σ0.kheap p = some (.tcb y) → on p = true := by
    intro p y hp
    obtain ⟨old, hOld⟩ := (hkF.ks p).2.1 y hp
    exact J.1.1.onCoreTcb hOld
  have hRun0 : ∀ y, σ0.kheap t.bv = some (.tcb y) → y.tcbState = .running := by
    intro y hy
    rw [← hcur] at hy
    simp only [σ0, faultIPSt, updK, Function.update_self, Option.some.injEq,
      KernelObject.tcb.injEq] at hy
    subst y
    exact hRun t hct x (hcur ▸ hk)
  have hBody := J0.vmEnterGuardedFinishS3 hARI hAT hVA hCap hnd hT hRef hDL hFpu hFW hmrt hmb
    hmax htu hni hnq hM hMR hVM hOff0 hDom0 hFo0 hIdle0 (rc := rc) hOn hcur hRun0 hSel
  unfold syscall.handle_syscall
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => ∃ σ',
    FaultIpOutVF on rc (.unknownSyscall fl4SysVMEnterNum) σ σ' ∧
    VEAnyX (L := L) arI AR r.2.1 r.2.2 σ') ?_ ?_
  · unfold syscall.syscall
    rw [hct, bind_ok]
    refine WP.spec_bind (Endp.obj.Tcb.reg.spec s t layout.reg.NEXT_IP) ?_
    rintro nx rfl
    simp only [lift, bind_ok]
    refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s t layout.reg.FAULT_IP val) ?_
    rintro sw rfl
    refine WP.spec_bind (hFlag t val hct) ?_
    intro f hf0
    have hmin : fl4_abi.syscall.SysVMEnter < fl4_abi.syscall.SYSCALL_MIN := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SYSCALL_MIN
      decide
    simp only [lift, bind_ok, hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, if_pos hmin]
    have hct0' : sched.cur_thread st (L.wr s (Endp.regA t layout.reg.FAULT_IP) val) = ok t := hct0
    have hv' : vcpu.bound st (L.wr s (Endp.regA t layout.reg.FAULT_IP) val) t = ok v := hv
    have hi' : (i != 0#u64) = true := bne_iff_ne.mpr hi0
    have hv0' : (v != 0#u64) = true := bne_iff_ne.mpr hv0
    have h1 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugPutChar := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugPutChar
      decide
    have h2 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugDumpScheduler := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugDumpScheduler
      decide
    have h3 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugHalt := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugHalt
      decide
    have h4 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugSnapshot := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugSnapshot
      decide
    have h5 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugCapIdentify := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugCapIdentify
      decide
    have h6 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugNameThread := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugNameThread
      decide
    have h7 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugGetThreadAffinity := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugGetThreadAffinity
      decide
    have h8 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugSendIPI := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugSendIPI
      decide
    have h9 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysSetTLSBase := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysSetTLSBase
      decide
    unfold syscall.handle_unknown_syscall syscall.debug_syscall
    simp only [hct0', hi, hv', bind_ok, fl4_abi.config.PRINTING, fl4_abi.config.DEBUG_BUILD,
      fl4_abi.config.SET_TLS_BASE_SELF, fl4_abi.config.ENABLE_SMP_SUPPORT,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, hi', hv0', if_pos rfl, ↓reduceIte,
      Bool.false_eq_true, uncurry_apply_pair]
    have hLift : Std.bind _ (fun r : S × A => ok (false, r.1, r.2)) ⦃ r => ∃ σ',
        FaultIpOutVF on rc (.unknownSyscall fl4SysVMEnterNum) σ σ' ∧
        VEAnyX (L := L) arI AR r.2.1 r.2.2 σ' ⦄ :=
      WP.spec_bind hBody fun r ⟨σ', hmem, hVE⟩ =>
        (WP.spec_ok _).2 ⟨σ', ⟨((), σ0), hF, hmem⟩, hVE⟩
    obtain ⟨⟨run, sb, ab⟩, hBudget, _⟩ := spec_exists hBud
    change syscall.budget_ok st arI (L.wr s (Endp.regA t layout.reg.FAULT_IP) val) a =
      ok (run, sb, ab) at hBudget
    have hBudgetRaw := hBudget
    dsimp only [val] at hBudgetRaw
    simp only [hBudget, hBudgetRaw, bind_ok, uncurry_apply_pair] at hLift ⊢
    have hEnter : (if run = true then vcpu.enter st arI sb ab t else ok (sb, ab)) ⦃ _ => True ⦄ := by
      cases run
      · exact (WP.spec_ok _).2 trivial
      · exact P0.vcpu.enter.p0 st arI sb ab t L.total hAT
    obtain ⟨⟨s2, a2⟩, he, _⟩ := spec_exists hEnter
    obtain ⟨⟨s3, a3⟩, hf, _⟩ := spec_exists (P0.syscall.finish.p0 st arI s2 a2 L.total hAT)
    simpa only [he, hf, bind_ok, uncurry_apply_pair] using hLift
  · rintro ⟨_, sf, af⟩ ⟨σ', hm, hV⟩
    exact (WP.spec_ok _).2 ⟨σ', hm, hV⟩


end

end Fl4Proofs.P3
