import Fl4Proofs.P3.JAtZV3RepBr0
import Fl4Proofs.P3.JAtZV3Vmcb
import Fl4Proofs.P2.AccessLvmEnterV

/-!
The VMEnter writes to the bound VCPU before the notification check.
The VMX capability agreement is `VirtSanEq.CapAgree` [P] and the
backend code agreement is `ZvVirtAgree` [P].
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Fl4Spec Notif Endp Fl4Proofs.P3.Vs
noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {A : Type} {arI : machine.Arch A} {AR : A → Cr3 → Prop}
variable {s sA : S} {a : A} {σ σA : State Unit}
variable {V : Set U64} {Z : XSets} {H : P1.Heap}
variable {Cs Ac D : Set U64} {Lst : U64 → List U64}

private theorem enterPrimary (hCap : VirtSanEq.CapAgree arI a) (ctl : U64) :
    ∃ r, vcpu.sanitize_vmcs arI a vcpu.vmx.CONTROL_PRIMARY_PROCESSOR_CONTROLS ctl = ok r ∧
      (core.result.Result.unwrap_or r 2996308992#u64).bv = vmxEnterPrimary ctl.bv := by
  obtain ⟨r, hr, hrel⟩ :=
    VirtSanEq.sanitize_vmcs_rel hCap vcpu.vmx.CONTROL_PRIMARY_PROCESSOR_CONTROLS ctl
  rw [v3_vmx_ids.2.1] at hrel
  refine ⟨r, hr, ?_⟩
  unfold vmxEnterPrimary
  cases r <;> cases e : sanitizeVmcs Vmx.controlPrimaryProcessorControls ctl.bv <;>
    simp_all [VirtSanEq.WordResRel, core.result.Result.unwrap_or, primaryForced]

/-- VMX staging writes the sanitized primary controls and the two other
VMEnter fields. The saved-exit flags are cleared by the subsequent step. -/
private theorem VmBaseF.enterVmxFields
    (J : VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s a σ)
    {v t : U64} (hv : v ∈ V) {vs : VcpuState} (hk : σ.kheap v.bv = some (.archObj (.vcpu vs)))
    (hvk : virtKind = .vmx) {i : U64} (hi : i ≠ 2#u64) (hCap : VirtSanEq.CapAgree arI a) (ip ctl intr : U64) :
    Fl4Proofs.P2.enterBlk st arI s a v ip ctl intr i t ⦃ s' =>
      let vs1 := vs.set virtKind (.vmcs Vmx.guestRip) ip.bv
      let vs2 := vs1.set virtKind (.vmcs Vmx.controlPrimaryProcessorControls) (vmxEnterPrimary ctl.bv)
      let vs3 := vs2.set virtKind (.vmcs Vmx.controlEntryInterruptionInfo) ((intr &&& 4294967295#u64).bv)
      VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s' a (updK σ v.bv (.archObj (.vcpu vs3))) ⦄ := by
  obtain ⟨r, hr, he⟩ := enterPrimary hCap ctl
  obtain ⟨hRip, hCtl, hIntr, -⟩ := v3_vmx_ids
  have hRipW : Vmx.writable Vmx.guestRip = true := by decide
  have hCtlW : Vmx.writable Vmx.controlPrimaryProcessorControls = true := by decide
  have hIntrW : Vmx.writable Vmx.controlEntryInterruptionInfo = true := by decide
  unfold Fl4Proofs.P2.enterBlk
  rw [if_neg hi]
  simp only [vcpu.write_vmcs, v3_vmcs_addr, hRip, hCtl, hIntr, bind_ok, L.write_eq,
    hr, VirtSanEq.PRIMF_eq, lift, WP.spec_ok]
  have J1 := J.vmcsWr hv hvk (f := Vmx.guestRip) hRipW ip hk
  have J2 := J1.vmcsWr hv hvk (f := Vmx.controlPrimaryProcessorControls) hCtlW (core.result.Result.unwrap_or r 2996308992#u64) (by simp only [updK, Function.update_self] <;> rfl)
  have J3 := J2.vmcsWr hv hvk (f := Vmx.controlEntryInterruptionInfo) hIntrW (intr &&& 4294967295#u64) (by simp only [updK, Function.update_self] <;> rfl)
  simpa only [he, zv_updK_updK] using J3


private theorem svmRipRead : vcpu.svm.RIP = ok 1400#u64 :=
  P1.eq_of_spec_fd P0.Consts.vcpu.svm.RIP.spec

private theorem svmShl32 (v : U64) : v <<< 32#i32 = ok ⟨v.bv <<< (32 : Nat)⟩ := by
  rw [shl_eq v 32#i32 (by decide) (by decide)] <;> rfl

set_option maxRecDepth 2048 in
/-- The three staging writes before clearing the saved-exit flags. -/
private theorem VmBaseF.enterSvmFields
    (J : VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s a σ)
    {v t : U64} (hv : v ∈ V) {vs : VcpuState} (hk : σ.kheap v.bv = some (.archObj (.vcpu vs)))
    (hvk : virtKind = .svm) (ht : t ∈ Z.T) {x : Tcb} (hxt : σ.kheap t.bv = some (.tcb x))
    (ip ctl intr : U64) :
    Fl4Proofs.P2.enterBlk st arI s a v ip ctl intr 2#u64 t ⦃ s' =>
      let vs1 := vs.set virtKind (.vmcb Svm.rip) ip.bv
      let vs2 := vs1.set virtKind (.vmcb Svm.interceptExc)
        (svmEnterIntercepts (vs1.get virtKind (.vmcb Svm.interceptExc)) ctl.bv)
      let event := if Fl4Proofs.P3.repFull x then
        (vs.get virtKind (.vmcb Svm.eventInj) &&& ~~~0xffff_ffff) ||| (intr.bv &&& 0xffff_ffff)
        else intr.bv
      let vs3 := vs2.set virtKind (.vmcb Svm.eventInj) (event &&& Svm.eventMask)
      VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s' a (updK σ v.bv (.archObj (.vcpu vs3))) ⦄ := by
  let sr := L.wr s (core.num.U64.wrapping_add v 1400#u64) ip
  let vs1 := vs.set virtKind (.vmcb Svm.rip) ip.bv
  have hrW : Svm.writable Svm.rip = true := by decide
  have hcW : Svm.writable Svm.interceptExc = true := by decide
  have heW : Svm.writable Svm.eventInj = true := by decide
  have h1 : VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D sr a
      (updK σ v.bv (.archObj (.vcpu vs1))) :=
    J.vmcbWr hv hvk (f := Svm.rip) hrW (by decide)
      (x := core.num.U64.wrapping_add v 1400#u64) rfl ip hk
  have hq1 : (updK σ v.bv (.archObj (.vcpu vs1))).kheap v.bv = some (.archObj (.vcpu vs1)) :=
    by simp only [updK, Function.update_self]
  let old := L.mem sr (core.num.U64.wrapping_add v vcpu.svm.INTERCEPT_EXC)
  have hold : old.bv = vs1.get virtKind (.vmcb Svm.interceptExc) := by
    have e : vcpu.svm.INTERCEPT_EXC.bv = Svm.interceptExc := by unfold vcpu.svm.INTERCEPT_EXC; rfl
    simpa only [old, e] using h1.rdVmcb hv hq1 hvk vcpu.svm.INTERCEPT_EXC
      (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide) (by unfold vcpu.svm.INTERCEPT_EXC; decide)
  let bits := (ctl &&& vcpu.SVM_I1_WRITABLE) ||| vcpu.SVM_I1_FORCED
  let ctl' : U64 := (old &&& 4294967295#u64) ||| ⟨bits.bv <<< (32 : Nat)⟩
  have hCtl : ctl'.bv = svmEnterIntercepts (vs1.get virtKind (.vmcb Svm.interceptExc)) ctl.bv := by
    simp only [ctl', UScalar.bv_or, UScalar.bv_and]
    rw [← hold]
    unfold bits svmEnterIntercepts vcpu.SVM_I1_WRITABLE vcpu.SVM_I1_FORCED
    rfl
  let sc := L.wr sr (core.num.U64.wrapping_add v vcpu.svm.INTERCEPT_EXC) ctl'
  let vs2 := vs1.set virtKind (.vmcb Svm.interceptExc) ctl'.bv
  have h2 : VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D sc a
      (updK σ v.bv (.archObj (.vcpu vs2))) := by
    simpa only [zv_updK_updK] using h1.vmcbWr hv hvk (f := Svm.interceptExc) hcW (by decide)
      (x := core.num.U64.wrapping_add v vcpu.svm.INTERCEPT_EXC)
      (by unfold vcpu.svm.INTERCEPT_EXC; rfl) ctl' hq1
  have hq2 : (updK σ v.bv (.archObj (.vcpu vs2))).kheap v.bv = some (.archObj (.vcpu vs2)) :=
    by simp only [updK, Function.update_self]
  have hNe : t.bv ≠ v.bv := fun e => by rw [e, hk] at hxt; cases hxt
  have hkt2 : (updK σ v.bv (.archObj (.vcpu vs2))).kheap t.bv = some (.tcb x) :=
    by simpa [updK, hNe] using hxt
  obtain ⟨full, hFull, eFull⟩ := spec_exists (h2.toVmBase.fullReply ht hkt2)
  have hGet (ipBits ctlBits : Word) :
      (((vs.set virtKind (.vmcb Svm.rip) ipBits).set virtKind (.vmcb Svm.interceptExc) ctlBits).get
        virtKind (.vmcb Svm.eventInj)) = vs.get virtKind (.vmcb Svm.eventInj) := by
    have hi : VField.canon .svm (.vmcb Svm.eventInj) ≠ VField.canon .svm (.vmcb Svm.interceptExc) := by decide
    have hr : VField.canon .svm (.vmcb Svm.eventInj) ≠ VField.canon .svm (.vmcb Svm.rip) := by decide
    simp only [hvk, VcpuState.get, VcpuState.set, Function.update_of_ne hi, Function.update_of_ne hr]
  have hEventRead : (L.mem sc (core.num.U64.wrapping_add v vcpu.svm.EVENT_INJ)).bv =
      vs.get virtKind (.vmcb Svm.eventInj) := by
    have e : vcpu.svm.EVENT_INJ.bv = Svm.eventInj := by unfold vcpu.svm.EVENT_INJ; rfl
    have h := h2.rdVmcb hv hq2 hvk vcpu.svm.EVENT_INJ
      (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide) (by unfold vcpu.svm.EVENT_INJ; decide)
    rw [h, e]
    exact hGet ip.bv ctl'.bv
  let event : U64 := if full then
    (L.mem sc (core.num.U64.wrapping_add v vcpu.svm.EVENT_INJ) &&& ~~~4294967295#u64) |||
      (intr &&& 4294967295#u64)
    else intr
  have hE : event.bv = if Fl4Proofs.P3.repFull x then
      (vs.get virtKind (.vmcb Svm.eventInj) &&& ~~~0xffff_ffff) ||| (intr.bv &&& 0xffff_ffff)
      else intr.bv := by
    by_cases hf : full = true
    · have hx := eFull.symm.trans hf
      rw [hx, if_pos rfl]
      simp only [event, if_pos hf]
      change ((L.mem sc (core.num.U64.wrapping_add v vcpu.svm.EVENT_INJ)).bv &&& ~~~0xffff_ffff) |||
        (intr.bv &&& 0xffff_ffff) = _
      rw [hEventRead]
    · have hx : Fl4Proofs.P3.repFull x ≠ true := fun e => hf (eFull.trans e)
      simp only [event, if_neg hf, if_neg hx]
  have hOut := h2.vmcbWr hv hvk (f := Svm.eventInj) heW (by decide)
    (x := core.num.U64.wrapping_add v vcpu.svm.EVENT_INJ)
    (by unfold vcpu.svm.EVENT_INJ; rfl) (event &&& vcpu.SVM_EVENT) hq2
  have heResult : Fl4Proofs.P2.enterBlk st arI s a v ip ctl intr 2#u64 t =
      ok (L.wr sc (core.num.U64.wrapping_add v vcpu.svm.EVENT_INJ) (event &&& vcpu.SVM_EVENT)) := by
    unfold Fl4Proofs.P2.enterBlk
    rw [if_pos rfl]
    simp only [svmRipRead, vcpu.get, vcpu.set, lift, L.read_eq, L.write_eq, bind_ok]
    rw [svmShl32, bind_ok]
    change Std.bind (vcpu.full_reply st sc t) (fun f =>
      Std.bind (if f then ok ((L.mem sc (core.num.U64.wrapping_add v vcpu.svm.EVENT_INJ) &&&
        ~~~4294967295#u64) ||| (intr &&& 4294967295#u64)) else ok intr) (fun m =>
      ok (L.wr sc (core.num.U64.wrapping_add v vcpu.svm.EVENT_INJ) (m &&& vcpu.SVM_EVENT)))) = _
    rw [hFull, bind_ok]
    cases full <;> simp only [event, Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [heResult, WP.spec_ok]
  have hMask : vcpu.SVM_EVENT.bv = Svm.eventMask := by unfold vcpu.SVM_EVENT Svm.eventMask; rfl
  simpa only [zv_updK_updK, vs2, vs1, UScalar.bv_and, hE, hCtl, hMask] using hOut

/-- Clear both saved-exit flags before checking the bound notification. -/
private theorem VmBaseF.clearEnterFlags
    (J : VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s a σ)
    {v : U64} (hv : v ∈ V) {vs : VcpuState} (hk : σ.kheap v.bv = some (.archObj (.vcpu vs))) :
    (do
      let s1 ← vcpu.set st s v vcpu.VALID 0#u64
      vcpu.set st s1 v vcpu.PENDING 0#u64) ⦃ s' =>
        VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s' a
          (updK σ v.bv (.archObj (.vcpu { vs with exit := { vs.exit with valid := false, pending := false } }))) ⦄ := by
  let w1 := core.num.U64.wrapping_add v vcpu.VALID
  let w2 := core.num.U64.wrapping_add v vcpu.PENDING
  have h1 : w1.val = v.val + 20528 := by
    have h := v3_toNat_add (J.vfitV hv).2 VirtVcpuRel.valid_lt
    show (v.bv + vcpu.VALID.bv).toNat = _
    have e : vcpu.VALID.bv = VcpuLay.VALID := by unfold vcpu.VALID; rfl
    rw [e, h, v3_fix_vals.2.1]
  have h2 : w2.val = v.val + 20520 := by
    have h := v3_toNat_add (J.vfitV hv).2 VirtVcpuRel.pending_lt
    show (v.bv + vcpu.PENDING.bv).toNat = _
    have e : vcpu.PENDING.bv = VcpuLay.PENDING := by unfold vcpu.PENDING; rfl
    rw [e, h, v3_fix_vals.2.2.1]
  unfold vcpu.set
  simp only [lift, bind_ok, L.write_eq, WP.spec_ok]
  have J1 := J.validClr hv h1 hk
  have J2 := J1.pendClr hv h2 (by simp only [updK, Function.update_self] <;> rfl)
  simpa only [zv_updK_updK, VcpuState.reported] using J2

/-- The notification and runnable-state part of the VMEnter spec step. -/
def enterSpecTail (t : ObjRef) : SMonad Unit Unit := do
  let nOpt ← getTcbObjRef Tcb.tcbBoundNotification t
  let active ← match nOpt with
    | some n => do
      let ntfn ← getNotification n
      pure (match ntfn.ntfnObj with
        | .activeNtfn _ => true
        | _ => false)
    | none => pure false
  match nOpt, active with
  | some n, true => do
    completeSignal n t
    let full ← vmFullReply t
    if full then do
      let badge ← asUser t (getRegister badge_register)
      vmReportF t badge
    else asUser t (setRegister msg_info_register 0)
  | _, _ => setThreadState t .runningVM

theorem vmEnterF_staged {σ : State Unit} {t v : ObjRef} {x : Tcb} {vs : VcpuState}
    (hkt : σ.kheap t = some (.tcb x)) (hvo : tcbVcpuOf σ t = some v)
    (hkv : σ.kheap v = some (.archObj (.vcpu vs))) :
    vmEnterF t σ = enterSpecTail t
      (updK σ v (.archObj (.vcpu
        (vs.enterF virtKind (Fl4Proofs.P3.repFull x)
          (x.tcbArch.tcbContext.userRegs (Endp.mrIdx 0))
          (x.tcbArch.tcbContext.userRegs (Endp.mrIdx 1))
          (x.tcbArch.tcbContext.userRegs (Endp.mrIdx 2)))))) := by
  unfold vmEnterF
  rw [nd_bind_one (show getTcbVcpu t σ = ({(some v, σ)}, False) from by
    rw [VirtReportEq.getTcbVcpu_eq, hvo])]
  simp only
  rw [nd_bind_one (asUser_getRegister_eq hkt _),
    nd_bind_one (asUser_getRegister_eq hkt _),
    nd_bind_one (asUser_getRegister_eq hkt _),
    nd_bind_one (VirtReportEq.vmFullReply_eq hkt),
    nd_bind_one (zv_vcpuUpdate_eq hkv _)]
  rfl

/-- Stage the VMEnter request and clear the exit flags before the
notification read. -/
theorem VmBaseF.stageEnter
    (J : VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s a σ)
    {v t : U64} (hv : v ∈ V) {vs : VcpuState} (hk : σ.kheap v.bv = some (.archObj (.vcpu vs)))
    (hVA : ZvVirtAgree arI) (hCap : VirtSanEq.CapAgree arI a)
    (ht : t ∈ Z.T) {x : Tcb} (hkt : σ.kheap t.bv = some (.tcb x)) (ip ctl intr : U64) :
    (do
      let code ← arI.virtualization a
      let s1 ← Fl4Proofs.P2.enterBlk st arI s a v ip ctl intr code t
      let s2 ← vcpu.set st s1 v vcpu.VALID 0#u64
      vcpu.set st s2 v vcpu.PENDING 0#u64) ⦃ s' =>
        VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s' a
          (updK σ v.bv (.archObj (.vcpu (vs.enterF virtKind (Fl4Proofs.P3.repFull x) ip.bv ctl.bv intr.bv)))) ⦄ := by
  obtain ⟨i, hi, hSvm, _⟩ := hVA a
  rw [hi, bind_ok]
  have hx : virtKind = .vmx ∨ virtKind = .svm := by
    have hr := J.vr v hv vs hk
    cases h : virtKind
    · rw [h] at hr
      exact hr.elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [h] at hr
      exact hr.elim
  have hLow : (4294967295#u64 : U64).bv = (0xffff_ffff : Word) := rfl
  rcases hx with hVmx | hS
  · refine WP.spec_bind (J.enterVmxFields hv hk hVmx (fun e => by
      have h := hSvm.1 e
      rw [hVmx] at h
      cases h) hCap ip ctl intr) ?_
    intro s' J'
    simp only at J'
    refine WP.spec_mono (J'.clearEnterFlags hv (by simp only [updK, Function.update_self] <;> rfl)) ?_
    intro s'' J''
    simpa only [zv_updK_updK, VcpuState.enterF, VcpuState.enter, hVmx,
      reduceCtorEq, false_and, ↓reduceIte, UScalar.bv_and, hLow] using J''
  · rw [hSvm.2 hS]
    refine WP.spec_bind (J.enterSvmFields hv hk hS ht hkt ip ctl intr) ?_
    intro s' J'
    simp only at J'
    refine WP.spec_mono (J'.clearEnterFlags hv (by simp only [updK, Function.update_self] <;> rfl)) ?_
    intro s'' J''
    simpa only [zv_updK_updK, VcpuState.enterF, VcpuState.enter, hS,
      true_and, ↓reduceIte] using J''

/-- FL4's first four syscall arguments are register reads irrespective
of the IPC-buffer pointer. -/
theorem enterArg (s : S) (t b i : U64) (hi : i.val < 4) :
    msg.syscall_arg st s t b i ⦃ r => r = L.mem s (regA t (regIdx (Endp.mrIdx i.val))) ⦄ := by
  have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
  have h : i < msg.N_MSG_REGISTERS := (P1.gt_iff_val).2 (by rw [hN]; exact hi)
  unfold msg.syscall_arg
  rw [if_pos h]
  refine WP.spec_bind (Endp.msg_register_spec i hi) ?_
  rintro r rfl
  exact Endp.obj.Tcb.reg.spec s t _

end
end Fl4Proofs.P3
