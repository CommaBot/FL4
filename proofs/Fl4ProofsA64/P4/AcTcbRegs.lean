/-
P4 (DESIGN.md §9), S2c, AArch64 (rows c2, and c1's `fl4CancelRun`): **the register invocations keep `Integrity` and
`PasRefined`**: `TCBReadRegisters`, `TCBWriteRegisters`, `TCBCopyRegisters`, `TCBSetTLSBase` as `fl4InvokeTcb` runs them
(l4v `invoke_tcb_respects` / `invoke_tcb_pas_refined`, `as_user_integrity_autarch`), and `fl4CancelRun` (a suspended thread
stops running its VCPU: the VCPU's `runCaller` and the thread's `tcbRunVcpu` are cleared, both only removing `runTcb` /
`runVcpu` edges).

Authority (l4v `authorised_tcb_inv`): every thread whose registers are read or written is the subject's
(`aag.objAbs t = aag.subject`); `asUser` is then `lrefl` on its TCB. `rescheduleRequired` needs S0's
`mayEditReadyQueues` (`hmq`).

**c1 interface (not an assumption of the model):** the arms with `suspendSource` / `resumeTarget` call `suspend` and
`fl4TcbRestart` (c1, which needs S2f's `cancelIpc`). Their theorems here take the c1 triples `hSusp` / `hRestart` as
hypotheses, to be discharged by c1; the register parts are fully proved.

New module; no existing statement changed.
-/
import Fl4ProofsA64.P4.AcTcbSched
import Fl4ProofsA64.P4.AcUtVcpu

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem PIV.mapMx {α : Type} {f : α → SMonad Z Unit} (h : ∀ a, PIV aag (f a)) :
    ∀ l : List α, PIV aag (NonDet.mapMx f l : SMonad Z Unit)
  | [] => PIV.pure ()
  | a :: l => PIV.bind (h a) fun _ => PIV.mapMx h l

theorem PIV.archThreadGet {α : Type} (f : ArchTcb → α) (t : ObjRef) : PIV aag (Fl4SpecA64.archThreadGet f t : SMonad Z α) := by
  unfold Fl4SpecA64.archThreadGet
  exact PIV.bind (PIV.getsThe _) fun _ => PIV.pure _

theorem archGetSanitiseRegisterInfo_piv (t : ObjRef) : PIV aag (archGetSanitiseRegisterInfo t : SMonad Z Bool) := by
  unfold archGetSanitiseRegisterInfo
  exact PIV.bind (PIV.archThreadGet _ _) fun _ => PIV.pure _

/-! ### `fl4CancelRun` -/

theorem fl4CancelRun_piv {t : ObjRef} (hs : aag.objAbs t = aag.subject) : PIV aag (fl4CancelRun t : SMonad Z Unit) := by
  intro σ hp y hy
  unfold fl4CancelRun getRunVcpu at hy
  obtain ⟨⟨vo, s1⟩, hy1, h1⟩ := bind_mem hy
  obtain ⟨x, hkx, e1⟩ := threadGet_memT hy1
  have e1' : vo = x.tcbExt.tcbRunVcpu ∧ s1 = σ := Prod.mk.inj e1
  obtain ⟨rfl, rfl⟩ := e1'
  cases hv : x.tcbExt.tcbRunVcpu with
  | none =>
    rw [hv] at h1
    have : y = ((), s1) := h1
    subst this
    exact ⟨Integrity.refl _ _, hp⟩
  | some vc =>
    rw [hv] at h1
    have hedge := hp.objs _ _ _ (StateObjsToPolicy.runTcb t vc ⟨x, by simp [tcbOf, hkx], hv⟩)
    rw [hs] at hedge
    have hvc : aag.objAbs vc = aag.subject := (hp.wf.1 _ hedge).symm
    obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
    unfold fl4VcpuExtUpdate at hy2
    obtain ⟨⟨v, s3⟩, hy3, h3⟩ := bind_mem hy2
    obtain ⟨hkv, e3⟩ := getVcpu_mem hy3
    simp only at hkv e3
    have e3' := e3.symm
    subst e3'
    unfold setVcpu at h3
    obtain ⟨old, hold, e4⟩ := setObject_memC h3
    have hs2 : s2 = updHeap s1 vc (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } })) :=
      (Prod.mk.inj e4).2
    subst hs2
    have hch : ∀ q, (updHeap s1 vc (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } }))).kheap q
        ≠ s1.kheap q → q = vc := by
      intro q hq
      by_contra hqv
      exact hq (by simp [updHeap, Function.update_of_ne hqv])
    have I1 : Integrity aag s1 (updHeap s1 vc (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } }))) :=
      Integrity.of_ownedUpd _ vc _ hvc
    have P1 : PasRefined aag (updHeap s1 vc (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } }))) := by
      refine PasRefined.of_noEdgeHeap hp (fun q hq => Or.inr ?_) (fun q t' hq ht => ?_) rfl rfl rfl
      · have := hch q hq
        subst this
        exact ⟨v, { v with vcpuExt := { v.vcpuExt with runCaller := none } }, hkv, by simp, rfl, rfl⟩
      · have := hch q hq
        subst this
        simp [updHeap] at ht
    unfold setRunVcpu at h2
    obtain ⟨x2, hk2, e5⟩ := threadSet_memT h2
    subst e5
    exact ⟨Integrity.trans I1 (Integrity.of_ownedUpd _ t _ hs), P1.of_tcbPol hk2
      ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩⟩

/-! ### The register invocations -/

theorem copyReg_piv {src dest : ObjRef} (hs : aag.objAbs src = aag.subject) (hd : aag.objAbs dest = aag.subject)
    (guest : Bool) (r : Register) :
    PIV aag (do
      let v ← asUser src (getRegister r)
      asUser dest (setRegister r (fl4SanitiseRegister guest r v)) : SMonad Z Unit) :=
  PIV.bind (PIV.asUser hs) fun _ => PIV.asUser hd

/-- `TCBCopyRegisters`. `hSusp` / `hRestart`: the c1 triples (module docstring). -/
theorem fl4InvokeTcb_copyRegisters_pive (hmq : aag.mayEditReadyQueues) {dest src : ObjRef}
    (hs : aag.objAbs src = aag.subject) (hd : aag.objAbs dest = aag.subject)
    (hSusp : PIV aag (suspend src : SMonad Z Unit)) (hRestart : PIV aag (fl4TcbRestart dest : SMonad Z Unit))
    (sS rT tF tI : Bool) (arch : ArchCopyRegisterSets) :
    PIVE aag (fl4InvokeTcb (.copyRegisters dest src sS rT tF tI arch) : PMonad Z (List Data)) := by
  simp only [fl4InvokeTcb]
  refine PIVE.liftE ?_
  refine PIV.bind (PIV.when _ fun _ => PIV.bind (fl4CancelRun_piv hs) fun _ => hSusp) fun _ => ?_
  refine PIV.bind (PIV.when _ fun _ => hRestart) fun _ => ?_
  refine PIV.bind (archGetSanitiseRegisterInfo_piv _) fun guest => ?_
  refine PIV.bind (PIV.when _ fun _ => ?_) fun _ => ?_
  · exact PIV.bind (PIV.mapMx (fun r => copyReg_piv hs hd guest r) _) fun _ =>
      PIV.bind (PIV.asUser hd) fun _ => PIV.asUser hd
  refine PIV.bind (PIV.when _ fun _ => PIV.mapMx (fun r => copyReg_piv hs hd guest r) _) fun _ => ?_
  refine PIV.bind (PIV.gets _) fun cur => PIV.bind (PIV.pure _) fun _ => ?_
  exact PIV.bind (PIV.when _ fun _ => rescheduleRequired_piv hmq) fun _ => PIV.pure _

/-- `TCBWriteRegisters`. -/
theorem fl4InvokeTcb_writeRegisters_pive (hmq : aag.mayEditReadyQueues) {dest : ObjRef}
    (hd : aag.objAbs dest = aag.subject) (hRestart : PIV aag (fl4TcbRestart dest : SMonad Z Unit))
    (rT : Bool) (values : List Word) (arch : ArchCopyRegisterSets) :
    PIVE aag (fl4InvokeTcb (.writeRegisters dest rT values arch) : PMonad Z (List Data)) := by
  simp only [fl4InvokeTcb]
  refine PIVE.liftE ?_
  refine PIV.bind (PIV.gets _) fun cur => PIV.bind (archGetSanitiseRegisterInfo_piv _) fun guest => ?_
  refine PIV.bind (PIV.asUser hd) fun _ => PIV.bind (PIV.pure _) fun _ => ?_
  refine PIV.bind (PIV.when _ fun _ => hRestart) fun _ => ?_
  exact PIV.bind (PIV.when _ fun _ => rescheduleRequired_piv hmq) fun _ => PIV.pure _

/-- `TCBReadRegisters`. `hSusp`: the c1 triple. -/
theorem fl4InvokeTcb_readRegisters_pive {src : ObjRef} (hs : aag.objAbs src = aag.subject)
    (hSusp : PIV aag (suspend src : SMonad Z Unit)) (sS : Bool) (n : Word) (arch : ArchCopyRegisterSets) :
    PIVE aag (fl4InvokeTcb (.readRegisters src sS n arch) : PMonad Z (List Data)) := by
  simp only [fl4InvokeTcb, invokeTcb]
  refine PIVE.bind (PIVE.liftE (PIV.when _ fun _ => fl4CancelRun_piv hs)) fun _ => ?_
  refine PIVE.liftE ?_
  refine PIV.bind (PIV.when _ fun _ => hSusp) fun _ => PIV.bind (PIV.gets _) fun _ => PIV.bind (PIV.pure _) fun _ => ?_
  exact PIV.asUser hs

/-- `TCBSetTLSBase`. -/
theorem fl4InvokeTcb_setTLSBase_pive (hmq : aag.mayEditReadyQueues) {tcb : ObjRef}
    (ht : aag.objAbs tcb = aag.subject) (base : Word) :
    PIVE aag (fl4InvokeTcb (.setTLSBase tcb base) : PMonad Z (List Data)) := by
  simp only [fl4InvokeTcb, invokeTcb]
  refine PIVE.liftE ?_
  refine PIV.bind (archGetSanitiseRegisterInfo_piv _) fun _ => PIV.bind (PIV.asUser ht) fun _ => ?_
  exact PIV.bind (PIV.gets _) fun _ => PIV.bind (PIV.when _ fun _ => rescheduleRequired_piv hmq) fun _ => PIV.pure _

end

end Fl4ProofsA64.P4
