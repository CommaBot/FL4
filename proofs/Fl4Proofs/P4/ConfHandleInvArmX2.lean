/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the arms of `performInvocation`, part 2, and the whole dispatch**: Untyped retype,
CNode (insert / move / rotate: `CnodeRR`), the TCB register, flag and bind-notification arms, the architecture invocations
(`archPerform_rr`) and I/O port `OUT`.
`PerfOkX` = `Arm1X`, `Arm2X` or `Arm3X` (`ConfTop2ArmX`: X-C3 Wave 2). Not covered by any: CNode delete / revoke / cancel-badged and the
other CNode cases, TCB `threadControlCaps`, I/O port `IN`. [P] `X86HwP`. No [J]/[W], no hook.
-/
import Fl4Proofs.P4.ConfHandleInvArmX1
import Fl4Proofs.P4.ConfTop2ArmX
import Fl4Proofs.P4.ConfUtTopAnyX
import Fl4Proofs.P4.ConfCsInvX
import Fl4Proofs.P4.ConfInvTcbRegsX
import Fl4Proofs.P4.ConfInvTcbBindNtfnX
import Fl4Proofs.P4.ConfVsInvX
import Fl4Proofs.P4.ConfIoPortX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

inductive Arm2X (aag : PASX L) (l : L) [X86HwP] (s t : State DetExt) : Invocation → Prop
  | untyped (p : ObjRef) (cref : CnodeIndex) (reset : Bool) (base retypeBase : ObjRef) (newType : ApiObjectType) (objSz : Nat)
      (slots : List CslotPtr) (isDevice : Bool) : GlobalsEquivX s t → aag.canRead p → aag.canRead s.curSc →
      (∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs p = aag.objAbs d.1) → CdtLab aag s → CdtLab aag t →
      (reset = true → XugFar s (p, cref) ∧ XugFar t (p, cref)) →
      (newType = .archObject .pml4Obj → s.archState.x64GlobalPml4.toNat % 4096 = 0) →
      (newType = .archObject .pml4Obj → ∀ r ∈ ptrsOf retypeBase slots.length objSz newType, r.toNat % 4096 = 0) →
      Arm2X aag l s t (.invokeUntyped (.retype (p, cref) reset base retypeBase newType objSz slots isDevice))
  | cnode (i : CnodeInvocation) : CnodeRR aag i → CdtLab aag s → CdtLab aag t → Arm2X aag l s t (.invokeCNode i)
  | writeRegs (dest : ObjRef) (values : List Word) (a : ArchCopyRegisterSets) : aag.canRead dest → RschPre aag s →
      Arm2X aag l s t (.invokeTCB (.writeRegisters dest false values a))
  | tlsBase (tcb : ObjRef) (v : Word) : aag.canRead tcb → RschPre aag s → Arm2X aag l s t (.invokeTCB (.setTLSBase tcb v))
  | flags (tcb : ObjRef) (clear set : TcbFlags) : aag.canRead tcb → FpuObs aag l s → FpuObs aag l t →
      Arm2X aag l s t (.invokeTCB (.setFlags tcb clear set))
  | bindNtfn (tcb n : ObjRef) : aag.canRead tcb → Arm2X aag l s t (.invokeTCB (.notificationControl tcb (some n)))
  | arch (i : ArchInvocation) : PasRefined aag s → RootAlignedA s → VsAligned s → ArchConfOk aag s t i →
      Arm2X aag l s t (.invokeArchObject i)
  | portOut (i : IoPortInvocation) : IsPortOut i → Arm2X aag l s t (.invokeArchObject (.invokeIOPort i))

theorem perf_arm2_rrX [X86HwP] {aag : PASX L} {l : L} {block call donate : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {oper : Invocation} (h : Arm2X aag l s t oper) :
    ERun aag l (performInvocation block call donate oper : PMonad DetExt (List Data)) s t := by
  cases h with
  | untyped p cref reset base retypeBase newType objSz slots isDevice hG hp hc hd cs ct hfar hgal hal =>
    exact perfSeq_rr (invokeUntyped_rr_any aag l hI hA hG hp hc hd cs ct hfar hgal hal)
  | cnode i hr cs ct => exact perfSeq_rr fun x hx y hy => invokeCnode_rr hI hA cs ct hr hx hy
  | writeRegs dest values a hd hr => exact writeRegisters_rr hI hA hd values a hr
  | tlsBase tcb v ht hr => exact setTLSBase_rr hI hA ht v hr
  | flags tcb clear set ht hf hf' => exact setFlags_rr hI hA ht clear set hf hf'
  | bindNtfn tcb n ht => exact invokeTcb_bindNtfn_rr hI hA ht n
  | arch i hp hra hal ha => exact archPerform_rr hp hra hal hI hA i ha
  | portOut i hi => exact liftE_rr (ioPortOut_rr hI hA i hi)

/-- The covered invocations, with their premises. -/
def PerfOkX (aag : PASX L) (l : L) [X86HwP] (block call donate : Bool) (s t : State DetExt) (oper : Invocation) : Prop :=
  Arm1X aag l block call donate s t oper ∨ Arm2X aag l s t oper ∨ Arm3X aag l block call donate s t oper

theorem perf_rrX [X86HwP] {aag : PASX L} {l : L} {block call donate : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {oper : Invocation} (h : PerfOkX aag l block call donate s t oper) :
    ERun aag l (performInvocation block call donate oper : PMonad DetExt (List Data)) s t :=
  h.elim (perf_arm1_rrX hI hA) (fun h => h.elim (perf_arm2_rrX hI hA) (perf_arm3_rrX hI hA))

end

end Fl4Proofs.P4
