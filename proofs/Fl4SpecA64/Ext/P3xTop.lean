/-
FL4 difference (Fl4SpecA64/PORTING.md, "P3x"): **P3x Tier A, the top-level decode** (the x86 twin:
`fl4DecodeInvocationV_base`).

`fl4DecodeInvocation_plain`: on the endpoint, notification, reply, IRQ handler, domain,
scheduling-context and CNode caps FL4's decoder is l4v's `decode_invocation` (`decodeInvocation` at
`specLabelWord (fl4LabelOf label)`), with the invocation read as FL4's (`Invocation.toFl4`).
`fl4DecodeInvocation_arch`: the same for an arch cap that is not an extension cap, for a mapped
frame or page table under `NoExtObjects`, off the labels of X3 / B4.
`fl4DecodeTcbInvocation_spec` and `_configure`, `_setSpace`: a thread cap's decode is l4v's off the FL4-only
TCB labels (X2, X3).
`fl4DecodeUntypedInvocationVirt_noExt`: an untyped cap's decode is l4v's with FL4's object sizes (B2) off
the retype gate (X1).

The ported modules are not changed.
-/
import Fl4SpecA64.Ext.P3xHooks

namespace Fl4SpecA64

open scoped P3xLaws

open Fl4Spec

noncomputable section
open Classical

section
variable {Z : Type} [StateExt Z]

/-! ### `liftME` of the two ways out -/

theorem liftME_returnOk {σ ε α β : Type} (f : α → β) (a : α) :
    (NonDetE.liftME f (NonDetE.returnOk a : NonDetE σ ε α)) = NonDetE.returnOk (f a) := by
  simp [NonDetE.liftME, NonDetE.returnOk]

theorem liftME_throwError {σ ε α β : Type} (f : α → β) (e : ε) :
    (NonDetE.liftME f (NonDetE.throwError e : NonDetE σ ε α)) = NonDetE.throwError e := by
  simp [NonDetE.liftME, NonDetE.throwError]

/-! ### Thread caps -/

/-- **P3x, TCB decode** on an l4v label that FL4 does not substitute. -/
theorem fl4DecodeTcbInvocation_spec (l : Fl4Label) (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (x : InvocationLabel) (hl : l = .spec x)
    (h1 : x ≠ .genInvocationLabel .tcbConfigure) (h2 : x ≠ .genInvocationLabel .tcbSetSpace)
    (h3 : x ≠ .genInvocationLabel .tcbSetFlags) :
    fl4DecodeTcbInvocation (Z := Z) l args cap slot excaps buffer =
      NonDetE.liftME Fl4Invocation.invokeTCB
        (decodeTcbInvocation (specLabelWord l) args cap slot excaps) := by
  subst hl
  cases x with
  | genInvocationLabel g =>
    cases g <;> first | rfl | (exfalso; exact h1 rfl) | (exfalso; exact h2 rfl) | (exfalso; exact h3 rfl)
  | archInvocationLabel a => rfl

/-- **P3x, TCB decode of `TCBConfigure`**: l4v's `decode_tcb_configure` (no Stage-2 VSpace in the VTable
slot's extra cap). -/
theorem fl4DecodeTcbInvocation_configure (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef)
    (h : fl4MappedStage2Root (the excaps[1]?).1 = false) :
    fl4DecodeTcbInvocation (Z := Z) (.spec (.genInvocationLabel .tcbConfigure)) args cap slot excaps buffer =
      NonDetE.liftME Fl4Invocation.invokeTCB (decodeTcbConfigure args cap slot excaps) := by
  show NonDetE.liftME _ (fl4DecodeTcbConfigure args cap slot excaps) = _
  rw [fl4DecodeTcbConfigure_eq_l4v args cap slot excaps h]

/-- **P3x, TCB decode of `TCBSetSpace`**: l4v's `decode_set_space`. -/
theorem fl4DecodeTcbInvocation_setSpace (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef)
    (h : fl4MappedStage2Root (the excaps[2]?).1 = false) :
    fl4DecodeTcbInvocation (Z := Z) (.spec (.genInvocationLabel .tcbSetSpace)) args cap slot excaps buffer =
      NonDetE.liftME Fl4Invocation.invokeTCB (decodeSetSpace args cap slot excaps) := by
  show NonDetE.liftME _ (fl4DecodeSetSpace args cap slot excaps) = _
  rw [fl4DecodeSetSpace_eq_l4v args cap slot excaps h]

/-! ### Untyped caps -/

/-- The retype gate (X1): a retype whose object type is FL4's Stage-2 VSpace or `ArmHighVSpace` (13, 14), or
the VCPU (12) when FL4 has no virtualization. -/
def ExtRetypeGate (args : List Data) : Prop :=
  dataToNat (the args[0]?) = 13 ∨ dataToNat (the args[0]?) = 14 ∨
    (dataToNat (the args[0]?) = 12 ∧ fl4A64Virt = false)

/-- Off the retype gate FL4's object-type decode is l4v's. -/
theorem fl4DataToObjType_noExt {w : Data} (h13 : dataToNat w ≠ 13) (h14 : dataToNat w ≠ 14) :
    fl4DataToObjType (Z := Z) w = dataToObjType w := by
  unfold fl4DataToObjType
  rw [if_neg (by simpa [ExtAObjectType.num] using h13), if_neg (by simpa [ExtAObjectType.num] using h14)]

/-- **P3x, untyped decode**: off the retype gate, FL4's decode is l4v's with FL4's object sizes (B2). -/
theorem fl4DecodeUntypedInvocationVirt_noExt (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap)
    (excaps : List Cap) (hg : ¬ ExtRetypeGate args) :
    fl4DecodeUntypedInvocationVirt (Z := Z) label args slot cap excaps =
      decodeUntypedInvocationWith fl4ObjBitsApi dataToObjType label args slot cap excaps := by
  unfold ExtRetypeGate at hg
  push_neg at hg
  obtain ⟨h13, h14, h12⟩ := hg
  have hr : ¬ fl4UntypedVirtRefused label args excaps := by
    unfold fl4UntypedVirtRefused
    rintro ⟨hv, _, _, _, h | h⟩
    · exact h12 h hv
    · exact h12 (by omega) hv
  rw [fl4DecodeUntypedInvocationVirt_other hr]
  simp only [fl4DecodeUntypedInvocation, decodeUntypedInvocationWith,
    fl4DataToObjType_noExt h13 h14]

/-! ### The dispatcher -/

/-- **P3x, decode, the plain caps** (module docstring). -/
theorem fl4DecodeInvocation_plain (calling firstPhase : Bool) (label : Data) (args : List Data)
    (capIndex : CapRef) (slot : CslotPtr) (cap : Cap) (excaps : List (Cap × CslotPtr))
    (buffer : Option ObjRef)
    (h : match cap with
      | .endpointCap _ _ _ => True | .notificationCap _ _ _ => True | .replyCap _ _ => True
      | .irqHandlerCap _ => True | .domainCap => True | .schedContextCap _ _ => True
      | .cnodeCap _ _ _ => True | _ => False) :
    fl4DecodeInvocation (Z := Z) calling firstPhase label args capIndex slot cap excaps buffer =
      NonDetE.liftME Invocation.toFl4
        (decodeInvocation firstPhase (specLabelWord (fl4LabelOf label)) args capIndex slot cap excaps buffer) := by
  cases cap with
  | endpointCap p b r =>
    unfold fl4DecodeInvocation decodeInvocation
    by_cases hs : AllowSend ∈ r
    · simp only [if_pos hs]; rw [liftME_returnOk]; rfl
    · simp only [if_neg hs]; rw [liftME_throwError]
  | notificationCap p b r =>
    unfold fl4DecodeInvocation decodeInvocation
    by_cases hs : AllowSend ∈ r
    · simp only [if_pos hs]; rw [liftME_returnOk]; rfl
    · simp only [if_neg hs]; rw [liftME_throwError]
  | replyCap p r =>
    unfold fl4DecodeInvocation decodeInvocation
    rw [liftME_returnOk]; rfl
  | irqHandlerCap irq =>
    unfold fl4DecodeInvocation decodeInvocation
    rw [liftME_liftME]; rfl
  | domainCap =>
    unfold fl4DecodeInvocation decodeInvocation
    cases firstPhase
    · simp only [Bool.false_eq_true, if_false]; rw [liftME_liftME]; rfl
    · simp only [if_true]; rw [liftME_throwError]
  | schedContextCap sc sz =>
    unfold fl4DecodeInvocation decodeInvocation
    cases firstPhase
    · simp only [Bool.false_eq_true, if_false]; rw [liftME_liftME]; rfl
    · simp only [if_true]; rw [liftME_throwError]
  | cnodeCap p b g =>
    unfold fl4DecodeInvocation decodeInvocation
    cases firstPhase
    · simp only [Bool.false_eq_true, if_false]; rw [liftME_liftME]; rfl
    · simp only [if_true]; rw [liftME_throwError]
  | _ => exact absurd h not_false

/-- **P3x, decode, arch caps**: FL4's dispatcher on an arch cap is l4v's `decode_invocation` as soon as the arch
decode is l4v's (`fl4ArchDecodeInvocation_*`). -/
theorem fl4DecodeInvocation_arch {σ : State Z} (calling firstPhase : Bool) (label : Data) (args : List Data)
    (capIndex : CapRef) (slot : CslotPtr) (a : ArchCap) (excaps : List (Cap × CslotPtr))
    (buffer : Option ObjRef)
    (h : ExceptT.run (fl4ArchDecodeInvocation (Z := Z) calling (fl4LabelOf label) args capIndex slot a excaps) σ =
      ExceptT.run (archSpecDecode calling (fl4LabelOf label) args capIndex slot a excaps) σ) :
    ExceptT.run (fl4DecodeInvocation (Z := Z) calling firstPhase label args capIndex slot (.archObjectCap a)
        excaps buffer) σ =
      ExceptT.run (NonDetE.liftME Invocation.toFl4
        (decodeInvocation firstPhase (specLabelWord (fl4LabelOf label)) args capIndex slot (.archObjectCap a)
          excaps buffer)) σ := by
  unfold fl4DecodeInvocation decodeInvocation
  rw [run_liftME_congr _ σ h, liftME_liftME, liftME_liftME]
  rfl

/-- **P3x, decode, thread caps**: FL4's dispatcher on a thread cap is l4v's `decode_invocation` as soon as the TCB
decode is l4v's (`fl4DecodeTcbInvocation_spec`, `_configure`, `_setSpace`). -/
theorem fl4DecodeInvocation_thread (calling firstPhase : Bool) (label : Data) (args : List Data)
    (capIndex : CapRef) (slot : CslotPtr) (p : ObjRef) (excaps : List (Cap × CslotPtr))
    (buffer : Option ObjRef)
    (h : fl4DecodeTcbInvocation (Z := Z) (fl4LabelOf label) args (.threadCap p) slot excaps buffer =
      NonDetE.liftME Fl4Invocation.invokeTCB
        (decodeTcbInvocation (specLabelWord (fl4LabelOf label)) args (.threadCap p) slot excaps)) :
    fl4DecodeInvocation (Z := Z) calling firstPhase label args capIndex slot (.threadCap p) excaps buffer =
      NonDetE.liftME Invocation.toFl4
        (decodeInvocation firstPhase (specLabelWord (fl4LabelOf label)) args capIndex slot (.threadCap p)
          excaps buffer) := by
  unfold fl4DecodeInvocation decodeInvocation
  cases firstPhase
  · simp only [Bool.false_eq_true, if_false]
    rw [h, liftME_liftME]
    rfl
  · simp only [if_true]
    rw [liftME_throwError]

end

end

end Fl4SpecA64
