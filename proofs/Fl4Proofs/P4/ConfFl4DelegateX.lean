/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, FL4's dispatcher on standard labels**: on TCB, arch, IRQControl and untyped caps,
`fl4DecodeInvocation` and `fl4PerformInvocation` are l4v's decoders and invocations (equalities, so any statement about
`handleInvocation`'s arms carries over). Conditions, per cap: TCB: not `tcbSetFlags` and no FL4 extension label; arch: `XflxArchStd`;
IRQControl: not the remapped label and not `irqIssueIRQHandler` (FL4's `arch_check_irq` differs there: `ConfFl4IrqX`); untyped: the
requested object type is not a TCB (FL4's TCB is 4 KiB). No premises. No [J]/[P]/[W].
-/
import Fl4Spec.Ext.Invocation
import Fl4Proofs.P3.VirtR7b
import Fl4Proofs.P4.AcCsLookup

namespace Fl4Proofs.P4

open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.VirtR7b
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

/-- **TCB caps, standard labels: decode.** -/
theorem xflx_decode_tcb {label : Data} (h1 : genInvocationType label ≠ .tcbSetFlags) (h2 : fl4TcbExtLabelOf label = none)
    (args : List Data) (cap : Cap) (slot : CslotPtr) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) :
    fl4DecodeTcbInvocation (Z := Z) label args cap slot excaps buffer =
      NonDetE.liftME Fl4Invocation.invokeTCB (decodeTcbInvocation label args cap slot excaps) := by
  unfold fl4DecodeTcbInvocation
  rw [if_neg h1, h2]

theorem xflx_perform_tcb (b c d : Bool) (i : TcbInvocation) :
    fl4PerformInvocation (Z := Z) b c d (.invokeTCB i) = invokeTcb i := rfl

/-- The arch caps and labels FL4 leaves to l4v. -/
def XflxArchStd (label : Data) : ArchCap → Prop
  | .pml4Cap _ _ => dataToNat label ≠ fl4Pml4FlushLabel ∧ dataToNat label ≠ fl4FrameBatchLabel
  | .pageCap _ _ _ _ _ _ => dataToNat label ≠ fl4DeriveSubframeLabel ∧ dataToNat label ≠ fl4TestAndClearLabel
  | .tdxControlCap => False
  | _ => True

/-- **Arch caps, standard labels: decode.** -/
theorem xflx_decode_arch {label : Data} {cap : ArchCap} (h : XflxArchStd label cap) (args : List Data) (x : CapRef)
    (cte : CslotPtr) (excaps : List (Cap × CslotPtr)) :
    fl4ArchDecodeInvocation (Z := Z) label args x cte cap excaps =
      NonDetE.liftME Fl4ArchInvocation.spec (archDecodeInvocation label args x cte cap excaps) := by
  unfold fl4ArchDecodeInvocation
  cases cap with
  | pml4Cap p m => dsimp only; rw [if_neg h.1, if_neg h.2]
  | pageCap d p r mt sz m => dsimp only; rw [if_neg h.1, if_neg h.2]
  | tdxControlCap => exact h.elim
  | _ => rfl

theorem xflx_perform_arch (b c d : Bool) (i : ArchInvocation) :
    fl4PerformInvocation (Z := Z) b c d (.invokeArchObject (.spec i)) = archPerformInvocation i := rfl

/-- **IRQControl, standard labels other than `irqIssueIRQHandler`: decode.** -/
theorem xflx_decode_irqControl {label : Data} (h : genInvocationType label ≠ .irqIssueIRQHandler) (args : List Data)
    (src : CslotPtr) (cps : List Cap) :
    decodeFl4IrqControl (Z := Z) false label args src cps =
      NonDetE.liftME Fl4IrqControlInvocation.spec (decodeIrqControlInvocation label args src cps) := by
  unfold decodeFl4IrqControl
  rw [if_neg (by decide), ← decodeIrqControlInvocationWith_archCheckIrq]
  unfold decodeIrqControlInvocationWith
  rw [if_neg h, if_neg h]

theorem xflx_perform_irqControl (b c d : Bool) (i : IrqControlInvocation) :
    fl4PerformInvocation (Z := Z) b c d (.invokeIRQControl (.spec i)) =
      (invokeIrqControl i >>= fun _ => NonDetE.returnOk [] : PMonad Z (List Data)) := rfl

/-- A type word other than 1 never decodes to a TCB. -/
theorem xflx_type {w : Data} (hn : dataToNat w ≠ 1) {σ t : State Z} {ty : ApiObjectType}
    (h : (Except.ok ty, t) ∈ ((dataToObjType w : SEMonad Z ApiObjectType) σ).1) : ty ≠ .tcbObject := by
  unfold dataToObjType at h
  rcases bindE_mem h with ⟨n, s1, h1, h2⟩ | ⟨e, s1, -, h2⟩
  swap
  · cases (Prod.mk.inj h2).1
  obtain ⟨en, -⟩ := Prod.mk.inj (returnOkE_mem h1)
  rw [Except.ok.inj en, if_neg (show ¬ dataToNat w = 1 from hn)] at h2
  intro e
  subst e
  split_ifs at h2
  all_goals first
    | cases Except.ok.inj (Prod.mk.inj (returnOkE_mem h2)).1
    | (cases hq : archDataToObjType (dataToNat w - 7) <;> rw [hq] at h2
       · cases (Prod.mk.inj (show _ = (_, _) from h2)).1
       · cases Except.ok.inj (Prod.mk.inj (returnOkE_mem h2)).1)

/-- **Untyped caps, a non-TCB type: decode.** -/
theorem xflx_decode_untyped {args : List Data} (hn : dataToNat (the args[0]?) ≠ 1) (label : Data) (slot : CslotPtr)
    (cap : Cap) (excaps : List Cap) (σ : State Z) :
    ExceptT.run (fl4DecodeUntypedInvocation label args slot cap excaps : SEMonad Z UntypedInvocation) σ =
      ExceptT.run (decodeUntypedInvocation label args slot cap excaps : SEMonad Z UntypedInvocation) σ := by
  rw [← decodeUntypedInvocationWith_objBitsApi]
  unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith
  refine nde_bind_congr rfl fun _ _ _ => nde_bind_congr rfl fun _ _ _ => nde_bind_congr rfl fun _ _ _ =>
    nde_bind_congr rfl fun _ _ _ => nde_bind_congr rfl fun ty _ h => ?_
  simp only [fl4ObjBitsApi_of_ne (xflx_type hn h)]

/-- **Untyped caps, a non-TCB type: perform.** -/
theorem xflx_perform_untyped {src : CslotPtr} {reset : Bool} {base retypeBase : ObjRef} {ty : ApiObjectType} {sz : Nat}
    {slots : List CslotPtr} {dev : Bool} (h : ty ≠ .tcbObject) :
    fl4InvokeUntyped (.retype src reset base retypeBase ty sz slots dev) =
      (invokeUntyped (.retype src reset base retypeBase ty sz slots dev) : PMonad Z Unit) := by
  rw [← invokeUntypedWith_objBitsApi]
  unfold fl4InvokeUntyped invokeUntypedWith retypeRegionWith
  simp only [fl4ObjBitsApi_of_ne h]

end

end Fl4Proofs.P4
