/-
P4 (DESIGN.md §9), S3b, AArch64: **the invocation decoder is read-only**, on every outcome, error results included
(`roe_fl4DecodeInvocation`). The syscall shell needs it: the decode-error reply and the `restart` write run at the
decoder's result state. `IsROE` is the exception-monad form of `IsRO`; one instance per decoder function, in
dependency order. No premises. New module.
-/
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcSignal5
import Fl4Proofs.P4.AcIpcXfer
import Fl4Proofs.P4.AcS3bTops
import Fl4Spec.Ext.Invocation

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

/-- Every outcome of `m`, normal or exceptional, leaves the state unchanged. -/
class IsROE {ε α : Type} (m : NonDetE (State Z) ε α) : Prop where
  ro : ∀ σ : State Z, ∀ x ∈ (m σ).1, x.2 = σ

section
variable {ε ε' α β : Type}

theorem IsROE.toRO (m : NonDetE (State Z) ε α) [h : IsROE m] : IsRO (show SMonad Z (Except ε α) from m) := ⟨h.ro⟩

instance roePure (a : α) : IsROE (Pure.pure a : NonDetE (State Z) ε α) :=
  ⟨fun σ x hx => by have : x = (Except.ok a, σ) := hx; rw [this]⟩
instance roeReturnOk (a : α) : IsROE (NonDetE.returnOk a : NonDetE (State Z) ε α) := by
  unfold NonDetE.returnOk; infer_instance
instance roeThrow (e : ε) : IsROE (NonDetE.throwError e : NonDetE (State Z) ε α) :=
  ⟨fun σ x hx => by have : x = (Except.error e, σ) := hx; rw [this]⟩
instance roeLiftE (m : SMonad Z α) [h : IsRO m] : IsROE (NonDetE.liftE m : NonDetE (State Z) ε α) :=
  ⟨fun σ x hx => by
    obtain ⟨a, s', ha, e⟩ := liftE_mem hx
    have e1 := h.ro σ _ ha
    rw [e]; exact e1⟩
instance roeBind (m : NonDetE (State Z) ε α) (f : α → NonDetE (State Z) ε β) [h1 : IsROE m]
    [h2 : ∀ a, IsROE (f a)] : IsROE (m >>= f) :=
  ⟨fun σ x hx => by
    rcases bindE_mem hx with ⟨a, s1, g1, g2⟩ | ⟨e, s1, g1, g2⟩
    · have e1 : s1 = σ := h1.ro σ _ g1
      subst e1
      exact (h2 a).ro _ _ g2
    · have e1 : s1 = σ := h1.ro σ _ g1
      rw [g2]; exact e1⟩
instance roeIte (c : Prop) (d : Decidable c) (m1 m2 : NonDetE (State Z) ε α) [h1 : IsROE m1] [h2 : IsROE m2] :
    IsROE (@_root_.ite _ c d m1 m2) :=
  ⟨fun σ x hx => by
    by_cases hc : c
    · letI := d; rw [if_pos hc] at hx; exact h1.ro σ x hx
    · letI := d; rw [if_neg hc] at hx; exact h2.ro σ x hx⟩
instance roeWhen (c : Prop) [Decidable c] (m : NonDetE (State Z) ε Unit) [h : IsROE m] : IsROE (NonDetE.whenE c m) := by
  unfold NonDetE.whenE; infer_instance
instance roeUnless (c : Prop) [Decidable c] (m : NonDetE (State Z) ε Unit) [h : IsROE m] :
    IsROE (NonDetE.unlessE c m) := by
  unfold NonDetE.unlessE; infer_instance
instance roeLiftME (f : α → β) (m : NonDetE (State Z) ε α) [h : IsROE m] : IsROE (NonDetE.liftME f m) := by
  unfold NonDetE.liftME; infer_instance
instance roeHandleE (m : NonDetE (State Z) ε α) (g : ε → NonDetE (State Z) ε' α) [h1 : IsROE m]
    [h2 : ∀ e, IsROE (g e)] : IsROE (NonDetE.handleE m g) :=
  ⟨fun σ x hx => by
    unfold NonDetE.handleE at hx
    obtain ⟨⟨r, s1⟩, g1, g2⟩ := bind_mem (show x ∈ ((NonDet.bind (ExceptT.run m) _ : SMonad Z _) σ).1 from hx)
    have e1 : s1 = σ := h1.ro σ _ g1
    subst e1
    cases r with
    | ok a =>
      have : x = (Except.ok a, s1) := g2
      rw [this]
    | error e => exact (h2 e).ro _ _ g2⟩
instance roeMapME (f : α → NonDetE (State Z) ε β) [h : ∀ a, IsROE (f a)] (l : List α) : IsROE (NonDetE.mapME f l) := by
  induction l with
  | nil => unfold NonDetE.mapME; infer_instance
  | cons a rest ih =>
    unfold NonDetE.mapME
    exact @roeBind _ _ _ _ _ _ _ (h a) (fun _ => @roeBind _ _ _ _ _ _ _ ih (fun _ => roePure _))
instance roeLookupErr (s : Bool) (m : LFMonad Z α) [IsROE m] : IsROE (lookupErrorOnFailure s m : SEMonad Z α) := by
  unfold lookupErrorOnFailure
  exact @roeHandleE _ _ _ _ _ m _ inferInstance (fun e => roeThrow _)

end

theorem roB {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : IsRO m) (h2 : ∀ a, IsRO (f a)) :
    IsRO (m >>= f) := ⟨fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := hx
  rw [(h2 y.1).ro y.2 x hx', h1.ro σ y hy]⟩
theorem roB' {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : IsRO m) (h2 : ∀ a, IsRO (f a)) :
    IsRO (NonDet.bind m f) := roB h1 h2

macro "roe0" : tactic => `(tactic|
  repeat' (first
    | infer_instance
    | refine roB ?_ (fun _ => ?_)
    | refine roB' ?_ (fun _ => ?_)
    | intro _
    | split
    | dsimp only))

instance roeThrowOpt {ε α : Type} (e : ε) (o : Option α) : IsROE (NonDetE.throwOpt e o : NonDetE (State Z) ε α) := by
  cases o with
  | none => exact roeThrow e
  | some a => exact roePure a
instance roSelect {α : Type} (P : Set α) : IsRO (NonDet.select P : SMonad Z α) :=
  ⟨fun σ x hx => by obtain ⟨-, e⟩ := hx; exact e⟩
instance roGet : IsRO (NonDet.get : SMonad Z (State Z)) :=
  ⟨fun σ x hx => by have : x = (σ, σ) := hx; rw [this]⟩
instance roeAssertE {ε : Type} (P : Prop) : IsROE (NonDetE.assertE P : NonDetE (State Z) ε Unit) := by
  unfold NonDetE.assertE; infer_instance
instance roLiftM {α β : Type} (f : α → β) (m : SMonad Z α) [h : IsRO m] : IsRO (NonDet.liftM f m) := by
  unfold NonDet.liftM; exact roB' h (fun _ => roPure' _)
instance roNdMapM {α β : Type} (f : α → SMonad Z β) [h : ∀ a, IsRO (f a)] (l : List α) : IsRO (NonDet.mapM f l) := by
  induction l with
  | nil => unfold NonDet.mapM; exact roPure' _
  | cons a rest ih =>
    unfold NonDet.mapM
    exact roB' (h a) (fun _ => roB' ih (fun _ => roPure' _))
instance roeMapMEx {ε α β : Type} (f : α → NonDetE (State Z) ε β) [h : ∀ a, IsROE (f a)] (l : List α) :
    IsROE (NonDetE.mapMEx f l) := by
  induction l with
  | nil => unfold NonDetE.mapMEx; exact roePure _
  | cons a rest ih =>
    unfold NonDetE.mapMEx
    exact @roeBind _ _ _ _ _ _ _ (h a) (fun _ => ih)
instance roGetsMap {α γ : Type} (f : State Z → γ → Option α) (p : γ) : IsRO (NonDet.getsMap f p) := by
  unfold NonDet.getsMap; exact roB' inferInstance (fun _ => inferInstance)
instance roSelectExt {D : Type} (a : State DetExt → D) (S : Set D) : IsRO (selectExt a S : SMonad Z D) := by
  unfold selectExt; roe0
instance roIsFinalCap (c : Cap) : IsRO (isFinalCap c : SMonad Z Bool) := by unfold isFinalCap; infer_instance
instance roLongRunning (sl : CslotPtr) : IsRO (slotCapLongRunningDelete sl : SMonad Z Bool) := by
  unfold slotCapLongRunningDelete; roe0
instance roArchThreadGet {α : Type} (f : ArchTcb → α) (t : ObjRef) : IsRO (archThreadGet f t : SMonad Z α) := by
  unfold archThreadGet; roe0
instance roIsBlocked (t : ObjRef) : IsRO (isBlocked t : SMonad Z Bool) := by unfold isBlocked; infer_instance
theorem roBindCont {ε α β : Type} {f : α → NonDetE (State Z) ε β} (h : ∀ a, IsROE (f a)) (x : Except ε α) :
    IsRO (show SMonad Z (Except ε β) from ExceptT.bindCont f x) := by
  cases x with
  | ok a => exact ⟨(h a).ro⟩
  | error e => exact roPure _

/-- Close an `IsROE` / `IsRO` goal by the instances, splitting binds, matches and conditionals. -/
macro "roe" : tactic => `(tactic|
  repeat' (first
    | infer_instance
    | refine @roeBind _ _ _ _ _ _ _ ?_ ?_
    | refine @roeIte _ _ _ _ _ _ _ _ ?_ ?_
    | refine roB ?_ (fun _ => ?_)
    | refine @roeLookupErr _ _ _ _ _ ?_
    | refine @roeLiftE _ _ _ _ _ ?_
    | refine roBindCont (fun _ => ?_) _
    | intro _
    | exact absurd (by assumption) (by assumption)
    | split
    | dsimp only))

instance roe_resolveAddressBits' (p : Cap × CapRef) : IsROE (resolveAddressBits' p : LFMonad Z (CslotPtr × CapRef)) := by
  induction h : p.2.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    rw [resolveAddressBits'.eq_def]
    split
    · split
      · roe
      · refine @roeBind _ _ _ _ _ _ _ inferInstance (fun _ => ?_)
        refine @roeBind _ _ _ _ _ _ _ inferInstance (fun _ => ?_)
        refine @roeBind _ _ _ _ _ _ _ inferInstance (fun _ => ?_)
        dsimp only
        split
        · infer_instance
        · rename_i hr
          refine @roeBind _ _ _ _ _ _ _ inferInstance (fun c => ?_)
          split
          · refine ih _ ?_ _ rfl
            rw [← h]
            simp only [List.length_drop]
            have : p.2.length ≠ 0 := by
              intro h0; apply hr; simp [List.drop_eq_nil_of_le, h0]
            omega
          · infer_instance
    · infer_instance

instance roe_resolveAddressBits (p : Cap × CapRef) : IsROE (resolveAddressBits p : LFMonad Z (CslotPtr × CapRef)) := by
  unfold resolveAddressBits; infer_instance


instance roe_archDeriveCap (c : ArchCap) : IsROE (archDeriveCap c : SEMonad Z Cap) := by
  unfold archDeriveCap; roe

instance roe_ensureNoChildren (cslotPtr : CslotPtr) : IsROE (ensureNoChildren cslotPtr : SEMonad Z Unit) := by
  unfold ensureNoChildren; roe

instance roe_deriveCap (slot : CslotPtr) (cap : Cap) : IsROE (deriveCap slot cap : SEMonad Z Cap) := by
  unfold deriveCap; roe

instance roe_ensureEmpty (slot : CslotPtr) : IsROE (ensureEmpty slot : SEMonad Z Unit) := by
  unfold ensureEmpty; roe

instance roe_lookupSlotForCnodeOp (isSource : Bool) (croot : Cap) (ptr : CapRef) (depth : Nat) : IsROE (lookupSlotForCnodeOp isSource croot ptr depth : SEMonad Z CslotPtr) := by
  unfold lookupSlotForCnodeOp; roe

instance roe_lookupPivotSlot (x0 : Cap) (x1 : CapRef) (x2 : Nat) : IsROE (lookupPivotSlot x0 x1 x2 : SEMonad Z CslotPtr) := by
  unfold lookupPivotSlot; roe

instance roe_lookupSourceSlot (x0 : Cap) (x1 : CapRef) (x2 : Nat) : IsROE (lookupSourceSlot x0 x1 x2 : SEMonad Z CslotPtr) := by
  unfold lookupSourceSlot; roe

instance roe_lookupTargetSlot (x0 : Cap) (x1 : CapRef) (x2 : Nat) : IsROE (lookupTargetSlot x0 x1 x2 : SEMonad Z CslotPtr) := by
  unfold lookupTargetSlot; roe

instance roe_decodeCnodeInvocation (label : Data) (args : List Data) (cap : Cap) (excaps : List Cap) : IsROE (decodeCnodeInvocation label args cap excaps : SEMonad Z CnodeInvocation) := by
  unfold decodeCnodeInvocation; roe

instance roe_decodeDomainScheduleConfigure (args : List Data) : IsROE (decodeDomainScheduleConfigure args : SEMonad Z DomainInvocation) := by
  unfold decodeDomainScheduleConfigure; roe

instance roe_decodeDomainScheduleSetStart (args : List Data) : IsROE (decodeDomainScheduleSetStart args : SEMonad Z DomainInvocation) := by
  unfold decodeDomainScheduleSetStart; roe

instance roe_decodeDomainSet (args : List Data) (excs : List (Cap × CslotPtr)) : IsROE (decodeDomainSet args excs : SEMonad Z DomainInvocation) := by
  unfold decodeDomainSet; roe

instance roe_decodeDomainInvocation (label : Data) (args : List Data) (excs : List (Cap × CslotPtr)) : IsROE (decodeDomainInvocation label args excs : SEMonad Z DomainInvocation) := by
  unfold decodeDomainInvocation; roe

instance roe_archCheckIrq (_irq : Data) : IsROE (archCheckIrq _irq : SEMonad Z Unit) := by
  unfold archCheckIrq; roe

instance roe_archDecodeIrqControlInvocation (label : Data) (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) : IsROE (archDecodeIrqControlInvocation label args srcSlot cps : SEMonad Z ArchIrqControlInvocation) := by
  unfold archDecodeIrqControlInvocation; roe

instance roe_decodeIrqControlInvocation (label : Data) (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) : IsROE (decodeIrqControlInvocation label args srcSlot cps : SEMonad Z IrqControlInvocation) := by
  unfold decodeIrqControlInvocation; roe

instance roe_decodeIrqControlInvocationWith (check : Data → SEMonad Z Unit) (label : Data) (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) [hccheck : ∀ a, IsROE (check a)] : IsROE (decodeIrqControlInvocationWith check label args srcSlot cps : SEMonad Z IrqControlInvocation) := by
  unfold decodeIrqControlInvocationWith; roe

instance roe_decodeIrqControlRemapped (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) : IsROE (decodeIrqControlRemapped args srcSlot cps : SEMonad Z Fl4IrqControlInvocation) := by
  unfold decodeIrqControlRemapped; roe

instance roe_fl4ArchCheckIrq (irq : Data) : IsROE (fl4ArchCheckIrq irq : SEMonad Z Unit) := by
  unfold fl4ArchCheckIrq; roe

instance roe_decodeFl4IrqControl (remapped : Bool) (label : Data) (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) : IsROE (decodeFl4IrqControl remapped label args srcSlot cps : SEMonad Z Fl4IrqControlInvocation) := by
  unfold decodeFl4IrqControl; roe

instance roe_decodeIrqHandlerInvocation (label : Data) (irq : Irq) (cps : List (Cap × CslotPtr)) : IsROE (decodeIrqHandlerInvocation label irq cps : SEMonad Z IrqHandlerInvocation) := by
  unfold decodeIrqHandlerInvocation; roe

instance roe_decodeSchedContextBind (scPtr : ObjRef) (excaps : List Cap) : IsROE (decodeSchedContextBind scPtr excaps : SEMonad Z SchedContextInvocation) := by
  unfold decodeSchedContextBind; roe

instance roe_decodeSchedContextUnbindObject (scPtr : ObjRef) (excaps : List Cap) : IsROE (decodeSchedContextUnbindObject scPtr excaps : SEMonad Z SchedContextInvocation) := by
  unfold decodeSchedContextUnbindObject; roe

instance roe_decodeSchedContextYieldTo (scPtr : ObjRef) : IsROE (decodeSchedContextYieldTo scPtr : SEMonad Z SchedContextInvocation) := by
  unfold decodeSchedContextYieldTo; roe

instance roe_decodeSchedContextInvocation (label : Data) (scPtr : ObjRef) (excaps : List Cap) : IsROE (decodeSchedContextInvocation label scPtr excaps : SEMonad Z SchedContextInvocation) := by
  unfold decodeSchedContextInvocation; roe

instance roe_decodeSchedControlInvocationFlags (label : Data) (args : List Data) (excaps : List Cap) : IsROE (decodeSchedControlInvocationFlags label args excaps : SEMonad Z SchedControlInvocation) := by
  unfold decodeSchedControlInvocationFlags; roe

instance roe_decodeIoportControlInvocation (label : Data) (args : List Data) (slot : CslotPtr) (_cap : ArchCap) (extraCaps : List Cap) : IsROE (decodeIoportControlInvocation label args slot _cap extraCaps : SEMonad Z ArchInvocation) := by
  unfold decodeIoportControlInvocation; roe

instance roe_findVspaceForAsid (asid : Asid) : IsROE (findVspaceForAsid asid : LFMonad Z ObjRef) := by
  unfold findVspaceForAsid; roe

instance roe_lookupPdptSlot (pd : ObjRef) (vptr : VSpaceRef) : IsROE (lookupPdptSlot pd vptr : LFMonad Z ObjRef) := by
  unfold lookupPdptSlot; roe

instance roe_decodePageDirectoryInvocation (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodePageDirectoryInvocation label args cte cap extraCaps : SEMonad Z ArchInvocation) := by
  unfold decodePageDirectoryInvocation; roe

instance roe_checkVpAlignment (sz : VMPageSize) (vptr : Word) : IsROE (checkVpAlignment sz vptr : SEMonad Z Unit) := by
  unfold checkVpAlignment; roe

instance roe_lookupPdSlot (pd : ObjRef) (vptr : VSpaceRef) : IsROE (lookupPdSlot pd vptr : LFMonad Z ObjRef) := by
  unfold lookupPdSlot; roe

instance roe_lookupPtSlot (vspace : ObjRef) (vptr : VSpaceRef) : IsROE (lookupPtSlot vspace vptr : LFMonad Z ObjRef) := by
  unfold lookupPtSlot; roe

instance roe_createMappingEntries (base : Paddr) (vptr : VSpaceRef) (x0 : VMPageSize) (x1 : VMRights) (x2 : VMAttributes) (x3 : ObjRef) : IsROE (createMappingEntries base vptr x0 x1 x2 x3 : SEMonad Z (VMPageEntry × ObjRef)) := by
  unfold createMappingEntries; roe

instance roe_ensureSafeMapping (x0 : VMPageEntry × ObjRef) : IsROE (ensureSafeMapping x0 : SEMonad Z Unit) := by
  unfold ensureSafeMapping; roe

instance roe_decodePageInvocation (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodePageInvocation label args cte cap extraCaps : SEMonad Z ArchInvocation) := by
  unfold decodePageInvocation; roe

instance roe_decodePageTableInvocation (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodePageTableInvocation label args cte cap extraCaps : SEMonad Z ArchInvocation) := by
  unfold decodePageTableInvocation; roe

instance roe_decodePdptInvocation (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodePdptInvocation label args cte cap extraCaps : SEMonad Z ArchInvocation) := by
  unfold decodePdptInvocation; roe

instance roe_ensurePortOperationAllowed (cap : ArchCap) (startPort : Word32) (sz : Nat) : IsROE (ensurePortOperationAllowed cap startPort sz : SEMonad Z Unit) := by
  unfold ensurePortOperationAllowed; roe

instance roe_decodePortInvocation (label : Data) (args : List Data) (cap : ArchCap) : IsROE (decodePortInvocation label args cap : SEMonad Z ArchInvocation) := by
  unfold decodePortInvocation; roe

instance roe_archDecodeInvocation (label : Data) (args : List Data) (_xSlot : CapRef) (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) : IsROE (archDecodeInvocation label args _xSlot cte cap extraCaps : SEMonad Z ArchInvocation) := by
  unfold archDecodeInvocation; roe

instance roe_subframeNode (nodeCap : Cap) (index depth : Data) : IsROE (subframeNode nodeCap index depth : SEMonad Z Cap) := by
  unfold subframeNode; roe

instance roe_decodeDeriveSubframe (args : List Data) (cte : CslotPtr) (cap : ArchCap) (excaps : List (Cap × CslotPtr)) : IsROE (decodeDeriveSubframe args cte cap excaps : SEMonad Z Fl4SubframeInvocation) := by
  unfold decodeDeriveSubframe; roe

instance roe_decodeFrameBatch (args : List Data) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeFrameBatch args cap extraCaps : SEMonad Z Fl4FrameBatchInvocation) := by
  unfold decodeFrameBatch; roe

instance roe_decodePml4Flush (cap : ArchCap) : IsROE (decodePml4Flush cap : SEMonad Z Fl4Pml4Invocation) := by
  unfold decodePml4Flush; roe

instance roe_frameMappingSlot (p : ObjRef) (sz : VMPageSize) (asid : Asid) (vaddr : VSpaceRef) : IsROE (frameMappingSlot p sz asid vaddr : SEMonad Z ObjRef) := by
  unfold frameMappingSlot; roe

instance roe_decodeTestAndClearAccessed (cap : ArchCap) : IsROE (decodeTestAndClearAccessed cap : SEMonad Z ObjRef) := by
  unfold decodeTestAndClearAccessed; roe

instance roe_fl4ArchDecodeInvocation (label : Data) (args : List Data) (xSlot : CapRef) (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) : IsROE (fl4ArchDecodeInvocation label args xSlot cte cap extraCaps : SEMonad Z Fl4ArchInvocation) := by
  unfold fl4ArchDecodeInvocation; roe

instance roe_decodeFl4SetFlags (args : List Data) (t : ObjRef) : IsROE (decodeFl4SetFlags args t : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4SetFlags; roe

instance roe_fl4Arg (buf : Option ObjRef) (i : Nat) : IsROE (fl4Arg buf i : SEMonad Z Data) := by
  unfold fl4Arg; roe

instance roe_decodeFl4ConfigureSingleStepping (buf : Option ObjRef) (t : ObjRef) : IsROE (decodeFl4ConfigureSingleStepping buf t : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4ConfigureSingleStepping; roe

instance roe_decodeFl4FpuTransfer (toFrame : Bool) (args : List Data) (t : ObjRef) (excaps : List (Cap × CslotPtr)) : IsROE (decodeFl4FpuTransfer toFrame args t excaps : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4FpuTransfer; roe

instance roe_fl4CheckBpNum (bp : Data) : IsROE (fl4CheckBpNum bp : SEMonad Z Unit) := by
  unfold fl4CheckBpNum; roe

instance roe_decodeFl4GetBreakpoint (buf : Option ObjRef) (t : ObjRef) : IsROE (decodeFl4GetBreakpoint buf t : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4GetBreakpoint; roe

instance roe_decodeFl4SetBreakpoint (buf : Option ObjRef) (t : ObjRef) : IsROE (decodeFl4SetBreakpoint buf t : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4SetBreakpoint; roe

instance roe_decodeFl4SetTimer (args : List Data) (t : ObjRef) : IsROE (decodeFl4SetTimer args t : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4SetTimer; roe

instance roe_decodeFl4UnsetBreakpoint (buf : Option ObjRef) (t : ObjRef) : IsROE (decodeFl4UnsetBreakpoint buf t : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4UnsetBreakpoint; roe

instance roe_decodeFl4TcbExt (l : Fl4TcbExtLabel) (args : List Data) (t : ObjRef) (excaps : List (Cap × CslotPtr)) (buf : Option ObjRef) : IsROE (decodeFl4TcbExt l args t excaps buf : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4TcbExt; roe

instance roe_decodeBindNotification (cap : Cap) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeBindNotification cap extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeBindNotification; roe

instance roe_decodeCopyRegisters (data : List Data) (p : ObjRef) (extraCaps : List Cap) : IsROE (decodeCopyRegisters data (Cap.threadCap p) extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeCopyRegisters; roe

instance roe_rangeCheck (v minV maxV : Word) : IsROE (rangeCheck v minV maxV : SEMonad Z Unit) := by
  unfold rangeCheck; roe

instance roe_decodeReadRegisters (data : List Data) (p : ObjRef) : IsROE (decodeReadRegisters data (Cap.threadCap p) : SEMonad Z TcbInvocation) := by
  unfold decodeReadRegisters; roe

instance roe_decodeSetFlags (args : List Data) (cap : Cap) : IsROE (decodeSetFlags args cap : SEMonad Z TcbInvocation) := by
  unfold decodeSetFlags; roe

instance roe_checkValidIpcBuffer (vptr : VSpaceRef) (c : Cap) : IsROE (checkValidIpcBuffer vptr c : SEMonad Z Unit) := by
  unfold checkValidIpcBuffer; roe

instance roe_decodeSetIpcBuffer (args : List Data) (cap : Cap) (slot : CslotPtr) (excs : List (Cap × CslotPtr)) : IsROE (decodeSetIpcBuffer args cap slot excs : SEMonad Z TcbInvocation) := by
  unfold decodeSetIpcBuffer; roe

instance roe_checkPrio (newPrio : Data) (authTcb : ObjRef) : IsROE (checkPrio newPrio authTcb : SEMonad Z Unit) := by
  unfold checkPrio; roe

instance roe_decodeSetMcpriority (args : List Data) (cap : Cap) (slot : CslotPtr) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeSetMcpriority args cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetMcpriority; roe

instance roe_decodeSetPriority (args : List Data) (cap : Cap) (slot : CslotPtr) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeSetPriority args cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetPriority; roe

instance roe_checkHandlerEp (pos : Nat) (hCapHSlot : Cap × CslotPtr) : IsROE (checkHandlerEp pos hCapHSlot : SEMonad Z (Cap × CslotPtr)) := by
  unfold checkHandlerEp; roe

instance roe_decodeUpdateSc (cap : Cap) (_slot : CslotPtr) (scCap : Cap) : IsROE (decodeUpdateSc cap _slot scCap : SEMonad Z (Option (Option ObjRef))) := by
  unfold decodeUpdateSc; roe

instance roe_decodeSetSchedParams (args : List Data) (cap : Cap) (slot : CslotPtr) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeSetSchedParams args cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetSchedParams; roe

instance roe_decodeCvSpace (args : List Data) (cap : Cap) (slot : CslotPtr) (excaps : List (Cap × CslotPtr)) : IsROE (decodeCvSpace args cap slot excaps : SEMonad Z TcbInvocation) := by
  unfold decodeCvSpace; roe

instance roe_decodeSetSpace (args : List Data) (cap : Cap) (slot : CslotPtr) (excaps : List (Cap × CslotPtr)) : IsROE (decodeSetSpace args cap slot excaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetSpace; roe

instance roe_decodeSetTimeoutEp (cap : Cap) (slot : CslotPtr) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeSetTimeoutEp cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetTimeoutEp; roe

instance roe_decodeSetTlsBase (args : List Data) (cap : Cap) : IsROE (decodeSetTlsBase args cap : SEMonad Z TcbInvocation) := by
  unfold decodeSetTlsBase; roe

instance roe_decodeTcbConfigure (args : List Data) (cap : Cap) (slot : CslotPtr) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeTcbConfigure args cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeTcbConfigure; roe

instance roe_decodeUnbindNotification (cap : Cap) : IsROE (decodeUnbindNotification cap : SEMonad Z TcbInvocation) := by
  unfold decodeUnbindNotification; roe

instance roe_decodeWriteRegisters (data : List Data) (p : ObjRef) : IsROE (decodeWriteRegisters data (Cap.threadCap p) : SEMonad Z TcbInvocation) := by
  unfold decodeWriteRegisters; roe

instance roe_decodeTcbInvocation (label : Data) (args : List Data) (p : ObjRef) (slot : CslotPtr) (excs : List (Cap × CslotPtr)) : IsROE (decodeTcbInvocation label args (Cap.threadCap p) slot excs : SEMonad Z TcbInvocation) := by
  unfold decodeTcbInvocation; roe

instance roe_fl4DecodeTcbInvocation (label : Data) (args : List Data) (p : ObjRef) (slot : CslotPtr) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) : IsROE (fl4DecodeTcbInvocation label args (Cap.threadCap p) slot excaps buffer : SEMonad Z Fl4Invocation) := by
  unfold fl4DecodeTcbInvocation; roe

instance roe_fl4DecodeInvocation (firstPhase : Bool) (label : Data) (args : List Data) (capIndex : CapRef) (slot : CslotPtr) (cap : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) : IsROE (fl4DecodeInvocation firstPhase label args capIndex slot cap excaps buffer : SEMonad Z Fl4Invocation) := by
  unfold fl4DecodeInvocation; roe

end

end Fl4Proofs.P4
