/-
P4 (DESIGN.md §9), S3b, AArch64: **the invocation decoder is read-only**, on every outcome, error results included
(`roe_fl4DecodeInvocation`). The syscall shell needs it: the decode-error reply and the `restart` write run at the
decoder's result state. `IsROE` is the exception-monad form of `IsRO`; one instance per decoder function, in
dependency order. No premises. New module.
-/
import Fl4ProofsA64.P4.AcSignal5
import Fl4ProofsA64.P4.AcIpcXfer
import Fl4ProofsA64.P4.AcS3bTops

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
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
instance roGetPte (t : PtType) (p : ObjRef) : IsRO (getPte t p : SMonad Z PTE) := by
  unfold getPte; roe0
instance roExtKind (a : Asid) : IsRO (extKindOfAsid a : SMonad Z (Option ExtRootKind)) := by
  unfold extKindOfAsid; roe0
instance roIsBlocked (t : ObjRef) : IsRO (isBlocked t : SMonad Z Bool) := by unfold isBlocked; infer_instance
instance roGetMr (t : ObjRef) (buf : Option ObjRef) (i : Nat) : IsRO (fl4GetMr t buf i : SMonad Z Data) := by
  unfold fl4GetMr; roe0
instance roVgicFrame (f : ObjRef) : IsRO (readVgicFrame f : SMonad Z (Option (Word × List Word))) := by
  unfold readVgicFrame; roe0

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

instance roe_archDeriveCap (c : ArchCap) : IsROE (archDeriveCap c : SEMonad Z Cap) := by
  unfold archDeriveCap ExtArchCap.deriveWith; roe

instance roe_ensureNoChildren (cslotPtr : CslotPtr) : IsROE (ensureNoChildren cslotPtr : SEMonad Z Unit) := by
  unfold ensureNoChildren; roe

instance roe_deriveCap (slot : CslotPtr) (cap : Cap) : IsROE (deriveCap slot cap : SEMonad Z Cap) := by
  unfold deriveCap; roe

instance roe_ensureEmpty (slot : CslotPtr) : IsROE (ensureEmpty slot : SEMonad Z Unit) := by
  unfold ensureEmpty; roe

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

instance roe_lookupSlotForCnodeOp (isSource : Bool) (croot : Cap) (ptr : CapRef) (depth : Nat) : IsROE (lookupSlotForCnodeOp isSource croot ptr depth : SEMonad Z CslotPtr) := by
  unfold lookupSlotForCnodeOp; roe

instance roe_lookupPivotSlot  (x0 : Cap) (x1 : CapRef) (x2 : Nat) : IsROE (lookupPivotSlot x0 x1 x2 : SEMonad Z CslotPtr) := by
  unfold lookupPivotSlot; roe

instance roe_lookupSourceSlot  (x0 : Cap) (x1 : CapRef) (x2 : Nat) : IsROE (lookupSourceSlot x0 x1 x2 : SEMonad Z CslotPtr) := by
  unfold lookupSourceSlot; roe

instance roe_lookupTargetSlot  (x0 : Cap) (x1 : CapRef) (x2 : Nat) : IsROE (lookupTargetSlot x0 x1 x2 : SEMonad Z CslotPtr) := by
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

instance roe_fl4IrqTarget (irq : Irq) (cnode : Cap) (index depth : Data) : IsROE (fl4IrqTarget irq cnode index depth : SEMonad Z CslotPtr) := by
  unfold fl4IrqTarget; roe

instance roe_decodeFl4IrqIssue (kind : Nat) (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) : IsROE (decodeFl4IrqIssue kind args srcSlot cps : SEMonad Z Fl4IrqControlInvocation) := by
  unfold decodeFl4IrqIssue; roe

instance roe_decodeFl4IrqMsi (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) : IsROE (decodeFl4IrqMsi args srcSlot cps : SEMonad Z Fl4IrqControlInvocation) := by
  unfold decodeFl4IrqMsi; roe

instance roe_decodeFl4IrqControl (l : Fl4Label) (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) : IsROE (decodeFl4IrqControl l args srcSlot cps : SEMonad Z Fl4IrqControlInvocation) := by
  unfold decodeFl4IrqControl; roe

instance roe_decodeFl4SchedControlInvocation (label : Data) (args : List Data) (excaps : List Cap) : IsROE (decodeFl4SchedControlInvocation label args excaps : SEMonad Z SchedControlInvocation) := by
  unfold decodeFl4SchedControlInvocation; roe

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

instance roe_decodeAsidControlInvocation (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodeAsidControlInvocation lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodeAsidControlInvocation; roe

instance roe_decodeAsidPoolInvocation (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodeAsidPoolInvocation lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodeAsidPoolInvocation; roe

instance roe_findVspaceForAsid (asid : Asid) : IsROE (findVspaceForAsid asid : LFMonad Z ObjRef) := by
  unfold findVspaceForAsid; roe

instance roe_decodeFrInvFlush (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodeFrInvFlush lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodeFrInvFlush; roe

instance roe_checkVpAlignment (sz : VMPageSize) (vptr : Word) : IsROE (checkVpAlignment sz vptr : SEMonad Z Unit) := by
  unfold checkVpAlignment; roe

instance roe_checkVspaceRoot (cap : Cap) (argNo : Nat) : IsROE (checkVspaceRoot cap argNo : SEMonad Z (ObjRef × Asid)) := by
  unfold checkVspaceRoot; roe

instance roe_decodeFrInvMap (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodeFrInvMap lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodeFrInvMap; roe

instance roe_decodeFrameInvocation (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodeFrameInvocation lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodeFrameInvocation; roe

instance roe_decodePtInvMap (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodePtInvMap lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodePtInvMap; roe

instance roe_decodePageTableInvocation (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodePageTableInvocation lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodePageTableInvocation; roe

instance roe_decodeSgiSignalInvocation (acap : ArchCap) : IsROE (decodeSgiSignalInvocation acap : SEMonad Z ArchInvocation) := by
  unfold decodeSgiSignalInvocation; roe

instance roe_decodeSmcInvocation (label : Data) (args : List Data) (acap : ArchCap) : IsROE (decodeSmcInvocation label args acap : SEMonad Z ArchInvocation) := by
  unfold decodeSmcInvocation; roe

instance roe_archCheckIrq (irq : Data) : IsROE (archCheckIrq irq : SEMonad Z Unit) := by
  unfold archCheckIrq; roe

instance roe_decodeVcpuAckVppi (mrs : List ObjRef) (cap : ArchCap) : IsROE (decodeVcpuAckVppi mrs cap : SEMonad Z ArchInvocation) := by
  unfold decodeVcpuAckVppi; roe

instance roe_rangeCheck (v minV maxV : Word) : IsROE (rangeCheck v minV maxV : SEMonad Z Unit) := by
  unfold rangeCheck; roe

instance roe_decodeVcpuInjectIrq (ptrs : List ObjRef) (cap : ArchCap) : IsROE (decodeVcpuInjectIrq ptrs cap : SEMonad Z ArchInvocation) := by
  unfold decodeVcpuInjectIrq; roe

instance roe_decodeVcpuReadRegister (args : List Word) (cap : ArchCap) : IsROE (decodeVcpuReadRegister args cap : SEMonad Z ArchInvocation) := by
  unfold decodeVcpuReadRegister; roe

instance roe_decodeVcpuSetTcb (cap : ArchCap) (extras : List (Cap × CslotPtr)) : IsROE (decodeVcpuSetTcb cap extras : SEMonad Z ArchInvocation) := by
  unfold decodeVcpuSetTcb; roe

instance roe_decodeVcpuWriteRegister (args : List Word) (cap : ArchCap) : IsROE (decodeVcpuWriteRegister args cap : SEMonad Z ArchInvocation) := by
  unfold decodeVcpuWriteRegister; roe

instance roe_decodeVcpuInvocation (label : Word) (args : List Word) (cap : ArchCap)
    (extras : List (Cap × CslotPtr)) : IsROE (decodeVcpuInvocation label args cap extras : SEMonad Z ArchInvocation) := by
  unfold decodeVcpuInvocation; roe

instance roe_decodeVsInvFlush (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodeVsInvFlush lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodeVsInvFlush; roe

instance roe_decodeVspaceInvocation (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodeVspaceInvocation lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodeVspaceInvocation; roe

instance roe_archDecodeInvocation (label : Data) (args : List Data) (_xSlot : CapRef) (cte : CslotPtr)
    (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) : IsROE (archDecodeInvocation label args _xSlot cte cap extraCaps : SEMonad Z ArchInvocation) := by
  unfold archDecodeInvocation; roe

instance roe_subframeNode (nodeCap : Cap) (index depth : Data) : IsROE (subframeNode nodeCap index depth : SEMonad Z Cap) := by
  unfold subframeNode; roe

instance roe_decodeDeriveSubframe (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    (excaps : List (Cap × CslotPtr)) : IsROE (decodeDeriveSubframe args cte cap excaps : SEMonad Z Fl4SubframeInvocation) := by
  unfold decodeDeriveSubframe; roe

instance roe_decodeExtAsidPoolAssign (pool : ArchCap) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeExtAsidPoolAssign pool extraCaps : SEMonad Z ExtVSpaceInvocation) := by
  unfold decodeExtAsidPoolAssign; roe

instance roe_findAnyRootForAsid (asid : Asid) : IsROE (findAnyRootForAsid asid : LFMonad Z ObjRef) := by
  unfold findAnyRootForAsid; roe

instance roe_findExtRoot (k : ExtRootKind) (asid : Asid) : IsROE (findExtRoot k asid : LFMonad Z ObjRef) := by
  unfold findExtRoot; roe

instance roe_decodeExtPageFlushAt (k : ExtRootKind) (label : Data) (args : List Data) (p : ObjRef)
    (sz : VMPageSize) (dev : Bool) (mapped : Option (Asid × VSpaceRef)) : IsROE (decodeExtPageFlushAt k label args p sz dev mapped : SEMonad Z ExtVSpaceInvocation) := by
  unfold decodeExtPageFlushAt; roe

instance roe_decodeExtPageFlush (label : Data) (args : List Data) (cap : ArchCap) : IsROE (decodeExtPageFlush label args cap : SEMonad Z ExtVSpaceInvocation) := by
  unfold decodeExtPageFlush; roe

instance roe_decodeExtTestAndClearAccessed (cap : ArchCap) : IsROE (decodeExtTestAndClearAccessed cap : SEMonad Z ObjRef) := by
  unfold decodeExtTestAndClearAccessed; roe

instance roe_fl4FrFlushFrame (label start «end» : Data) (p : ObjRef) (pgsz : VMPageSize) (vaddr : VSpaceRef)
    (vspace : ObjRef) (asid : Asid) (x0 : Option (VMPageSize × PTE)) : IsROE (fl4FrFlushFrame label start «end» p pgsz vaddr vspace asid x0 : SEMonad Z ArchInvocation) := by
  unfold fl4FrFlushFrame; roe

instance roe_decodeFl4FrInvFlush (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodeFl4FrInvFlush lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodeFl4FrInvFlush; roe

instance roe_decodeFl4VcpuAckVppi (vc : ObjRef) (args : List Data) : IsROE (decodeFl4VcpuAckVppi vc args : SEMonad Z Fl4VcpuInvocation) := by
  unfold decodeFl4VcpuAckVppi; roe

instance roe_decodeFl4VcpuReadReg (vc : ObjRef) (args : List Data) : IsROE (decodeFl4VcpuReadReg vc args : SEMonad Z Fl4VcpuInvocation) := by
  unfold decodeFl4VcpuReadReg; roe

instance roe_decodeFl4VcpuWriteReg (vc : ObjRef) (args : List Data) : IsROE (decodeFl4VcpuWriteReg vc args : SEMonad Z Fl4VcpuInvocation) := by
  unfold decodeFl4VcpuWriteReg; roe

instance roe_fl4VsFlushFrame (label start «end» : Data) (vspace : ObjRef) (asid : Asid) (x0 : Option (VMPageSize × PTE)) : IsROE (fl4VsFlushFrame label start «end» vspace asid x0 : SEMonad Z ArchInvocation) := by
  unfold fl4VsFlushFrame; roe

instance roe_decodeFl4VsInvFlush (lbl : Data) (ags : List Data) (cte : CslotPtr) (acap : ArchCap) (exs : List (Cap × CslotPtr)) : IsROE (decodeFl4VsInvFlush lbl ags cte acap exs : SEMonad Z ArchInvocation) := by
  unfold decodeFl4VsInvFlush; roe

instance roe_checkExtRoot (k : ExtRootKind) (cap : Cap) (argNo : Nat) : IsROE (checkExtRoot k cap argNo : SEMonad Z (ObjRef × Asid)) := by
  unfold checkExtRoot; roe

instance roe_decodeHighPageMap (cte : CslotPtr) (frame : ArchCap) (vcap : Cap) (vaddr rightsMask attr : Data) : IsROE (decodeHighPageMap cte frame vcap vaddr rightsMask attr : SEMonad Z ExtVSpaceInvocation) := by
  unfold decodeHighPageMap; roe

instance roe_decodeHighPageTableMap (cte : CslotPtr) (ptCap : ArchCap) (vcap : Cap) (vaddr : Data) : IsROE (decodeHighPageTableMap cte ptCap vcap vaddr : SEMonad Z ExtVSpaceInvocation) := by
  unfold decodeHighPageTableMap; roe

instance roe_decodeS2Flush (label : Data) (args : List Data) (cap : Cap) : IsROE (decodeS2Flush label args cap : SEMonad Z ExtVSpaceInvocation) := by
  unfold decodeS2Flush; roe

instance roe_decodeS2PageMapAt (cte : CslotPtr) (p : ObjRef) (R : CapRights) (pgsz : VMPageSize) (dev : Bool)
    (mapped : Option (Asid × VSpaceRef)) (r : ObjRef) (asid : Asid) (vaddr rightsMask attr : Data) : IsROE (decodeS2PageMapAt cte p R pgsz dev mapped r asid vaddr rightsMask attr : SEMonad Z ExtVSpaceInvocation) := by
  unfold decodeS2PageMapAt; roe

instance roe_decodeS2PageMap (cte : CslotPtr) (frame : ArchCap) (vcap : Cap) (vaddr rightsMask attr : Data) : IsROE (decodeS2PageMap cte frame vcap vaddr rightsMask attr : SEMonad Z ExtVSpaceInvocation) := by
  unfold decodeS2PageMap; roe

instance roe_decodeS2PageTableMap (cte : CslotPtr) (ptCap : ArchCap) (vcap : Cap) (vaddr : Data) : IsROE (decodeS2PageTableMap cte ptCap vcap vaddr : SEMonad Z ExtVSpaceInvocation) := by
  unfold decodeS2PageTableMap; roe

instance roe_decodeTestAndClearAccessed (cap : ArchCap) : IsROE (decodeTestAndClearAccessed cap : SEMonad Z ObjRef) := by
  unfold decodeTestAndClearAccessed; roe

instance roe_decodeVcpuRun (vc : ObjRef) (args : List Data) (calling : Bool) : IsROE (decodeVcpuRun vc args calling : SEMonad Z Fl4VcpuInvocation) := by
  unfold decodeVcpuRun; roe

instance roe_decodeVcpuStateTransfer (vc : ObjRef) (args : List Data) (excaps : List (Cap × CslotPtr))
    (toFrame : Bool) : IsROE (decodeVcpuStateTransfer vc args excaps toFrame : SEMonad Z Fl4VcpuInvocation) := by
  unfold decodeVcpuStateTransfer; roe

theorem roe_fl4ArchDecodeInvocation (calling : Bool) (l : Fl4Label) (args : List Data) (xSlot : CapRef)
    (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) (hl : l ≠ archL .armVCPUInjectIRQ) : IsROE (fl4ArchDecodeInvocation calling l args xSlot cte cap extraCaps : SEMonad Z Fl4ArchInvocation) := by
  unfold fl4ArchDecodeInvocation; roe

instance roe_decodeFl4SetFlags (args : List Data) (t : ObjRef) : IsROE (decodeFl4SetFlags args t : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4SetFlags; roe

instance roe_decodeFl4FpuTransfer (toFrame : Bool) (args : List Data) (t : ObjRef)
    (excaps : List (Cap × CslotPtr)) : IsROE (decodeFl4FpuTransfer toFrame args t excaps : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4FpuTransfer; roe

instance roe_fl4Arg (buf : Option ObjRef) (i : Nat) : IsROE (fl4Arg buf i : SEMonad Z Data) := by
  unfold fl4Arg; roe

instance roe_decodeFl4SetPacKeys (args : List Data) (buf : Option ObjRef) (t : ObjRef) : IsROE (decodeFl4SetPacKeys args buf t : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4SetPacKeys; roe

instance roe_decodeFl4SetTimer (args : List Data) (t : ObjRef) : IsROE (decodeFl4SetTimer args t : SEMonad Z Fl4TcbInvocation) := by
  unfold decodeFl4SetTimer; roe

instance roe_decodeSetHighVSpace (target : ObjRef) (slot : CslotPtr) (excaps : List (Cap × CslotPtr)) : IsROE (decodeSetHighVSpace target slot excaps : SEMonad Z SetHighVSpaceInvocation) := by
  unfold decodeSetHighVSpace; roe

instance roe_decodeBindNotification (cap : Cap) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeBindNotification cap extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeBindNotification; roe

instance roe_decodeCopyRegisters (data : List Data) (p0 : ObjRef) (extraCaps : List Cap) : IsROE (decodeCopyRegisters data (Cap.threadCap p0) extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeCopyRegisters; roe

instance roe_decodeReadRegisters (data : List Data) (p0 : ObjRef) : IsROE (decodeReadRegisters data (Cap.threadCap p0) : SEMonad Z TcbInvocation) := by
  unfold decodeReadRegisters; roe

instance roe_decodeSetFlags (args : List Data) (cap : Cap) : IsROE (decodeSetFlags args cap : SEMonad Z TcbInvocation) := by
  unfold decodeSetFlags; roe

instance roe_checkValidIpcBuffer (vptr : VSpaceRef) (c : Cap) : IsROE (checkValidIpcBuffer vptr c : SEMonad Z Unit) := by
  unfold checkValidIpcBuffer; roe

instance roe_decodeSetIpcBuffer (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excs : List (Cap × CslotPtr)) : IsROE (decodeSetIpcBuffer args cap slot excs : SEMonad Z TcbInvocation) := by
  unfold decodeSetIpcBuffer; roe

instance roe_checkPrio (newPrio : Data) (authTcb : ObjRef) : IsROE (checkPrio newPrio authTcb : SEMonad Z Unit) := by
  unfold checkPrio; roe

instance roe_decodeSetMcpriority (args : List Data) (cap : Cap) (slot : CslotPtr)
    (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeSetMcpriority args cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetMcpriority; roe

instance roe_decodeSetPriority (args : List Data) (cap : Cap) (slot : CslotPtr)
    (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeSetPriority args cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetPriority; roe

instance roe_checkHandlerEp (pos : Nat) (hCapHSlot : Cap × CslotPtr) : IsROE (checkHandlerEp pos hCapHSlot : SEMonad Z (Cap × CslotPtr)) := by
  unfold checkHandlerEp; roe

instance roe_decodeUpdateSc (cap : Cap) (_slot : CslotPtr) (scCap : Cap) : IsROE (decodeUpdateSc cap _slot scCap : SEMonad Z (Option (Option ObjRef))) := by
  unfold decodeUpdateSc; roe

instance roe_decodeSetSchedParams (args : List Data) (cap : Cap) (slot : CslotPtr)
    (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeSetSchedParams args cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetSchedParams; roe

instance roe_decodeCvSpace (args : List Data) (cap : Cap) (slot : CslotPtr) (excaps : List (Cap × CslotPtr)) : IsROE (decodeCvSpace args cap slot excaps : SEMonad Z TcbInvocation) := by
  unfold decodeCvSpace; roe

instance roe_decodeSetSpace (args : List Data) (cap : Cap) (slot : CslotPtr) (excaps : List (Cap × CslotPtr)) : IsROE (decodeSetSpace args cap slot excaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetSpace; roe

instance roe_decodeSetTimeoutEp (cap : Cap) (slot : CslotPtr) (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeSetTimeoutEp cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeSetTimeoutEp; roe

instance roe_decodeSetTlsBase (args : List Data) (cap : Cap) : IsROE (decodeSetTlsBase args cap : SEMonad Z TcbInvocation) := by
  unfold decodeSetTlsBase; roe

instance roe_decodeTcbConfigure (args : List Data) (cap : Cap) (slot : CslotPtr)
    (extraCaps : List (Cap × CslotPtr)) : IsROE (decodeTcbConfigure args cap slot extraCaps : SEMonad Z TcbInvocation) := by
  unfold decodeTcbConfigure; roe

instance roe_decodeUnbindNotification (cap : Cap) : IsROE (decodeUnbindNotification cap : SEMonad Z TcbInvocation) := by
  unfold decodeUnbindNotification; roe

instance roe_decodeWriteRegisters (data : List Data) (p0 : ObjRef) : IsROE (decodeWriteRegisters data (Cap.threadCap p0) : SEMonad Z TcbInvocation) := by
  unfold decodeWriteRegisters; roe

instance roe_decodeTcbInvocation (label : Data) (args : List Data) (p0 : ObjRef) (slot : CslotPtr)
    (excs : List (Cap × CslotPtr)) : IsROE (decodeTcbInvocation label args (Cap.threadCap p0) slot excs : SEMonad Z TcbInvocation) := by
  unfold decodeTcbInvocation; roe

instance roe_fl4DecodeCvSpace (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) : IsROE (fl4DecodeCvSpace args cap slot excaps : SEMonad Z TcbInvocation) := by
  unfold fl4DecodeCvSpace; roe

instance roe_fl4DecodeSetSpace (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) : IsROE (fl4DecodeSetSpace args cap slot excaps : SEMonad Z TcbInvocation) := by
  unfold fl4DecodeSetSpace; roe

instance roe_fl4DecodeTcbConfigure (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) : IsROE (fl4DecodeTcbConfigure args cap slot excaps : SEMonad Z TcbInvocation) := by
  unfold fl4DecodeTcbConfigure; roe

instance roe_fl4DecodeTcbInvocation (l : Fl4Label) (args : List Data) (p0 : ObjRef) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) : IsROE (fl4DecodeTcbInvocation l args (Cap.threadCap p0) slot excaps buffer : SEMonad Z Fl4Invocation) := by
  have ext : ∀ e t (d : SEMonad Z Fl4TcbInvocation), decodeFl4TcbExt? e args t excaps buffer = some d → IsROE d := by
    intro e t d h
    unfold decodeFl4TcbExt? at h
    cases e <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> infer_instance
  unfold fl4DecodeTcbInvocation
  repeat' (first
    | infer_instance
    | exact @roeLiftME _ _ _ _ _ _ _ (ext _ _ _ (by assumption))
    | refine @roeLiftME _ _ _ _ _ _ _ ?_
    | split
    | dsimp only [objRefOf])

instance roe_decodeUntypedInvocationWith (bitsApi : ApiObjectType → Nat → Nat)
    (toType : Data → SEMonad Z ApiObjectType) (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap)
    (excaps : List Cap) [∀ d, IsROE (toType d)] : IsROE (decodeUntypedInvocationWith bitsApi toType label args slot cap excaps : SEMonad Z UntypedInvocation) := by
  unfold decodeUntypedInvocationWith; roe

instance roe_dataToObjType (type : Data) : IsROE (dataToObjType type : SEMonad Z ApiObjectType) := by
  unfold dataToObjType; roe

instance roe_fl4DataToObjType (type : Data) : IsROE (fl4DataToObjType type : SEMonad Z ApiObjectType) := by
  unfold fl4DataToObjType; roe

instance roe_fl4DecodeUntypedInvocationVirt (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap)
    (excaps : List Cap) : IsROE (fl4DecodeUntypedInvocationVirt label args slot cap excaps : SEMonad Z UntypedInvocation) := by
  unfold fl4DecodeUntypedInvocationVirt; roe

theorem roe_fl4DecodeInvocation (calling firstPhase : Bool) (label : Data) (args : List Data) (capIndex : CapRef)
    (slot : CslotPtr) (cap : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ) : IsROE (fl4DecodeInvocation calling firstPhase label args capIndex slot cap excaps buffer : SEMonad Z Fl4Invocation) := by
  unfold fl4DecodeInvocation
  repeat' (first
    | exact roe_fl4ArchDecodeInvocation _ _ _ _ _ _ _ hl
    | infer_instance
    | refine @roeBind _ _ _ _ _ _ _ ?_ ?_
    | refine @roeIte _ _ _ _ _ _ _ _ ?_ ?_
    | refine @roeLiftME _ _ _ _ _ _ _ ?_
    | intro _
    | split
    | dsimp only)

end

end Fl4ProofsA64.P4
