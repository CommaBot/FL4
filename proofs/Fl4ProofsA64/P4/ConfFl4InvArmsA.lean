/-
P4 (DESIGN.md §9), AArch64 confidentiality **W12-S5 Phase 5b: the plain arms of `CespPre.dec`** (`ConfFl4InvArmsA`; twin of x86 `ConfFl4Inv2X`'s caps, over `P3xTop` / `P3xDecode`).

`CespCapOk σ label excaps cap` is the single-state [S] class of caps on which FL4's decoder is l4v's through `Invocation.toFl4`:
endpoint, notification, reply, IRQ handler, domain, scheduling context and CNode caps (`fl4DecodeInvocation_plain`), and the arch caps the `P3x` arch decoders cover
(`CespArch`: ASID control / SGI / SMC, ASID pool, VSpace root, page table, frame; the page-table and frame arms with `NoExtObjects` and no extension
extra caps, off the FL4-only and flush labels). Thread, untyped, IRQ-control, VCPU and extension caps are out of scope [S]: the thread / untyped /
IRQ-control requests are in `PerformSubst`, the rest have no `P3x` equation.
* `cesp_dec_of_cap`: under the canonical label (`specLabelWord (fl4LabelOf label) = label`) and `CespCapOk`, FL4's decode step has the outcomes of l4v's through `toFl4`.
* `CespPre.of_caps`: `CespPre` from the label / cap facts at the looked-up cap plus the two non-decoder fields (`noSubst`, `reply`).
No [J]/[P]/[W]. New module.
-/
import Fl4ProofsA64.P4.ConfFl4InvPlainA
import Fl4SpecA64.Ext.P3xDecode

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

/-- [S] The arch caps on which `P3x` proves FL4's arch decoder is l4v's. -/
def CespArch (σ : State DetExt) (l : Fl4Label) (excaps : List (Cap × CslotPtr)) : ArchCap → Prop
  | .asidControlCap => True
  | .sgiSignalCap _ _ => True
  | .smcCap _ => True
  | .asidPoolCap _ _ => NoExtExcaps excaps
  | .pageTableCap _ .vsRootPtT _ => isVSpaceFlushLabel (invocationType (specLabelWord l)) = false
  | .pageTableCap _ .normalPtT _ => NoExtObjects σ ∧ NoExtExcaps excaps
  | .frameCap _ _ _ _ _ => NoExtObjects σ ∧ NoExtExcaps excaps ∧ l ≠ .ext .armPageDeriveSubframe ∧
      l ≠ .ext .armPageTestAndClearAccessed ∧ isPageFlushLabel (invocationType (specLabelWord l)) = false
  | _ => False

/-- [S] The caps on which FL4's decoder is l4v's (module docstring). -/
def CespCapOk (σ : State DetExt) (label : Data) (excaps : List (Cap × CslotPtr)) : Cap → Prop
  | .endpointCap _ _ _ => True
  | .notificationCap _ _ _ => True
  | .replyCap _ _ => True
  | .irqHandlerCap _ => True
  | .domainCap => True
  | .schedContextCap _ _ => True
  | .cnodeCap _ _ _ => True
  | .archObjectCap a => CespArch σ (fl4LabelOf label) excaps a
  | _ => False

theorem cesp_arch_eq (σ : State DetExt) (calling : Bool) (l : Fl4Label) (args : List Data) (cptr : CapRef) (slot : CslotPtr)
    (a : ArchCap) (excaps : List (Cap × CslotPtr)) (h : CespArch σ l excaps a) :
    ExceptT.run (fl4ArchDecodeInvocation (Z := DetExt) calling l args cptr slot a excaps) σ =
      ExceptT.run (archSpecDecode calling l args cptr slot a excaps) σ := by
  cases a with
  | asidControlCap => rw [fl4ArchDecodeInvocation_plain calling l args cptr slot _ excaps trivial]
  | sgiSignalCap _ _ => rw [fl4ArchDecodeInvocation_plain calling l args cptr slot _ excaps trivial]
  | smcCap _ => rw [fl4ArchDecodeInvocation_plain calling l args cptr slot _ excaps trivial]
  | asidPoolCap p b => rw [fl4ArchDecodeInvocation_asidPool calling l args cptr slot p b excaps h]
  | pageTableCap p ty m =>
    cases ty
    · rw [fl4ArchDecodeInvocation_vsRoot calling l args cptr slot p m excaps h]
    · exact fl4ArchDecodeInvocation_pt h.1 calling l args cptr slot p m excaps h.2
    all_goals exact h.elim
  | frameCap p R sz dev m =>
    exact fl4ArchDecodeInvocation_frame h.1 calling l args cptr slot p R sz dev m excaps h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  | _ => exact h.elim

/-- **FL4's decode step is l4v's** on `CespCapOk` caps under the canonical label. -/
theorem cesp_dec_of_cap (calling fp : Bool) (label : Data) (args : List Data) (cptr : CapRef) (slot : CslotPtr) (cap : Cap)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (σ : State DetExt) (hl : specLabelWord (fl4LabelOf label) = label)
    (h : CespCapOk σ label excaps cap) :
    ((fl4DecodeInvocation (Z := DetExt) calling fp label args cptr slot cap excaps buffer : SEMonad DetExt Fl4Invocation) σ).1 =
      ((NonDetE.liftME Invocation.toFl4 (decodeInvocation fp label args cptr slot cap excaps buffer) : SEMonad DetExt Fl4Invocation) σ).1 := by
  have key : ExceptT.run (fl4DecodeInvocation (Z := DetExt) calling fp label args cptr slot cap excaps buffer) σ =
      ExceptT.run (NonDetE.liftME Invocation.toFl4
        (decodeInvocation fp (specLabelWord (fl4LabelOf label)) args cptr slot cap excaps buffer) : SEMonad DetExt Fl4Invocation) σ := by
    cases cap with
    | endpointCap p b r => rw [fl4DecodeInvocation_plain calling fp label args cptr slot _ excaps buffer trivial]
    | notificationCap p b r => rw [fl4DecodeInvocation_plain calling fp label args cptr slot _ excaps buffer trivial]
    | replyCap p r => rw [fl4DecodeInvocation_plain calling fp label args cptr slot _ excaps buffer trivial]
    | irqHandlerCap i => rw [fl4DecodeInvocation_plain calling fp label args cptr slot _ excaps buffer trivial]
    | domainCap => rw [fl4DecodeInvocation_plain calling fp label args cptr slot _ excaps buffer trivial]
    | schedContextCap p n => rw [fl4DecodeInvocation_plain calling fp label args cptr slot _ excaps buffer trivial]
    | cnodeCap p b g => rw [fl4DecodeInvocation_plain calling fp label args cptr slot _ excaps buffer trivial]
    | archObjectCap a =>
      exact fl4DecodeInvocation_arch calling fp label args cptr slot a excaps buffer
        (cesp_arch_eq σ calling (fl4LabelOf label) args cptr slot a excaps h)
    | _ => exact h.elim
  rw [hl] at key
  exact congrArg Prod.fst key

/-- **`CespPre` from the cap facts** (module docstring). -/
theorem CespPre.of_caps {rep calling fp : Bool} {cptr : CapRef} {σ : State DetExt}
    (hlab : ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
      specLabelWord (fl4LabelOf info.miLabel) = info.miLabel)
    (hcap : ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
      ∀ a s1, (Except.ok a, s1) ∈ ((frontM σ.curThread cptr info : FMonad DetExt _) s0).1 →
      ∀ args s2, (args, s2) ∈ ((getMrs σ.curThread a.2.2.2 info : SMonad DetExt (List Data)) s1).1 →
        CespCapOk s2 info.miLabel a.2.2.1 a.2.1)
    (hns : ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
      ∀ a s1, (Except.ok a, s1) ∈ ((frontM σ.curThread cptr info : FMonad DetExt _) s0).1 →
      ∀ i s3, (Except.ok i, s3) ∈ ((decStep fp cptr σ.curThread info a : SEMonad DetExt Invocation) s1).1 → ¬ PerformSubst i)
    (hrep : calling = true → ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
      ∀ a s1, (Except.ok a, s1) ∈ ((frontM σ.curThread cptr info : FMonad DetExt _) s0).1 →
      ∀ e s2, (Except.error e, s2) ∈ ((decStep fp cptr σ.curThread info a : SEMonad DetExt Invocation) s1).1 →
        ((fl4ReplyFromKernelError (Z := DetExt) rep σ.curThread (msgFromSyscallError e) : SMonad DetExt Unit) s2).1 =
          ((replyFromKernel (Z := DetExt) σ.curThread (msgFromSyscallError e) : SMonad DetExt Unit) s2).1) :
    CespPre rep calling fp cptr σ where
  dec := fun info s0 mi a s1 fr args s2 hm =>
    cesp_dec_of_cap calling fp info.miLabel args cptr a.1 a.2.1 a.2.2.1 a.2.2.2 s2 (hlab info s0 mi)
      (hcap info s0 mi a s1 fr args s2 hm)
  noSubst := hns
  reply := hrep

end

end Fl4ProofsA64.P4
