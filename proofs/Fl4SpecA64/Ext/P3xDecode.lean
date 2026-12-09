/-
FL4 difference (Fl4SpecA64/PORTING.md, "P3x"): **P3x Tier A, decode and perform** (module docstring of
`Ext/P3xBase` for the setting; the x86 twin is `Fl4Spec/Ext/VirtP3x`, `fl4DecodeInvocationV_base`,
`fl4PerformInvocationV_base`).

On a state with `NoExtObjects`, and caps that are not extension caps (`IsExtCap`, so under `NoExtCaps`):

1. **Arch decode** (`fl4ArchDecodeInvocation_*`): every arm of `fl4ArchDecodeInvocation` without an
   extension cap is `l4v`'s `arch_decode_invocation` (`archDecodeInvocation` at `specLabelWord`), except
   on the FL4-only labels and the EL1 cache labels named in the "Exceptions" section of the
   PORTING.md P3x table (X3, B4);
2. **Top-level decode** (`fl4DecodeInvocation_*`): the endpoint, notification, reply, IRQ handler, domain,
   scheduling-context, CNode and arch arms are l4v's `decode_invocation`; a thread cap's too, off the
   FL4-only TCB labels (X2, X3);
3. **Untyped** (`fl4DecodeUntypedInvocationVirt_noExt`): off the retype gate (X1) the decode is FL4's
   (4 KiB TCBs) and is l4v's under `decodeUntypedInvocationWith` (B2);
4. **Perform** (`fl4PerformInvocation_*`): every invocation outside the substituted ones (`PerformSubst`)
   is performed by the ported `perform_invocation`.

The ported modules are not changed.
-/
import Fl4SpecA64.Ext.P3xBase

namespace Fl4SpecA64

open scoped P3xLaws

open Fl4Spec

noncomputable section
open Classical

section
variable {Z : Type} [StateExt Z]

/-! ### Monad lemmas -/

/-- A bind depends only on the outcome of the first computation at the state. -/
theorem run_bind_congr {σ ε α β : Type} {A B : NonDetE σ ε α} (g : α → NonDetE σ ε β) (s : σ)
    (h : ExceptT.run A s = ExceptT.run B s) :
    ExceptT.run (A >>= g) s = ExceptT.run (B >>= g) s := by
  show NonDet.bind (ExceptT.run A) _ s = NonDet.bind (ExceptT.run B) _ s
  unfold NonDet.bind
  rw [h]

/-- `liftME` composes. -/
theorem liftME_liftME {σ ε α β γ : Type} (f : β → γ) (g : α → β) (m : NonDetE σ ε α) :
    NonDetE.liftME f (NonDetE.liftME g m) = NonDetE.liftME (f ∘ g) m := by
  simp [NonDetE.liftME]

/-- `liftME` follows the first computation's outcome at the state. -/
theorem run_liftME_congr {σ ε α β : Type} (f : α → β) {A B : NonDetE σ ε α} (s : σ)
    (h : ExceptT.run A s = ExceptT.run B s) :
    ExceptT.run (NonDetE.liftME f A) s = ExceptT.run (NonDetE.liftME f B) s :=
  run_bind_congr _ s h

/-- The kind of root a mapped frame names, without extension objects. -/
theorem kindBind_noExt {σ : State Z} (hn : NoExtObjects σ) {β : Type} (asid : Asid)
    (g : Option ExtRootKind → SEMonad Z β) :
    ExceptT.run ((NonDetE.liftE (extKindOfAsid asid) : SEMonad Z (Option ExtRootKind)) >>= g) σ =
      ExceptT.run (g none) σ :=
  ndE_liftE_bind _ _ σ none (extKindOfAsid_noExt hn asid)

/-! ### Arch decode -/

/-- l4v's arch decode, as FL4's dispatcher wraps it. -/
abbrev archSpecDecode (calling : Bool) (l : Fl4Label) (args : List Data) (xSlot : CapRef)
    (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) :
    SEMonad Z Fl4ArchInvocation :=
  NonDetE.liftME Fl4ArchInvocation.spec <|
    archDecodeInvocation (specLabelWord l) args xSlot cte cap extraCaps

/-- The extra caps are not extension caps. -/
def NoExtExcaps (excaps : List (Cap × CslotPtr)) : Prop := ∀ x ∈ excaps, ¬ IsExtCap x.1

/-- The first extra cap, when there is one, is not an extension cap. -/
theorem noExt_head {excaps : List (Cap × CslotPtr)} (h : NoExtExcaps excaps) (hl : excaps.length > 0) :
    ¬ IsExtCap (the excaps[0]?).1 := by
  cases excaps with
  | nil => exact absurd hl (by simp)
  | cons e es => exact h e (List.mem_cons_self ..)

/-- A cap that is not an extension cap is not `.archObjectCap (.ext _)`. -/
theorem noExt_ext {c : Cap} (h : ¬ IsExtCap c) : ∀ e, c ≠ .archObjectCap (.ext e) := by
  intro e he; subst he; exact h trivial

/-- **P3x, arch decode, the plain arms**: ASID control, SGI signal and SMC caps. -/
theorem fl4ArchDecodeInvocation_plain (calling : Bool) (l : Fl4Label) (args : List Data) (xSlot : CapRef)
    (cte : CslotPtr) (cap : ArchCap) (excaps : List (Cap × CslotPtr))
    (h : (match cap with | .asidControlCap => True | .sgiSignalCap _ _ => True | .smcCap _ => True | _ => False)) :
    fl4ArchDecodeInvocation (Z := Z) calling l args xSlot cte cap excaps =
      archSpecDecode calling l args xSlot cte cap excaps := by
  cases cap <;> first | exact absurd h not_false | rfl

/-- **P3x, arch decode, ASID pool caps** (no extension cap to assign). -/
theorem fl4ArchDecodeInvocation_asidPool (calling : Bool) (l : Fl4Label) (args : List Data)
    (xSlot : CapRef) (cte : CslotPtr) (p : ObjRef) (b : Asid) (excaps : List (Cap × CslotPtr))
    (hx : NoExtExcaps excaps) :
    fl4ArchDecodeInvocation (Z := Z) calling l args xSlot cte (.asidPoolCap p b) excaps =
      archSpecDecode calling l args xSlot cte (.asidPoolCap p b) excaps := by
  unfold fl4ArchDecodeInvocation
  cases excaps with
  | nil => rfl
  | cons e es =>
    obtain ⟨c, s⟩ := e
    have hc : ¬ IsExtCap c := hx _ (List.mem_cons_self ..)
    cases c <;> first | rfl | skip
    rename_i a
    cases a <;> first | rfl | exact absurd trivial hc

/-- **P3x, arch decode, VSpace root caps**: off the cache-maintenance labels (B4) it is l4v's. -/
theorem fl4ArchDecodeInvocation_vsRoot (calling : Bool) (l : Fl4Label) (args : List Data)
    (xSlot : CapRef) (cte : CslotPtr) (p : ObjRef) (m : Option (Asid × VSpaceRef))
    (excaps : List (Cap × CslotPtr)) (hl : isVSpaceFlushLabel (invocationType (specLabelWord l)) = false) :
    fl4ArchDecodeInvocation (Z := Z) calling l args xSlot cte (.pageTableCap p .vsRootPtT m) excaps =
      archSpecDecode calling l args xSlot cte (.pageTableCap p .vsRootPtT m) excaps := by
  unfold fl4ArchDecodeInvocation
  simp only [hl]
  rfl

/-- **P3x, arch decode, page table caps** (`ARMPageTableMap` / `ARMPageTableUnmap`): without extension
objects and extension caps, l4v's. -/
theorem fl4ArchDecodeInvocation_pt {σ : State Z} (hn : NoExtObjects σ) (calling : Bool) (l : Fl4Label)
    (args : List Data) (xSlot : CapRef) (cte : CslotPtr) (p : ObjRef) (m : Option (Asid × VSpaceRef))
    (excaps : List (Cap × CslotPtr)) (hx : NoExtExcaps excaps) :
    ExceptT.run (fl4ArchDecodeInvocation (Z := Z) calling l args xSlot cte (.pageTableCap p .normalPtT m) excaps) σ =
      ExceptT.run (archSpecDecode calling l args xSlot cte (.pageTableCap p .normalPtT m) excaps) σ := by
  unfold fl4ArchDecodeInvocation
  simp only []
  by_cases h1 : l = archL .armPageTableMap ∧ args.length > 1 ∧ excaps.length > 0
  · rw [if_pos h1]
    have hv := noExt_head hx h1.2.2
    generalize (the excaps[0]?).1 = vcap at hv
    cases vcap with
    | archObjectCap a => cases a <;> first | rfl | exact absurd trivial hv
    | _ => rfl
  · rw [if_neg h1]
    by_cases h2 : l = archL .armPageTableUnmap
    · rw [if_pos h2]
      cases m with
      | none => rfl
      | some am =>
        obtain ⟨asid, va⟩ := am
        simp only []
        rw [kindBind_noExt hn]
        all_goals rfl
    · rw [if_neg h2]
      all_goals rfl

/-- **P3x, arch decode, frame caps**: off the FL4-only labels (`ARMPageDeriveSubframe`,
`ARMPageTestAndClearAccessed`, X3) and the cache-maintenance labels (B4), l4v's. -/
theorem fl4ArchDecodeInvocation_frame {σ : State Z} (hn : NoExtObjects σ) (calling : Bool) (l : Fl4Label)
    (args : List Data) (xSlot : CapRef) (cte : CslotPtr) (p : ObjRef) (R : CapRights) (sz : VMPageSize)
    (dev : Bool) (m : Option (Asid × VSpaceRef)) (excaps : List (Cap × CslotPtr)) (hx : NoExtExcaps excaps)
    (h1 : l ≠ .ext .armPageDeriveSubframe) (h2 : l ≠ .ext .armPageTestAndClearAccessed)
    (h3 : isPageFlushLabel (invocationType (specLabelWord l)) = false) :
    ExceptT.run (fl4ArchDecodeInvocation (Z := Z) calling l args xSlot cte (.frameCap p R sz dev m) excaps) σ =
      ExceptT.run (archSpecDecode calling l args xSlot cte (.frameCap p R sz dev m) excaps) σ := by
  unfold fl4ArchDecodeInvocation
  simp only [if_neg h1, if_neg h2, h3, Bool.false_eq_true, if_false]
  by_cases h4 : l = archL .armPageMap ∧ args.length > 2 ∧ excaps.length > 0
  · rw [if_pos h4]
    have hv := noExt_head hx h4.2.2
    generalize (the excaps[0]?).1 = vcap at hv
    cases vcap with
    | archObjectCap a => cases a <;> first | rfl | exact absurd trivial hv
    | _ => rfl
  · rw [if_neg h4]
    by_cases h5 : l = archL .armPageUnmap
    · rw [if_pos h5]
      cases m with
      | none => rfl
      | some am =>
        obtain ⟨asid, va⟩ := am
        simp only []
        rw [kindBind_noExt hn]
        all_goals rfl
    · rw [if_neg h5]
      all_goals rfl

end

end

end Fl4SpecA64
