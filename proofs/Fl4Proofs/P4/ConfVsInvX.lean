/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, `archPerformInvocation`** (l4v `arch_perform_invocation_reads_respects`).

The dispatcher over the x86_64 invocations, from the per-invocation theorems of `ConfVsMapX`, `ConfVsUnmapAX`, `ConfVsUnmapBX`,
`ConfAsidPoolX`, `ConfAsidCtlX` and `ConfIoCtlX`. `MapOk`/`MapOkA` (the mapped ASID is the subject's) are derived from `PasRefined`
and the invoked cap being held in a slot of the subject (`UnmapHeld`); the user PML4 index of the mapped address is not a policy fact and
stays a premise. The premises per invocation are `ArchConfOk`.
Not covered: `invokeIOPort` (port IN/OUT) is `False` in `ArchConfOk` ([S], left to X-C3), so the theorem says nothing about it.
Premises: `PasRefined`, `RootAlignedA`, `VsAligned` on the first run, [P] `X86HwP`. No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfVsMapX
import Fl4Proofs.P4.ConfVsUnmapBX
import Fl4Proofs.P4.ConfAsidCtlX
import Fl4Proofs.P4.ConfIoCtlX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- An ASID named by a cap held in a slot of the subject is the subject's. -/
theorem asid_of_slot {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {sl : CslotPtr} {ac : ArchCap} {a : Asid}
    (h : capsOfState σ sl = some (.archObjectCap ac)) (ho : aag.objAbs sl.1 = aag.subject) (ha : a ∈ acapAsid ac) :
    aag.asidAbs a = aag.subject := by
  have := (CapPolicyOk.of_slot hp h).asid ac a rfl ha
  rw [ho] at this
  exact (hp.wf.1 _ this).symm

/-- What an unmap invocation knows of its cap: `ac` is held in `sl`, a slot of the subject, and its mapped address has a user PML4 index. -/
structure UnmapHeld (aag : PASX L) (σ : State DetExt) (sl : CslotPtr) (ac : ArchCap) (mapped : Option (Asid × VSpaceRef)) :
    Prop where
  held : capsOfState σ sl = some (.archObjectCap ac)
  own : aag.objAbs sl.1 = aag.subject
  user : ∀ a v, mapped = some (a, v) → UserPml4 (ucast 9 (getPml4Index v))

theorem UnmapHeld.canRead {aag : PASX L} {σ : State DetExt} {sl : CslotPtr} {ac : ArchCap} {m : Option (Asid × VSpaceRef)}
    (h : UnmapHeld aag σ sl ac m) : aag.canRead sl.1 := by
  show SubjectReads aag.policy aag.subject (aag.objAbs sl.1)
  rw [h.own]
  exact .lrefl

theorem UnmapHeld.mapOkA {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {sl : CslotPtr} {ac : ArchCap}
    {m : Option (Asid × VSpaceRef)} (h : UnmapHeld aag σ sl ac m) (hm : ∀ a v, m = some (a, v) → a ∈ acapAsid ac) :
    MapOkA aag m :=
  fun a v e => ⟨asid_of_slot hp h.held h.own (hm a v e), h.user a v e⟩

/-- The mapped address of a page cap. -/
def pageMapped : ArchCap → Option (Asid × VSpaceRef)
  | .pageCap _ _ _ _ _ m => m
  | _ => none

theorem UnmapHeld.mapOk {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {sl : CslotPtr} {cap : ArchCap}
    (h : UnmapHeld aag σ sl cap (pageMapped cap)) : MapOk aag cap := by
  intro d b R mt sz a v e
  subst e
  exact ⟨asid_of_slot hp h.held h.own ⟨v, rfl⟩, h.user a v rfl⟩

/-- Premises of the page table / page directory / PDPT unmap arms; a cap of another kind makes the invocation fail. -/
def PtUnmapOk (aag : PASX L) (σ : State DetExt) (cap : Cap) (ct : CslotPtr) : Prop :=
  match cap with
  | .archObjectCap (.pageTableCap p m) => UnmapHeld aag σ ct (.pageTableCap p m) m ∧ aag.canRead p
  | _ => True

def PdUnmapOk (aag : PASX L) (σ : State DetExt) (cap : Cap) (ct : CslotPtr) : Prop :=
  match cap with
  | .archObjectCap (.pageDirectoryCap p m) => UnmapHeld aag σ ct (.pageDirectoryCap p m) m
  | _ => True

def PdptUnmapOk (aag : PASX L) (σ : State DetExt) (cap : Cap) (ct : CslotPtr) : Prop :=
  match cap with
  | .archObjectCap (.pdPointerTableCap p m) => UnmapHeld aag σ ct (.pdPointerTableCap p m) m
  | _ => True

/-- Premises of each invocation (l4v `authorised_for_globals`/`arch_perform_invocation` preconditions); `s` is the first run's state,
`t` the second's (only `CdtLab` is asked of it). -/
def ArchConfOk (aag : PASX L) (s t : State DetExt) : ArchInvocation → Prop
  | .invokePageTable (.pageTableMap _ ct _ _ _) => aag.canRead ct.1
  | .invokePageTable (.pageTableUnmap cap ct) => PtUnmapOk aag s cap ct
  | .invokePageDirectory (.pageDirectoryMap _ ct _ _ _) => aag.canRead ct.1
  | .invokePageDirectory (.pageDirectoryUnmap cap ct) => PdUnmapOk aag s cap ct
  | .invokePDPT (.pdptMap _ ct _ _ _) => aag.canRead ct.1
  | .invokePDPT (.pdptUnmap cap ct) => PdptUnmapOk aag s cap ct
  | .invokePage (.pageMap _ ct _ _) => aag.canRead ct.1
  | .invokePage (.pageUnmap cap ct) => UnmapHeld aag s ct cap (pageMapped cap)
  | .invokePage (.pageGetAddr _) => True
  | .invokeASIDControl (.makePool frame slot parent _) => aag.canRead parent.1 ∧ aag.canRead slot.1 ∧ aag.canRead frame ∧
      aag.objAbs parent.1 = aag.objAbs slot.1 ∧ CdtLab aag s ∧ CdtLab aag t
  | .invokeASIDPool (.assign _ _ ct) => aag.canRead ct.1
  | .invokeIOPort _ => False
  | .invokeIOPortControl (.ioPortControlInvocation _ _ dest ctrl) => aag.canRead ctrl.1 ∧ aag.canRead dest.1 ∧
      aag.objAbs ctrl.1 = aag.objAbs dest.1 ∧ CdtLab aag s ∧ CdtLab aag t

theorem noReturn_rr {aag : PASX L} {l : L} {s t : State DetExt} {m : SMonad DetExt Unit} (h : ERun aag l m s t) :
    ERun aag l (archNoReturn m : SMonad DetExt (List Data)) s t :=
  rr_bind h fun _ _ _ _ _ hI hA => pureRR hI hA _

theorem fail_rr {α : Type} {aag : PASX L} {l : L} {s t : State DetExt} : ERun aag l (NonDet.fail : SMonad DetExt α) s t :=
  fun _ hx => absurd hx (fun h => h)

section
variable [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
  (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
include hp hra hal hI hA

theorem ptInv_unmap_rr {cap : Cap} {ct : CslotPtr} (h : PtUnmapOk aag s cap ct) :
    ERun aag l (performPageTableInvocation (.pageTableUnmap cap ct) : SMonad DetExt Unit) s t := by
  cases cap with
  | archObjectCap ac =>
    cases ac with
    | pageTableCap p m =>
      obtain ⟨hu, hpt⟩ := h
      exact ptUnmap_rr hp hra hal hI hA p m hu.canRead (hu.mapOkA hp fun _ v e => ⟨v, e⟩) hpt
    | _ => exact fail_rr
  | _ => exact fail_rr

theorem pdInv_unmap_rr {cap : Cap} {ct : CslotPtr} (h : PdUnmapOk aag s cap ct) :
    ERun aag l (performPageDirectoryInvocation (.pageDirectoryUnmap cap ct) : SMonad DetExt Unit) s t := by
  cases cap with
  | archObjectCap ac =>
    cases ac with
    | pageDirectoryCap p m =>
      have hu : UnmapHeld aag s ct (.pageDirectoryCap p m) m := h
      exact pdUnmap_rr hp hra hal hI hA p m hu.canRead (hu.mapOkA hp fun _ v e => ⟨v, e⟩)
    | _ => exact fail_rr
  | _ => exact fail_rr

theorem pdptInv_unmap_rr {cap : Cap} {ct : CslotPtr} (h : PdptUnmapOk aag s cap ct) :
    ERun aag l (performPdptInvocation (.pdptUnmap cap ct) : SMonad DetExt Unit) s t := by
  cases cap with
  | archObjectCap ac =>
    cases ac with
    | pdPointerTableCap p m =>
      have hu : UnmapHeld aag s ct (.pdPointerTableCap p m) m := h
      exact pdptUnmap_rr hp hra hI hA p m hu.canRead (hu.mapOkA hp fun _ v e => ⟨v, e⟩)
    | _ => exact fail_rr
  | _ => exact fail_rr

/-- **`arch_perform_invocation_reads_respects`** (every invocation but port IN/OUT). -/
theorem archPerform_rr (i : ArchInvocation) (h : ArchConfOk aag s t i) :
    ERun aag l (archPerformInvocation i : PMonad DetExt (List Data)) s t := by
  unfold archPerformInvocation
  refine liftE_rr ?_
  cases i with
  | invokePageTable o =>
    refine noReturn_rr ?_
    cases o with
    | pageTableMap cap ct pde slot vs => exact pageTableMap_rr hI hA cap pde slot vs h
    | pageTableUnmap cap ct => exact ptInv_unmap_rr hp hra hal hI hA h
  | invokePageDirectory o =>
    refine noReturn_rr ?_
    cases o with
    | pageDirectoryMap cap ct e slot vs => exact pageDirectoryMap_rr hI hA cap e slot vs h
    | pageDirectoryUnmap cap ct => exact pdInv_unmap_rr hp hra hal hI hA h
  | invokePDPT o =>
    refine noReturn_rr ?_
    cases o with
    | pdptMap cap ct e slot vs => exact pdptMap_rr hI hA cap e slot vs h
    | pdptUnmap cap ct => exact pdptInv_unmap_rr hp hra hal hI hA h
  | invokePage o =>
    cases o with
    | pageMap cap ct entries vs => exact pageMap_rr hI hA cap entries vs h
    | pageUnmap cap ct =>
      have hu : UnmapHeld aag s ct cap (pageMapped cap) := h
      exact pageUnmap_rr hp hra hal hI hA cap hu.canRead (hu.mapOk hp)
    | pageGetAddr ptr => exact pureRR hI hA _
  | invokeASIDControl o =>
    cases o with
    | makePool frame slot parent base =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact noReturn_rr (asidControl_rr hI hA frame base h1 h2 h3 h4 h5 h6)
  | invokeASIDPool o =>
    cases o with
    | assign asid pool ct => exact noReturn_rr (asidPool_rr hI hA asid pool h)
  | invokeIOPort o => exact h.elim
  | invokeIOPortControl o =>
    cases o with
    | ioPortControlInvocation f lst dest ctrl =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact noReturn_rr (ioportControl_rr hI hA f lst h1 h2 h3 h4 h5)

end

end

end Fl4Proofs.P4
