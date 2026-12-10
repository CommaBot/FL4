/-
P4 (DESIGN.md §9), confidentiality **W11-B0, AArch64: the closed three-label policy pair at `witSA`** (the Send witness world of the guest-exit tops).

`witSA` is `witISA` of `ConfEntryWitA` without the unmasked interrupt line: the same heap, CDT and ASID table, a different `machineState` (the
`irqMasks`). The policy `aagW` of `ConfEntryWitA` and its equivalences carry over unchanged, since neither `PasRefined` nor the heap-side
`StatesEquivFor` fields read `irqMasks` of the two (equal) machine states:

* `cews_refined`: `PasRefined aagW (witSA wNow m sl uw)` for every `m` (from `aagW_refined` by `PasRefined.of_sameHeap`).
* `cews_reads`, `cews_affects`: `ReadsEquiv aagW` and `AffectsEquiv aagW Lb3.mid` at the pair `witSA mt` / `witSA mt'`.
* `cews_ne`: the two spec states differ (the idle SC's budget).
* `cews_policy`: the above together.

No named premises. Nothing in `ConfEntryWitA` / `ConfEntryIrqA` is edited. New module.
-/
import Fl4ProofsA64.P4.ConfEntryWitA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4AcBase Fl4Spec Fl4SpecA64
open Classical

noncomputable section

variable {mt mt' sl : U64} {uw : U64 → U64}

/-- **The policy refines `witSA`** (its heap, CDT, IRQ nodes and ASID table are `witISA`'s). -/
theorem cews_refined (m : U64) : PasRefined aagW (witSA wNow m sl uw) :=
  PasRefined.of_sameHeap (σ := witISA m sl uw) (σ' := witSA wNow m sl uw) (aagW_refined m) rfl rfl rfl
    (fun s s' h => CdtEdgeOk.old (aagW_refined (sl := sl) (uw := uw) m) h rfl rfl)

theorem cews_khRel : KhRel (witSA wNow mt sl uw) (witSA wNow mt' sl uw) := witI_khRel (uw := uw)

theorem cews_reads : ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) where
  states := fun d hd => by
    have hne := wReadsA hd
    exact statesEq_of_kh (fun x hx => kh_eq_of_notHi (mt := mt) (mt' := mt') (sl := sl) (uw := uw) (by rw [hx]; exact hne))
      cews_khRel rfl rfl rfl rfl rfl rfl rfl rfl
  curThread := rfl
  curDomain := rfl
  schedulerAction := rfl
  irqState := rfl
  curTime := rfl
  consumedTime := rfl
  domainTime := rfl
  domSched := rfl
  curSc := fun _ => rfl
  workUnits := rfl
  timeState := rfl
  lastMachineTime := rfl
  irqMasks := rfl
  releaseQueue := rfl

theorem cews_affects : AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) := fun _ =>
  statesEq_of_kh (fun x hx => kh_eq_of_notHi (mt := mt) (mt' := mt') (sl := sl) (uw := uw) (fun e => mReads hx (by rw [e])))
    cews_khRel rfl rfl rfl rfl rfl rfl rfl rfl

/-- The two spec states differ in the idle SC's budget. -/
theorem cews_ne (h : mt ≠ mt') : witSA wNow mt sl uw ≠ witSA wNow mt' sl uw := fun e => by
  have h1 : (witSA wNow mt sl uw).kheap Fl4SpecA64.idleScPtr =
      some (.schedContext (idleScObjA wNow mt (specPtr (idleTA IB 0))) 0) := witISA_idleSc (uw := uw) mt
  have h2 : (witSA wNow mt' sl uw).kheap Fl4SpecA64.idleScPtr =
      some (.schedContext (idleScObjA wNow mt' (specPtr (idleTA IB 0))) 0) := witISA_idleSc (uw := uw) mt'
  rw [e, h2] at h1
  have h3 := (KernelObject.schedContext.inj (Option.some.inj h1)).1
  have h4 := congrArg (fun s : SchedContext => (s.scRefills.head?).map Refill.rAmount) h3
  have h5 : mt.bv = mt'.bv := by first | simpa [idleScObjA] using h4 | simpa [idleScObjA] using h4.symm
  exact h (by cases mt; cases mt'; simpa using h5)

/-- **The policy-level premises of the pair at `witSA`, closed.** -/
theorem cews_policy (h : mt ≠ mt') : witSA wNow mt sl uw ≠ witSA wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧
    PasRefined aagW (witSA wNow mt' sl uw) ∧ ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
    AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) :=
  ⟨cews_ne h, cews_refined _, cews_refined _, cews_reads, cews_affects⟩

end

end Fl4ProofsA64.P4
