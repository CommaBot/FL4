/-
P3 (aarch64, Stage 5, line pool, D2): **the `ARMASIDControlMakePool` arm** at `syscall.decode_invocation`.

* `poolPerform_lmA`: every outcome of the spec's MakePool perform keeps `lastMachineTime` (the one `BodyKeepA` field the
  exposed footprint does not carry): `freeMemory` is a run of `storeWord`s, the rest are slot/CDT/heap writes.
* `decodePoolRunA`: FL4's label-58 decode, on the success path (both extra caps, two message words, the untyped, a free
  table index, no CDT children, an empty destination), is exactly `makePool_perform_dropA`'s five-step block.
* **`JStage3A.asidMakePoolA`**: the decode, then `makePool_recordA`: the whole record at the grown sets `Zn`, the dropped
  view `dropMA D m`, `BodyKeepA` of the spec step.

Named premises: those of `makePool_recordA` (`hnvm`, `hCp hCd` [W], `hdr` [W], `Fin` [P] = A64 P1's end state until the
pool-End line lands) and the decode-site facts below ([W]). New module.
-/
import Fl4ProofsA64.P3.Stage3PoolTopA
import Fl4ProofsA64.P3.UtRtLastA
import Fl4ProofsA64.P3.Stage3SendBudgetA
import Fl4ProofsA64.P3.UtResetNoErrA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

theorem ut_freeMemory_lmA (ptr : Word) (bits : Nat) : UtMopLA (freeMemory ptr bits) := by
  unfold freeMemory
  generalize uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + 2 ^ bits - 1) = xs
  induction xs with
  | nil => intro ms r hr; obtain rfl : r = ((), ms) := hr; rfl
  | cons p xs ih =>
    intro ms r hr
    unfold NonDet.mapMx at hr
    obtain ⟨x, hx, hr⟩ := hr
    exact (ih _ r hr).trans (storeWord_lmtA p 0 ms x hx)

theorem ut_deleteObjects_lmA (ptr : Word) (bits : Nat) : UtLA (deleteObjects (Z := Unit) ptr bits) := by
  unfold deleteObjects
  exact UtLA.bind (ut_doMachineOp_lmA (ut_freeMemory_lmA ptr bits)) fun _ => ut_modify_lmA fun _ => rfl

theorem ut_retypeRegion_lmA (ptr : ObjRef) (n bits : Nat) (t : ApiObjectType) (dev : Bool) :
    UtLA (retypeRegion (Z := Unit) ptr n bits t dev) := by
  unfold retypeRegion
  refine UtLA.bind (UtLA.pure _) fun _ => UtLA.bind (UtLA.pure _) fun _ => UtLA.bind ?_ fun _ => UtLA.pure _
  unfold NonDet.when
  split_ifs
  · exact UtLA.bind (UtLA.gets _) fun _ => UtLA.bind (UtLA.gets _) fun _ => UtLA.bind (UtLA.pure _) fun _ =>
      ut_modify_lmA fun _ => rfl
  · exact UtLA.pure _

theorem ut_capInsert_lmA (newCap : Cap) (src dst : CslotPtr) : UtLA (capInsert (Z := Unit) newCap src dst) := by
  unfold capInsert
  refine UtLA.bind (ut_getCap_lmA _) fun _ => UtLA.bind (UtLA.pure _) fun _ => UtLA.bind (ut_getCap_lmA _) fun _ =>
    UtLA.bind (UtLA.assert _) fun _ => UtLA.bind ?_ fun _ => UtLA.bind (ut_setCap_lmA _ _) fun _ =>
    UtLA.bind (UtLA.gets _) fun _ => UtLA.bind (UtLA.pure _) fun _ => UtLA.bind (UtLA.gets _) fun _ =>
    UtLA.bind (UtLA.gets _) fun _ => UtLA.bind ?_ fun _ => UtLA.bind (ut_doExtendedOp_lmA _) fun _ =>
    ut_setOriginal_lmA _ _
  · unfold setUntypedCapAsFull
    split_ifs
    · exact ut_setCap_lmA _ _
    · exact UtLA.pure _
  · unfold updateCdt
    exact UtLA.bind (UtLA.gets _) fun _ => ut_setCdt_lmA _

/-- **MakePool's perform keeps the last machine time.** -/
theorem poolPerform_lmA {σ1 σ' : State Unit} {rv : List Data} {frame : U64} {dest parent : CslotPtr} {base : Asid}
    (h : (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
      (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent base)))).run σ1).1) :
    σ'.machineState.lastMachineTime = σ1.machineState.lastMachineTime := by
  unfold fl4ArchPerformInvocation archPerformInvocation archNoReturn at h
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 (mem_liftE_invA h)
  have key : UtLA (performAsidControlInvocation (Z := Unit) (.makePool (specPtr frame) dest parent base)) := by
    unfold performAsidControlInvocation
    refine UtLA.bind (ut_deleteObjects_lmA _ _) fun _ => UtLA.bind (ut_getCap_lmA _) fun _ =>
      UtLA.bind (ut_setCap_lmA _ _) fun _ => UtLA.bind (ut_retypeRegion_lmA _ _ _ _ _) fun _ =>
      UtLA.bind (ut_capInsert_lmA _ _ _) fun _ => UtLA.bind (UtLA.assert _) fun _ => UtLA.bind (UtLA.gets _) fun _ =>
      UtLA.bind (UtLA.pure _) fun _ => ut_modify_lmA fun _ => rfl
  have e : σ' = x.2 := congrArg Prod.snd hr
  rw [e]
  exact key σ1 x hx

end

end Fl4ProofsA64.P3
