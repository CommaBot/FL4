/-
P3 (AArch64): TCB slot replacement's post-delete object checks.
The frame comparison uses the shared Stage-3 cap projection. Rights and
mapping metadata can change while the underlying frame identity stays fixed.
-/
import Fl4ProofsA64.P3.TcbInvokeDispatchA
import Fl4ProofsA64.P3.CapRelA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Classical

private theorem frameIdentity_wordA (p q rights rights' a a' v v' : U64)
    (size size' : capability.FrameSize) (dev dev' mapped mapped' ept ept' : Bool) :
    objects.same_object_as (.Frame p size rights dev mapped ept a v)
        (.Frame q size' rights' dev' mapped' ept' a' v') =
      ok (decide (p = q ∧ size = size' ∧ dev = dev')) := by
  change (if p = q then (do
    let sameSize ← capability.FrameSize.Insts.CoreCmpPartialEqFrameSize.eq size size'
    if sameSize then ok (decide (dev = dev')) else ok false) else ok false) = _
  by_cases h : p = q
  · rw [if_pos h]
    cases size <;> cases size' <;>
      simp [capability.FrameSize.Insts.CoreCmpPartialEqFrameSize.eq, read_discriminant,
        capability.FrameSize.read_discriminant, h, bind_ok]
  · rw [if_neg h]
    simp [h]

/-- The common frame identity test applies to native and Stage-2 caps,
including a native source being rechecked through a Stage-2 mapping. -/
theorem tcbFrameObject_eqA (p q rights rights' a a' v v' : U64)
    (size size' : capability.FrameSize) (dev dev' mapped mapped' ept ept' : Bool) :
    objects.same_object_as (.Frame p size rights dev mapped ept a v)
        (.Frame q size' rights' dev' mapped' ept' a' v') =
      ok (decide (fl4TcbSameObject (absCapA (.Frame p size rights dev mapped ept a v))
        (absCapA (.Frame q size' rights' dev' mapped' ept' a' v')))) := by
  rw [frameIdentity_wordA]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  have hp : specPtr p = specPtr q ↔ p = q := ⟨specPtr_inj, congrArg specPtr⟩
  cases ept <;> cases ept' <;> cases size <;> cases size' <;>
    simp [fl4TcbSameObject, fl4TcbFrame, absCapA, absFrameE, frameSizeOfA, ArchCap.isFrameCap,
      ArchCap.acapObj, ArchCap.acapRights, ArchCap.acapFsize, ExtArchCap.objRef, archCapIsDevice, hp]

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A}

theorem tcbStillValid_nullA (s : S) (target slot src : U64) (newCap : capability.Cap)
    (hsrc : obj.Slot.is_null src = ok true) :
    tcb.still_valid st s target slot newCap src = ok false := by
  simp only [tcb.still_valid, hsrc, bind_ok, ite_true]

/-- The invoked Thread cap is read only after the live source passes its
object check. These reads take the state after deletion. -/
theorem tcbStillValid_liveA (s : S) (target slot src : U64) (newCap live : capability.Cap)
    (hsrc : obj.Slot.is_null src = ok false) (hcap : obj.Slot.cap st src s = ok live) :
    tcb.still_valid st s target slot newCap src = (do
      let good ← objects.same_object_as newCap live
      if good then
        let invoked ← obj.Slot.cap st slot s
        objects.same_object_as (.Thread target) invoked
      else ok false) := by
  simp only [tcb.still_valid, hsrc, bind_ok, Bool.false_eq_true, ite_false, hcap]

/-- Successful full deletion is sequenced before source/invoked-cap checks
and before insertion, even when the existing cap is null. -/
theorem tcbInstallCap_afterDeleteA {s s1 : S} {a a1 : A}
    (target slot index src root : U64) (newCap : capability.Cap)
    (hroot : obj.Tcb.slot target index = ok root)
    (hdel : cdt.delete st ar s a root true = ok (.Ok (), s1, a1)) :
    tcb.install_tcb_cap st ar s a target slot index newCap src = (do
      let nullCap ← capability.Cap.is_null newCap
      if nullCap then ok (.Ok (), s1, a1)
      else do
        let same ← tcb.still_valid st s1 target slot newCap src
        if same then
          let s2 ← cdt.insert st s1 newCap src root
          ok (.Ok (), s2, a1)
        else ok (.Ok (), s1, a1)) := by
  unfold tcb.install_tcb_cap
  have hb : core.result.Result.Insts.CoreOpsTry.branch (.Ok () : core.result.Result Unit error.Exc) =
      ok (.Continue ()) := rfl
  simp only [hroot, bind_ok, hdel, hb, uncurry_apply_pair]

end
end Fl4ProofsA64.P3
