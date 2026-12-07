/-
P4 (DESIGN.md §9), FinInv, AArch64: **`SchedKeepK` from S1's charge frames** (`IsFC`, `P4/AcSched*`): a charge frame
changes only scheduling contexts' accounting, so it keeps the objects and caps `K` reads. `finaliseCap_K`: the arm
preservation with no interface left.
-/
import Fl4ProofsA64.P4.AcFinInvArms
import Fl4ProofsA64.P4.AcSignal1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

theorem KS.of_frameC {α : Type} {m : SMonad Unit α} (h : FCOp m) : KS m := fun σ x hx => by
  have f := h σ x hx
  have same : ∀ q (o : KernelObject), (∀ s n, o ≠ .schedContext s n) →
      (x.2.kheap q = some o ↔ σ.kheap q = some o) := fun q o ho => by
    have ns : ¬ IsSc o := fun ⟨s, n, e⟩ => ho s n e
    exact ⟨fun hk => f.back hk ns, fun hk => f.fwd hk ns⟩
  have ra : RootAlignedA σ → RootAlignedA x.2 := RootAlignedA.of_diff (fun q => by
    rcases f.kheap q with e | ⟨sc, n, sc', a, b, -⟩
    · exact Or.inl e
    · exact Or.inr ⟨_, _, a, b, by simp [IsVsObj], by simp [IsVsObj]⟩) (by rw [f.arch])
  refine ⟨{ ra := ra, ep := fun q y => same q _ (by simp), ntfn := fun q y => same q _ (by simp)
            reply := fun q y => same q _ (by simp), tcb := fun t y hy => ⟨y, (same t _ (by simp)).2 hy, rfl, rfl⟩ },
    fun c => ?_⟩
  have slot : ∀ sl : CslotPtr, (HolderOkA x.2 sl.1 ∧ capsOfState x.2 sl = some c) ↔
      (HolderOkA σ sl.1 ∧ capsOfState σ sl = some c) := by
    intro sl
    rcases f.kheap sl.1 with e | ⟨sc, n, sc', a, b, -⟩
    · unfold HolderOkA capsOfState
      rw [e]
    · unfold capsOfState
      rw [a, b]
      exact ⟨fun h => by simp [capOf] at h, fun h => by simp [capOf] at h⟩
  exact ⟨fun ⟨sl, h⟩ => ⟨sl, (slot sl).1 h⟩, fun ⟨sl, h⟩ => ⟨sl, (slot sl).2 h⟩⟩

instance (o : Option ObjRef) (a b : Option Bool) : IsFC (ifCondRefillUnblockCheck o a b : SMonad Unit Unit) := by
  unfold ifCondRefillUnblockCheck NonDet.maybeM
  cases o <;> infer_instance

/-- **`SchedKeepK` holds.** -/
theorem schedKeepK : SchedKeepK where
  switch t := KS.of_frameC (inferInstance : IsFC (possibleSwitchTo (Z := Unit) t)).fc
  resched := KS.of_frameC (inferInstance : IsFC (rescheduleRequired (Z := Unit))).fc
  unblock o := KS.of_frameC (inferInstance : IsFC (ifCondRefillUnblockCheck (Z := Unit) o (some false) (some true))).fc

/-- `vcpuArm_fin`'s `hW`. -/
theorem finK_frame (σ : State Unit) (h : FinK σ) : FrameNoWrapA σ := h.frame

/-- **Every `finaliseCap` arm keeps `K`** (`AcFinInvArms.fl4FinaliseCap_K`, interface discharged). -/
theorem finaliseCap_K {σ : State Unit} (h : FinK σ) {cap : Cap} {slot : CslotPtr}
    (hh : HolderOkA σ slot.1) (hc : capsOfState σ slot = some cap)
    (harch : ∀ a, cap = .archObjectCap a → ∃ v, a = .vcpuCap v) {final : Bool} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (fl4FinaliseCap cap final σ).1) : FinK x.2 :=
  fl4FinaliseCap_K schedKeepK h hh hc harch hx

end

end Fl4ProofsA64.P4
