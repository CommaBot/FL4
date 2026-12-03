import Fl4Proofs.P3.VmHiErr
import Fl4Proofs.P3.VmPerfRvm

/-!
P3 (line mmuAD, Stage 3, 3.3 oracle): **no thread becomes `runningVM` in the extended invocation handler**
(`rvmSub_hiVF`): every outcome `y` (ok or error) of `fl4HandleInvocationVF onCore remoteCur rep …` from `σ` has
`RvmSub σ y.2`. Spec only; the sibling of P3/VmHiErr's `hiVF_err_nrvm`, over the `OI` family (`oi_fl4DecodeInvocationV`
for the extended decoder, `oi_fl4PerformInvocationVF`, then `hiG`'s shell). The oracle at a preempted outcome is
`JAtZB.vmOrcAcross` of this fact (P3/VmEntryS3Oracle).

No named premise. New file.
-/
open Classical

namespace Fl4Proofs.P3.SInvAll
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.Vs

noncomputable section

set_option maxHeartbeats 2000000

variable {N : OIx}

theorem oi_getEptV (p : ObjRef) : OIK N (getEpt (Z := Unit) p) := ik_of_keepSt (keepSt_getEpt p) _
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_getEptV _)

theorem oi_findGuestRootV (asid : Asid) : OIKE N (findGuestRoot (Z := Unit) asid) :=
  ik_of_keepSt (keepSt_findGuestRoot asid) _
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_findGuestRootV _)

theorem oi_guestLookupSlotV (root : ObjRef) (gpa : Word) (level : Nat) :
    OIKE N (guestLookupSlot (Z := Unit) root gpa level) :=
  ik_of_keepSt (keepSt_guestLookupSlot root gpa level) _
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_guestLookupSlotV _ _ _)

theorem oi_decodeVcpuInvocationV (label : Data) (args : List Data) (v : ObjRef) (ex : List (Cap × CslotPtr)) :
    OIKE N (decodeVcpuInvocation (Z := Unit) label args v ex) := by
  unfold decodeVcpuInvocation; orv_auto

theorem oi_decodeEptInvocationV (label : Data) (args : List Data) (slot : CslotPtr) (c : ArchCap)
    (ex : List (Cap × CslotPtr)) : OIKE N (decodeEptInvocation (Z := Unit) label args slot c ex) := by
  unfold decodeEptInvocation eptCapRoot guestSlot; orv_auto

theorem oi_decodePageMapEptV (args : List Data) (slot : CslotPtr) (c : ArchCap) (ex : List (Cap × CslotPtr)) :
    OIKE N (decodePageMapEpt (Z := Unit) args slot c ex) := by
  unfold decodePageMapEpt eptCapRoot guestSlot; orv_auto

theorem oi_decodeEptAsidPoolAssignV (p : ObjRef) (b : Asid) (x : CslotPtr) :
    OIKE N (decodeEptAsidPoolAssign (Z := Unit) p b x) := by
  unfold decodeEptAsidPoolAssign; orv_auto

theorem oi_decodeSetEptRootV (t : ObjRef) (ex : List (Cap × CslotPtr)) :
    OIKE N (decodeSetEptRoot (Z := Unit) t ex) := by
  unfold decodeSetEptRoot; orv_auto

/-- **The extended decode keeps `OIS`** (as `ct_fl4DecodeInvocationV` keeps the current thread). -/
theorem oi_fl4DecodeInvocationV (fp : Bool) (label : Data) (args : List Data) (ci : CapRef) (slot : CslotPtr)
    (cap : Cap) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) :
    OIKE N (fl4DecodeInvocationV (Z := Unit) fp label args ci slot cap ex buf) := by
  have hb : OIKE N (NonDetE.liftME Fl4InvocationV.base
      (fl4DecodeInvocation (Z := Unit) fp label args ci slot cap ex buf)) :=
    ike_liftME _ (oi_fl4DecodeInvocation _ _ _ _ _ _ _ _)
  unfold fl4DecodeInvocationV
  split
  · exact ike_liftME _ (oi_decodeVcpuInvocationV _ _ _ _)
  · exact ike_liftME _ (oi_decodeEptInvocationV _ _ _ _ _)
  · split
    · exact ike_liftME _ (oi_decodePageMapEptV _ _ _ _)
    · split
      · exact ike_throw _
      · split
        · exact ike_returnOk _
        · exact hb
  · split
    · exact ike_liftME _ (oi_decodeEptAsidPoolAssignV _ _ _)
    · exact hb
  · split
    · exact ike_liftME _ (oi_decodeSetEptRootV _ _)
    · exact hb
  · split
    · exact ike_throw _
    · exact hb
  · exact hb


/-- `hiG` keeps `OIS` for a decoder and a dispatcher that do. -/
theorem oi_hiG {ι : Type}
    {dec : Bool → Data → List Data → CapRef → CslotPtr → Cap → List (Cap × CslotPtr) → Option ObjRef →
      SEMonad Unit ι}
    {perf : Bool → Bool → Bool → ι → PMonad Unit (List Data)}
    (hdec : ∀ fp l args cptr sl cap ex buf, OIKE N (dec fp l args cptr sl cap ex buf))
    (hperf : ∀ blk call don inv, OIKE N (perf blk call don inv))
    (rep calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    OIKE N (hiG (Z := Unit) dec perf rep calling blocking canDonate firstPhase cptr) := by
  unfold hiG; orv_auto
  all_goals first | exact hdec _ _ _ _ _ _ _ _ | exact hperf _ _ _ _

/-- **The extended invocation handler keeps `OIS`** at any `N`. -/
theorem oi_fl4HandleInvocationVF (onCore remoteCur : ObjRef → Bool) (rep calling blocking canDonate firstPhase : Bool)
    (cptr : CapRef) :
    OIKE N (fl4HandleInvocationVF (Z := Unit) onCore remoteCur rep calling blocking canDonate firstPhase cptr) := by
  rw [fl4HandleInvocationVF_hiG]
  exact oi_hiG (fun _ _ _ _ _ _ _ _ => oi_fl4DecodeInvocationV _ _ _ _ _ _ _ _)
    (fun _ _ _ _ => oi_fl4PerformInvocationVF onCore remoteCur _ _ _ _) rep calling blocking canDonate firstPhase cptr

end

end Fl4Proofs.P3.SInvAll

namespace Fl4Proofs.P3
open Fl4Spec

/-- **No thread becomes `runningVM` in the extended invocation handler** (module docstring). -/
theorem rvmSub_hiVF (onCore remoteCur : ObjRef → Bool) (rep calling blocking canDonate firstPhase : Bool)
    (cptr : CapRef) (σ : State Unit) (y : Except Unit Unit × State Unit)
    (hy : y ∈ ((fl4HandleInvocationVF (Z := Unit) onCore remoteCur rep calling blocking canDonate firstPhase
      cptr).run σ).1) : RvmSub σ y.2 :=
  SInvAll.oi_fl4HandleInvocationVF
    (N := ⟨.runningVM, fun o => ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM, Or.inr rfl⟩)
    onCore remoteCur rep calling blocking canDonate firstPhase cptr σ (fun _ x hp hs => ⟨x, hp, hs⟩) y hy

end Fl4Proofs.P3
