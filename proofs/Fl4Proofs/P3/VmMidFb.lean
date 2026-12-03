/-
P3 (line mmuAD, Stage 3, `VMidF` producer; spec only): **the extended dispatcher's frame batch from the leaves of one
entry.** `ik_performFrameBatchVF_w` is SpecFbX's `ik_performFrameBatchW` for `performFrameBatchVF` (P3/VmFinFbV's
`ik_performFrameBatchXV` / `ik_fbEntryXV_of`): the finaliser of a DELETE is `finaliseCapVF` of a frame cap, which is
`arch_finalise_cap` or the guest unmap of an EPT-mapped frame (`ik_finaliseCapVF_page`).

No named premise. New file.
-/
import Fl4Proofs.P3.VmFinFbV
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv

noncomputable section

variable {P : State Unit → Prop}

theorem ik_finaliseCapVF_page (dev : Bool) (p : ObjRef) (R : CapRights) (mt : VMMapType) (sz : VMPageSize)
    (m : Option (Asid × VSpaceRef)) (fin : Bool)
    (haf : ∀ a b, IK P (archFinaliseCap (Z := Unit) a b))
    (hg : ∀ a gpa p' l t, IK P (guestUnmap (Z := Unit) a gpa p' l t)) :
    IK P (finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) fin) := by
  cases mt <;> rcases m with _ | ⟨a, gpa⟩ <;> first
    | exact haf _ _
    | (unfold finaliseCapVF; exact ik_bind (ik_when _ (hg _ _ _ _ _)) fun _ => ik_pure _)

/-- **`IK P` of the extended frame batch** from the leaves of the writes of one entry and of the final flush. -/
theorem ik_performFrameBatchVF_w (b : Fl4FrameBatchInvocation)
    (hci : ∀ c src dest, IsFrameCap c → IK P (capInsert (Z := Unit) c src dest))
    (hpp : ∀ pi, IK P (performPageInvocation (Z := Unit) pi))
    (haf : ∀ a b, IK P (archFinaliseCap (Z := Unit) a b))
    (hg : ∀ a gpa p' l t, IK P (guestUnmap (Z := Unit) a gpa p' l t))
    (hes : ∀ sl, IK P (emptySlot (Z := Unit) sl .nullCap))
    (hun : ∀ sz vs va p, IK P (unmapPageUnflushed (Z := Unit) sz vs va p))
    (hset : ∀ c sl, IsFrameCap c → IK P (setCap (Z := Unit) c sl))
    (hf : IK P (flushAll (Z := Unit) b.vspace b.asid)) :
    IK P (performFrameBatchVF b) := by
  refine ik_performFrameBatchXV (fun w => ?_) hf
  refine ik_fbEntryXV_of b w fbx_lookupTargetSlot fbx_lookupSourceSlot fbx_ensureEmpty fbx_deriveCap
    (fun s c src dest _ hs hc _ _ _ _ _ => hci c src dest hc s hs) (fun sl v => ?_) (fun sl => ?_)
    (fun sl => ?_) hun
    (fun s dev p R _ sz _ sl hs _ => hset (.archObjectCap (.pageCap dev p R .vmNoMap sz none)) sl trivial s hs)
  · unfold fbMap
    refine ike_bind (ike_liftE (fbx_ik_getCap _)) fun c => ?_
    split
    · refine ike_bind (ike_whenE _ (ike_throw _)) fun _ => ike_bind (fbx_decodePageInvocation _ _ _ _ _) fun iv => ?_
      split
      · exact ike_bind (ike_liftE (hpp _)) fun _ => ike_returnOk _
      · exact ike_liftE ik_fail
    · exact ike_throw _
  · unfold fbDelX
    refine ike_liftE (ik_bind (fbx_ik_getCap _) fun c => ?_)
    split
    · exact ik_bind (fbx_isFinalCap _) fun _ => ik_bind (haf _ _) fun _ => hes _
    · exact ik_fail
  · unfold fbDelXV
    refine ike_liftE (ik_bind (fbx_ik_getCap _) fun c => ?_)
    split
    · exact ik_bind (fbx_isFinalCap _) fun _ => ik_bind (ik_finaliseCapVF_page _ _ _ _ _ _ _ haf hg) fun _ => hes _
    · exact ik_fail

end

end Fl4Proofs.P3.SInvU
