import Fl4Proofs.P3.VirtF13
import Fl4Proofs.P3.SpecFbKeepDel
import Fl4Proofs.P3.VmDelFinSpec
import Fl4Proofs.P3.VsRel
import Fl4Proofs.P3.DelSpec

/-!
Native and VM FrameBatch DELETE agree on reached mapped EPT frames
whose native and guest unmaps both return the unchanged state.
This side result does not constrain the VM refinement.
-/

namespace Fl4Proofs.P3
open Classical Fl4Spec SInv SInvU VirtR7b VirtR7d VirtF13 Vs

noncomputable section

/-- At a mapped EPT cap, both finalisers' unmaps succeed without writing. -/
def FbEptDeleteNoop (sl : CslotPtr) (s : State Unit) : Prop :=
  ∀ dev p R sz asid gpa,
    SInvU.capAt s sl = some (.archObjectCap (.pageCap dev p R .vmEptMap sz (some (asid, gpa)))) →
    unmapPage (Z := Unit) sz asid gpa p s = ({((), s)}, False) ∧
      NonDet.when (asid ≠ 0) (guestUnmap (Z := Unit) asid gpa p (pageBitsForSize sz) false) s =
        ({((), s)}, False)

/-- Every DELETE call in the native run has the no-op property. Errors
stop the batch, so only successful entries contribute to the tail. -/
def FbEptDeleteSafe (b : Fl4FrameBatchInvocation) :
    List (Data × Data × Data) → State Unit → Prop
  | [], _ => True
  | w :: ws, s =>
    (∀ sl t, FbDeleteReady b w s sl t → FbEptDeleteNoop sl t) ∧
      ∀ d t, (.ok d, t) ∈ ((fbEntry (Z := Unit) b w).run s).1 → FbEptDeleteSafe b ws t

/-- The deferred native unmap either keeps the frame or clears its mapping
metadata before DELETE. -/
theorem fbDeferDelete_frame {b : Fl4FrameBatchInvocation} {sl : CslotPtr} {u t : State Unit}
    {dev : Bool} {p : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize}
    {m : Option (Asid × VSpaceRef)} {d : Bool}
    (hc : SInvU.capAt u sl = some (.archObjectCap (.pageCap dev p R mt sz m)))
    (hp : (.ok d, t) ∈ ((fbDeferDelete b sl dev p R mt sz m).run u).1) :
    ∃ dev' p' R' mt' sz' m', SInvU.capAt t sl = some (.archObjectCap (.pageCap dev' p' R' mt' sz' m')) := by
  have unchanged (h : (.ok d, t) ∈
      ((NonDetE.returnOk (ε := Data) false : NonDetE (State Unit) Data Bool).run u).1) :
      ∃ dev' p' R' mt' sz' m', SInvU.capAt t sl = some (.archObjectCap (.pageCap dev' p' R' mt' sz' m')) := by
    have ht := (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2
    exact ⟨dev, p, R, mt, sz, m, by simpa only [ht] using hc⟩
  cases m with
  | none => exact unchanged hp
  | some pair =>
    obtain ⟨asid, va⟩ := pair
    by_cases hdf : b.deferDelete ∧ mt = .vmVSpaceMap ∧ dev = false ∧ asid = b.asid
    · simp only [fbDeferDelete, if_pos hdf] at hp
      obtain ⟨x, hx, hxe⟩ := fbx_mem_liftE hp
      obtain ⟨_, rfl⟩ := Prod.mk.inj hxe
      obtain ⟨_, _, z, hz, hr⟩ := hx
      rw [Set.mem_singleton_iff.1 hr]
      exact ⟨dev, p, R, .vmNoMap, sz, none, setCap_at hz⟩
    · exact unchanged (by simpa only [fbDeferDelete, if_neg hdf] using hp)

private theorem FbDeleteReady.frame {b : Fl4FrameBatchInvocation} {w : Data × Data × Data}
    {s t : State Unit} {sl : CslotPtr} (h : FbDeleteReady b w s sl t) :
    ∃ dev p R mt sz m, SInvU.capAt t sl = some (.archObjectCap (.pageCap dev p R mt sz m)) := by
  obtain ⟨_, u, v, dev, p, R, mt, sz, m, d, _, hg, hp⟩ := h
  have hread := getCap_capAt (mem_run_liftE' hg)
  have he : v = u := hread.1
  have hc : SInvU.capAt u sl = some (.archObjectCap (.pageCap dev p R mt sz m)) := hread.2
  subst v
  exact fbDeferDelete_frame hc hp

private theorem frameFinalise_conservative {sl : CslotPtr} {s : State Unit} {dev : Bool}
    {p : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize} {m : Option (Asid × VSpaceRef)}
    (hc : SInvU.capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)))
    (hn : FbEptDeleteNoop sl s) (fin : Bool) :
    finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) fin s =
      finaliseCap (.archObjectCap (.pageCap dev p R mt sz m)) fin s := by
  cases mt <;> cases m <;> try rfl
  case vmEptMap.some pair =>
    obtain ⟨asid, gpa⟩ := pair
    obtain ⟨hn, hv⟩ := hn dev p R sz asid gpa hc
    simp only [finaliseCapVF, finaliseCap, archFinaliseCap]
    rw [Notif.nd_bind_one hv, Notif.nd_bind_one hn]

private theorem lfp_step {σ α ι : Type} {F : (ι → NonDet σ α) → ι → NonDet σ α}
    (hm : NDMono F) (i : ι) (s : σ) : NonDet.lfp F i s = F (NonDet.lfp F) i s :=
  le_antisymm (ik_lfp_le F _ (hm _ _ (lfp_prefixed F hm)) i s) (lfp_prefixed F hm i s)

private theorem recDel_step (c : RecDelCall) (s : State Unit) :
    (recDel (Z := Unit) c).run s = (recDelF recDel c).run s :=
  lfp_step recDelF_mono c s

/-- One step of the VM-aware deletion fixed point, including the failure flag. -/
theorem recDelVF_step (c : RecDelCall) (s : State Unit) :
    (recDelVF (Z := Unit) c).run s = (recDelFVF recDelVF c).run s :=
  lfp_step recDelFVF_mono c s

/-- A frame finaliser removes the cap without a cleanup cap. -/
theorem finaliseCapVF_frame_pair {dev : Bool} {p : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize}
    {m : Option (Asid × VSpaceRef)} {fin : Bool} {s : State Unit} {y : (Cap × Cap) × State Unit}
    (hy : y ∈ (finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) fin s).1) :
    y.1 = (.nullCap, .nullCap) := by
  cases mt <;> cases m <;> try exact archFinaliseCap_frame hy
  case vmEptMap.some mapping =>
    obtain ⟨asid, gpa⟩ := mapping
    obtain ⟨_, _, h⟩ := hy
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).1

set_option maxHeartbeats 1000000 in
theorem capDeleteVF_frame_mem {sl : CslotPtr} {s t : State Unit}
    {dev : Bool} {p : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize}
    {m : Option (Asid × VSpaceRef)} {r : Except Unit Unit}
    (hget : getCap (Z := Unit) sl s = ({(.archObjectCap (.pageCap dev p R mt sz m), s)}, False)) :
    (r, t) ∈ ((capDeleteVF (Z := Unit) sl).run s).1 ↔
      r = .ok () ∧ ∃ u, ((.nullCap, .nullCap), u) ∈
        (finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m))
          (decide (isFinalCap' (.archObjectCap (.pageCap dev p R mt sz m)) s)) s).1 ∧
        ((), t) ∈ (emptySlot (Z := Unit) sl .nullCap u).1 := by
  let c := Cap.archObjectCap (.pageCap dev p R mt sz m)
  have hc : c ≠ .nullCap := by intro h; simp [c] at h
  change getCap (Z := Unit) sl s = ({(c, s)}, False) at hget
  constructor
  · intro h
    unfold capDeleteVF at h
    obtain ⟨x, hx, hnext⟩ := fbx_mem_bindE h
    rw [recDelVF_step] at hx
    unfold recDelFVF withoutPreemption at hx
    obtain ⟨y, hy, hbody⟩ := fbx_mem_bindE hx
    rw [recDelVF_step] at hy
    unfold recDelFVF withoutPreemption at hy
    rw [runE_bind_ok (runE_liftE hget), ite_eq_right hc] at hy
    rw [runE_bind_ok (runE_liftE (m := isFinalCap (Z := Unit) c) rfl)] at hy
    obtain ⟨z, hz, hznext⟩ := fbx_mem_bindE hy
    obtain ⟨⟨pair, u⟩, hw, rfl⟩ := fbx_mem_liftE hz
    have hpair := finaliseCapVF_frame_pair hw
    dsimp only at hpair
    subst pair
    rcases hznext with ⟨q, epair, hsuc⟩ | ⟨_, he, _⟩
    swap
    · cases he
    simp only [Except.ok.injEq] at epair
    subst q
    simp only [capRemoveable, ↓reduceIte] at hsuc
    obtain rfl := Set.mem_singleton_iff.1 hsuc
    rcases hbody with ⟨q, epair, hbody⟩ | ⟨_, he, _⟩
    swap
    · cases he
    simp only [Except.ok.injEq] at epair
    subst q
    simp only [true_or, NonDet.when, ↓reduceIte] at hbody
    obtain ⟨q, hq, hqnext⟩ := fbx_mem_bindE hbody
    obtain ⟨⟨value, v⟩, hv, rfl⟩ := fbx_mem_liftE hq
    cases value
    rcases hqnext with ⟨_, _, hret⟩ | ⟨_, he', _⟩
    · have hx' := Set.mem_singleton_iff.1 hret
      rw [hx'] at hnext
      rcases hnext with ⟨_, _, hr⟩ | ⟨_, he, _⟩
      · obtain ⟨er, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hr)
        subst r t
        exact ⟨rfl, u, hw, hv⟩
      · cases he
    · cases he'
  · rintro ⟨rfl, u, hfin, hslot⟩
    have hd := rd_fin_removableG (Fn := finaliseCapVF) (e := true) hget hc hfin (by simp [capRemoveable])
    obtain ⟨v, hv⟩ := rd_cte_okG (Fn := finaliseCapVF) (σ2 := t) hd (by simpa only [true_or, NonDet.when, ↓reduceIte] using hslot)
    exact capDeleteG_ok (Fn := finaliseCapVF) hv

/-- The live guest write and CNode removal keep the fields used by the batch loop. -/
theorem fbKeep_capDeleteVF_eptFrame {sl : CslotPtr} {s t : State Unit}
    {dev : Bool} {p : ObjRef} {R : CapRights} {sz : VMPageSize} {asid : Asid} {gpa : Word}
    (hg : getCap (Z := Unit) sl s =
      ({(.archObjectCap (.pageCap dev p R .vmEptMap sz (some (asid, gpa))), s)}, False))
    (h : (.ok (), t) ∈ ((capDeleteVF (Z := Unit) sl).run s).1) :
    FbKeep s t ∧ t.machineState.underlyingMemory = s.machineState.underlyingMemory := by
  obtain ⟨-, u, hfin, hempty⟩ := (capDeleteVF_frame_mem hg).1 h
  change ((Cap.nullCap, Cap.nullCap), u) ∈
    ((NonDet.when (asid ≠ 0) (guestUnmap (Z := Unit) asid gpa p (pageBitsForSize sz) false) >>=
      fun _ => pure (Cap.nullCap, Cap.nullCap)) s).1 at hfin
  obtain ⟨v, hv, hret⟩ := hfin
  have hu := (Prod.mk.inj (Set.mem_singleton_iff.1 hret)).2
  have hUnmap : FK fbUF (guestUnmap (Z := Unit) asid gpa p (pageBitsForSize sz) false) :=
    fk_guestUnmapEpt (fun _ l es => fbu_setObject _ (.ept l es) (by simp [aaType])) _ _ _ _ _
  have huf := (dk_when (asid ≠ 0) hUnmap) s v hv
  have hC := emptySlot_null_nkn sl u ((), t) hempty
  refine ⟨?_, ?_⟩
  · exact (FbKeep.of_fbUF (by rw [hu]; exact huf)).trans (FbKeep.of_cnK hC)
  · have hm := congrArg (fun q : AbstractState => q.machineState.underlyingMemory) hC.1
    change t.machineState.underlyingMemory = u.machineState.underlyingMemory at hm
    rw [hu] at hm
    exact hm.trans (congrArg (fun q => q.2.2.2.2.2.2.2.2) huf)

private theorem capDeleteVF_conservative {s : State Unit} {sl : CslotPtr} {dev : Bool}
    {p : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize} {m : Option (Asid × VSpaceRef)}
    (hc : SInvU.capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)))
    (hn : FbEptDeleteNoop sl s) : (capDeleteVF (Z := Unit) sl).run s = (capDelete sl).run s := by
  have hslot : (recDel (Z := Unit) (.finaliseSlotCall sl true)).run s =
      (recDelVF (.finaliseSlotCall sl true)).run s := by
    rw [recDel_step, recDelVF_step]
    unfold recDelF recDelFVF
    refine nde_bind_congr rfl fun cap t hg => ?_
    obtain ⟨rfl, hcap⟩ := getCap_capAt (mem_run_liftE' hg)
    have e := Option.some.inj (hcap.symm.trans hc)
    change cap = _ at e
    subst cap
    have hnonnull : Cap.archObjectCap (.pageCap dev p R mt sz m) ≠ .nullCap := by
      intro contra
      cases contra
    simp only [if_neg hnonnull]
    refine nde_bind_congr rfl fun fin u hf => ?_
    have hu : u = t := (Prod.mk.inj (Set.mem_singleton_iff.1
      (mem_run_liftE' hf : (fin, u) ∈ ({(decide (isFinalCap' _ t), t)} : Set _)))).2
    subst u
    refine nde_bind_congr (run_liftE_congr (frameFinalise_conservative hc hn fin).symm) fun pair v hv => ?_
    have hr : pair = (.nullCap, .nullCap) := by
      have hx := mem_run_liftE' hv
      cases m with
      | none => exact (Prod.mk.inj (Set.mem_singleton_iff.1 hx)).1
      | some mapping =>
        obtain ⟨asid, va⟩ := mapping
        obtain ⟨_, _, h⟩ := hx
        exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).1
    subst pair
    simp only [capRemoveable, ↓reduceIte]
  symm
  unfold capDelete capDeleteVF
  refine nde_bind_congr ?_ fun _ _ _ => rfl
  rw [recDel_step, recDelVF_step]
  unfold recDelF recDelFVF
  exact nde_bind_congr hslot fun _ _ _ => rfl

/-- Native and unmapped frame caps select the same finaliser in both deletions. -/
theorem capDeleteVF_frame_eq_native {s : State Unit} {sl : CslotPtr} {dev : Bool}
    {p : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize} {m : Option (Asid × VSpaceRef)}
    (hc : SInvU.capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)))
    (h : mt = .vmEptMap → m = none) :
    (capDeleteVF (Z := Unit) sl).run s = (capDelete sl).run s := by
  refine capDeleteVF_conservative hc ?_
  intro dev' p' R' sz' asid gpa he
  rw [hc] at he
  have e := Cap.archObjectCap.inj (Option.some.inj he)
  simp only [ArchCap.pageCap.injEq] at e
  have hm := (h e.2.2.2.1).symm.trans e.2.2.2.2.2
  cases hm

/-- A non-EPT frame deletion keeps the native batch's loop fields. -/
theorem fbKeep_capDeleteVF_frame {s t : State Unit} {sl : CslotPtr} {dev : Bool}
    {p : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize} {m : Option (Asid × VSpaceRef)}
    (hc : SInvU.capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)))
    (hm : mt = .vmEptMap → m = none)
    (h : (.ok (), t) ∈ ((capDeleteVF (Z := Unit) sl).run s).1) :
    FbKeep s t ∧ t.machineState.underlyingMemory = s.machineState.underlyingMemory := by
  rw [capDeleteVF_frame_eq_native hc hm] at h
  exact fbKeep_capDelete_frame hc h

/-- The VM batch agrees with the native batch when both unmaps succeed
as no-ops at every reached DELETE of a mapped EPT frame. A stale EPT cap
can refer to an ASID since reused by a native root. In that case the
native unmap can clear a native entry even without a live guest
mapping. Agreement also compares the monad's failure bit. -/
theorem performFrameBatchVF_eq_native (b : Fl4FrameBatchInvocation) {s : State Unit}
    (h : FbEptDeleteSafe b b.entries s) :
    performFrameBatchVF b s = performFrameBatch b s := by
  refine performFrameBatchWith_congr (P := FbEptDeleteSafe b) h ?_ ?_
  · intro w ws u sl t hs hr
    obtain ⟨dev, p, R, mt, sz, m, hcap⟩ := hr.frame
    exact capDeleteVF_conservative hcap (hs.1 sl t hr)
  · intro w ws u d t hs hx
    exact hs.2 d t hx

end
end Fl4Proofs.P3
