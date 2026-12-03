/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c), VG arms, part C): SetEPTRoot and the assembled tops (spec only).

* `capDeleteVF_keep0`: a `capDeleteVF` of a slot holding null or a level-0 EPT cap writes no other slot (its
  finaliser keeps the untyped view and returns `(nullCap, nullCap)`; then `empty_slot`).
* `sg_invokeSetEptRootF`: SetEPTRoot keeps `SG N M t` under `SetEptOK` (the target's slot 5 holds null or a level-0 EPT
  cap — derived at the call site from the concrete `EptSlotOK`, P3/EptCore, an internal hypothesis; the source slot holds
  the inserted level-0 EPT cap and is not slot 5; a thread cap to the target is held, so slot 5 is a lookup
  destination).
* `nk_/idk_fl4PerformInvocationVF`: the extended dispatcher keeps the IRQ node and the idle thread.
* **`sg_fl4PerformInvocationVF`** (`SI N t ∧ S N M` from a state whose node is `N`) and **`vg_fl4PerformInvocationVF`**
  (VmFinVF's bundle `VG` = `SpecGlobS ∧ IdleOutV ∧ UtInv3 ∧ IdleVtS`): the base facts `InvOKN`, `DecodedFrom` asked of the
  `.base` invocations only (as `fo_/il_fl4PerformInvocationVF`), the VM decoders' slot facts `EptOK` / `VcpuOK` and the
  SetEPTRoot record `SetEptOK` at the perform state.

No named premise.
-/
import Fl4Proofs.P3.VmFinArmVgB
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvG Fl4Proofs.P3.SInvIV

noncomputable section

set_option maxHeartbeats 4000000

variable {N M : Irq → ObjRef} {t : ObjRef}

/-! ## `capDeleteVF` of a slot holding null or a level-0 EPT cap -/

/-- Every outcome of `capDeleteVF` of a slot whose cap finalises to `(nullCap, nullCap)` is its finaliser, then
`empty_slot` (the forward half of `capDeleteVF_frame_mem`, for any such cap). -/
theorem capDeleteVF_rm_mem {sl : CslotPtr} {s t' : State Unit} {c : Cap} {r : Except Unit Unit}
    (hget : getCap (Z := Unit) sl s = ({(c, s)}, False)) (hc : c ≠ .nullCap)
    (hp : ∀ fin (y : (Cap × Cap) × State Unit), y ∈ (finaliseCapVF (Z := Unit) c fin s).1 → y.1 = (.nullCap, .nullCap))
    (h : (r, t') ∈ ((capDeleteVF (Z := Unit) sl).run s).1) :
    ∃ u, ((.nullCap, .nullCap), u) ∈ (finaliseCapVF (Z := Unit) c (decide (isFinalCap' c s)) s).1 ∧
      ((), t') ∈ (emptySlot (Z := Unit) sl .nullCap u).1 := by
  unfold capDeleteVF at h
  obtain ⟨x, hx, hnext⟩ := fbx_mem_bindE h
  rw [recDelVF_step] at hx
  unfold recDelFVF withoutPreemption at hx
  obtain ⟨y, hy, hbody⟩ := fbx_mem_bindE hx
  rw [recDelVF_step] at hy
  unfold recDelFVF withoutPreemption at hy
  rw [Fl4Proofs.P3.Vs.runE_bind_ok (Fl4Proofs.P3.Vs.runE_liftE hget), ite_eq_right hc] at hy
  rw [Fl4Proofs.P3.Vs.runE_bind_ok (Fl4Proofs.P3.Vs.runE_liftE (m := isFinalCap (Z := Unit) c) rfl)] at hy
  obtain ⟨z, hz, hznext⟩ := fbx_mem_bindE hy
  obtain ⟨⟨pair, u⟩, hw, rfl⟩ := fbx_mem_liftE hz
  have hpair := hp _ _ hw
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
    · obtain ⟨-, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hr)
      subst t'
      exact ⟨u, hw, hv⟩
    · cases he
  · cases he'

/-- Every outcome of `capDeleteVF` of an empty slot is `empty_slot`'s. -/
theorem capDeleteVF_null_mem {sl : CslotPtr} {s t' : State Unit} {r : Except Unit Unit}
    (hget : getCap (Z := Unit) sl s = ({(.nullCap, s)}, False))
    (h : (r, t') ∈ ((capDeleteVF (Z := Unit) sl).run s).1) :
    ((), t') ∈ (emptySlot (Z := Unit) sl .nullCap s).1 := by
  unfold capDeleteVF at h
  obtain ⟨x, hx, hnext⟩ := fbx_mem_bindE h
  rw [recDelVF_step] at hx
  unfold recDelFVF withoutPreemption at hx
  obtain ⟨y, hy, hbody⟩ := fbx_mem_bindE hx
  rw [recDelVF_step] at hy
  unfold recDelFVF withoutPreemption at hy
  rw [Fl4Proofs.P3.Vs.runE_bind_ok (Fl4Proofs.P3.Vs.runE_liftE hget), if_pos rfl] at hy
  obtain rfl := Set.mem_singleton_iff.1 hy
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
    · obtain ⟨-, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hr)
      subst t'
      exact hv
    · cases he
  · cases he'

theorem finaliseCapVF_ept0 (p : ObjRef) (m : Option (Asid × VSpaceRef)) (fin : Bool) :
    finaliseCapVF (Z := Unit) (.archObjectCap (.eptCap p 0 m)) fin =
      archFinaliseCap (.eptCap p 0 m) fin := by
  rcases m with _ | ⟨a, g⟩
  · rfl
  · show (if fin = true ∧ (0 : Nat) ≠ 0 then _ else _) = _
    rw [if_neg (by simp)]
    rfl

theorem ept0_pair {p : ObjRef} {m : Option (Asid × VSpaceRef)} {fin : Bool} {s : State Unit}
    {y : (Cap × Cap) × State Unit} (hy : y ∈ (finaliseCapVF (Z := Unit) (.archObjectCap (.eptCap p 0 m)) fin s).1) :
    y.1 = (.nullCap, .nullCap) := by
  rw [finaliseCapVF_ept0] at hy
  rcases m with _ | ⟨a, g⟩ <;> cases fin
  all_goals first
    | (rw [Set.mem_singleton_iff.1 hy])
    | (obtain ⟨z, -, hx⟩ := hy; rw [Set.mem_singleton_iff.1 hx])

/-- The slot holds null or a level-0 EPT cap. -/
def NullOrEpt0 (σ : State Unit) (sl : CslotPtr) : Prop :=
  capAt σ sl = some .nullCap ∨ ∃ p m, capAt σ sl = some (.archObjectCap (.eptCap p 0 m))

/-- **`capDeleteVF` of a slot holding null or a level-0 EPT cap writes no other slot.** -/
theorem capDeleteVF_keep0 {sl : CslotPtr} {s : State Unit} (hc : NullOrEpt0 s sl) :
    ∀ y ∈ ((capDeleteVF (Z := Unit) sl).run s).1, ∀ x, x ≠ sl → capAt y.2 x = capAt s x := by
  intro y hy x hx
  obtain ⟨r, t'⟩ := y
  rcases hc with hc | ⟨p, m, hc⟩
  · have he := capDeleteVF_null_mem (getCap_det hc) hy
    rcases fb_emptySlot_nul he x with e | ⟨e, -⟩
    · exact e
    · exact absurd e hx
  · obtain ⟨u, hu, he⟩ := capDeleteVF_rm_mem (getCap_det hc) (by intro e; cases e)
      (fun fin z hz => ept0_pair hz) hy
    have e1 : uV u = uV s := by
      rw [finaliseCapVF_ept0] at hu
      exact uk_archFinaliseCap (uvw := uV s) _ _ s rfl _ hu
    rcases fb_emptySlot_nul he x with e | ⟨e, -⟩
    · exact e.trans (capAt_view e1 x)
    · exact absurd e hx

/-! ## SetEPTRoot -/

/-- What SetEPTRoot needs at its perform state (module docstring). -/
structure SetEptOK (σ : State Unit) (i : SetEptRootInvocation) : Prop where
  slot5 : NullOrEpt0 σ (i.target, tcbCnodeIndex 5)
  src : capAt σ i.srcSlot = some i.newCap
  newEpt : ∃ r m, i.newCap = .archObjectCap (.eptCap r 0 m)
  srcNe : i.srcSlot ≠ (i.target, tcbCnodeIndex 5)
  live : ∃ s0, capAt σ s0 = some (.threadCap i.target)

theorem sg_invokeSetEptRootF (i : SetEptRootInvocation) (σ : State Unit) (hσ : SG N M t σ) (h : SetEptOK σ i) :
    ∀ y ∈ ((invokeSetEptRootF (Z := Unit) i).run σ).1, SG N M t y.2 := by
  intro y hy
  have hdel : ∀ z ∈ ((capDeleteVF (Z := Unit) (i.target, tcbCnodeIndex 5)).run σ).1, SG N M t z.2 :=
    fun z hz => ⟨iw_capDeleteVF _ σ hσ.1 z hz, sg_capDeleteVF _ σ hσ.2 z hz⟩
  unfold invokeSetEptRootF at hy
  obtain ⟨z, hz, ⟨a, -, hy⟩ | ⟨e, -, rfl⟩⟩ := fbx_mem_bindE hy
  swap
  · exact hdel z hz
  have hz1 := hdel z hz
  have keep := capDeleteVF_keep0 h.slot5 z hz
  obtain ⟨s0, hs0⟩ := h.live
  have hs0ne : s0 ≠ (i.target, tcbCnodeIndex 5) := by
    intro e; subst e
    rcases h.slot5 with h5 | ⟨p, m, h5⟩ <;> rw [h5] at hs0 <;> cases hs0
  have hsrc : capAt z.2 i.srcSlot = some i.newCap := (keep _ h.srcNe).trans h.src
  have hs0' : capAt z.2 s0 = some (.threadCap i.target) := (keep _ hs0ne).trans hs0
  obtain ⟨x, hx, rfl⟩ := fbx_mem_liftE hy
  obtain ⟨r, m, hn⟩ := h.newEpt
  have hR : RefRel i.newCap i.newCap := by
    rw [hn]
    exact ⟨fun _ h => h, rfl, fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩
  have hD : DestRefV (uV z.2) (i.target, tcbCnodeIndex 5) :=
    ⟨s0, _, hs0', (by simp [sRefs]), fun _ _ _ e => (by cases e), ⟨5, (by decide), rfl⟩⟩
  have hP : PosOK (uV z.2) (i.target, tcbCnodeIndex 5) := posOK_of_destRef hz1.1.1.1.2 hD
  exact ⟨hv_capInsertSI _ _ _ z.2 ⟨hz1.1, ⟨_, hsrc, Or.inr hR⟩, hP, Or.inl (notIV_of_destRef hz1.1.2.1 hD)⟩ x hx,
    hv_capInsertS _ _ _ z.2 ⟨hz1.2, ⟨_, hsrc, Or.inr hR⟩, hP, Or.inl (notNode_of_destRef hz1.2.1.2 hD)⟩ x hx⟩

/-! ## The IRQ node and the idle thread -/

theorem nk_of_gkV {α : Type} {m : NonDet (State Unit) α} (h : Fl4Proofs.P3.Vs.GK m) : NK N m :=
  fun _ hσ _ hy => (h.inode hy).trans hσ

theorem idk_of_gkV {K : ObjRef} {α : Type} {m : NonDet (State Unit) α} (h : Fl4Proofs.P3.Vs.GK m) : IdK K m :=
  fun _ hσ _ hy => (h.idle hy).trans hσ

theorem gkV_guestUnmap (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    Fl4Proofs.P3.Vs.GK (guestUnmap (Z := Unit) asid gpa ptr level table) :=
  fk_guestUnmap (fun p _ => Fl4Proofs.P3.Vs.gk_setObject p _) _ _ _ _ _

theorem gkV_ioPortRevoke (c : ArchCap) : Fl4Proofs.P3.Vs.GK (ioPortRevoke (Z := Unit) c) :=
  fk_ioPortRevoke (fun p _ => Fl4Proofs.P3.Vs.gk_setObject p _) _

theorem nk_capDeleteVF (slot : CslotPtr) : NKE N (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]; exact nk_capDeleteG (Fl4Proofs.P3.VmFin.nk_VF N) slot

theorem nk_capRevokeVF (slot : CslotPtr) : NKE N (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]; exact nk_capRevokeG (Fl4Proofs.P3.VmFin.nk_VF N) slot

theorem idk_capDeleteVF {K : ObjRef} (slot : CslotPtr) : IdKE K (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]; exact idk_capDeleteG (Fl4Proofs.P3.VmFin.idk_VF K) slot

theorem idk_capRevokeVF {K : ObjRef} (slot : CslotPtr) : IdKE K (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]; exact idk_capRevokeG (Fl4Proofs.P3.VmFin.idk_VF K) slot

macro_rules | `(tactic| nk_leaf) => `(tactic| with_reducible exact nk_capDeleteVF _)
macro_rules | `(tactic| nk_leaf) => `(tactic| with_reducible exact nk_capRevokeVF _)
macro_rules | `(tactic| nk_leaf) => `(tactic| exact nk_of_gkV (gk_vmReportF _ _))
macro_rules | `(tactic| nk_leaf) => `(tactic| exact nk_of_gkV (gk_getVcpuV _))
macro_rules | `(tactic| nk_leaf) => `(tactic| exact nk_of_gkV (gk_vcpuUpdateV _ _))
macro_rules | `(tactic| nk_leaf) => `(tactic| exact nk_of_gkV (gk_vcpuDetachF _))
macro_rules | `(tactic| nk_leaf) => `(tactic| exact nk_of_gkV (gkV_guestUnmap _ _ _ _ _))
macro_rules | `(tactic| nk_leaf) => `(tactic| exact nk_of_gkV (gkV_ioPortRevoke _))
macro_rules | `(tactic| idk_leaf) => `(tactic| with_reducible exact idk_capDeleteVF _)
macro_rules | `(tactic| idk_leaf) => `(tactic| with_reducible exact idk_capRevokeVF _)
macro_rules | `(tactic| idk_leaf) => `(tactic| exact idk_of_gkV (gk_vmReportF _ _))
macro_rules | `(tactic| idk_leaf) => `(tactic| exact idk_of_gkV (gk_getVcpuV _))
macro_rules | `(tactic| idk_leaf) => `(tactic| exact idk_of_gkV (gk_vcpuUpdateV _ _))
macro_rules | `(tactic| idk_leaf) => `(tactic| exact idk_of_gkV (gk_vcpuDetachF _))
macro_rules | `(tactic| idk_leaf) => `(tactic| exact idk_of_gkV (gkV_guestUnmap _ _ _ _ _))
macro_rules | `(tactic| idk_leaf) => `(tactic| exact idk_of_gkV (gkV_ioPortRevoke _))

theorem nk_performFrameBatchVF (b : Fl4FrameBatchInvocation) : NK N (performFrameBatchVF (Z := Unit) b) := by
  unfold performFrameBatchVF
  refine ik_performFrameBatchWith (fun w => ?_) (by unfold flushAll; nk_auto)
  refine ik_fbEntryWith b w (fun _ => by unfold fbEntry; nk_auto) (by nk_auto) (fun _ => by nk_auto)
    (fun _ _ _ _ _ _ _ => ik_fbDeferDelete _ _ _ _ _ _ _ _ (fun va => by unfold unmapPageUnflushed; nk_auto)
      (by nk_auto))
    (fun sl => nk_capDeleteVF sl)

theorem idk_performFrameBatchVF {K : ObjRef} (b : Fl4FrameBatchInvocation) :
    IdK K (performFrameBatchVF (Z := Unit) b) := by
  unfold performFrameBatchVF
  refine ik_performFrameBatchWith (fun w => ?_) (by unfold flushAll; idk_auto)
  refine ik_fbEntryWith b w (fun _ => by unfold fbEntry; idk_auto) (by idk_auto) (fun _ => by idk_auto)
    (fun _ _ _ _ _ _ _ => ik_fbDeferDelete _ _ _ _ _ _ _ _ (fun va => by unfold unmapPageUnflushed; idk_auto)
      (by idk_auto))
    (fun sl => idk_capDeleteVF sl)

set_option maxHeartbeats 8000000 in
theorem nk_fl4PerformInvocationVF (onCore remoteCur : ObjRef → Bool) (bl call don : Bool) (inv : Fl4InvocationV) :
    NKE N (fl4PerformInvocationVF (Z := Unit) onCore remoteCur bl call don inv) := by
  cases inv with
  | base b =>
    cases b
    case invokeUntyped ui => simp only [fl4PerformInvocationVF, fl4InvokeUntypedV]; cases ui; unfold setVcpu; nk_auto
    case invokeNotification n bd =>
      simp only [fl4PerformInvocationVF]; unfold sendSignalVF vmSignalCompletes Fl4Spec.vmFullReply; nk_auto
    case invokeTCB ti =>
      cases ti
      case threadControlCaps => simp only [fl4PerformInvocationVF, invokeTcbVF, installTcbCapVF, installTcbFrameCapVF]; nk_auto
      case threadControlSched => simp only [fl4PerformInvocationVF, invokeTcbVF, installTcbCapVF]; nk_auto
      all_goals (simp only [fl4PerformInvocationVF, invokeTcbVF]; exact nk_invokeTcb _)
    case invokeCNode ci =>
      cases ci
      case revokeCall s => simp only [fl4PerformInvocationVF, invokeCnodeVF]; nk_auto
      case deleteCall s => simp only [fl4PerformInvocationVF, invokeCnodeVF]; nk_auto
      all_goals (simp only [fl4PerformInvocationVF, invokeCnodeVF]; nk_auto)
    case invokeArchObject i =>
      cases i with
      | frameBatch bi => simp only [fl4PerformInvocationVF]; exact ike_liftE (nk_performFrameBatchVF bi)
      | _ => exact nk_fl4PerformInvocation _ _ _ _
    all_goals exact nk_fl4PerformInvocation _ _ _ _
  | vcpu i =>
    simp only [fl4PerformInvocationVF]
    refine ike_liftE ?_
    cases i <;> simp only [performVcpuInvocationF, associateVcpuTcbF, ioPortSetOwner] <;> nk_auto
  | ept i =>
    simp only [fl4PerformInvocationVF]
    refine ike_liftE ?_
    cases i <;> simp only [performEptInvocation, storeGuestEntry] <;> nk_auto
  | setEptRoot i => simp only [fl4PerformInvocationVF, invokeSetEptRootF]; nk_auto

set_option maxHeartbeats 8000000 in
theorem idk_fl4PerformInvocationVF {K : ObjRef} (onCore remoteCur : ObjRef → Bool) (bl call don : Bool)
    (inv : Fl4InvocationV) : IdKE K (fl4PerformInvocationVF (Z := Unit) onCore remoteCur bl call don inv) := by
  cases inv with
  | base b =>
    cases b
    case invokeUntyped ui => simp only [fl4PerformInvocationVF, fl4InvokeUntypedV]; cases ui; unfold setVcpu; idk_auto
    case invokeNotification n bd =>
      simp only [fl4PerformInvocationVF]; unfold sendSignalVF vmSignalCompletes Fl4Spec.vmFullReply; idk_auto
    case invokeTCB ti =>
      cases ti
      case threadControlCaps => simp only [fl4PerformInvocationVF, invokeTcbVF, installTcbCapVF, installTcbFrameCapVF]; idk_auto
      case threadControlSched => simp only [fl4PerformInvocationVF, invokeTcbVF, installTcbCapVF]; idk_auto
      all_goals (simp only [fl4PerformInvocationVF, invokeTcbVF]; exact idk_invokeTcb _)
    case invokeCNode ci =>
      cases ci
      case revokeCall s => simp only [fl4PerformInvocationVF, invokeCnodeVF]; idk_auto
      case deleteCall s => simp only [fl4PerformInvocationVF, invokeCnodeVF]; idk_auto
      all_goals (simp only [fl4PerformInvocationVF, invokeCnodeVF]; idk_auto)
    case invokeArchObject i =>
      cases i with
      | frameBatch bi => simp only [fl4PerformInvocationVF]; exact ike_liftE (idk_performFrameBatchVF bi)
      | _ => exact idk_fl4PerformInvocation _ _ _ _
    all_goals exact idk_fl4PerformInvocation _ _ _ _
  | vcpu i =>
    simp only [fl4PerformInvocationVF]
    refine ike_liftE ?_
    cases i <;> simp only [performVcpuInvocationF, associateVcpuTcbF, ioPortSetOwner] <;> idk_auto
  | ept i =>
    simp only [fl4PerformInvocationVF]
    refine ike_liftE ?_
    cases i <;> simp only [performEptInvocation, storeGuestEntry] <;> idk_auto
  | setEptRoot i => simp only [fl4PerformInvocationVF, invokeSetEptRootF]; idk_auto

/-! ## The tops -/

set_option maxHeartbeats 8000000 in
/-- **The extended dispatcher keeps `SI N t ∧ S N M`** from a state whose IRQ node is `N` (module docstring). -/
theorem sg_fl4PerformInvocationVF (onCore remoteCur : ObjRef → Bool) (bl call don : Bool) (inv : Fl4InvocationV)
    (σ : State Unit) (hσ : SG N M t σ) (hN : NodeIs N σ)
    (hB : ∀ i, inv = .base i → InvOKN (uV σ) i ∧ DecodedFrom (uV σ) i)
    (hE : ∀ i, inv = .ept i → EptOK σ i)
    (hV : ∀ i, inv = .vcpu i → VcpuOK σ i)
    (hR : ∀ i, inv = .setEptRoot i → SetEptOK σ i) :
    ∀ y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur bl call don inv).run σ).1, SG N M t y.2 := by
  cases inv with
  | base b =>
    obtain ⟨hok, hD⟩ := hB b rfl
    obtain ⟨fp0, label, args, ci, sl, cap, ex, buf, σ0, s0, hv, hc, hex, hmem⟩ := hD
    have hg : GapOKN (uV σ) b :=
      okv_fl4DecodeG fp0 label args ci sl cap ex buf hc (fun p hp => (hex p hp).1) σ0 hv _ s0 hmem
    have hs : SgOKN (uV σ) b :=
      okv_fl4DecodeS fp0 label args ci sl cap ex buf hc (fun p hp => (hex p hp).1) σ0 hv _ s0 hmem
    have native : ∀ y ∈ ((fl4PerformInvocation (Z := Unit) bl call don b).run σ).1, SG N M t y.2 :=
      fun y hy => ⟨iwP_fl4Perform bl call don b σ hσ.1 hN hok hg hs y hy,
        sgP_fl4Perform bl call don b σ hσ.2 hN hok hg hs y hy⟩
    cases b
    case invokeUntyped ui =>
      intro y hy
      simp only [fl4PerformInvocationVF] at hy
      obtain ⟨z, hz, e⟩ := mem_ret_bindE hy
      rw [e]
      exact ⟨iw_fl4InvokeUntypedV ui σ hσ.1 hg z hz, sg_fl4InvokeUntypedV ui σ hσ.2 hg z hz⟩
    case invokeNotification n bd =>
      intro y hy
      refine (?_ : IKE (SG N M t) _) σ hσ y hy
      simp only [fl4PerformInvocationVF, withoutPreemption]
      exact ike_bind (ike_liftE (sg_of_uk fun _ => uk_sendSignalVF _ _ _ _)) fun _ => ike_returnOk _
    case invokeTCB ti =>
      intro y hy
      simp only [fl4PerformInvocationVF] at hy
      exact ⟨iw_invokeTcbVF ti σ hσ.1 y hy, sg_invokeTcbVF ti σ hσ.2 y hy⟩
    case invokeCNode ci =>
      intro y hy
      simp only [fl4PerformInvocationVF] at hy
      obtain ⟨z, hz, e⟩ := mem_ret_bindE hy
      rw [e]
      exact ⟨iw_invokeCnodeVF ci σ hσ.1 hok hs z hz, sg_invokeCnodeVF ci σ hσ.2 hok hs z hz⟩
    case invokeArchObject i =>
      cases i with
      | frameBatch bi =>
        intro y hy
        simp only [fl4PerformInvocationVF] at hy
        obtain ⟨x, hx, rfl⟩ := mem_liftE' hy
        exact ⟨iw_performFrameBatchVF bi σ hσ.1 hg x hx, sg_performFrameBatchVF bi σ hσ.2 hg x hx⟩
      | _ => exact native
    all_goals exact native
  | vcpu i =>
    intro y hy
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨x, hx, rfl⟩ := mem_liftE' hy
    exact sg_performVcpuInvocationF i σ hσ (hV i rfl) x hx
  | ept i =>
    intro y hy
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨x, hx, rfl⟩ := mem_liftE' hy
    obtain ⟨a, ha, hx⟩ := hx
    rw [Set.mem_singleton_iff.1 hx]
    exact sg_performEptInvocation i σ hσ (hE i rfl) a ha
  | setEptRoot i =>
    intro y hy
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨z, hz, e⟩ := mem_ret_bindE hy
    rw [e]
    exact sg_invokeSetEptRootF i σ hσ (hR i rfl) z hz

/-- **The extended dispatcher keeps VmFinVF's bundle `VG`** (`SpecGlobS`, `IdleOutV`, `UtInv3`, `IdleVtS`). -/
theorem vg_fl4PerformInvocationVF (onCore remoteCur : ObjRef → Bool) (bl call don : Bool) (inv : Fl4InvocationV)
    (σ : State Unit) (hσ : Fl4Proofs.P3.VmFin.VG σ)
    (hB : ∀ i, inv = .base i → InvOKN (uV σ) i ∧ DecodedFrom (uV σ) i)
    (hE : ∀ i, inv = .ept i → EptOK σ i)
    (hV : ∀ i, inv = .vcpu i → VcpuOK σ i)
    (hR : ∀ i, inv = .setEptRoot i → SetEptOK σ i) :
    ∀ y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur bl call don inv).run σ).1,
      Fl4Proofs.P3.VmFin.VG y.2 := by
  intro y hy
  obtain ⟨hG, hI, hU, hV0⟩ := hσ
  obtain ⟨h1, h2⟩ := sg_fl4PerformInvocationVF (N := σ.interruptIrqNode) (M := fun _ => σ.idleThread)
    (t := σ.idleThread) onCore remoteCur bl call don inv σ ⟨si_at hG hI hU hV0, S_of_specGlob hG hI hU⟩ rfl
    hB hE hV hR y hy
  have en : y.2.interruptIrqNode = σ.interruptIrqNode := nk_fl4PerformInvocationVF onCore remoteCur bl call don inv σ rfl y hy
  have et : y.2.idleThread = σ.idleThread := idk_fl4PerformInvocationVF onCore remoteCur bl call don inv σ rfl y hy
  rw [← en, ← et] at h1 h2
  obtain ⟨a, b⟩ := specGlob_of_S h2
  exact ⟨a, b, h2.1, h1.2.2⟩

end

end Fl4Proofs.P3.SInvU
