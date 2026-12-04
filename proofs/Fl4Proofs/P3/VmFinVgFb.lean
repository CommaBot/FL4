/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c), VG arms): **the extended dispatcher's frame batch keeps `FbQ N b`
and a view predicate** (`fbq_runV`, the VF sibling of SpecFbP3's `fbq_run`: DELETE goes through `capDeleteVF`, written
out as `fbDelXV`, while the COPY_MAP rollback keeps the native `fbDelX`), and `p3_performFrameBatchVF`. Spec only. No
named premise.
-/
import Fl4Proofs.P3.VmFinFbV
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv

noncomputable section

set_option maxHeartbeats 4000000

variable {N : Irq → ObjRef}

/-- **The VM batch keeps `FbQ N b` and a view predicate `RV`** (`fbq_run`'s statement at `performFrameBatchVF`). -/
theorem fbq_runV {RV : UView → Prop} (b : Fl4FrameBatchInvocation)
    (hci : ∀ s c src dest c0, FbQ N b s → RV (uV s) → DestRefV (uV s) dest → capAt s dest = some .nullCap →
      capAt s src = some c0 → isPageCap c0 = true → IsFrameCap c → ∀ x ∈ (capInsert (Z := Unit) c src dest s).1,
      RV (uV x.2))
    (hpp : ∀ s pi sl dev p R mt sz m, FbQ N b s → RV (uV s) → ArchSpecOKN (uV s) (.invokePage pi) →
      PgSl sl (.invokePage pi) → capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)) →
      ∀ x ∈ (performPageInvocation (Z := Unit) pi s).1, RV (uV x.2))
    (hes : ∀ s sl dev p R mt sz m, FbQ N b s → RV (uV s) → capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)) →
      ∀ x ∈ (emptySlot (Z := Unit) sl .nullCap s).1, RV (uV x.2))
    (hset : ∀ s dev p R mt sz m sl, FbQ N b s → RV (uV s) →
      capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)) →
      ∀ x ∈ (setCap (Z := Unit) (.archObjectCap (.pageCap dev p R .vmNoMap sz none)) sl s).1, RV (uV x.2)) :
    ∀ σ, FbQ N b σ → RV (uV σ) → ∀ y ∈ (performFrameBatchVF (Z := Unit) b σ).1, FbQ N b y.2 ∧ RV (uV y.2) := by
  intro σ hσ hr y hy
  have hu : ∀ {α : Type} {m : NonDet (State Unit) α}, (∀ v, UK v m) → IK (fun s => FbQ N b s ∧ RV (uV s)) m :=
    fun h s hs x hx => by
      have e := h (uV s) s rfl x hx
      exact ⟨fbq_uk h s hs.1 x hx, by rw [e]; exact hs.2⟩
  have hdelE : ∀ sl s dev p R mt sz m, (FbQ N b s ∧ RV (uV s)) →
      capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)) →
      ∀ x ∈ (emptySlot (Z := Unit) sl .nullCap s).1, FbQ N b x.2 ∧ RV (uV x.2) := by
    intro sl s dev p R mt sz m ⟨hs, hrs⟩ hc x hx
    refine ⟨⟨⟨hv_emptySlotN sl _ s ⟨hs.1.1, fun c hc' => ?_⟩ x hx, io_emptySlot sl _ s hs.1.2 x hx⟩, ?_⟩,
      hes s sl dev p R mt sz m hs hrs hc x hx⟩
    · have : c = .archObjectCap (.pageCap dev p R mt sz m) := Option.some.inj (hc'.symm.trans hc)
      subst this
      exact safeDel_of_sRefs (by simp [sRefs])
    · exact fbq_root hs.2 hc (Or.inl trivial) (fun x' cx hx' => fbk_emptySlot hx') x hx
  refine ik_performFrameBatchXV (P := fun s => FbQ N b s ∧ RV (uV s)) (fun w => ik_fbEntryXV_of b w
    fbx_lookupTargetSlot fbx_lookupSourceSlot fbx_ensureEmpty fbx_deriveCap ?_ ?_
    (fun sl => ik_fbDelXF sl (fun _ => hu fun v => uk_isFinalCap _) (fun _ _ => hu fun v => uk_archFinaliseCap _ _)
      (fun s dev p R mt sz m h hc => hdelE sl s dev p R mt sz m h hc))
    (fun sl => ik_fbDelXVF sl (fun _ => hu fun v => uk_isFinalCap _)
      (fun dev p R mt sz m fin => hu fun v => uk_finaliseCapVF_frame dev p R mt sz m fin)
      (fun dev p R mt sz m fin v => uk_finaliseCapVF_frame dev p R mt sz m fin)
      (fun s dev p R mt sz m h hc => hdelE sl s dev p R mt sz m h hc))
    (fun _ _ _ _ => hu fun v => uk_unmapPageUnflushed _ _ _ _) ?_) (hu fun v => uk_flushAll _ _) σ ⟨hσ, hr⟩ y hy
  · -- COPY_MAP's `cap_insert`
    intro s c src dest c0 ⟨hs, hrs⟩ hfc hdest hnull hc0 hpg hder x hx
    have hD : DestRefV (uV s) dest :=
      okv_lookupSlotForCnodeOpN false _ _ _ hs.2.2 s rfl dest s hdest
    refine ⟨⟨?_, ?_⟩, hci s c src dest c0 hs hrs hD hnull hc0 hpg hfc x hx⟩
    · obtain ⟨dev, p, R, mt, sz, m, rfl⟩ := fbx_frame_of_isPageCap hpg
      have hR := (fb_frame_refRel hder).1
      exact hv_capInsert3 c src dest s ⟨hs.1, ⟨_, hc0, Or.inr hR⟩, posOK_of_destRef hs.1.1.2 hD⟩ x hx
    · have hnu : ∀ d b n f, c ≠ .untypedCap d b n f := fun d b n f e => by rw [e] at hfc; exact hfc
      exact fbq_root hs.2 hnull (Or.inr rfl) (fun x' cx hx' => hv_capInsert_keep c hnu src dest x' hx' cx) x hx
  · -- the map
    intro sl v
    refine ik_fbMapF2 b sl v (fun _ _ _ _ _ _ => hu fun v => uk_decodePageInvocation _ _ _ _ _) ?_
    intro s pi dev p R mt sz m ⟨hs, hrs⟩ hok hpg hcap x hx
    refine ⟨⟨p3_performPageInvocation pi s ⟨hs.1, hok⟩ x hx, ?_⟩, hpp s pi sl dev p R mt sz m hs hrs hok hpg hcap x hx⟩
    cases pi with
    | pageMap c sl' en vs =>
      simp only [PgSl] at hpg
      subst hpg
      exact fbq_root hs.2 hcap (Or.inl trivial) (fun x' cx hx' => fbk_pageMap hx') x hx
    | pageUnmap a sl' =>
      have hsl : capAt s sl' = some (.archObjectCap a) := hok
      obtain ⟨hcn, x0, hx0⟩ := hs.2
      cases a with
      | pageCap dev' p' R' mt' sz' mp' =>
        have hne := fbk_slot_ne hcn hx0 hsl (Or.inl trivial)
        refine ⟨hcn, x0, ?_⟩
        refine (?_ : IK (fun t => capAt t x0 = some b.destCnode) _) s hx0 x hx
        cases mp' <;> simp only [performPageInvocation, performPageInvocationUnmap] <;>
          repeat' (first | exact fbkI_setCap hne | exact fbkI_uk (fun v => uk_unmapPage _ _ _ _) | ik_step0 | ik_unfold)
      | _ => all_goals exact (hx : False).elim
    | pageGetAddr _ => exact ((fbq_uk (b := b) (N := N) fun v => by simp only [performPageInvocation]; uk_auto) s hs x hx).2
  · -- the deferred unmap's `set_cap`
    intro s dev p R mt sz m sl ⟨hs, hrs⟩ hc0 x hx
    exact ⟨⟨hv_setCapRE (c0 := .archObjectCap (.pageCap dev p R mt sz m)) (nnu_arch (.pageCap dev p R .vmNoMap sz none)) sl s
        ⟨hs.1, hc0, refEq_arch rfl rfl⟩ x hx,
      fbq_root hs.2 hc0 (Or.inl trivial) (fun x' cx hx' => fbk_setCap hx') x hx⟩,
      hset s dev p R mt sz m sl hs hrs hc0 x hx⟩

/-- **The VM batch keeps `P3 N`** from its decode's `FbOKN`. -/
theorem p3_performFrameBatchVF (b : Fl4FrameBatchInvocation) (σ : State Unit) (hI : P3 N σ) (hok : FbOKN (uV σ) b) :
    ∀ y ∈ (performFrameBatchVF (Z := Unit) b σ).1, P3 N y.2 := fun y hy =>
  (fbq_runV (RV := fun _ => True) b (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) σ ⟨hI, hok⟩ trivial y hy).1.1

end

end Fl4Proofs.P3.SInvU
