/-
P4 (DESIGN.md §9), confidentiality **C4 witness W2 at `DetExt` (delete, satisfiability of `capDeleteOne_rr`'s premises)**.

On the `emb`-embedded `uS` family (CNode `4` holds the endpoint cap `endpointCap 2 0 rwF` in slot `(4,[false])`, the endpoint `2` is idle, the hidden notification `0` differs between the runs): both states
`PasRefined`, the pair `ReadsEquiv`/`AffectsEquiv` and different, the slot observed, the CDT empty (`CdtSame`, `CdtParentSame`), `FinalObs` of the cap at the slot in both states (every slot holding a cap
is in an observed object), and `hF` — the final arm `fastFinalise (endpointCap 2 …) true` is `cancelAllIpc` of an idle endpoint, a no-op in both runs. So every premise of E2's `capDeleteOne_rr`
(at `Z = DetExt`) holds on a genuinely different pair; **the outcome itself is not exhibited** (finality `isFinalCap'` scans all slots: its explicit value and the post-state `PasRefined` are not computed here).
No premise; no `sorry`.
-/
import Fl4ProofsA64.P4.ConfWitUnwrap
import Fl4ProofsA64.P4.ConfWitEmb
import Fl4ProofsA64.P4.ConfInvDelOne
import Fl4ProofsA64.P4.ConfInvFinal1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem uSD_finalObs (n0 : Notification) (cap : Cap) : FinalObs (wAag gF ExL.lo) (emb (uS n0)) cap := by
  intro q cap' hq _
  have hc := (getCap_singleton_iff (σ := emb (uS n0))).1 hq
  have hne : q.1 ≠ 0 := by
    intro h0
    rw [h0] at hc
    change CapAt ((uS n0).kheap 0) q.2 cap' at hc
    rw [uS_kheap] at hc
    simp only [uK, if_true] at hc
    rcases hc with ⟨sz, cs, e, -⟩ | ⟨x, e, -⟩ <;> cases e
  exact canRead_of_owned (lo_owned hne)

theorem uSD_slot_cap (n0 : Notification) : capsOfState (emb (uS n0)) slotU = some capU := by
  unfold capsOfState slotU capU
  simp [emb_kheap, uS_kheap, uK, csF, capOf]

theorem uSD_fastFinalise (n0 : Notification) {x : Unit × State DetExt}
    (hx : x ∈ ((fastFinalise capU true : SMonad DetExt Unit) (emb (uS n0))).1) : x = ((), emb (uS n0)) := by
  unfold capU fastFinalise at hx
  simp only [NonDet.when, if_true] at hx
  unfold cancelAllIpc at hx
  have hk : (emb (uS n0)).kheap 2 = some (.endpoint .idleEP) := by
    change (uS n0).kheap 2 = _
    rw [uS_kheap]; simp [uK]
  obtain ⟨y, hy, h⟩ := bind_mem hx
  rw [getEndpoint_eq hk] at hy
  have e : y = (Endpoint.idleEP, emb (uS n0)) := Set.mem_singleton_iff.mp hy
  subst e
  exact pure_mem h

/-- **W2 at `DetExt` (premises)**: `capDeleteOne_rr` applies to a pair of different `PasRefined` states. -/
theorem delete_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PasRefined (wAag gF ExL.lo) (emb (uS o)) ∧ PasRefined (wAag gF ExL.lo) (emb (uS o')) ∧ emb (uS o) ≠ emb (uS o') ∧
    ∀ x ∈ ((capDeleteOne slotU : SMonad DetExt Unit) (emb (uS o))).1, ∀ y ∈ ((capDeleteOne slotU : SMonad DetExt Unit) (emb (uS o'))).1,
      ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 := by
  obtain ⟨hI, hA, hn⟩ := uS_pair o o' hne
  have hcdt : ∀ (n : Notification) (slot : CslotPtr), CdtSame (wAag gF ExL.lo) (emb (uS n)) slot := fun n slot x hx => by
    exact absurd hx (by show (none : Option CslotPtr) ≠ _; simp)
  have hpar : ∀ (n : Notification) (slot : CslotPtr), CdtParentSame (wAag gF ExL.lo) (emb (uS n)) slot := fun n slot p hp => by
    exact absurd hp (by show (none : Option CslotPtr) ≠ _; simp)
  refine ⟨pasRefined_emb.2 (wit_refined (uS_witSt ho)), pasRefined_emb.2 (wit_refined (uS_witSt ho')), fun h => hn (emb_injective h),
    fun x hx y hy => ?_⟩
  refine capDeleteOne_rr (wAag gF ExL.lo) ExL.lo (ReadsEquiv.emb hI) (AffectsEquiv.emb hA) (slot := slotU)
    (canRead_of_owned (lo_owned (by decide))) (hcdt o _) (hcdt o' _) (hpar o _) (hpar o' _)
    (fun cap _ => uSD_finalObs o cap) (fun cap _ => uSD_finalObs o' cap) ?_ hx hy
  intro cap hc _ x hx y hy
  rw [uSD_slot_cap] at hc
  obtain rfl := Option.some.inj hc.symm
  have e1 := uSD_fastFinalise o hx
  have e2 := uSD_fastFinalise o' hy
  rw [e1, e2]
  exact ⟨ReadsEquiv.emb hI, AffectsEquiv.emb hA⟩

end

end Fl4ProofsA64.P4
