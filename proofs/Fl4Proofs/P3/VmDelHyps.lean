/-
P3 (line mmuAD, gen 42b59, the Architect's order 02:11Z item 7 and ruling 04:32Z): **the deletion loop's object-cap
finalisation at the record** — P3/DelW's `FinObjHypWRcZG finaliseCapVF` at `WVE` / `WxVE` / `RdVE` / `RzVE`
(**`finHypVE`**), the per-cap dispatcher over `FinObjKind` into P3/VmDelFinWx's `FinPostVX`:

* final: endpoint, reply, SC, thread (P3/VmDelFinNat), IRQ handler (P3/VmDelIrq), table caps (P3/VmDelFinVs), ASID
  pool and VCPU (P3/VmDelFinWx);
* any finality: notification (P3/VmDelIrq's `finNtfnKV`), EPT cap, EPT-mapped or unmapped frame (P3/VmDelFin's
  `finEptL`), VSpace-mapped frame (`finFrVsL`), IO port (`finIoL`);
* non-final otherwise: P3/VmDelTriv's `finNonfinL`.

`FinPostVE` gives `FinPostVX` (`FinPostVE.x`). **`rdTrivVE`**: P3/DelW's `RdTrivHyp` at `WVE` / `RdVE` (the caps the loop
finalises itself: P3/XTopJointWJLRd's `JAtZB.rdTrivB`, `RdThrVE` vacuous). Premises: the union of the per-cap ones — `ArchRefines` [P],
`P0.StoreTotal` / `P0.ArchTotal` / `MRKeepD` [P], `ARKeep` [P], `ZvVirtAgree` [P], the platform's `ticks_to_us` [P].
No named premise added. New file (root import after P3/VmDelIrq).
-/
import Fl4Proofs.P3.VmDelIrq
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **P3/DelW's `FinObjHypWRcZG finaliseCapVF` at the record** (module docstring). -/
theorem finHypVE [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) (hK : ARKeep arI AR) (hVA : ZvVirtAgree arI)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64) :
    FinObjHypWRcZG (L := L) arI Fl4Spec.finaliseCapVF (WVE (L := L) arI AR Z H Cs kb)
      (WxVE (L := L) arI AR Z H Cs kb) (RdVE (L := L) (A := A) Z.th H Z.vx) (RzVE (L := L) (A := A) H Cs) Z.th := by
  intro s a σ G sl c _ hW hAs hc hk _
  obtain ⟨V, X, XL, Vv, Ac, Lst, D, J, hkb⟩ := hW
  have hT := hD.2.1
  have hx : ∀ {P : (capability.Cap × capability.Cap) × S × A → Prop},
      (∀ r, P r → FinPostVE (L := L) arI AR Z H Cs kb s σ G sl c r) →
      objects.finalise_cap st arI s a c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) false ⦃ r => P r ⦄ →
      objects.finalise_cap st arI s a c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) false ⦃ r =>
        FinPostVX (L := L) arI AR Z H Cs kb s σ G sl c r ⦄ :=
    fun hP h => WP.spec_mono h fun r hr => FinPostVE.x arI (hP r hr)
  have hnf : ¬ FrIoK c → (∀ p l a' v, c ≠ .Ept p l true a' v) → ¬ Fl4Spec.isFinalCap' (absCap c) σ →
      objects.finalise_cap st arI s a c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) false ⦃ r =>
        FinPostVX (L := L) arI AR Z H Cs kb s σ G sl c r ⦄ := fun hfi hE hfin =>
    hx (fun _ h => h.1) (J.finNonfinL arI hkb hAs hc hk hfi hE hfin)
  have hfi0 : ∀ {c : capability.Cap}, isFrame c = false → (∀ f l o, c ≠ .IoPort f l o) → ¬ FrIoK c :=
    fun hf hio h => h.elim (fun h => by rw [hf] at h; cases h) fun ⟨f, l, o, e⟩ => hio f l o e
  show objects.finalise_cap st arI s a c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) false ⦃ r =>
    FinPostVX (L := L) arI AR Z H Cs kb s σ G sl c r ⦄
  cases c with
  | Endpoint e b x1 x2 x3 x4 =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.Endpoint e b x1 x2 x3 x4)) σ
    · exact hx (fun _ h => h) (J.finEpL arI hkb hAs hc hfin)
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | Notification p b w r => exact hx (fun _ h => h.1) (J.finNtfnKV arI hkb hAs hc)
  | Reply p g =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.Reply p g)) σ
    · exact hx (fun _ h => h) (J.finReplyL arI hT hkb hAs hc hfin)
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | Thread p =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.Thread p)) σ
    · exact hx (fun _ h => h) (J.finThreadL arI hT hVA hK hticks hkb hAs hc hfin)
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | SchedContext p sb =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.SchedContext p sb)) σ
    · exact hx (fun _ h => h) (J.finScL arI hT hticks hkb hAs hc hfin)
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | IrqHandler i =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.IrqHandler i)) σ
    · exact hx (fun _ h => h) (J.finIrqL arI hkb hAs hc hfin)
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | Frame p sz r d m e asid va =>
    cases m with
    | false => exact hx (fun _ h => h) (J.finEptL arI hA hD hkb hAs (.frameOff p sz r d e asid va) hc)
    | true =>
      cases e with
      | true => exact hx (fun _ h => h) (J.finEptL arI hA hD hkb hAs (.frameEpt p sz r d asid va) hc)
      | false => exact hx (fun _ h => h) (J.finFrVsL arI hA hkb hAs hc)
  | PageTable p m a' v =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.PageTable p m a' v)) σ
    · exact hx (fun _ h => h) (J.finVsL arI hA hkb hAs hc (Or.inl ⟨p, m, a', v, rfl⟩) (fun _ _ h => by cases h) hfin)
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | PageDirectory p m a' v =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.PageDirectory p m a' v)) σ
    · exact hx (fun _ h => h) (J.finVsL arI hA hkb hAs hc (Or.inr (Or.inl ⟨p, m, a', v, rfl⟩))
        (fun _ _ h => by cases h) hfin)
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | Pdpt p m a' v =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.Pdpt p m a' v)) σ
    · exact hx (fun _ h => h) (J.finVsL arI hA hkb hAs hc (Or.inr (Or.inr (Or.inl ⟨p, m, a', v, rfl⟩)))
        (fun _ _ h => by cases h) hfin)
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | Pml4 p m a' =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.Pml4 p m a')) σ
    · exact hx (fun _ h => h) (J.finVsL arI hA hkb hAs hc (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, m, a', rfl⟩))))
        (fun _ _ h => by cases h) hfin)
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | AsidPool p bb =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.AsidPool p bb)) σ
    · exact J.finPoolL arI hA hkb hAs hc hfin
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | Vcpu v =>
    by_cases hfin : Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ
    · exact J.finVcpuL arI hT hVA hK hkb hAs hc hfin
    · exact hnf (hfi0 rfl fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hfin
  | Ept p l m asid va => exact hx (fun _ h => h) (J.finEptL arI hA hD hkb hAs (.ept p l m asid va) hc)
  | IoPort f l o => exact hx (fun _ h => h) (J.finIoL arI hK hkb hAs hc)
  | _ => simp [FinObjKind] at hk

/-- **P3/DelW's `RdTrivHyp` at the record** (module docstring): P3/XTopJointWJLRd's `JAtZB.rdTrivB` for `RdLO`, no
VSpace key (`VsPend.of_nokey`), the `Ept` / `Vcpu` / `Thread` facts vacuous but `RdVcpuVE`'s second half, from
`VmEptState` (`VcpuCore.extv`, `VList.hL`). -/
theorem rdTrivVE [Fl4Proofs.P1.PlainStore st] (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64) :
    RdTrivHyp (L := L) (WVE (L := L) arI AR Z H Cs kb) (RdVE (L := L) (A := A) Z.th H Z.vx) Z.th := by
  intro s a σ G sl c hDS hW hA hc hcn hnk hCN hZ
  obtain ⟨V, X, XL, Vv, Ac, Lst, D, J, -⟩ := hW
  have B := J.st.1.1
  have hcv := capV_of_capAt hc
  have hk : Vs.VKey c = none := by
    cases c <;> first | rfl | (exfalso; exact hnk trivial)
  refine ⟨⟨B.rdTrivB arI B.live.1 hDS hA hc hcn hnk hCN hZ,
      fun hvx => Vs.VsPend.of_nokey (B.carry.vsNamed hvx) (by rw [hcv]; exact hk)⟩,
    ⟨fun _ _ _ _ h _ => absurd (by rw [hcv.symm.trans h]; trivial) hnk,
      fun _ _ _ _ h _ => absurd (by rw [hcv.symm.trans h]; trivial) hnk⟩,
    ⟨fun _ h _ => absurd (by rw [hcv.symm.trans h]; trivial) hnk, fun y hy _ w hw => ?_⟩,
    fun _ h => absurd (by rw [hcv.symm.trans h]; trivial) hnk⟩
  have h := J.st.1.2.extv.cap y hy
  rw [hw] at h
  exact (J.st.1.2.vl.hL w).2 h

end

end

end Fl4Proofs.P3
