/-
P3 (line mmuAD, gen 42b59, the Architect's order 02:11Z item 6, binding 03:23Z): **a final IRQ handler cap's
finalisation at the record `VmEptDelSt`** (P3/DelW's `FinObjHypWRcZG finaliseCapVF` post, P3/VmDelFin's `FinPostVE`):
the IRQ node's notification finalisation (P3/VmDelFinNat, P3/VmDelTriv), its `empty_slot` (P3/VmDelEmpty) and the
handler's `post_cap_deletion` result (`deleted_irq_handler`'s remainder), as the native P3/XTopJointWJLFinT's
`delete_oneJL` / `jFinAtL_irq`. `NatFoot` is not touched: the node's emptying is the record's own `empty_slot` step.

* **`VmEptDelSt.finNtfnKV`**: a notification cap's finalisation at the record, final (`finNtfnL`, the slots kept by
  P3/XTopJointFin's `JAtZB.finNtfnJ`) or not (`finNonfinL`): `FinPostVE`, a null cleanup and every slot kept.
* **`VmEptDelSt.deleteOneV`**: FL4's `delete_one` of a notification slot against the spec's `cap_delete_one`, `WVE`
  after: the finalisation (`finNtfnKV`), then P3/DelEmpty's `empty_stepWR'` with P3/VmDelEmpty's `emptyHypVE` (the
  slot's `RdVE` from `FinPostVE`; its `RdThrVE` is vacuous, the slot holds a notification cap).
* **`VmEptDelSt.finIrqL`**: P3/XTopJointWJLFinT's `finIrqG` (the spec half of `jFinAtL_irq`) at `WVE`, the node's
  `delete_one` by `deleteOneV`; `finaliseCapVF` of an IRQ handler cap is `finaliseCap` (unhooked); the handler's slot
  `RdVE` after: `JAtZB.rdOf` (an IRQ handler cap is not physical, names nothing and has no VSpace key), the `Ept`,
  `Vcpu` (first half) and `Thread` facts vacuous, `RdVcpuVE`'s second half from `VmEptState` after (`VcpuCore.extv`,
  `VList.hL`).

No named premise. New file (root import after P3/VmDelTriv).
-/
import Fl4Proofs.P3.VmDelTriv
import Fl4Proofs.P3.VmDelFinNat
import Fl4Proofs.P3.XTopJointWJLFinT
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **A notification cap's finalisation at the record, final or not, every slot kept** (module docstring). -/
theorem VmEptDelSt.finNtfnKV [Fl4Proofs.P1.PlainStore st] {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {p b : U64} {w r : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Notification p b w r)) :
    objects.finalise_cap st arI s a (.Notification p b w r)
      (decide (Fl4Spec.isFinalCap' (absCap (.Notification p b w r)) σ)) false ⦃ res =>
      FinPostVE (L := L) arI AR Z H Cs kb s σ G sl (.Notification p b w r) res ∧ res.1.2 = .Null ∧
        SlotsSame Z.th (L.mem s) (L.mem res.2.1) ⦄ := by
  have B := J.st.1.1
  by_cases hfin : Fl4Spec.isFinalCap' (absCap (.Notification p b w r)) σ
  · obtain ⟨Tr, Cq, hJ⟩ := B.jpl
    have hHp : H p = some .ntfn := ((hJ.typed _ hAs.isSlot).2.1 p b w r (capV_of_capAt hc)).2
    have h1 := J.finNtfnL arI hkb hAs hc hfin
    rw [decide_eq_true hfin] at h1 ⊢
    refine WP.spec_mono (WP.spec_and h1 (B.finNtfnJ (B.hset.2.1 p hHp))) ?_
    rintro res ⟨hF, e1, -, σ1, V1, hm1, B1, -, -, hSS1, -, -⟩
    exact ⟨hF, by rw [e1], hSS1⟩
  · refine WP.spec_mono (J.finNonfinL arI hkb hAs hc trivial (by
      rintro (h | ⟨f, l, o, e⟩)
      · simp [isFrame] at h
      · cases e) (fun _ _ _ _ h => by cases h) hfin) ?_
    rintro res ⟨hF, e⟩
    subst e
    exact ⟨hF, rfl, SlotsSame.refl _ _⟩

set_option maxHeartbeats 4000000 in
/-- **`delete_one` of a notification cap at the record** (module docstring). -/
theorem VmEptDelSt.deleteOneV [Fl4Proofs.P1.PlainStore st] {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hA : AbsSlot Z.th sl) {p b : U64} {w r : Bool}
    (hk : capV (L.mem s) (cslotAddr sl) = .Notification p b w r) :
    cdt.delete_one st arI s a (cslotAddr sl) ⦃ res =>
      ∃ σ' G', ((), σ') ∈ (Fl4Spec.capDeleteOne (Z := Unit) sl σ).1 ∧ DState (L := L) Z.th res.1 σ' G' ∧
        capV (L.mem res.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem res.1) y = capV (L.mem s) y) ∧
        MdbStep (L.mem s) G (L.mem res.1) G' ∧ WVE (L := L) arI AR Z H Cs kb res.1 res.2 σ' G' ⦄ := by
  have B := J.st.1.1
  have hDS : DState (L := L) Z.th s σ G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  have hP : Placed Z.th := B.xtop.rel.1
  obtain ⟨c, ac, hc, hca, hg⟩ := hDS.1.1.abs_cap hA
  rw [hca.abs] at hg
  have hcv := capV_of_capAt hc
  unfold cdt.delete_one
  rw [slot_cap_eq, hc]
  simp only [bind_ok, cap_is_null_eq]
  rw [hcv] at hk; subst hk
  have hcn : capability.Cap.Notification p b w r ≠ .Null := by simp
  simp only [isNullB_false hcn, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨bf, hbf, hbf2, -⟩ := finalHyp_full Z.th hP s σ G sl _ hDS hA hc hcn
  have hNF : NeedsFin (.Notification p b w r) := Or.inl ⟨trivial, rfl⟩
  rw [hbf2 hNF] at hbf
  rw [is_final_with_cap_eq _ _ _ hc, hbf]; simp only [bind_ok]
  rw [← finalise_cap_ntfn arI s a p b w r _ false]
  apply WP.spec_bind (J.finNtfnKV arI hkb hA hc)
  rintro ⟨⟨rem, cl⟩, s1, a1⟩ ⟨⟨hrem, -, -, σ1, G1, hmem, hDS1, -, -, hm1, hW1, hRd1, -⟩, hcl, hSS⟩
  simp only at hrem hcl hmem hDS1 hm1 hW1 hRd1 hSS
  subst hcl
  simp only [uncurry_apply_pair]
  have hmem' := hmem
  rw [VirtF13.finaliseCapVF_eq _ _ id] at hmem'
  refine WP.spec_mono (empty_stepWR' arI (WVE (L := L) arI AR Z H Cs kb) (WxVE (L := L) arI AR Z H Cs kb)
    (RdVE (L := L) (A := A) Z.th H Z.vx) Z.th hP (cl := .Null) (fun h => absurd rfl h) (emptyHypVE arI Z H Cs kb)
    s1 a1 σ1 G1 hDS1 (WVE.x arI hW1) (fun _ => hW1) hA (fun _ => hRd1 (Or.inl hrem)) trivial trivial) ?_
  rintro ⟨s2, a2⟩ ⟨σ2, G2, hes, hDS2, hx2, hoth, -, -, -, hm2, hW2⟩
  refine ⟨σ2, G2, ?_, hDS2, hx2, fun y hy hyx => by rw [hoth y hy hyx, hSS.capV hy], hm1.trans hm2, hW2⟩
  unfold Fl4Spec.capDeleteOne
  refine mem_bind_nd (x := (absCap (.Notification p b w r), σ)) (by rw [hg]; rfl) ?_
  simp only [absCap, Fl4Spec.NonDet.unless, reduceCtorEq, ↓reduceIte]
  refine mem_bind_nd (x := (decide (Fl4Spec.isFinalCap' (absCap (.Notification p b w r)) σ), σ)) rfl ?_
  refine mem_bind_nd (x := ((), σ1)) (fastFinalise_of_finaliseCap hmem') ?_
  exact hes

set_option maxHeartbeats 4000000 in
/-- **A final IRQ handler cap's finalisation at the record** (module docstring). -/
theorem VmEptDelSt.finIrqL [Fl4Proofs.P1.PlainStore st] {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {i : U64}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.IrqHandler i))
    (hfin : Fl4Spec.isFinalCap' (absCap (.IrqHandler i)) σ) :
    objects.finalise_cap st arI s a (.IrqHandler i) (decide (Fl4Spec.isFinalCap' (absCap (.IrqHandler i)) σ)) false
      ⦃ r => FinPostVE (L := L) arI AR Z H Cs kb s σ G sl (.IrqHandler i) r ⦄ := by
  have B := J.st.1.1
  have hDS : DState (L := L) Z.th s σ G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  obtain ⟨c', ac, hc', hca, -⟩ := hDS.1.1.abs_cap hAs
  rw [hc] at hc'; cases eq_of_ok_eq hc'
  have hcw : CapWf (.IrqHandler i) := hca.1
  have hi : i.val < 128 := hcw
  have hphys : physF (.IrqHandler i) = false := ok_inj (phys_eq _).symm
  have ed : decide (Fl4Spec.isFinalCap' (absCap (.IrqHandler i)) σ) = true := decide_eq_true hfin
  rw [ed]
  refine WP.spec_mono (finIrqG arI (th := Z.th) (WVE (L := L) arI AR Z H Cs kb) hDS hAs hc B.intL
    B.xtop.fin.1.1.2.2.2.1 (irqSlotOK_of_spec B.intL B.xtop.rel.2.1.1 B.xtop.fin.1.1.2.2.2.1 J.sg.irqNode hi)
    ⟨V, X, XL, Vv, Ac, Lst, D, J, hkb⟩ fun hA' p b w r hn => by
      have hd := J.deleteOneV arI hkb hA' (by rw [cslotAddr_nil]; exact hn)
      rw [cslotAddr_nil] at hd
      exact hd) ?_
  rintro r ⟨h1, h2, σ', G', hm, hDS', hcv', hsl, hmS, hW'⟩
  obtain ⟨V', X', XL', Vv', Ac', Lst', D', J', -⟩ := id hW'
  refine ⟨by rw [ed]; exact h1, by rw [h2]; trivial, by rw [h2]; exact hcw, σ', G',
    by rw [ed, VirtF13.finaliseCapVF_eq _ _ id]; exact hm, hDS', hcv', hsl, hmS, hW',
    fun _ => ⟨J'.st.1.1.rdOf hcv' (Or.inl hphys) (fun q h => h) rfl,
      ⟨fun _ _ _ _ h _ => (by rw [hcv'] at h; cases h), fun _ _ _ _ h _ => (by rw [hcv'] at h; cases h)⟩,
      ⟨fun _ h => (by rw [hcv'] at h; cases h), fun y hy _ w hw => ?_⟩, fun _ h => (by rw [hcv'] at h; cases h)⟩,
    fun _ _ _ e => by rw [h1] at e; cases e⟩
  have h := J'.st.1.2.extv.cap y hy
  rw [hw] at h
  exact (J'.st.1.2.vl.hL w).2 h

end

end

end Fl4Proofs.P3
