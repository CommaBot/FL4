/-
P3 (line mmuAD, gen 42b60, the Architect's order 02:11Z and ruling 05:24Z, option (a)): **`delete(slot, true)` at the
record refines `capDeleteVF`** — P3/DelVF's `delete_fullVF` with the loop run at `WMR MR WVE` / `WMR MR WxVE` (as the
native loop runs at `WMR MR WJL`), `RdVE` / `RzVE`, and the preempted invariant `WpVE`.

* **`zombHypVE`** / **`swapHypVE`**: P3/DelW's `ZombieHypWZ WVE RzVE` / `SwapHypWZ WVE`, thin wrappers over P3/VmDelRec's
  `VmEptDelSt.zombie` / `.swap` (`RzVE` is `RzJ` and the thread's VCPU word `0`, `zombie`'s `hRz`).
* The spec side of `MRV`: **`mtk_finaliseCapVF`** (`finaliseCapVF` keeps `msFT`: P3/VmDelFinSpec's
  `relk_finaliseCapVF` with P3/MachFieldFamT's `mtk_finaliseCap`, the VCPU arms `mtk_getVcpuV` / `mtk_vcpuUpdateV` /
  `mtk_vmReportF` / `mtk_vcpuDetachF`, the EPT / frame / IO-port arms by `fk_guestUnmap` / `fk_ioPortRevoke` at
  `mtk_setObject`). With P3/P3JDelMT's `FinObjHypWRcZG.mrvC` (FL4 side `MRKeepD`) it lifts P3/VmDelHyps' `finHypVE`.
* **`WpVE`**: the deletion's state after a preemption, as `WJPMV` (`WJP`'s shape at a `WMR MR WVE` pre-state, with
  `DomRel` / `MdbOKV`) beside P3/RetVmReset's `VmEptPre`. **`ppHypVE`**: `PPHypDW (WMR MR WVE) WpVE`, by P3/VmDelPP's
  `VmEptDelSt.ppStep` (the record, `MR`, `ValidMachineTime`), `vim_pp` (`ValidIrqMasks`) and P3/XTopJointWJLPP's
  `JAtZB.ppSlots` (`SlotsSame`).
* **`delHypsVE`**: `DelHypsWRZG finaliseCapVF` at `WMR MR WVE` / `WMR MR WxVE` / `WpVE` (`finAgree_vf`; the other
  fields by P3/P3JDelMT's `mrvC` lifts of `rdTrivVE`, `postHypVE`, `zombHypVE`, `swapHypVE`, `emptyHypVE`; `wx` by
  `WVE.x`).
* **`VmEptState.capDelete`**: `delete_fullVF` from a `VmEptState` with the record's three spec facts and `MRV`
  (`FinalHyp` by P3/DelRound's `finalHyp_full`, `Placed` and `DState` from the base).

Premises: the union of the components' — `ArchRefines` [P], `P0.StoreTotal` / `P0.ArchTotal` / `MRKeepD` [P],
`ARKeep` [P], `ZvVirtAgree` [P], the platform's `ticks_to_us` [P], `numDomains = 1`, `MachPlatC` [P], `PPPlatA` [P],
`ARMask` [P]. No named premise added. New file (root import after P3/VmDelHyps).
-/
import Fl4Proofs.P3.VmDelHyps
import Fl4Proofs.P3.DelVF
import Fl4Proofs.P3.RetVmReset
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## `finaliseCapVF` keeps `msFT` -/

section
open Fl4Spec Fl4Proofs.P3.Vs Fl4Proofs.P3.MachT

theorem mtk_getVcpuV (v : ObjRef) : MTK (getVcpu (Z := Unit) v) := fk_of_keepSt (keepSt_getVcpu v)

theorem mtk_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : MTK (vcpuUpdate (Z := Unit) v g) :=
  fk_vcpuUpdate (fun p _ => mtk_setObject p _) v g

/-- `vmReportF` keeps `msFT`; a bounded number of steps (P3/EptFinThreadSpec's `gk_vmReportF` with `MTK` leaves). -/
theorem mtk_vmReportF (t : ObjRef) (badge : Word) : MTK (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  iterate 20 (iterate 20 (try (first | with_reducible exact mtk_getVcpuV _ |
    with_reducible exact mtk_vcpuUpdateV _ _ | mtk_leaf | dk_step0)))

theorem mtk_vcpuDetachF (t : ObjRef) : MTK (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF getTcbVcpu
  refine dk_bind (dk_gets _) fun vo => ?_
  cases vo with
  | none => exact dk_pure _
  | some v =>
    exact dk_bind (mtk_getThreadState' _) fun _ => dk_bind (dk_when _ (mtk_vmReportF _ _)) fun _ =>
      mtk_vcpuUpdateV _ _

/-- **`finaliseCapVF` keeps `msFT`** (module docstring). -/
theorem mtk_finaliseCapVF (c : Cap) (b : Bool) : MTK (finaliseCapVF (Z := Unit) c b) :=
  relk_finaliseCapVF (R := fun σ σ' => msFT σ' = msFT σ) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    mtk_finaliseCap mtk_vcpuDetachF mtk_getVcpuV
    (fun _ _ _ _ _ => fk_guestUnmap (fun p _ => mtk_setObject p _) _ _ _ _ _)
    (fun _ => fk_ioPortRevoke (fun p _ => mtk_setObject p _) _) c b

end

/-! ## The loop's steps and bundle at `WMR MR WVE` -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **P3/DelW's `ZombieHypWZ` at the record** (module docstring). -/
theorem zombHypVE (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64) :
    ZombieHypWZ (L := L) (A := A) (WVE (L := L) arI AR Z H Cs kb) (RzVE (L := L) (A := A) H Cs) Z.th := by
  intro s s' a σ σ' G sl p zt n hW hRz hcd hZF hD1 hD2 hF hsc hA hxn hz hal hoth hmS
  obtain ⟨V, X, XL, Vv, Ac, Lst, D, J, hkb⟩ := hW
  obtain ⟨V2, Ac', Lst', D', J', hks⟩ := J.zombie
    (fun q h => ⟨((hRz q h).1 q h).1, ((hRz q h).1 q h).2.1, ((hRz q h).1 q h).2.2, (hRz q h).2 q h⟩)
    hcd hZF hD1 hD2 hF hsc hA hxn hz hal hoth hmS
  exact ⟨V, X, XL, V2, Ac', Lst', D', J', hks.trans hkb⟩

/-- **P3/DelW's `SwapHypWZ` at the record** (module docstring). -/
theorem swapHypVE (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64) :
    SwapHypWZ (L := L) (A := A) (WVE (L := L) arI AR Z H Cs kb) Z.th := by
  intro s s' a σ σ' G G' sl p zt n hW hn1 hD1 hD2 hF hsw hA hz hpx hG' hcap hmS
  subst hG'
  obtain ⟨V, X, XL, Vv, Ac, Lst, D, J, hkb⟩ := hW
  obtain ⟨V2, Ac', Lst', D', J', hks⟩ := J.swap hn1 hD1 hD2 hF hsw hA hz hpx hcap hmS
  exact ⟨V, X, XL, V2, Ac', Lst', D', J', hks.trans hkb⟩

/-- **The deletion's state after a preemption at the record** [definition] (module docstring; the ruling's `WpVE`):
`WJP`'s shape at a `WMR MR WVE` pre-state (`WJPV`), and `VmEptPre` (`WJPM`'s `JAtPreMV` at `VmEptState`). -/
def WpVE (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop) (Z : XSets) (H : P1.Heap)
    (Cs : Set U64) (kb : U64) (s : S) (a : A) (σ : Fl4Spec.State Unit) (G : MdbGhost) : Prop :=
  (∃ (s0 : S) (a0 : A) (σ0 : Fl4Spec.State Unit), WMR MR (WVE (L := L) arI AR Z H Cs kb) s0 a0 σ0 G ∧
    sched.preemption_point st arI s0 a0 = ok (.Err .Preempted, s, a) ∧
    (.error (), σ) ∈ ((Fl4Spec.preemptionPoint (Z := Unit)).run σ0).1 ∧
    DomRel (L.mem s) (L.ksb s) σ ∧ MdbOKV (L.ksb s) (L.mem s) G) ∧
  ∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s a σ

set_option maxHeartbeats 4000000 in
/-- **P3/DelW's `PPHypDW` at `WMR MR WVE` / `WpVE`** (module docstring). -/
theorem ppHypVE (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hM : MachPlatC arI MR) (hPA : PPPlatA arI AR) (Z : XSets) [VxE Z] (H : P1.Heap) (Cs : Set U64) (kb : U64) :
    PPHypDW (L := L) arI (WMR MR (WVE (L := L) arI AR Z H Cs kb)) (WpVE (L := L) arI AR MR Z H Cs kb) Z.th := by
  intro s a σ G _ ⟨⟨V, X, XL, Vv, Ac, Lst, D, J, hkb⟩, hR, hV, hVI⟩
  have B := J.st.1.1
  obtain ⟨⟨r1, s', a'⟩, hr, ⟨σ', hc, hX', hok, hR', hV'⟩, -, hw⟩ :=
    spec_exists (WP.spec_and (J.ppStep hAK hA hnd hM hPA hR hV) (P1.sched.preemption_point.pp hA s a B.blk))
  rw [hr, WP.spec_ok]
  simp only at hc hX' hok hR' hV' hw ⊢
  have hSS : SlotsSame Z.th (L.mem s) (L.mem s') := B.ppSlots arI hw
  have hks : L.ksb s' = L.ksb s := hw.1
  have hVI' : ValidIrqMasks σ' := hc.elim (fun h => vim_pp h.2 hVI) (fun h => vim_pp h.2 hVI)
  refine ⟨hSS, σ', hc, hX'.rel.2.1, ?_⟩
  rcases hc with ⟨rfl, -⟩ | ⟨rfl, hm⟩
  · obtain ⟨Ac', Lst', J'⟩ := hok rfl
    exact ⟨⟨V, X, XL, Vv, Ac', Lst', D, J', hks.trans hkb⟩, hR', hV', hVI'⟩
  · exact ⟨⟨s, a, σ, ⟨⟨V, X, XL, Vv, Ac, Lst, D, J, hkb⟩, hR, hV, hVI⟩, hr, hm, hX'.rel.2.2.2.1,
      hX'.rel.2.2.2.2.1⟩, V, X, XL, Z.mv G Vv, H, Cs, Ac, Lst, D, s, a, σ,
      ⟨J.st, inferInstance, J.ns, J.pp, hR, hV, hVI⟩, hr, hm⟩

/-- **P3/DelW's `DelHypsWRZG finaliseCapVF` at the record** (module docstring). -/
theorem delHypsVE [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) (hK : ARKeep arI AR) (hVA : ZvVirtAgree arI)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlatC arI MR) (hKD : MRKeepD arI MR) (hPA : PPPlatA arI AR)
    (hAM : ARMask arI AR) (Z : XSets) [VxE Z] (H : P1.Heap) (Cs : Set U64) (kb : U64) :
    DelHypsWRZG (L := L) arI Fl4Spec.finaliseCapVF (WMR MR (WVE (L := L) arI AR Z H Cs kb))
      (WMR MR (WxVE (L := L) arI AR Z H Cs kb)) (WpVE (L := L) arI AR MR Z H Cs kb)
      (RdVE (L := L) (A := A) Z.th H Z.vx) (RzVE (L := L) (A := A) H Cs) Z.th := by
  have hT := hD.2.1
  have hmask : ∀ (a : A) (irq : U64) (b : Bool), ∃ a', arI.mask_irq a irq b = ok a' := fun a i m => by
    obtain ⟨a', h, -⟩ := spec_exists (hT.mask_irq a i m); exact ⟨a', h⟩
  have hfree : ∀ (a : A) (irq : U64), ∃ a', arI.irq_free a irq = ok a' := fun a i => by
    obtain ⟨a', h, -⟩ := spec_exists (hT.irq_free a i); exact ⟨a', h⟩
  exact ⟨finAgree_vf, (finHypVE arI hA hD hK hVA hticks Z H Cs kb).mrvC arI hM hKD hT mtk_finaliseCapVF,
    (rdTrivVE arI Z H Cs kb).mrvC, ppHypVE arI hK hT hnd hM hPA Z H Cs kb,
    (postHypVE arI hAM hmask hfree Z H Cs kb).mrvC arI hM hKD, (zombHypVE arI Z H Cs kb).mrvC hM,
    (swapHypVE arI Z H Cs kb).mrvC hM, (emptyHypVE arI Z H Cs kb).mrvC hM,
    fun _ _ _ _ h => ⟨WVE.x arI h.1, h.2⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`delete(slot, true)` at `VmEptState` refines `capDeleteVF`** (module docstring): P3/DelVF's `delete_fullVF` at
`delHypsVE`, from a `VmEptState` with `NoSwitch`, `SpecGlob`, `PPR0` (the record) and `MRV`. -/
theorem VmEptState.capDelete [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) (hK : ARKeep arI AR) (hVA : ZvVirtAgree arI)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlatC arI MR) (hKD : MRKeepD arI MR) (hPA : PPPlatA arI AR)
    (hAM : ARMask arI AR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hns : Vs.NoSwitch σ) (hsg : SpecGlob σ)
    (hp0 : PPR0 σ) (hmv : MRV MR a σ)
    (K : Nat) (hKc : ∀ p r, Z.th p = some (.cnode r) → 2 ^ r ≤ K) (hK6 : 6 ≤ K)
    (sl : Fl4Spec.CslotPtr) (hAs : AbsSlot Z.th sl) (hxn : capV (L.mem s) (cslotAddr sl) ≠ .Null)
    (hbound : psiD (L.mem s) Z.G + 2 * K + 2 < 2 ^ 64 - 1) :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => ∃ σ' G', DState (L := L) Z.th r.2.1 σ' G' ∧
      psiD (L.mem r.2.1) G' ≤ psiD (L.mem s) Z.G ∧ (nnS G').card ≤ (nnS Z.G).card ∧
      MdbStep (L.mem s) Z.G (L.mem r.2.1) G' ∧
      ((r.1 = .Ok () ∧ (.ok (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1 ∧
          psiD (L.mem r.2.1) G' < psiD (L.mem s) Z.G ∧ capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
          ∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → ChgZ (L.mem s) (L.mem r.2.1) y) ∨
        (r.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1)) ∧
      WPost (WMR MR (WVE (L := L) arI AR Z H Cs (L.ksb s))) (WpVE (L := L) arI AR MR Z H Cs (L.ksb s))
        r.1 r.2.1 r.2.2 σ' G' ⦄ := by
  have B := J.1.1
  have hDS : DState (L := L) Z.th s σ Z.G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  have hP : Placed Z.th := B.xtop.rel.1
  exact delete_fullVF arI _ _ _ _ _ Z.th hP (finalHyp_full Z.th hP)
    (delHypsVE arI hA hD hK hVA hticks hnd hM hKD hPA hAM Z H Cs (L.ksb s)) K hKc hK6 sl hAs s a σ Z.G hDS
    ⟨⟨V, X, XL, Z.vs, Ac, Lst, D, ⟨J, hns, hsg, hp0⟩, rfl⟩, hmv⟩ hxn hbound

end

end

end Fl4Proofs.P3
