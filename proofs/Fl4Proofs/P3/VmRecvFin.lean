import Fl4Proofs.P3.VmEntryS3Fault
import Fl4Proofs.P3.VmRecvS
import Fl4Proofs.P3.VmFinVF
import Fl4Proofs.P3.VmFinishR
import Fl4Proofs.P3.SpecInvSiG
import Fl4Proofs.P3.SpecInvAllO6
import Fl4Proofs.P3.SpecInvSgI6
import Fl4Proofs.P3.SpecInvFoG6
import Fl4Proofs.P3.XTopJointKEntryU13

/-!
P3 (line mmuAD, Stage 3, finish facts of `handle_recv`; spec side and the VM / R state records).

* `recvFinFrames`: the spec frames of `handleRecv` the finish reads: `DomListOK`, `FpuOwnOK`, `RvmSub` (no thread becomes
  `runningVM`), `IdleVtS` (the family bundle `VmFin.VG`) and the idle thread.
* `JAtZB.idleTcb`, `JAtZRB.idleTcb`, `JAtZRB.onCoreTcb`, `JAtZRB.vmOrcAcross`, `JAtZRB.kfinVE_ofFacts`: the R siblings of the
  V finish-fact producers.
* `VmEptState.recvFinishFacts`: a `handleRecv` outcome with a `VEAnyS` post carries `FinishFactsS3`.
* `VEAnyS.finish`: FL4's `finish` at a `VEAnyS` state with its finish facts, against `fl4KernelExitVF`.

No new named premise. [J] the entry-state finish facts (`FinishFactsS3`, `VmFin.VG`). [P] `P0.ArchTotal`, `FpuImplDet`,
`FpuWriteDet`, `SetDlDet`, the existing finish platform facts.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc
  Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvDom

noncomputable section

section Spec

set_option maxHeartbeats 4000000 in
/-- **The spec frames of `handleRecv` the finish reads** (module docstring). -/
theorem recvFinFrames (b c : Bool) {σ : State Unit} {z : Unit × State Unit}
    (hz : z ∈ (handleRecv (Z := Unit) b c σ).1)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hG : VmFin.VG σ) :
    DomListOK z.2 ∧ FpuOwnOK z.2 ∧ RvmSub σ z.2 ∧ SInvIV.IdleVtS z.2 := by
  refine ⟨domListOK_of_dlV (dl_handleRecv b c σ z hz) hDom, ?_, ?_, ?_⟩
  · obtain ⟨hOwn, hFpu'⟩ := SInvF.oi_handleRecv b c σ ⟨rfl, hFo⟩ z hz
    exact fun o ho => hFpu' o (hOwn.symm.trans ho)
  · exact SInvAll.oi_handleRecv
      (N := ⟨.runningVM, fun o => ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM, Or.inr rfl⟩)
      b c σ (fun _ x hp hs => ⟨x, hp, hs⟩) z hz
  · exact SInvIV.idleVtS_step (SInvIV.iksi_of_ik fun N t => SInvIV.iw_handleRecv b c)
      (fun K => SInvG.idk_handleRecv b c) hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 z hz

theorem recvFinIdle (b c : Bool) {σ : State Unit} {z : Unit × State Unit}
    (hz : z ∈ (handleRecv (Z := Unit) b c σ).1) : z.2.idleThread = σ.idleThread :=
  SInvG.idk_handleRecv (N := σ.idleThread) b c σ rfl z hz

set_option maxHeartbeats 4000000 in
/-- The spec frames of `handleYield` the finish reads (the `handleRecv` bundle's sibling). -/
theorem yieldFinFrames {σ : State Unit} {z : Unit × State Unit}
    (hz : z ∈ (handleYield (Z := Unit) σ).1)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hG : VmFin.VG σ) :
    DomListOK z.2 ∧ FpuOwnOK z.2 ∧ RvmSub σ z.2 ∧ SInvIV.IdleVtS z.2 ∧ z.2.idleThread = σ.idleThread := by
  refine ⟨domListOK_of_dlV (dl_handleYield σ z hz) hDom, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hOwn, hFpu'⟩ := SInvF.oi_handleYield σ ⟨rfl, hFo⟩ z hz
    exact fun o ho => hFpu' o (hOwn.symm.trans ho)
  · exact SInvAll.oi_handleYield
      (N := ⟨.runningVM, fun o => ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM, Or.inr rfl⟩)
      σ (fun _ x hp hs => ⟨x, hp, hs⟩) z hz
  · exact SInvIV.idleVtS_step (SInvIV.iksi_of_ik fun N t => SInvIV.iw_handleYield)
      (fun K => SInvG.idk_handleYield) hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 z hz
  · exact SInvG.idk_handleYield (N := σ.idleThread) σ rfl z hz

end Spec

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
  {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
  {MR : A → Fl4Spec.MachineState → Prop}
  {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
  {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
  {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The idle thread is a spec TCB at a `JAtZB` state. -/
theorem JAtZB.idleTcb (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∃ x, σ.kheap σ.idleThread = some (.tcb x) := by
  obtain ⟨Q, R, hc, hs⟩ := J.xtop.fin.1.1.1.lists
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hth := (hJ.tcb _).2 (J.zH.1 _ hc.idleT)
  obtain ⟨x, hkx, -⟩ := J.xtop.rel.2.1.1.tcb _ hth
  exact ⟨x, by rw [hs.idleTh]; exact hkx⟩

/-- The idle thread is a spec TCB at a `JAtZRB` state. -/
theorem JAtZRB.idleTcb (J : JAtZRB (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∃ x, σ.kheap σ.idleThread = some (.tcb x) := by
  obtain ⟨Q, R, hc, hs⟩ := J.xtop.fin.1.1.1.lists
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hth := (hJ.tcb _).2 (J.zH.1 _ hc.idleT)
  obtain ⟨x, hkx, -⟩ := J.xtop.rel.2.1.1.tcb _ hth
  exact ⟨x, by rw [hs.idleTh]; exact hkx⟩

/-- A TCB covered by the joint scheduler relation is on the executing core (R state). -/
theorem JAtZRB.onCoreTcb (B : JAtZRB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {t : Fl4Spec.ObjRef} {x : Fl4Spec.Tcb} (hk : σ.kheap t = some (.tcb x)) :
    v3OnCore st s t = true := by
  obtain ⟨u, hu, rfl⟩ := B.obj.tcb t x hk
  obtain ⟨Q, R, hC, _⟩ := B.xtop.fin.1.1.1.lists
  have e : ({ bv := u.bv } : U64) = u := by cases u; rfl
  unfold v3OnCore
  simp only [e, hC.aff u hu, hC.cur, decide_true]

/-- `VmOrc` from a V state to an R state under `RvmSub`. -/
theorem JAtZB.vmOrcAcrossR {Z' : XSets} {H' : P1.Heap} {Cs' Ac' D' : Set U64} {Lst' : U64 → List U64}
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (B' : JAtZRB (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' σ')
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) (hR : RvmSub σ σ') :
    VmOrc st on rc s' σ' := by
  intro t x hk hx
  obtain ⟨y, hy, hry⟩ := hR t x hk hx
  have h0 := (hO t y hy hry).1.trans (B.onCoreTcb hy)
  exact ⟨h0.trans (B'.onCoreTcb hk).symm, fun h => by rw [h0] at h; cases h⟩

/-- The R sibling of `JAtZB.kfinVE_ofFacts`. -/
theorem JAtZRB.kfinVE_ofFacts
    (J : JAtZRB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) :
    KFinVE (L := L) arI on rc Z H Cs s σ := by
  have hD : DomRel (L.mem s) (L.ksb s) σ := J.xtop.rel.2.2.2.1
  have hNd : NdOK (L := L) s σ := by
    refine ⟨hD, hDom, ?_⟩
    rw [hD.2.2.2, hDom.idx0 hD.1]; rfl
  exact ⟨Or.inr hNd, hO, ⟨archSwFT_of hFpu hFW hAT, archSwFI_of hAT⟩,
    archNdF_of hFpu, hFo, hIdle⟩

variable (arI AR)

/-- **The finish facts of a `handleRecv` outcome** (module docstring). -/
theorem VmEptState.recvFinishFacts
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (b c : Bool)
    {z : Unit × State Unit} (hz : z ∈ (handleRecv (Z := Unit) b c σ).1)
    {s' : S} {a' : A} (hV' : VEAnyS (L := L) arI AR s' a' z.2)
    {on rc : ObjRef → Bool} (hI : FinishFactsS3 (st := st) (L := L) on rc s σ) (hG : VmFin.VG σ) :
    FinishFactsS3 (st := st) (L := L) on rc s' z.2 := by
  obtain ⟨hO, hDom, hFo, -⟩ := hI
  obtain ⟨hD', hF', hR, hV⟩ := recvFinFrames b c hz hDom hFo hG
  rcases hV' with ⟨V', X', XL', Z', H', Cs', Ac', Lst', D', _, J'⟩ | ⟨V', X', XL', Z', H', Cs', Ac', Lst', D', _, J'⟩
  · exact ⟨J.1.1.vmOrcAcross J'.1.1 hO hR, hD', hF', SInvR.G5.idleVt_of J'.1.1.idleTcb hV⟩
  · exact ⟨J.1.1.vmOrcAcrossR J'.1.1 hO hR, hD', hF', SInvR.G5.idleVt_of J'.1.1.idleTcb hV⟩

/-- **The finish facts of a `handleYield` outcome.** -/
theorem VmEptState.yieldFinishFacts
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {z : Unit × State Unit} (hz : z ∈ (handleYield (Z := Unit) σ).1)
    {s' : S} {a' : A} (hV' : VEAnyX (L := L) arI AR s' a' z.2)
    {on rc : ObjRef → Bool} (hI : FinishFactsS3 (st := st) on rc s σ) (hG : VmFin.VG σ) :
    FinishFactsS3 (st := st) on rc s' z.2 := by
  obtain ⟨hO, hDom, hFo, -⟩ := hI
  obtain ⟨hD', hF', hR, hV, -⟩ := yieldFinFrames hz hDom hFo hG
  obtain ⟨V', X', XL', Z', H', Cs', Ac', Lst', D', _, J'⟩ := hV'
  exact ⟨J.1.1.vmOrcAcross J'.1.1 hO hR, hD', hF', SInvR.G5.idleVt_of J'.1.1.idleTcb hV⟩

end

set_option maxHeartbeats 4000000 in
/-- **FL4's `finish` at a `VEAnyS` state with its finish facts**, against `fl4KernelExitVF` (module docstring). -/
theorem VEAnyS.finish {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
    {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (hV : VEAnyS (L := L) arI AR s a σ)
    {on rc : Fl4Spec.ObjRef → Bool} (hF : FinishFactsS3 (st := st) (L := L) on rc s σ) :
    syscall.finish st arI s a ⦃ r => ∃ σ', ((), σ') ∈ (Fl4Spec.fl4KernelExitVF (Z := Unit) on rc σ).1 ∧
      VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  obtain ⟨hO, hD, hFo, hI⟩ := hF
  rcases hV with ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, _, J⟩ | ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, _, J⟩
  · have F := J.1.1.kfinVE_ofFacts hAT hFpu hFW hD hFo hI hO
    refine WP.spec_mono (J.finishVF hAT hVA hARI.toARKeep hmb F.orc F.hd hnd
      (sniHyp_of hAT hDL) (sendHyp_of hAT) hT hRef F.arch F.archNd F.fo F.idle hmax htu) ?_
    rintro r ⟨σ', hmem, _, _, _, _, J'⟩
    exact ⟨σ', hmem, J'.anyX arI⟩
  · have F := J.1.1.kfinVE_ofFacts hAT hFpu hFW hD hFo hI hO
    refine WP.spec_mono (J.finishVF hAT hVA hARI.toARKeep hmb F.orc F.hd hnd
      (sniHyp_of hAT hDL) (sendHyp_of hAT) hT hRef F.arch F.archNd F.fo F.idle hmax htu) ?_
    rintro r ⟨σ', hmem, V', Ac', Lst', D', J'⟩
    exact ⟨σ', hmem, J'.anyX arI⟩

end

end Fl4Proofs.P3
