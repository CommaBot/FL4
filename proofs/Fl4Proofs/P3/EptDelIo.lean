/-
P3 (line mmuAD, gen 42b46, the ruling's item 1): **the delete of a slot holding an IO-port cap at `VmEptState`, final
or not** — FL4's `cdt::delete(slot, true)` of `IoPort f l w` (`finalise_slot_immediate`'s one round: P3/EptFinIo's
`VmEptState.finIoPort`, then `empty_slot` with the cleanup cap `IoPort f l w` when final, `Null` otherwise) against the
spec's `capDeleteVF` (`finaliseCapVF` of the `ioPortCap`, then `empty_slot` with the cleanup cap, whose
`post_cap_deletion` is `free_ioport_range`).

* **Not final**: the cleanup cap is null; the emptying is P3/EptDelRoot's `JAtZB.delStep` (its `hap0` widened this gen
  to `physF c = false ∨ FrApartH H c`: an IO-port cap is not physical, `physF_ioPort`), `VcpuCore` / `EptCore` after
  by `VcpuCore.ofEmpty` / `EptCore.ofEmpty` (**`VmEptState.ofEmptyIo`**: the emptied cap is no `Vcpu`, `Thread` or
  `Ept` cap).
* **Final**: P3/DelEmpty's **`empty_stepWR1`** (`empty_stepWR'` with its `post_cap_deletion` premise asked of the one
  cleanup cap, generalised in place this gen) at the invariant "`VmEptState V X XL` at the current ghost, `ksb` kept":
  the emptying as above (`JAtZB.emptyL`, `ofEmptyIo`), then **`VmEptState.postIo`**.
* **`post_cap_deletion` of an IO-port cap at `JAtZB`** (**`JAtZB.postIo`**): P3/XTopPostDel's `post_ioX` at `JAtZB`
  (`JAtZB.ioLay`, generalised in place this gen from `JAtZ.ioLay`), `JAtZB` after by `jowes_ksDB` and
  `JAtZB.cs_frameK` (the debug words kept: `KsW` writes), with the write footprint **`IoBW`** finer than `KsW`
  (**`post_io_foot`**: `free_ioports` writes only bitmap words `ksb + 5344 + 8 w`, `w < 1024`). An `IoBW` word is a
  `KsW` word (**`ioBW_ksW`**), an `OObj` word (**`ioBW_oobj`**) and not the VCPU-list head `ksb + 80`
  (**`ioBW_nh`**); the ASID-table and EPT words lie outside the kernel-state block's first 13568 bytes
  (`VObj`, `EptCore.ks`), so they are missed as well. The spec's step is `ioMaskSt` (**`post_io_eq`**): the heap and
  the ASID table kept. **`VmEptState.postIo`**: `VmEptState.ofB` across it.
* **`VmEptState.delIoPort`**: from `VmEptState V X XL` and a slot holding `IoPort f l w` with `f ≤ l < 2^16`, FL4's
  delete ends in `Ok ()`, an outcome of `capDeleteVF`, `VmEptState V X XL` at the new ghost, the slot null, every other
  slot and `ksb` kept.

(gen 42b59) **`JAtZB.ofPostX`** (`JAtZB.postIo`'s rebuild across a cleanup's kernel-state step, out of its proof),
**`VmEptState.postIoK`** (`postIo` with the spec's `KsStep`; `postIo` its projection) and **`VmEptState.postIrqK`** (an
IRQ handler cap's cleanup: P3/XTopPostDel's `post_irqXW`, the IRQ's state word only), for P3/VmDelTriv's `postHypVE`.

Premises: `ARKeep arI AR` [P] (existing, through `finIoPort`); `ARMask` [P] with `mask_irq` / `irq_free` totality
(`postIrqK`, as P3/XTopJointWJLPP's `jPostDelHypL`). No named premise added. No route through `JAtZV3`.
-/
import Fl4Proofs.P3.EptFinIo
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-- **The IO-port bitmap's words** (`ioA kb w`, `w < 1024`). -/
def IoBW (kb b : U64) : Prop := ∃ w : U64, w.val < 1024 ∧ b = ioA kb w

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]

/-- An `IoBW` word is a `KsW` word. -/
theorem ioBW_ksW {kb b : U64} (hf : kb.val + 13568 ≤ 2 ^ 64) (h : IoBW kb b) : KsW kb b := by
  obtain ⟨w, hw, rfl⟩ := h
  have hv := ioA_val hf hw
  have hK : (⟨BitVec.ofNat 64 (5344 + 8 * w.val)⟩ : U64).val = 5344 + 8 * w.val := by
    show (BitVec.ofNat 64 _).toNat = _; simp; omega
  exact ⟨⟨BitVec.ofNat 64 (5344 + 8 * w.val)⟩, by rw [hK]; omega, by rw [hK]; omega, by rw [hK]; omega,
    by rw [hK, hv]; omega, by rw [hK]; omega⟩

/-- An `IoBW` word is an `OObj` word (the kernel-state block past the IRQ node). -/
theorem ioBW_oobj {s : S} {σ : Fl4Spec.State Unit} {N T C E R : Set U64} {B : Set (U64 × Fl4Spec.Word)} {c b : U64}
    (hf : (L.ksb s).val + 13568 ≤ 2 ^ 64) (h : IoBW (L.ksb s) b) : Vs.OObj st N T C E R B c s σ b := by
  obtain ⟨w, hw, rfl⟩ := h
  have hv := ioA_val hf hw
  exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr (by omega)⟩)

/-- An `IoBW` word is not the VCPU-list head word. -/
theorem ioBW_nh {s : S} {b : U64} (hf : (L.ksb s).val + 13568 ≤ 2 ^ 64) (h : IoBW (L.ksb s) b) :
    b ≠ P1.vHeadA st s := by
  obtain ⟨w, hw, rfl⟩ := h
  intro e
  have hv := ioA_val hf hw
  have hh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val hf
  rw [e] at hv
  omega

end

section
open Fl4Spec Fl4Proofs.P3.Det

/-- **The spec's `post_cap_deletion` of an IO-port cap** has the one outcome `ioMaskSt`. -/
theorem post_io_eq {σ σ' : State Unit} {f l o : U64}
    (h : ((), σ') ∈ (postCapDeletion (Z := Unit) (absCap (.IoPort f l o)) σ).1) :
    σ' = ioMaskSt (BitVec.ofNat 16 f.val) (BitVec.ofNat 16 l.val) false σ := by
  have hd : Det (setIoportMask (Z := Unit) (BitVec.ofNat 16 f.val) (BitVec.ofNat 16 l.val) false) := by
    unfold setIoportMask
    exact det_bind (det_gets _) fun _ => det_bind (det_pure' _) fun _ => det_modify _
  exact congrArg Prod.snd (hd.det σ _ _ h (setIoportMask_mem _ _ _ σ))

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}

/-- **`free_ioports`' footprint**: bitmap words only (`set_mask_spec`). -/
theorem post_io_foot {th : TypedHeap} {s : S} {a : A} (hIo : IoLayout th (L.ksb s)) (f l o : U64)
    (hfl : f.val ≤ l.val) (hl : l.val < 65536) :
    objects.post_cap_deletion st arI s a (.IoPort f l o) ⦃ r => P1.WritesIn st s r.1 (IoBW (L.ksb s)) ⦄ := by
  unfold objects.post_cap_deletion ioport.free_ioports
  simp only
  refine WP.spec_bind (set_mask_spec hIo s rfl f l hfl hl false) ?_
  intro s1 hM
  rw [WP.spec_ok]
  exact ⟨hM.1, hM.2.1, fun b hb hn => hM.2.2.1 b hb fun w hw e => hn ⟨w, hw, e⟩⟩

end

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **`JAtZB` across a cleanup's kernel-state step** (gen 42b59: `JAtZB.postIo`'s rebuild, shared with
`JAtZB.postIrq`): the slots kept, `KsW` writes, the spec's `KsStep`, `XTopAt` after. -/
theorem JAtZB.ofPostX (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (hSS : SlotsSame Z.th (L.mem s) (L.mem s')) (hw : P1.WritesIn st s s' (KsW (L.ksb s))) (hO : KsStep σ σ')
    (hX' : XTopAt (L := L) AR Z s' a' σ') :
    ∃ (Ac' : Set U64) (Lst' : U64 → List U64), JAtZB (L := L) arI AR Z H Cs Ac' Lst' D s' a' σ' := by
  obtain ⟨Ac', Lst', R⟩ := jowes_ksDB arI s s' a a' σ σ' hw hO Z H Cs Ac Lst D rfl B hX'
  exact ⟨Ac', Lst', B.cs_frameK (hvn := B.vsKs hw) hw.1 hX' (KBack.of_kheap hO.kh) (IpcFrKeep.of_kheap hO.kh)
    (B.carry.frame subset_rfl (IpcFrKeep.of_kheap hO.kh) (KSz.of_kheap hO.kh)) (JCs.sameB B hSS (KSz.of_kheap hO.kh)) R
    (Vs.VsSlotsT.of_eq fun y hy => hSS.capV hy) hSS (dbgKeep_of_writes B.blk hw fun _ hb => B.ksW_notDbg hb) hO.idle⟩

set_option maxHeartbeats 4000000 in
/-- **An IO-port cap's `post_cap_deletion` at `JAtZB`** (module docstring). -/
theorem JAtZB.postIo (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {f l o : U64} (hfl : f.val ≤ l.val)
    (hl : l.val < 65536) :
    objects.post_cap_deletion st arI s a (.IoPort f l o) ⦃ r =>
      SlotsSame Z.th (L.mem s) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s ∧ ∃ σ',
        ((), σ') ∈ (Fl4Spec.postCapDeletion (Z := Unit) (absCap (.IoPort f l o)) σ).1 ∧
        CRel Z.th (L.mem r.1) σ' Z.G ∧ P1.WritesIn st s r.1 (IoBW (L.ksb s)) ∧ KsStep σ σ' ∧
        σ'.archState.x64AsidTable = σ.archState.x64AsidTable ∧
        ∃ (Ac' : Set U64) (Lst' : U64 → List U64), JAtZB (L := L) arI AR Z H Cs Ac' Lst' D r.1 r.2 σ' ⦄ := by
  refine WP.spec_mono (WP.spec_and (post_ioX arI B.xtop B.ks B.ioLay f l o hfl hl)
    (post_io_foot (arI := arI) (a := a) B.ioLay f l o hfl hl)) ?_
  rintro ⟨s', a'⟩ ⟨⟨hSS, hks, σ', hm, hCR, hw, hO, hX'⟩, hwI⟩
  obtain ⟨Ac', Lst', B'⟩ := B.ofPostX hSS hw hO hX'
  have hat : σ'.archState.x64AsidTable = σ.archState.x64AsidTable := by rw [post_io_eq hm]; rfl
  exact ⟨hSS, hks, σ', hm, hCR, hwI, hO, hat, Ac', Lst', B'⟩

/-- **An IO-port cap's `post_cap_deletion` keeps `VmEptState`, with the spec's `KsStep`** (gen 42b59, for the record's
`post`; `VmEptState.postIo` its projection). -/
theorem VmEptState.postIoK (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {f l o : U64}
    (hfl : f.val ≤ l.val) (hl : l.val < 65536) :
    objects.post_cap_deletion st arI s a (.IoPort f l o) ⦃ r =>
      SlotsSame Z.th (L.mem s) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s ∧ ∃ σ',
        ((), σ') ∈ (Fl4Spec.postCapDeletion (Z := Unit) (absCap (.IoPort f l o)) σ).1 ∧
        CRel Z.th (L.mem r.1) σ' Z.G ∧ KsStep σ σ' ∧
        ∃ (Ac' : Set U64) (Lst' : U64 → List U64),
          VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ⦄ := by
  refine WP.spec_mono (J.1.1.postIo hfl hl) ?_
  rintro r ⟨hSS, hks, σ', hm, hCR, hw, hO, hat, Ac', Lst', B'⟩
  have hf := J.1.1.kern.ksbFit
  exact ⟨hSS, hks, σ', hm, hCR, hO, Ac', Lst', J.ofB B' hw (fun b hb => ioBW_oobj hf hb) (fun b hb => ioBW_nh hf hb)
    (J.1.1.vkeep_of hw fun _ hb => J.1.1.ksW_nv (ioBW_ksW hf hb)) hO.kh hat⟩

/-- **An IO-port cap's `post_cap_deletion` keeps `VmEptState`** (module docstring; `VmEptState.ofB` with the `IoBW`
footprint; gen 42b59: `postIoK`'s projection). -/
theorem VmEptState.postIo (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {f l o : U64}
    (hfl : f.val ≤ l.val) (hl : l.val < 65536) :
    objects.post_cap_deletion st arI s a (.IoPort f l o) ⦃ r =>
      SlotsSame Z.th (L.mem s) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s ∧ ∃ σ',
        ((), σ') ∈ (Fl4Spec.postCapDeletion (Z := Unit) (absCap (.IoPort f l o)) σ).1 ∧
        CRel Z.th (L.mem r.1) σ' Z.G ∧
        ∃ (Ac' : Set U64) (Lst' : U64 → List U64),
          VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ⦄ :=
  WP.spec_mono (J.postIoK hfl hl) fun _ ⟨h1, h2, σ', h3, h4, _, h5⟩ => ⟨h1, h2, σ', h3, h4, h5⟩

set_option maxHeartbeats 4000000 in
/-- **An IRQ handler cap's `post_cap_deletion` keeps `VmEptState`, with the spec's `KsStep`** (gen 42b59, for the
record's `post`): P3/XTopPostDel's `post_irqXW`, `JAtZB.ofPostX`, then `VmEptState.ofB` over the IRQ's one state word
(an `OObj` word below the IRQ node, not the VCPU-list head), the spec's heap and ASID table kept (`setIrqSt`). From
`ARMask` [P] and the platform's `mask_irq` / `irq_free` totality, as P3/XTopJointWJLPP's `jPostDelHypL`. -/
theorem VmEptState.postIrqK (hAM : ARMask arI AR)
    (hmask : ∀ (a : A) (irq : U64) (b : Bool), ∃ a', arI.mask_irq a irq b = ok a')
    (hfree : ∀ (a : A) (irq : U64), ∃ a', arI.irq_free a irq = ok a')
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {irq : U64} (hirq : irq.val < 128) :
    objects.post_cap_deletion st arI s a (.IrqHandler irq) ⦃ r =>
      SlotsSame Z.th (L.mem s) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s ∧ ∃ σ',
        ((), σ') ∈ (Fl4Spec.postCapDeletion (Z := Unit) (absCap (.IrqHandler irq)) σ).1 ∧
        CRel Z.th (L.mem r.1) σ' Z.G ∧ KsStep σ σ' ∧
        ∃ (Ac' : Set U64) (Lst' : U64 → List U64),
          VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ⦄ := by
  have B := J.1.1
  refine WP.spec_mono (post_irqXW arI hAM B.xtop B.ks B.intL hmask hfree irq hirq) ?_
  rintro r ⟨hSS, hks, σ', hm, hCR, hw, hO, hX', hw1, rfl⟩
  obtain ⟨Ac', Lst', B'⟩ := B.ofPostX hSS hw hO hX'
  have hv := irqStA_val B.kern.ksbFit hirq
  have hh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
  exact ⟨hSS, hks, _, hm, hCR, hO, Ac', Lst', J.ofB B' hw1
    (fun b hb => by subst hb; exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩))
    (fun b hb e => by subst hb; rw [e] at hv; omega) (B.vkeep_of hw fun _ hb => B.ksW_nv hb) hO.kh rfl⟩

/-- **`VmEptState` across the emptying of a slot holding an IO-port cap** (`VcpuCore.ofEmpty`, `EptCore.ofEmpty`: the
cap is no `Vcpu`, `Thread` or `Ept` cap). -/
theorem VmEptState.ofEmptyIo (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {x f l w : U64}
    (hcx : capV (L.mem s) x = .IoPort f l w) {G' : MdbGhost} {Ac' : Set U64} {Lst' : U64 → List U64}
    {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (B' : JAtZB (L := L) arI AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' s' a' σ') (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hcp : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y) (hx0 : capV (L.mem s') x = .Null)
    (hmS : MdbStep (L.mem s) Z.G (L.mem s') G') (hcn : Ipc.CnK σ σ') :
    VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' s' a' σ' :=
  ⟨⟨B', J.1.2.ofEmpty J.1.1 hw hcp hx0 (fun v h => by rw [hcx] at h; cases h) (fun t h => by rw [hcx] at h; cases h)
      hmS hcn⟩,
    J.2.ofEmpty J.1.1 hw hcp hx0 hcn (fun p lv a1 v h _ => by rw [hcx] at h; cases h)
      (fun p lv a1 v h _ => by rw [hcx] at h; cases h)⟩

set_option maxHeartbeats 4000000 in
/-- **The delete of a slot holding an IO-port cap at `VmEptState`, final or not** (module docstring). -/
theorem VmEptState.delIoPort [Fl4Proofs.P1.PlainStore st] (hK : ARKeep arI AR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {sl : Fl4Spec.CslotPtr} {f l w : U64} (hAs : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.IoPort f l w)) (hfl : f.val ≤ l.val) (hl : l.val < 65536) :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => r.1 = .Ok () ∧
      ∃ (σ' : Fl4Spec.State Unit) (G' : MdbGhost) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        (.ok (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1 ∧
        VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' r.2.1 r.2.2 σ' ∧
        capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s) y) ∧
        L.ksb r.2.1 = L.ksb s ⦄ := by
  have B := J.1.1
  have hP := B.xtop.rel.1
  have hR := B.xtop.rel.2.1.1
  have hDS : DState (L := L) Z.th s σ Z.G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  obtain ⟨fin, hfin, hNF, -⟩ := finalHyp_full Z.th hP s σ Z.G sl _ hDS hAs hc (fun h => by cases h)
  have hfe : fin = decide (Fl4Spec.isFinalCap' (absCap (.IoPort f l w)) σ) := hNF (Or.inl ⟨trivial, rfl⟩)
  obtain ⟨⟨cs, s1, a1⟩, hr, hcs, σ1, Ac1, Lst1, hfc, J1, hSS, hks1⟩ := spec_exists (J.finIoPort hK hfl hl fin)
  have hcs' : cs = (.Null, if fin then .IoPort f l w else .Null) := hcs
  subst hcs'
  have B1 := J1.1.1
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = .IoPort f l w := by
    rw [hSS.capV hAs.isSlot]; exact capV_of_capAt hc
  cases fin with
  | false =>
    have hf1 : objects.finalise_cap st arI s a (.IoPort f l w) false false = ok ((.Null, .Null), s1, a1) := hr
    have hfc' : ((.nullCap, .nullCap), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap (.IoPort f l w))
        (decide (Fl4Spec.isFinalCap' (absCap (.IoPort f l w)) σ)) σ).1 := by
      rw [← hfe]; exact hfc
    refine WP.spec_mono (JAtZB.delStep arI hAs hc hR (by intro h; cases h) (by simp [absCap])
      (Or.inl (physF_ioPort f l w)) (fun q h => h) rfl hfin hf1 hfc' B1 hSS) ?_
    rintro ⟨r1, s2, a2⟩ ⟨hr', σ2, G2, Ac', Lst', D', hdel, B2, hks2, hw2, hcn2, hmS, hnull, hoth⟩
    exact ⟨hr', σ2, G2, Ac', Lst', D', hdel, J1.ofEmptyIo hcv1 B2 hw2 hoth hnull hmS hcn2, hnull,
      fun y hy hne => (hoth y hy hne).trans (hSS.capV hy), hks2.trans hks1⟩
  | true =>
    have hf1 : objects.finalise_cap st arI s a (.IoPort f l w) true false =
        ok ((.Null, .IoPort f l w), s1, a1) := hr
    have hfc' : ((.nullCap, absCap (.IoPort f l w)), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit)
        (absCap (.IoPort f l w)) (decide (Fl4Spec.isFinalCap' (absCap (.IoPort f l w)) σ)) σ).1 := by
      rw [← hfe]; exact hfc
    have hDS1 : DState (L := L) Z.th s1 σ1 Z.G := ⟨B1.xtop.rel.2.1, B1.del, B1.xtop.rel.2.2.1⟩
    have hRd : RdLX (L := L) (A := A) Z.th H Z.vx s1 a1 σ1 Z.G (cslotAddr sl) :=
      B1.rdOf hcv1 (Or.inl (physF_ioPort f l w)) (fun q h => h) rfl
    -- the loop invariant: `VmEptState` at the current ghost, `ksb` kept
    let W : S → A → Fl4Spec.State Unit → MdbGhost → Prop := fun s2 a2 σ2 G2 =>
      ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        VmEptState (L := L) arI V X XL AR (Z.mv G2 Z.vs) H Cs Ac' Lst' D' s2 a2 σ2 ∧ L.ksb s2 = L.ksb s1
    let Wx : S → A → Fl4Spec.State Unit → MdbGhost → Prop := fun s2 a2 σ2 G2 =>
      s2 = s1 ∧ a2 = a1 ∧ σ2 = σ1 ∧ G2 = Z.G
    let Rd : S → A → Fl4Spec.State Unit → MdbGhost → U64 → Prop := fun s2 a2 σ2 G2 x =>
      RdLX (L := L) (A := A) Z.th H Z.vx s2 a2 σ2 G2 x ∧ x = cslotAddr sl
    have hE : EmptyHypWR (L := L) W Wx Rd Z.th := by
      intro s2 s3 a2 σ2 σ3 G2 G3 sl3 hWx hRd3 hD2 hD3 hF hes hA3 hxn hx0 hoth hmS
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hWx
      obtain ⟨Ac', Lst', D', B', hks, -, -, -, -⟩ :=
        JAtZB.emptyL arI (E0 := Z.vx) (V := Z.vs) B1 B1.live.1 B1.live.2.1 B1.live.2.2 hRd3.1 hD2 hD3 hF hes hA3
          hxn hx0 hoth hmS
      exact ⟨Ac', Lst', D', J1.ofEmptyIo (by rw [hRd3.2]; exact hcv1) B' (SlotFrame2.writesIn hF) hoth hx0 hmS
        (emptySlot_null_nkn _ _ _ hes), hks⟩
    have hEmp := empty_stepWR1 arI W Wx Rd Z.th hP (cl := .IoPort f l w)
      (fun _ s2 a2 σ2 G2 _ hW2 => by
        obtain ⟨Ac', Lst', D', J2, hks2⟩ := hW2
        exact WP.spec_mono (J2.postIo hfl hl) fun r ⟨hSS', hks', σ', hm, hCR, Ac'', Lst'', J'⟩ =>
          ⟨hSS', σ', hm, hCR, Ac'', Lst'', D', J', hks'.trans hks2⟩)
      hE s1 a1 σ1 Z.G hDS1 ⟨rfl, rfl, rfl, rfl⟩ (fun h => absurd (hcv1.symm.trans h) (by intro h; cases h)) hAs
      (fun _ => ⟨hRd, rfl⟩) trivial
      ⟨by have : (2 : Nat) ^ 16 = 65536 := by norm_num
          omega, by have : (2 : Nat) ^ 16 = 65536 := by norm_num
                    omega, hfl⟩
    apply delete_rm arI hc (by intro h; cases h) hfin hf1
    refine WP.spec_mono hEmp ?_
    rintro ⟨s2, a2⟩ ⟨σ2, G2, hes, -, hnull, hoth, -, -, -, -, Ac', Lst', D', J2, hks2⟩
    simp only at hes hnull hoth J2 hks2 ⊢
    -- the spec's delete
    obtain ⟨c0, ac, hc0, hca, hg⟩ := hR.abs_cap hAs
    rw [hc] at hc0
    obtain rfl : capability.Cap.IoPort f l w = c0 := eq_of_ok_eq hc0
    rw [hca.abs] at hg
    have hfr := rdvf_fin_removable (e := true) hg (by simp [absCap]) hfc' (by simp [Fl4Spec.capRemoveable])
    obtain ⟨v, hv⟩ := rdvf_cte_ok hfr (σ2 := σ2) (by
      simp only [Fl4Spec.NonDet.when, true_or, ↓reduceIte]; exact hes)
    exact ⟨by first | trivial | rfl, σ2, G2, Ac', Lst', D', capDeleteVF_ok hv, J2, hnull,
      fun y hy hne => (hoth y hy hne).trans (hSS.capV hy), hks2.trans hks1⟩

end

end

end Fl4Proofs.P3
