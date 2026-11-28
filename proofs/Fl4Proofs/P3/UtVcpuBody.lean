/-
P3 (line mmuAD, gen 42b30; the Architect's ruling 2026-11-28 21:58Z, item 1): **the VCPU retype body
`JAtZB.utVcpuBodyJ`** (type 14, the `.other 15` branch of the native skeleton), from a `VmState` (`JAtZB` with
`VcpuCore`), concluding `UtBodyPostB` at the footprint P3/RetVm14's `RetWV` (`vcpu::init`'s words `CrL` and the slot
words), the object predicate `VcpuObj` (the spec's initialised VCPUs) and the extra conjunct `VcpuX` (the VCPU list,
cap typing and relation at `VsI V rb w`).

* **`JAtZB.vlw`**: the two non-window words of `CrL` (the list head word `ksb + 80`, an old VCPU's `PREV` word
  `w + 20496`) against what the skeleton's frame lemmas read: the TCBs, SCs and replies of the sets, every RAM untyped
  cap's free part, the debug words (`DbgW`), P1's capability words (`CapW`, `vhead_capw` / `vcpu_obj_capw`), every
  TCB's deadline word; a `PREV` word also is neither an `OObj` nor a `VObj` word (`JAtZB.oobjV`,
  `JAtZB.vcpuWr_side`) and no `DomRel` word.
* **`specFree_ofKhT`**: `SpecFree` reads the spec heap's object types only (the spec's run `fl4InvokeUntypedV` and the
  ported `invoke_untyped` agree on them, P3/UtBodyJ `invokeUntypedV_split`).
* **`retObjOK_vcpu`**: the VCPU body's spec objects satisfy `RetObjOK 14`.
* **`JAtZB.utVcpuBodyJ`**: FL4's side from P3/UtVcpuRet's `JAtZB.retypeVcpu` (as `RetPostNB` with the extra
  footprint `CrL` for `JPlaced.retypeG`), the spec's from P3/UtVcpuSpec's `invokeUntypedV_noreset_vcpu` (the window's
  initialised VCPUs, then CNodes changed) and `invokeUntypedV_split` (CDT and original bits as the ported run's);
  `XTopAt` by `JAtZB.xtopV`; P1's creation by `JAtZB.create_noresetB` with the window as the `pml4` footprint and the
  head / `PREV` words as `E`; the rest of `JAtZB` as in the PML4 body with no set grown and the window's caps `Vcpu`
  caps (set-free, frame-free, map-free). The source region's end is `UtCapP3.pfit`
  (`p + 2^sb ≤ 2^64`, mmuAD gen 42b31; the strict bound is not needed).

No named premise. No `sorry`; only the three standard axioms.
-/
import Fl4Proofs.P3.UtVcpuRet
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1 Fl4Proofs.P3.Ipc
open VirtRetypeLoop VirtLoopFrame VirtRetypeInit VirtInitWalk VirtRetFullV2 VirtLoopSharp

noncomputable section

/-- `SpecFree` reads the spec heap's object types only. -/
theorem specFree_ofKhT {m : U64 → U64} {G : MdbGhost} {σ σ' : Fl4Spec.State Unit} (h : Sched.SpecFree m G σ)
    (hT : khT σ' = khT σ) : Sched.SpecFree m G σ' := by
  intro x hx p sb fi hcv o ko ho
  have e := congrFun hT o
  unfold khT at e
  cases h1 : σ.kheap o with
  | none => rw [ho, h1] at e; cases e
  | some ko1 =>
    have e' : some (Fl4Spec.aType ko) = some (Fl4Spec.aType ko1) := by rw [ho, h1] at e; exact e
    rw [objBits_of_aType (Option.some.inj e')]
    exact h x hx p sb fi hcv o ko1 h1

/-- The VCPU body's spec objects satisfy `RetObjOK 14` (no ASID pool, no EPT table). -/
theorem retObjOK_vcpu {t : Fl4Spec.ApiObjectType} {dev : Bool} {us : Nat} : RetObjOK 14 (VcpuObj t dev us) := by
  intro q ko h
  unfold VcpuObj at h
  subst h
  exact ⟨fun h => absurd rfl h, fun f h => (by cases h), fun l es h => (by cases h), fun h1 _ => absurd h1 (by norm_num)⟩

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {V : Set U64}

set_option maxHeartbeats 4000000 in
/-- **The VCPU list words** (module docstring): the list head word and an old VCPU's `PREV` word. -/
theorem JAtZB.vlw {s : S} {a : A} {σ : Fl4Spec.State Unit} (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (C : VcpuCore (L := L) V Z H s σ) {b : U64}
    (hb : b = P1.vHeadA st s ∨ ∃ w ∈ V, b.val = w.val + 20496 ∧ w.val + 32768 ≤ 2 ^ 64) :
    P1.Aligned b ∧
    (∀ t ∈ Z.T, b.val < t.val ∨ t.val + 4096 ≤ b.val) ∧
    (∀ q ∈ Z.C, ∀ x n, σ.kheap q.bv = some (.schedContext x n) →
      b.val < q.val ∨ q.val + 2 ^ (n + Fl4Spec.minSchedContextBits) ≤ b.val) ∧
    (∀ r ∈ Z.R, b.val < r.val ∨ r.val + 32 ≤ b.val) ∧
    (∀ x ∈ Z.G.chains.flatten, ∀ p sb fi, capV (L.mem s) x = .Untyped p sb fi false →
      b.val < p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ b.val) ∧
    ¬ P1.DbgW st (P1.Heap.tcbs H) Cs s b ∧
    P1.CapW (P1.Heap.tcbs H) (P1.Heap.omega H) (P1.Heap.frame H) b ∧
    (∀ y, H y = some .tcb → b ≠ P1.tdA y) ∧
    ((∃ w ∈ V, b.val = w.val + 20496 ∧ w.val + 32768 ≤ 2 ^ 64) → b ≠ P1.vHeadA st s ∧
      ¬ OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b ∧ ¬ VObj Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s) b ∧
      ∀ o ∈ domOffs, b.val ≠ (L.ksb s).val + o.val) := by
  have hf := B.kern.ksbFit
  have hka := B.kern.ksbAl
  have hv : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val hf
  obtain ⟨Tr, Cq, hJ⟩ := B.jpl
  have hTZ : ∀ y, H y = some .tcb → y ∈ Z.T := fun y hy => B.thT y ((hJ.tcb y).2 hy)
  have e12 : (2 : Nat) ^ P1.HKind.bits .tcb = 4096 := rfl
  obtain ⟨Q0, R0, hcq, -⟩ := B.xtop.fin.1.1.1.lists
  rcases hb with rfl | ⟨w, hw, hbv, hwf⟩
  · -- the list head word, in the kernel-state block
    refine ⟨by unfold P1.Aligned; rw [hv]; omega, fun t ht => ?_, fun q hq x n hk => ?_, fun r hr => ?_,
      fun x hx p sb fi hcv => ?_, ?_, P1.vhead_capw B.blk, fun y hy e => ?_, fun ⟨w, hw, hbv, _⟩ => ?_⟩
    · rcases hcq.ksOut t ht with h | h <;> (try simp only [Nat.reducePow] at h) <;> omega
    · rcases Nat.lt_or_ge (P1.vHeadA st s).val q.val with h | h
      · exact Or.inl h
      · refine Or.inr (Nat.le_of_not_lt fun h' => ?_)
        have := (B.xtop.fin.1.1.1.scOut q hq x n hk _ ⟨h, h'⟩).2.2.2
        omega
    · rcases B.ks.rep r hr with h | h <;> omega
    · rcases (B.jcov.ks x hx p sb fi hcv).1 with h | h
      · right; omega
      · left; omega
    · refine B.notDbg' (fun p hp => ?_) (fun c _ => ?_)
      · rw [e12]; rcases hcq.ksOut p (hTZ p hp) with h | h <;> (try simp only [Nat.reducePow] at h) <;> omega
      · have hnb : L.nodeBase s c = (L.ksb s).val + 13568 + c.val * 4288 := rfl
        rw [hnb]; omega
    · have h1 := congrArg UScalar.val e
      rw [B.tdA_val' (hTZ y hy)] at h1
      rcases hcq.ksOut y (hTZ y hy) with h | h <;> (try simp only [Nat.reducePow] at h) <;> omega
    · exfalso
      rw [hv] at hbv
      rcases C.vm.ks w hw with h | h <;> omega
  · -- an old VCPU's `PREV` word, inside the VCPU
    have Ly := B.jvLay C.vm
    have hw0 := (Ly.vfit w hw).1
    have hal : P1.Aligned b := by unfold P1.Aligned; omega
    have hO : ¬ OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b := fun h => by
      rcases B.oobjV C.vm hw h with h | h <;> omega
    have hnB : ∀ wp ∈ Z.B, wp.1 ≠ b := fun wp hwp e => hO (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨wp, hwp, by rw [e], by rw [e]; omega⟩)))))))
    obtain ⟨hu, hAp, -, hks⟩ := B.vcpuWr_side (C.vm.spec w hw) (C.vm.heap w hw) (C.vm.ks w hw) hal (by omega)
      (by omega) hnB
    obtain ⟨-, hf2, hf3⟩ := hu.far
    refine ⟨hal, fun t ht => (hf2 t ht).imp (fun h => by omega) id,
      fun q hq x n hk => (hf3 q hq x n hk).imp (fun h => by omega) id,
      fun r hr => (hu.rep r hr).imp (fun h => by omega) id, fun x hx p sb fi hcv => ?_, ?_, ?_, fun y hy e => ?_,
      fun _ => ⟨fun e => ?_, hO, hu.vobj, fun o ho e => ?_⟩⟩
    · obtain ⟨y, hy⟩ := C.vm.spec w hw
      have e15 : Fl4Spec.objBits (.archObj (.vcpu y)) = 15 := rfl
      have ew : w.bv.toNat = w.val := rfl
      have := B.sfree x hx p sb fi hcv _ _ hy
      rw [e15, ew, show (2 : Nat) ^ 15 = 32768 by norm_num] at this
      rcases this with (h | h) | ⟨h1, h2⟩ <;> omega
    · refine B.notDbg' (fun p hp => ?_) (fun c hc => ?_)
      · have h1 := hAp p _ hp (fun z h => by cases h)
        rw [e12] at h1 ⊢; omega
      · have hnb : L.nodeBase s c = (L.ksb s).val + 13568 + c.val * 4288 := rfl
        have := B.kern.csLt c hc
        rw [hnb]; omega
    · have hwa : (core.num.U64.wrapping_add w 20496#u64).val = w.val + 20496 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      rw [show b = core.num.U64.wrapping_add w 20496#u64 from UScalar.eq_of_val_eq (by rw [hwa]; exact hbv)]
      exact P1.vcpu_obj_capw B.kern.heap (C.vm.heap w hw) (by simp) (by simp)
    · have h1 := congrArg UScalar.val e
      rw [B.tdA_val' (hTZ y hy)] at h1
      rcases hf2 y (hTZ y hy) with h | h <;> omega
    · rw [e, hv] at hbv
      rcases C.vm.ks w hw with h | h <;> omega
    · have := (domOffs_lt' ho).1
      rcases hks with h | h <;> omega

set_option maxHeartbeats 16000000 in
/-- **The VCPU retype body** (module docstring): from `JAtZB` with `VcpuCore V` at the entry, a RAM untyped source in
a CNode slot and the decoded arguments of type 14 (no reset), FL4's `untyped::retype` ends in `UtBodyPostB` at the
VCPU footprint `RetWV`, the initialised VCPUs `VcpuObj` and `VcpuX`. -/
theorem JAtZB.utVcpuBodyJ {s : S} {ar : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s ar σ)
    (C : VcpuCore (L := L) V Z H s σ) [VxE Z] (hni : Entered σ) (hA0 : P0.ArchTotal arI)
    (hcA : VirtSanEq.CapAgree arI ar) (hkA : VirtInitWalk.VirtCodeAgree arI ar) {pp : U64} {rs : Nat}
    {idx : List Bool} (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs) {p sb fi : U64}
    (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi false))
    {nt us dest off win : U64} {t : Fl4Spec.ApiObjectType} {r : Nat} {reset : Bool} {fiv : U64}
    (hnt : nt.val = 14)
    (hctx : RetCtx (L := L) Z.th s σ (pp.bv, idx) sb fi false nt us dest off win t r reset fiv) (hfiv : fiv = fi)
    (hBO : BufObjHyp Z.B σ) (hRU : ∀ lo hi : Nat, p.val + fi.val ≤ lo → hi ≤ p.val + 2 ^ sb.val →
      KeptRefsP3 (L := L) H (RegionD H lo hi) s ∧ DbgTimerKept (L := L) H (RegionD H lo hi) Cs s) :
    untyped.retype st arI s ar (cslotAddr (pp.bv, idx)) false
        ⟨Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)⟩ nt us dest off win false ⦃ res =>
      UtBodyPostB (L := L) arI AR Z.th Z.G H s σ 14
        (VcpuX (L := L) V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat
          (windowSlots dest r off.val win.val).length)
        (RetWV V Z.th (P1.vHeadA st s) (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat
          (windowSlots dest r off.val win.val).length) VcpuObj
        (.retype (pp.bv, idx) false p.bv (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) t us.val
          (windowSlots dest r off.val win.val) false) res ⦄ := by
  subst hfiv
  have hBF : BufFreeHyp Z.B (L.mem s) Z.G := bufFree_of_obj J.sfree hBO
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hU := J.utc _ p sb fiv false hAs hcap rfl
  have hpfU : p.val + 2 ^ sb.val ≤ 2 ^ 64 := hU.pfit
  have hnd : Sched.NotDev (L.mem s) (cslotAddr (pp.bv, idx)) p sb fiv := Sched.notDev_ram (capV_of_capAt hcap)
  obtain ⟨hP, ⟨-, -, hM, hC, hI⟩, hFI0, -, hMO0, -⟩ := J.xtop.rel
  have hc2 : sched.cur_thread st s = ok (L.curW s) := cur_thread_eq s
  have hty := hctx.ty
  have ht : t = .archObject .vcpuObj := by
    have e := hty; rw [hnt] at e; simpa [objTypeOf, Fl4Spec.archDataToObjType] using e.symm
  subst ht
  have hb : Fl4Spec.fl4ObjBitsApi (.archObject .vcpuObj) us.val = zOf nt.val us.val := (objTypeOf_fl4 hty us.val).2.1
  have hz15 : zOf nt.val us.val = 15 := by rw [hnt]; simp [zOf]
  have h32 : (2 : Nat) ^ zOf nt.val us.val = 32768 := by rw [hz15]; norm_num
  have hpos : 0 < 2 ^ zOf nt.val us.val := Nat.two_pow_pos _
  have hg : win.val * 2 ^ zOf nt.val us.val = win.val * 32768 := by rw [h32]
  have hksz : KSz σ σ := fun o ko h => ⟨ko, h, rfl⟩
  have hsb : sb.val < 64 := capAt_untyped_inv hcap
  obtain ⟨hA1, hA2, hA3, -⟩ := retype_region p fiv sb.val (zOf nt.val us.val) win.val hsb (by rw [hz15]; norm_num)
    hU.pal hU.pfit hU.fiLe hctx.window.1 hctx.memory
  have hlen : (windowSlots dest r off.val win.val).length = win.val := by simp [windowSlots]
  have hhigh := hU.high hnd
  have hxG : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, _, hcap, by simp⟩
  obtain ⟨k1, k2, -⟩ := J.jcov.ks _ hxG p sb fiv (capV_of_capAt hcap)
  obtain ⟨Tr, Cq, hJp⟩ := J.jpl
  have hSR1 := J.xtop.rel.2.1.1
  -- FL4's side (`retypeVcpu`)
  refine WP.spec_mono (J.retypeVcpu C hA0 hcA hkA hpp hidx hcap hnt hctx rfl) (fun res hres => ?_)
  obtain ⟨⟨hok, har, σ', G', hrunV, hR', hV', hM', hC', hI', ⟨hU', hSt⟩, -, hFin, hVl', hEx', -, hVR', dslot, hE,
    hThX, hdsC⟩, hW⟩ := hres
  rw [← h32] at hE hThX
  have hks' : L.ksb res.2.1 = L.ksb s := hW.1
  -- the footprints
  have hwX : P1.WritesIn st s res.2.1 (fun b => (Sched.SlotWd Z.th b ∨
      (((Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat ≤ b.val ∧
        b.val < (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat + win.val * 32768) ∨
        ∃ w ∈ V, b.val = w.val + 20496 ∧ w.val + 32768 ≤ 2 ^ 64)) ∨ b = P1.vHeadA st s) :=
    ⟨hW.1, hW.2.1, fun b hb hn => hW.2.2 b hb (fun h => hn (by
      rcases h with (h | h | h) | ⟨-, h⟩
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inl (Or.inl (Sched.slotSpan_wd hP hb h))))⟩
  have hwI : P1.WritesIn st s res.2.1 (fun b => InSlot Z.th b ∨
      CrL V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat win.val (P1.vHeadA st s) b) :=
    hW.mono fun b h => h.elim Or.inr fun h => Or.inl h.2
  -- the spec's outcome: the window's initialised VCPUs added, then CNodes changed
  have hWf := J.winFree hAs hcap hA1 hA3
  have hrp : ∀ q ∈ regionPtrs (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val))
      (windowSlots dest r off.val win.val).length 32768,
      (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat ≤ q.toNat ∧
        q.toNat < (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat + win.val * 2 ^ zOf nt.val us.val := by
    intro q hq
    rw [hlen] at hq
    obtain ⟨j, hj, rfl⟩ := regionPtrs_mem hq
    have hjk : (j + 1) * 32768 ≤ win.val * 32768 := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hjk
    rw [ptrAdd_toNat (rb := Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) (n := j * 32768) (by omega)]
    omega
  obtain ⟨-, σB, hA, hcnk, hkc⟩ := invokeUntypedV_noreset_vcpu (pp.bv, idx) p.bv
    (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) us.val (windowSlots dest r off.val win.val) false σ
    {pp.bv, dest.bv} (Or.inl rfl)
    (fun d hd => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd; exact Or.inr rfl)
    (by
      rintro q (rfl | hq)
      · obtain ⟨cs, h, -⟩ := hSR1.cnode pp rs hpp; exact ⟨rs, cs, h⟩
      · rw [Set.mem_singleton_iff.1 hq]; obtain ⟨cs, h, -⟩ := hSR1.cnode dest r hctx.cnode.1; exact ⟨r, cs, h⟩)
    (fun q hq => by
      cases h : σ.kheap q with
      | none => rfl
      | some ko =>
        exfalso
        have := hrp q hq
        have := Nat.one_le_two_pow (n := Fl4Spec.objBits ko)
        rcases hWf.1 q ko h with h' | h' <;> omega)
    (.ok (), σ') (by rw [hrunV]; rfl)
  have hnew : ∀ q ∈ regionPtrs (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val))
      (windowSlots dest r off.val win.val).length 32768,
      σ'.kheap q = some (.archObj (.vcpu (Fl4Spec.initVcpu Fl4Spec.virtKind))) := by
    intro q hq
    have hB := (hA.new q hq).2
    rcases hkc q with e | ⟨r0, cs, cs', e1, -⟩
    · exact e.trans hB
    · rw [hB] at e1; cases e1
  -- the CDT and the original bits: the ported run's (`invokeUntypedV_split`)
  obtain ⟨z, hz, hz1, hzT, hzc, hzo⟩ := invokeUntypedV_split (pp.bv, idx) false p.bv
    (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) (.archObject .vcpuObj) us.val
    (windowSlots dest r off.val win.val) false σ (.ok (), σ') (by rw [hrunV]; rfl)
  obtain ⟨hcdtK, horgK⟩ := invokeUntyped_noreset_co Fl4Spec.fl4ObjBitsApi (pp.bv, idx) p.bv
    (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) (.archObject .vcpuObj) us.val
    (windowSlots dest r off.val win.val) false σ (by simp) (by simp) z hz
  have hcdt : ∀ sl, sl ∉ windowSlots dest r off.val win.val → σ'.cdt sl = σ.cdt sl :=
    fun sl h => (congrFun hzc sl).trans (hcdtK sl h)
  have horg : ∀ sl, sl ∉ windowSlots dest r off.val win.val → σ'.isOriginalCap sl = σ.isOriginalCap sl :=
    fun sl h => (congrFun hzo sl).trans (horgK sl h)
  have hcdtW : ∀ d ∈ windowSlots dest r off.val win.val, σ'.cdt d = some (pp.bv, idx) := fun d hd =>
    (congrFun hzc d).trans (invokeUntyped_cdt_slots _ _ _ _ _ _ _ _ _ σ z hz hz1 d hd)
  -- `XTopAt` after (`xtopV`: the window, the `PREV` words and the head word read by no relation)
  have hcjC : vcj (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat =
      capsOf nt.val us false (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat (2 ^ zOf nt.val us.val) := by
    funext j; simp [capsOf, hnt, vcj, vI, zOf14]
  have hTS : ∀ t0, Z.th t0 = some .tcb → ∀ p0 asid, capAt (L.mem res.2.1) (slotOf t0 1) = ok (.Pml4 p0 true asid) →
      capAt (L.mem s) (slotOf t0 1) = ok (.Pml4 p0 true asid) := fun t0 ht0 p0 asid hc =>
    retExp_pml4_backT hE hM hM' (fun j _ p a => by simp [vcj]) ⟨t0, 1, Or.inr ⟨ht0, by decide⟩, rfl⟩ hc
  have hsc1 : ∀ (q : U64) y n, σ.kheap q.bv = some (.schedContext y n) →
      ∃ ko, σ.kheap q.bv = some ko ∧ Fl4Spec.objBits ko = n + Fl4Spec.minSchedContextBits := by
    intro q y n hq
    obtain ⟨ko, hko, hty'⟩ := hksz _ _ hq
    exact ⟨ko, hko, objBits_of_aType_sc hty'⟩
  have hfr1 := J.free_noObj hAs hcap hBF rfl hsc1
  have hX' := J.xtopV hwX
    (fun b hb => hb.elim (fun h => hfr1 b (by omega) (by omega))
      fun hb' => let h := (J.vlw C (Or.inr hb')).2.2.2.2.2.2.2.2 hb'; ⟨h.2.1, h.2.2.1⟩)
    (fun b hb => hb.elim (fun h o ho e => by have := (domOffs_lt' ho).1; rcases k1 with h' | h' <;> omega)
      fun hb' => ((J.vlw C (Or.inr hb')).2.2.2.2.2.2.2.2 hb').2.2.2)
    hA (fun _ _ _ _ h => by cases h) hcnk hkc ⟨hR', hV', hM', hC', hI'⟩ (hFin hFI0) (hSt.okv hMO0) hTS
  -- the spec state's fields
  have hC2 := CnStep.of_cnK hcnk
  have hctB : σB.curThread = σ.curThread := by have e := congrArg Fl4Spec.AbstractState.curThread hA.abs; exact e
  have hcscB : σB.curSc = σ.curSc := by have e := congrArg Fl4Spec.AbstractState.curSc hA.abs; exact e
  have hidB : σB.idleThread = σ.idleThread := by have e := congrArg Fl4Spec.AbstractState.idleThread hA.abs; exact e
  have hiscB : σB.idleSc = σ.idleSc := by have e := congrArg Fl4Spec.AbstractState.idleSc hA.abs; exact e
  have hgpP : (σ'.archState.x64GlobalPml4, σ'.archState.x64Plat) = (σ.archState.x64GlobalPml4, σ.archState.x64Plat) :=
    (congrArg (fun z => (z.archState.x64GlobalPml4, z.archState.x64Plat)) hcnk.1).trans
      (congrArg (fun a => (a.x64GlobalPml4, a.x64Plat)) hA.arch)
  have hgp' : σ'.archState.x64GlobalPml4 = σ.archState.x64GlobalPml4 := congrArg Prod.fst hgpP
  have hao : ∀ q ao, σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao) := fun q ao h => by
    have hB := hA.kold h
    rcases hkc q with e | ⟨r0, cs, cs', e1, -⟩
    · rw [e]; exact hB
    · rw [hB] at e1; cases e1
  have hslA : ∀ d ∈ windowSlots dest r off.val win.val, AbsSlot Z.th d ∧
      ∃ i, off.val ≤ i ∧ i < off.val + win.val ∧ d = (dest.bv, Fl4Spec.natToCref r i) := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
    rw [List.mem_range'_1] at hi
    refine ⟨⟨dest, rfl, Or.inl ?_⟩, i, hi.1, hi.2, rfl⟩
    rw [natToCref_length _ _ (by have := hctx.cnode.2.1; omega)]; exact hctx.cnode.1
  have horig' : ∀ sl, σ'.isOriginalCap sl = true → σ.isOriginalCap sl = true ∨ AbsSlot Z.th sl := fun sl h => by
    by_cases hs : sl ∈ windowSlots dest r off.val win.val
    · exact Or.inr (hslA sl hs).1
    · exact Or.inl (by rw [← horg sl hs]; exact h)
  have hidl : IdleKeep (L := L) s res.2.1 :=
    J.idleW_keep hX'.fin.1.1.1 (hC2.idle.trans hidB) (hC2.isc.trans hiscB)
  -- P1's creation (`create_noresetB`: the window as the `pml4` footprint, the head and `PREV` words as `E`)
  have hW0 : WFrame (L := L) s res.2.1 (fun v => (((False ∧ TcbLoopW Z.th
      (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat win.val (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS)
      (L.mem s (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS)) v) ∨ SlotSpan Z.th v) ∨
      (True ∧ (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat ≤ v.val ∧
        v.val < (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat + win.val * 2 ^ zOf nt.val us.val)) ∨
      (v = P1.vHeadA st s ∨ ∃ w ∈ V, v.val = w.val + 20496 ∧ w.val + 32768 ≤ 2 ^ 64)) :=
    ⟨hW.1, hW.2.1, fun b hb hn => hW.2.2 b hb (fun h => hn (by
      rcases h with (⟨g1, g2⟩ | h | h) | ⟨-, h⟩
      · exact Or.inl (Or.inr ⟨trivial, g1, by omega⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inl (Or.inr h))))⟩
  have hEw : ∀ v, (v = P1.vHeadA st s ∨ ∃ w ∈ V, v.val = w.val + 20496 ∧ w.val + 32768 ≤ 2 ^ 64) →
      P1.CapW (P1.Heap.tcbs H) (P1.Heap.omega H) (P1.Heap.frame H) v ∧
      (∀ y, H y = some .tcb → v ≠ P1.dnA y ∧ v ≠ P1.dpA y ∧ v ≠ P1.tdA y) ∧
      ∀ c ∈ Cs, v ≠ L.nodeAt s c layout.node.DEBUG_TCBS := by
    intro v hv
    obtain ⟨-, -, -, -, -, hdb, hcw, htd, -⟩ := J.vlw C hv
    exact ⟨hcw, fun y hy => ⟨fun e => hdb (Or.inl ⟨y, hy, Or.inl e⟩), fun e => hdb (Or.inl ⟨y, hy, Or.inr e⟩),
      htd y hy⟩, fun c hc e => hdb (Or.inr ⟨c, hc, e⟩)⟩
  obtain ⟨H', Ac', hblk', hout, hjc'⟩ := J.create_noresetB hni hpp hidx hcap hE (hRU _ _ hA1 hA3)
    (fun _ j _ => by simp [vcj, isUt]) ⟨by omega, fun h => absurd h (by omega)⟩ (k := 2 ^ zOf nt.val us.val) rfl hA2
    (T := False) id hW0 hEw (fun hz => (hz 15 (by simp [newKind, hnt])).elim) hidl
  -- `JPlaced` after (`retypeG` from FL4's side as `RetPostNB`, the extra footprint `CrL`)
  have hRPN : RetPostNB (L := L) Z.th (L.mem s) Z.G σ σ arI ar s s Fl4Spec.fl4ObjBitsApi (L.ksb s)
      (CrL V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat win.val (P1.vHeadA st s))
      (.retype (pp.bv, idx) false p.bv (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) (.archObject .vcpuObj)
        us.val (windowSlots dest r off.val win.val) false) res :=
    ⟨nsat_det hrunV trivial, .ok (), σ', G', Z.th, Or.inl ⟨hok, rfl⟩, nhas_det hrunV ⟨rfl, KSame.refl _⟩,
      hP, hR', hV', hM', hC', hI', hU', hSt, hFin, hks', _, _, _, dslot, _, hE,
      ⟨Or.inr ⟨hok, ⟨rfl, by rw [hb], hlen.symm, hA2⟩, s, Z.th, _, _,
        Or.inl ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩, le_rfl, le_rfl, hThX.2, fun a h => h,
        ⟨nt.val, hty, hThX, us, rfl, hcjC⟩, hdsC,
        ⟨hW.1, hW.2.1, fun v hv hn => hW.2.2 v hv fun h => hn (h.elim Or.inr fun h => Or.inl (Or.inl (Or.inr h.2)))⟩,
        fun h => absurd rfl h.2.2, fun hT => by cases hT⟩,
       fun _ j _ hu => by simp [vcj, isUt] at hu⟩⟩
  have hgc : ∀ y ∈ ((Fl4Spec.fl4InvokeUntypedV (Z := Unit) (.retype (pp.bv, idx) false p.bv
        (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) (.archObject .vcpuObj) us.val
        (windowSlots dest r off.val win.val) false)).run σ).1,
      ∀ o sz cs y0 n0, σ.kheap o = some (.cnode sz cs) → ¬ Fl4Spec.wellFormedCnodeN sz cs →
        y.2.kheap o ≠ some (.schedContext y0 n0) := by
    intro y hy o sz cs y0 n0 h0 _ hk
    rw [hrunV] at hy
    obtain rfl := Set.mem_singleton_iff.1 hy
    have hk' : σB.kheap o = some (.schedContext y0 n0) := by
      rcases hkc o with e | ⟨r0, cs0, cs', -, e2⟩
      · exact e.symm.trans hk
      · rw [e2] at hk; cases hk
    rcases hA.kback hk' with h1 | ⟨-, h2⟩
    · rw [h0] at h1; cases h1
    · cases h2
  have hg1 : Fl4Spec.getCap (Z := Unit) (pp.bv, idx) σ = ({(.untypedCap false p.bv sb.val fiv.val, σ)}, False) := by
    obtain ⟨c, a, hc, hca, hg⟩ := J.xtop.rel.2.1.1.slot_cap (sl := (pp.bv, idx)) (p := pp) rfl
      (by simpa [hidx] using hpp)
    rw [hcap] at hc; have := eq_of_ok_eq hc; subst this
    rw [hg, hca.abs]; rfl
  obtain ⟨th2, σ2, A2, k2', w2, lo2, hi2, eA2, ek2, ew2, -, -, hor2, hhas2, hthx2, hJP2⟩ :=
    Sched.JPlaced.retypeG (L := L) hJp J.jcov J.ut hI hM hksz hRPN hok nt.val hty (Or.inr (Or.inr hnt))
      (fun kd h => by rw [newKind_bits h, hb]) (fun kd h => by rw [newKind_bits h]; have := hctx.size.2.1; omega)
      (fun z h => by simp [newKind, hnt] at h) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
      J.kern.ksbAl J.kern.nodeFit (fun ct h => by rw [hc2] at h; cases eq_of_ok_eq h; exact J.kern.curT) J.intL
      J.sfree hgc (capV_of_capAt hcap) rfl hg1 (fun _ => hA1) (fun _ => rfl) hidl.2
  subst eA2
  have e2' : k2' = 2 ^ zOf nt.val us.val := by rw [ek2, hb]
  have e3' : w2 = win.val := by rw [ew2, hlen]
  subst e2' e3'
  have hlohi : (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat = lo2 ∧
      (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat + win.val * 2 ^ zOf nt.val us.val = hi2 := by
    rcases hor2 with h | ⟨-, -, -, -, -, -, -, -, -, -, hRB⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · cases hRB
  obtain ⟨rfl, rfl⟩ := hlohi
  have hk0 : thKindN nt.val us.val = none := by
    unfold thKindN; rw [if_neg (by omega), if_neg (by omega)]
  have hth2 : th2 = Z.th := funext fun q => by rw [(hthx2 rfl).1 q, hk0]; simp
  subst hth2
  obtain ⟨y2, hy2, -, hKS⟩ := hhas2
  rw [hrunV] at hy2
  obtain rfl := Set.mem_singleton_iff.1 hy2
  have hJPa := (hJP2 H' hout).of_kheap hKS.1
  -- `JKern` after
  have h0C : (0#u64) ∈ Cs := by
    obtain ⟨n, hn⟩ := J.kern.csN
    have := (hn _).1 J.kern.cpuCs
    exact (hn _).2 (by simp; omega)
  have hWd : ¬ CrL V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat win.val (P1.vHeadA st s)
      (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS) := by
    rintro (⟨g1, g2⟩ | h | h)
    · exact hU.dwReg hnd ⟨by omega, by omega⟩
    · exact (J.vlw C (Or.inl h)).2.2.2.2.2.1 (Or.inr ⟨0#u64, h0C, rfl⟩)
    · exact (J.vlw C (Or.inr h)).2.2.2.2.2.1 (Or.inr ⟨0#u64, h0C, rfl⟩)
  have hDbg : L.mem res.2.1 (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS) =
      L.mem s (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS) :=
    hwI.mem_eq J.kern.dwAl fun h => h.elim (fun ⟨x, hx, h1, h2⟩ => J.kern.dwObj x hx ⟨h1, h2⟩) hWd
  have K1 := J.kern_keep (D' := {q | q ∈ D ∧ ¬ NewQ (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat
      (2 ^ zOf nt.val us.val) win.val (vcj (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat) q})
    hwI.1 hwI.2.1 hX'.fin.1.1.1 (hC2.ct.trans hctB) (hC2.csc.trans hcscB) horig' hgpP hao hDbg
  have hRD := (retype_window_dead J.jcov J.ut hI hE ⟨p, sb, fiv, capV_of_capAt hcap⟩).1
  have hoffD : ∀ q kd, H q = some kd → q ∉ D → H' q = some kd := fun q kd hq hqD =>
    hout_old hout rfl rfl hE.k1 hq (by
      by_contra hm
      exact hqD (hRD q kd hq (by unfold MeetsW; omega)).1)
  have hres : σ.schedulerAction ≠ .chooseNewThread := by rw [hni.2]; simp
  have hcsR : L.cscW res.2.1 = L.cscW s :=
    cscW_of_sched J.xtop.fin.1.1.1 hX'.fin.1.1.1 hwI.1 hwI.2.1 (hC2.csc.trans hcscB)
  have hcscH : H' (L.cscW res.2.1) ≠ none := by
    rw [hcsR]
    obtain ⟨kd, hkd⟩ := Option.ne_none_iff_exists'.1 J.kern.cscH
    rw [hoffD _ kd hkd (J.cscLive.resolve_right hres)]; simp
  have hTb : ∀ q, H q = some .tcb → q.val + 4096 ≤ (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat ∨
      (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat + win.val * 2 ^ zOf nt.val us.val ≤ q.val :=
    fun q hq => by have := hU.free q .tcb ((hJp.tcb q).2 hq); simp only [objSize] at this; omega
  have hnewK : ∀ q kd, NewAt (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat (2 ^ zOf nt.val us.val)
      win.val q → newKind nt.val us.val = some kd →
      (q.val + 2 ^ kd.bits ≤ (L.ksb res.2.1).val ∨ (L.ksb res.2.1).val + 13568 ≤ q.val) ∧
      ∀ c ∈ Cs, q.val + 2 ^ kd.bits ≤ L.nodeBase res.2.1 c ∨ L.nodeBase res.2.1 c + 4288 ≤ q.val := by
    intro q kd hq hK
    obtain ⟨j, hj, hqv⟩ := hq
    have hjk : (j + 1) * 32768 ≤ win.val * 32768 := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hjk
    have hbk : 2 ^ kd.bits = 32768 := by rw [newKind_bits hK, h32]
    rw [h32] at hqv
    have hnb : ∀ c, L.nodeBase res.2.1 c = L.nodeBase s c := fun c => by
      simp only [P1.LawfulStore.nodeBase, hks']
    refine ⟨?_, fun c hc => ?_⟩
    · rw [hks', hbk]; rcases k1 with h | h <;> omega
    · rw [hnb, hbk]; rcases k2 c hc with h | h <;> omega
  have hcurR : (L.curW res.2.1).val + 2 ^ 12 ≤ (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat ∨
      (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat + win.val * 2 ^ zOf nt.val us.val ≤
        (L.curW res.2.1).val := by
    have := hU.free _ .tcb K1.curT; simp only [objSize] at this; omega
  have hA0 : 0 < (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat := by omega
  have K2 := K1.hout (D' := {q | q ∈ D ∧ ¬ NewQ (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat
      (2 ^ zOf nt.val us.val) win.val (vcj (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat) q})
    hJPa.heap hout hE.k1 hA0 hnewK hcurR hcscH
  -- the untyped caps' facts after (`ret_utcW`, the footprint's untyped side `CrL`)
  obtain ⟨-, p0, sb0, fi0, fi1, d0, e0, e1u, -, hAf1, -, -, -⟩ := hE.usrc
  rw [capV_of_capAt hcap] at e0
  simp only [capability.Cap.Untyped.injEq] at e0
  obtain ⟨hp0, hsb0, hfi0, hd0⟩ := e0
  subst p0 sb0 fi0 d0
  have hsrcG' : cslotAddr (pp.bv, idx) ∈ G'.chains.flatten :=
    (hM'.members _).2 ⟨hAs.isSlot, _, capAt_capV _ _, by rw [e1u]; simp⟩
  have hfi1 : fi1.val ≤ 2 ^ sb.val := hU'.fib _ hsrcG' p sb fi1 false e1u
  have hDn0 : ∀ d ∈ windowSlots dest r off.val win.val, capAt (L.mem s) (cslotAddr d) = ok .Null := by
    intro d hd
    obtain ⟨-, i, h1, h2, rfl⟩ := hslA d hd
    rw [cslotAddr_natToCref _ _ _ (by have := hctx.cnode.2.1; omega) (by have := hctx.window.2.2; omega)]
    exact hctx.empty i h1 h2
  have hDu : ∀ d ∈ windowSlots dest r off.val win.val, ∀ p1 sb1 fi2 dv,
      capV (L.mem res.2.1) (cslotAddr d) ≠ .Untyped p1 sb1 fi2 dv := by
    intro d hd p1 sb1 fi2 dv e
    have hm : cslotAddr d ∈ G'.chains.flatten :=
      (hM'.members _).2 ⟨(hslA d hd).1.isSlot, _, capAt_capV _ _, by rw [e]; simp⟩
    rcases hE.gmem _ hm with h0 | ⟨j, hj, ej⟩
    · obtain ⟨-, c0, hc0, hn⟩ := (hM.members _).1 h0
      rw [hDn0 d hd] at hc0; exact hn (eq_of_ok_eq hc0).symm
    · rw [ej] at e
      have h3 := (hE.newc j hj).symm.trans e
      simp [vcj] at h3
  have hcapK := RetExp.capK hE hM hM' hC hC' hcdt (fun _ h => h)
  have hDL : DestLive Z.th (L.mem s) (L.ksb s) dest := by
    obtain ⟨-, -, -, y, rr, gs, g, hy, hcy⟩ := hctx.cnode
    exact DestLive.same (Or.inl ⟨y, rr, gs, g, hy, capV_of_capAt hcy⟩) (SlotsSame.refl _ _) rfl
  have hutc := J.ret_utcW (G' := G') hAs (capV_of_capAt hcap) e1u (by omega) hfi1
    (· ∈ windowSlots dest r off.val win.val) (fun d hd => (hslA d hd).1) (fun d hd => hDn0 d hd) hDu hcapK hwI
    (fun b hb => by
      rcases hb with ⟨g1, g2⟩ | h | h
      · left; omega
      · rcases (J.vlw C (Or.inl h)).2.2.2.2.1 _ hxG p sb fiv (capV_of_capAt hcap) with h' | h' <;> omega
      · rcases (J.vlw C (Or.inr h)).2.2.2.2.1 _ hxG p sb fiv (capV_of_capAt hcap) with h' | h' <;> omega)
    (fun sl1 p1 sb1 fi2 hsl1 hne hcv1 b hb => by
      have hm1 : cslotAddr sl1 ∈ Z.G.chains.flatten :=
        (hM.members _).2 ⟨hsl1.isSlot, _, capAt_capV _ _, by rw [hcv1]; simp⟩
      rcases hb with ⟨g1, g2⟩ | h | h
      · exact ut_free_other J.ut hm1 hxG hne hcv1 (capV_of_capAt hcap) (b := b.val) (by omega) (by omega)
      · exact (J.vlw C (Or.inl h)).2.2.2.2.1 _ hm1 p1 sb1 fi2 hcv1
      · exact (J.vlw C (Or.inr h)).2.2.2.2.1 _ hm1 p1 sb1 fi2 hcv1)
    hWd hcdt horg hgp' hM' (RetExp.src_child hE hctx.window.1 hP hC' hAs)
    (fun d hd sl p1 sb1 fi2 dev hsl hcv hdv hnc => by
      obtain ⟨-, i, -, -, rfl⟩ := hslA d hd
      exact J.live_slot arI hsl hcv hdv hnc ⟨dest, r, rfl, hctx.cnode.1,
        natToCref_length _ _ (by have := hctx.cnode.2.1; omega), hDL⟩)
  -- the scheduler and call-stack fields (`uaRestW`, `addRPW`: the footprint's scheduler side `CrL`)
  have hsp : ∀ o ko, σ.kheap o = some ko →
      o.toNat + 2 ^ Fl4Spec.objBits ko ≤ p.val + fiv.val ∨ p.val + 2 ^ sb.val ≤ o.toNat := by
    intro o ko hk
    rcases J.sfree _ hxG p sb fiv (capV_of_capAt hcap) o ko hk with (h | h) | ⟨h3, h4⟩
    · left; omega
    · right; exact h
    · left; exact h4
  have hWT : ∀ b, CrL V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat win.val (P1.vHeadA st s) b →
      ∀ t0 ∈ Z.T, b.val < t0.val ∨ t0.val + 4096 ≤ b.val := by
    rintro b (⟨g1, g2⟩ | h | h) t0 ht0
    · have := hU.free t0 .tcb ((hJp.tcb t0).2 (J.zH.1 t0 ht0)); simp only [objSize] at this; omega
    · exact (J.vlw C (Or.inl h)).2.1 t0 ht0
    · exact (J.vlw C (Or.inr h)).2.1 t0 ht0
  have hWC : ∀ b, CrL V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat win.val (P1.vHeadA st s) b →
      ∀ q ∈ Z.C, ∀ x n, σ.kheap q.bv = some (.schedContext x n) →
        b.val < q.val ∨ q.val + 2 ^ (n + Fl4Spec.minSchedContextBits) ≤ b.val := by
    rintro b (⟨g1, g2⟩ | h | h) q hq x n hx
    · have := hsp _ _ hx
      simp only [Fl4Spec.objBits, UScalar.bv_toNat] at this
      rw [Nat.add_comm n]; omega
    · exact (J.vlw C (Or.inl h)).2.2.1 q hq x n hx
    · exact (J.vlw C (Or.inr h)).2.2.1 q hq x n hx
  have hWR : ∀ b, CrL V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat win.val (P1.vHeadA st s) b →
      ∀ r0 ∈ Z.R, b.val < r0.val ∨ r0.val + 32 ≤ b.val := by
    rintro b (⟨g1, g2⟩ | h | h) r0 hr0
    · obtain ⟨x, hx, -⟩ := J.xtop.ipc.toE.reply r0 hr0
      have := hsp _ _ hx
      simp only [Fl4Spec.objBits, Fl4Spec.replyBits, UScalar.bv_toNat] at this; omega
    · exact (J.vlw C (Or.inl h)).2.2.2.1 r0 hr0
    · exact (J.vlw C (Or.inr h)).2.2.2.1 r0 hr0
  have hIN : IdleNew (fun q => q ∈ regionPtrs (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val))
      (windowSlots dest r off.val win.val).length 32768)
      (fun _ => .archObj (.vcpu (Fl4Spec.initVcpu Fl4Spec.virtKind))) :=
    fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  obtain ⟨hCR1, -, hRF1, hRR1, hY1, hMc1, hBw1, hNSC1, hInv1, hCur1, hOwn1, hOff1, hAct1, hBsa1, hIs1, hCRun1⟩ :=
    J.uaRestW hwI hWT hWC hWR hA hIN hcnk (Nn := ∅) (fun _ h => h.elim)
  obtain ⟨hRP1, hSA1⟩ := J.addRPW hwI hWT hWC hWR hA hIN hcnk (Nn := ∅) (Rn := ∅) (fun _ h => h.elim) (by omega)
    hU.pfit hU.free hsp (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (Or.inl rfl)
  simp only [Set.union_empty] at hNSC1 hRP1 hSA1
  -- the set and heap fields (`addSetsA`: no set grows; the new VCPUs `.other 15` objects)
  have hreg : ∀ q, NewAt (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat (2 ^ zOf nt.val us.val)
      win.val q → q.bv ∈ regionPtrs (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val))
        (windowSlots dest r off.val win.val).length 32768 := by
    rintro q ⟨j, hj, hq⟩
    rw [h32] at hq
    rw [hlen]
    unfold regionPtrs
    refine List.mem_map.2 ⟨j, List.mem_range.2 hj, ?_⟩
    have hjk : (j + 1) * 32768 ≤ win.val * 32768 := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hjk
    apply BitVec.eq_of_toNat_eq
    beta_reduce
    rw [ptrAdd_toNat (rb := Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) (n := j * 32768) (by omega)]
    simp only [UScalar.bv_toNat]
    omega
  have hrev : ∀ o ∈ regionPtrs (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val))
      (windowSlots dest r off.val win.val).length 32768,
      ∃ q, NewAt (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat (2 ^ zOf nt.val us.val) win.val q ∧
        q.bv = o := by
    intro o ho
    rw [hlen] at ho
    obtain ⟨j, hj, rfl⟩ := regionPtrs_mem ho
    have hjk : (j + 1) * 32768 ≤ win.val * 32768 := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hjk
    refine ⟨⟨Fl4Spec.ptrAdd (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) (j * 32768)⟩, ⟨j, hj, ?_⟩, rfl⟩
    show (Fl4Spec.ptrAdd _ _).toNat = _
    rw [ptrAdd_toNat (rb := Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) (n := j * 32768) (by omega), h32]
  have hback : ∀ o ko, σ'.kheap o = some ko → σ.kheap o = some ko ∨
      (∃ r cs cs', σ.kheap o = some (.cnode r cs) ∧ ko = .cnode r cs') ∨
      (∃ e ∈ (∅ : Set U64), e.bv = o ∧ ko = .endpoint Fl4Spec.defaultEp) ∨
      (∃ n ∈ (∅ : Set U64), n.bv = o ∧ ko = .notification Fl4Spec.defaultNotification) ∨
      (∃ r ∈ (∅ : Set U64), r.bv = o ∧ ko = .reply Fl4Spec.defaultReply) ∨
      (∃ q, NewAt (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat (2 ^ zOf nt.val us.val) win.val q ∧
        q.bv = o ∧ (∃ ao, ko = .archObj ao) ∧ ∃ m, 12 ≤ m ∧ newKind nt.val us.val = some (.other m)) := by
    intro o ko hk
    rcases hkc o with e | ⟨r0, cs, cs', e1, e2⟩
    · rcases hA.kback (e.symm.trans hk) with h1 | ⟨hW', h2⟩
      · exact Or.inl h1
      · obtain ⟨q, hq, hqo⟩ := hrev o hW'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, hqo, ⟨_, h2⟩, 15, by norm_num,
          by simp [newKind, hnt]⟩))))
    · rw [e2] at hk
      cases hk
      rcases hA.kback e1 with h1 | ⟨-, h2⟩
      · exact Or.inr (Or.inl ⟨r0, cs, cs', h1, rfl⟩)
      · cases h2
  obtain ⟨hAF', hKs', hIp', hnk', hcov', hobj', hzH', hset', hscC'⟩ :=
    J.addSetsA (Z' := { Z with G := G' }) hwI.1 (by omega) hU.pfit hU.free (by rcases k1 with h | h <;> omega) hsp
      (fun wp hwp => hBF wp hwp _ hxG p sb fiv (capV_of_capAt hcap)) J.carry.archFit hA1 hA3 (by omega) hout
      (En := ∅) (Nn := ∅) (Rn := ∅) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
      (fun q _ kd hK => Or.inr (Or.inr (Or.inr ⟨15, by simp [newKind, hnt] at hK; first | exact hK.symm | exact hK⟩)))
      hback rfl (Set.union_empty _).symm rfl rfl (Set.union_empty _).symm (Set.union_empty _).symm
      (fun q m hq hK ao hao' => by
        rw [hnew _ (hreg q hq)] at hao'
        cases hao'
        simp [newKind, hnt] at hK
        subst hK
        exact le_rfl)
  -- the CSpace fields (`JCs`; `SpecFree` through the ported run's object types)
  have hcjZ : ∀ j, j < win.val → ∀ p1 zt n1,
      vcj (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat j ≠ .Zombie p1 zt n1 :=
    fun j _ p1 zt n1 => by simp [vcj]
  have hSFz : SpecFree (L.mem res.2.1) G' z.2 := SpecFree.retype J.sfree J.ut hksz (capV_of_capAt hcap) rfl hg1
    (fun _ => hA1) hz rfl hU' hI' hE (fun _ => ⟨rfl, by rw [hb], hlen.symm, fun j _ hu => by simp [vcj, isUt] at hu⟩)
    (fun cd => by first | exact le_refl _ | decide | simp [Fl4Spec.defaultObject, Fl4Spec.objBits, Fl4Spec.fl4ObjBitsApi])
  have hCs : JCs (L := L) { Z with G := G' } res.2.1 σ' :=
    JCs.retype rfl rfl J.del hE hM hP hM' hcjZ (fun _ _ _ h => h) hU' (hFin hFI0).fm (specFree_ofKhT hSFz hzT)
  -- `JRest` after
  have hJR : JRest (L := L) arI { Z with G := G' } H' Cs Ac' Lst
      {q | q ∈ D ∧ ¬ NewQ (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat (2 ^ zOf nt.val us.val) win.val
        (vcj (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat) q} res.2.1 σ' :=
    ⟨hCR1, hRF1, hRR1, hY1, hMc1, hBw1, hRP1, hSA1, ⟨_, _, hJPa⟩, hjc', K2, hutc, hNSC1, hInv1, hCur1, hOwn1,
      hOff1, hAct1, hBsa1, hIs1, hCRun1, hblk'⟩
  -- the VSpace caps placed: the new `Vcpu` caps are set-free
  have hvc : Vs.VsSlotsW Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.mem res.2.1) := by
    obtain ⟨-, hCRZ, -, -, hMOZ, -, -⟩ := hX'.rel
    obtain ⟨P', L4', L3', L2', L1', hVI⟩ := hMOZ.2.2.1
    refine Vs.VsCapsW.slots (G := G') ?_ hCRZ.2.2.1
    intro x hx
    rcases hE.gmem x hx with hx0 | ⟨j, hj, rfl⟩
    · by_cases hu : isUt (capV (L.mem s) x) = true
      · exact Vs.vcapW_ut (hE.utk x hx0 hu)
      · rw [(hE.keep x hx0 (by simpa using hu)).2]
        exact J.vsc x ((hM.members x).1 hx0).1
    · have h1 := hVI _ hx
      rw [hE.newc j hj] at h1 ⊢
      exact (Vs.VCapOK.setFree (by simp [vcj, Vs.SetFree]) h1).toW
  -- the buffer fields (`JBuf`): fresh VCPUs (no TCB, no frame), then CNode slots
  have hfk : IpcFrKeep σ σ' :=
    (IpcFrKeep.of_specAdd hA (fun _ _ x e => by cases e) (fun _ _ vms e => by cases e)).trans
      (IpcFrKeep.of_keepC hkc)
  have hbf : JBuf (L := L) { Z with G := G' } res.2.1 σ' :=
    ⟨J.bok.keep hfk, J.fcov.ipcFr hfk, J.fcap.retype hE hM hM' (fun _ => UFr.keep hfk.page)
      (fun j _ => by simp [vcj, Vs.FrIn])⟩
  -- `LiveDN` and `zD` after (`ret_liveN`; the footprint off the debug words)
  have hTH : P1.Heap.tcbs H' = P1.Heap.tcbs H :=
    tcbs_hout hout (newKind_ne_tcb (by omega)) hE.k1 hTb
  have hnewZ : ∀ q ∈ ZTcb (L := L) Z.th s,
      q ∈ {q | q ∈ D ∧ ¬ NewQ (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat (2 ^ zOf nt.val us.val)
        win.val (vcj (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat) q} :=
    fun q hq => ⟨J.zD q hq, not_newQ_of_off hE.k1 (hTb q (J.zH.1 q (J.thT q (J.ztcb_tcb hq))))⟩
  have hWdS : ∀ sl ∈ windowSlots dest r off.val win.val, ∃ p r', sl.1 = p.bv ∧ Z.th p = some (.cnode r') ∧
      sl.2.length = r' ∧ DestCap Z.th (L.mem s) p := fun sl hsl => by
    obtain ⟨-, i, -, -, rfl⟩ := hslA sl hsl
    obtain ⟨-, -, -, y, rr, gs, g, hy, hcy⟩ := hctx.cnode
    exact ⟨dest, r, rfl, hctx.cnode.1, natToCref_length _ _ (by have := hctx.cnode.2.1; omega),
      y, rr, gs, g, hy, capV_of_capAt hcy⟩
  have hdbgW : ∀ b, CrL V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat win.val (P1.vHeadA st s) b →
      ¬ P1.DbgW st (P1.Heap.tcbs H) Cs s b := by
    rintro b (⟨g1, g2⟩ | h | h)
    · exact J.notDbg' (fun q hq => by have := hTb q hq; show b.val < q.val ∨ q.val + 4096 ≤ b.val; omega)
        (fun c hc => by rcases k2 c hc with h | h <;> omega)
    · exact (J.vlw C (Or.inl h)).2.2.2.2.2.1
    · exact (J.vlw C (Or.inr h)).2.2.2.2.2.1
  obtain ⟨hLvN, hzDN⟩ := J.ret_liveN hX' rfl rfl rfl (fun _ _ h => h) (NewEmpty.refl _ _ _) hTH
    (dbgKeep_of_writes J.blk hwI fun b hb => hb.elim (fun h => J.inSlot_notDbg h) (hdbgW b))
    (fun q hq => hjc'.dead q (hnewZ q hq)) hnewZ (hC2.idle.trans hidB) hE hcjZ
    (windowSlots dest r off.val win.val) hWdS hAs.isSlot hcapK (fun d hd => capV_of_capAt (hDn0 d hd)) hcdtW horg
  -- `JCarry` after, then `JAtZB`
  have hcy0 := (⟨J.carry.bufPg.frame subset_rfl hfk.page, hAF'⟩ : JCarryS Z.B _ σ')
  have hTN : TabNew σ σ' (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat
      ((Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat + win.val * 2 ^ zOf nt.val us.val) :=
    tabNew_win fun o ao' ho hv => by
      rcases hback o _ ho with h | ⟨_, _, _, -, e⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨q, hq, hqo, -⟩
      · exact Or.inl ⟨ao', h, hv⟩
      · cases e
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · exact Or.inr ⟨q, hq, hqo, by omega⟩
  have hram : ∀ p1 sb1 fi2 d, capV (L.mem s) (cslotAddr (pp.bv, idx)) = .Untyped p1 sb1 fi2 d → d = false :=
    fun _ _ _ _ h => by rw [capV_of_capAt hcap] at h; cases h; rfl
  have JZ := J.add_frame (Z' := { Z with G := G' }) rfl rfl rfl hwI.1 hX' hCs hJR
    hKs' J.thT hIp' hnk' hcov' hobj' hzH' hset' hscC' hvc hbf
    hLvN hzDN (hcy0.withP (devRetypeR J.carry.devApart J.carry.devSep hE hCs.ut hram (fun j _ _ _ _ => by simp [vcj])
      hwI.1 (idleH_of hX' hobj' hzH'.1 ⟨_, _, hJPa⟩ hInv1 hAct1) (hH_of_hout hout fun kd h => by rw [newKind_bits h]))
      (J.carry.vsTyp.stepN hvc (retype_hold hE hM hM' fun j _ => Or.inr fun _ => by simp [vcj, Vs.TabR])
        (tabSet_mono (fun _ h => h) (fun _ h => h) (fun _ h => h)) (BNewOff.of_sub subset_rfl) rfl hwI.1
        (ArchFwd.of_ipcFr hfk))
      (devTabRetypeR J.carry.devTab J.carry.devSep hE hram (fun j _ _ _ _ => by simp [vcj]) hTN) (fun hvx => by
        rw [hks']
        refine Vs.VsNamed.retypeGrow (J.carry.vsNamed hvx) J.vsc J.xtop.fin.2.1 J.xtop.fin.2.2.1 J.xtop.fin.2.2.2.1
          (by rw [← hks']; exact hX'.fin.2.1) hX'.fin.2.2.1
          ((Vs.ArchShr.of_specAdd hA).trans (Vs.ArchShr.of_objCn hcnk.2 (ostep_of_cnk hcnk hkc).2.2)) hE hM hM'
          J.ut hxG (capV_of_capAt hcap) hpos (by omega) (by omega) (fun j hj kk q hkq => ?_)
        simp [vcj, Vs.VKey] at hkq))
  refine ⟨σ', hrunV, hok, ⟨Z.th, G', ?_⟩, ?_⟩
  · obtain ⟨hPl, hCR, hFI, hD, hMO, -, -⟩ := hX'.rel
    exact ⟨hPl, hCR, hFI, hD, hMO⟩
  · rw [har]
    refine ⟨_, H', Cs, Ac', Lst, _, JZ, inferInstance, by rw [hlen]; exact ⟨hVl', hEx'.vcpu, hVR'⟩,
      fun h => absurd h (by norm_num), fun _ _ _ _ _ _ _ _ he => ?_⟩
    cases he
    exact RetWin.introO (k := 2 ^ zOf nt.val us.val) (dslot := dslot)
      (cj := vcj (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat) (σB := σB) (by rw [hnt]) hA2
      ⟨us, rfl, by funext j; simp [capsOf, vcj, vI, h32]⟩ (by rw [hlen]; exact hdsC)
      (by rw [hlen]; exact hW.mono fun b h => h.elim Or.inl fun h => Or.inr (Sched.slotSpan_wd hP h.1 h.2))
      (by rw [hlen, ← hnt]; exact hThX) hSt (by rw [hlen]; exact hE) hM hM' (by rw [hlen, ← hnt]; exact hout)
      (hA.congrW (fun q => by rw [hlen, h32]; exact ⟨fun h => ⟨h, fun e => by cases e⟩, fun h => h.1⟩) fun _ _ => rfl)
      (fun q _ _ => rfl) (fun _ => retObjOK_vcpu) hcnk hkc
      (RetNew.ofNone (by rw [hlen, ← hnt]; exact hThX) (by simp [thKindN]) (fun h _ => absurd h (by norm_num)))
      (capV_of_capAt hcap) hA1 (by rw [hlen]; exact hA3)
      (fun _ a ha g1 g2 => hU.zero hnd a ha (by omega) (by rw [hlen] at g2; omega))

end

end

end Fl4Proofs.P3
