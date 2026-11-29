/-
P3 (line mmuAD, gen 42b36): **the reset loop's obligations for `VcpuCore ∧ EptCore`** — the Architect's ruling
(2026-11-29 02:48Z) item 1: P3/UtResetLoopJM's `ResetQObl` for `Q := VcpuCore ∧ EptCore`, so
`JAtZB.reset_loopQ` / `reset_untypedQ` carry the VM record through FL4's `reset_untyped`.

* **`VmQ.setFi`** (the free-index write): FL4 rewrites the source slot's two words (`Untyped p sb f` → `Untyped p sb
  f'`, the same shape), the spec writes the CNode slot (`setCnodeSlot`). The obligation gives no typed-heap fact for
  the CNode: it comes from the spec's CNode object (`KTyped`, P3/FinBase: a well-formed spec CNode is one of the
  typed heap), and the index length from the relation after (`StateRel.cnode` at the written CNode: its contents
  are well formed and hold the index). Then P3/EptStep1's `VcpuCore.ofWG` (same-shape rewrite, no `Vcpu` / `IoPort`
  cap) and P3/EptFrameMap's `EptCore.slotRw` (no `Ept` cap before or after, a `CnK` step).
* **`VmQ.pp`** (the preemption point): FL4 writes only `WORK_UNITS` and the current core's `CUR_TIME` /
  `CONSUMED` (`PPW`, P3/UtDom's `ppw_val`), all inside the kernel-global area that `JVm.ks` / `EptCore.ks` keep the
  VCPUs and tables off, none the VCPU list head; the spec keeps its objects and arch state (`pp_ksm'`):
  P3/RetVmReset's `VmQ.ofSS`.
* **`ResetQObl.vm`**: the three obligations (`VmQ.zero`, `VmQ.setFi`, `VmQ.pp`).

No named premise. No `sorry`; only the three standard axioms. New file only.
-/
import Fl4Proofs.P3.RetVmDrop
import Fl4Proofs.P3.UtDom
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs : Set U64} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Sched

set_option maxHeartbeats 4000000 in
/-- **The free-index write's `ResetQObl` obligation for `VcpuCore ∧ EptCore`** (module docstring). -/
theorem VmQ.setFi {s s' : S} {a : A} {σ : Fl4Spec.State Unit} {Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {pp : U64} {rs : Nat} {idx : List Bool} {cs : Fl4Spec.CnodeContents} {p sb f f' : U64}
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (B2 : JAtZB (L := L) arI AR Z H Cs Ac Lst D s' a (setCnodeSlot σ pp.bv rs cs idx (.untypedCap false p.bv sb.val f'.val)))
    (hkc : σ.kheap pp.bv = some (.cnode rs cs)) (hwf : Fl4Spec.wellFormedCnodeN rs cs)
    (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb f false))
    (hcap2 : capAt (L.mem s') (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb f' false))
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hfr : ∀ w : U64, P1.Aligned w → w.val ≠ (cslotAddr (pp.bv, idx)).val →
      w.val ≠ (cslotAddr (pp.bv, idx)).val + 8 → L.mem s' w = L.mem s w)
    (hv : VKeep (L := L) Z.th s s')
    (hQ : VcpuCore (L := L) V Z H s σ ∧ EptCore (L := L) X XL Z.th s σ) :
    VcpuCore (L := L) V Z H s' (setCnodeSlot σ pp.bv rs cs idx (.untypedCap false p.bv sb.val f'.val)) ∧
      EptCore (L := L) X XL Z.th s' (setCnodeSlot σ pp.bv rs cs idx (.untypedCap false p.bv sb.val f'.val)) := by
  obtain ⟨Cv, C⟩ := hQ
  set x := cslotAddr (pp.bv, idx) with hxdef
  set σ' := setCnodeSlot σ pp.bv rs cs idx (.untypedCap false p.bv sb.val f'.val) with hσ'
  have hP : Placed Z.th := B.xtop.rel.1
  -- the source CNode in the typed heap (`KTyped`), the index length from the relation after
  have hpp : Z.th pp = some (.cnode rs) := (B.xtop.rel.2.2.1.kt pp.bv).1 rs cs hkc hwf
  have hidx : idx.length = rs := by
    obtain ⟨cs', hk', hwf', -⟩ := B2.xtop.rel.2.1.1.cnode pp rs hpp
    simp only [hσ', setCnodeSlot, Function.update_self, Option.some.injEq,
      Fl4Spec.KernelObject.cnode.injEq, true_and] at hk'
    subst hk'
    unfold Fl4Spec.wellFormedCnodeN at hwf'
    have h : idx ∈ Fl4Spec.dom (Function.update cs idx (some (.untypedCap false p.bv sb.val f'.val))) := by
      simp [Fl4Spec.dom]
    rw [hwf'] at h
    exact h
  have hA : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hxs : IsSlot Z.th x := hA.isSlot
  have hfx := hxs.fit hP
  have hcv : capV (L.mem s) x = .Untyped p sb f false := capV_of_capAt hcap
  have hcv2 : capV (L.mem s') x = .Untyped p sb f' false := capV_of_capAt hcap2
  -- FL4's writes: the slot's two words
  have h8 : (wordOf x 8#u64).val = x.val + 8 := wa8_val (by omega)
  have hW : P1.WritesIn st s s' (fun b => b = x ∨ b = wordOf x 8#u64) := by
    refine ⟨hks, hcpu, fun b hb hn => hfr b hb (fun e => hn (Or.inl (UScalar.eq_of_val_eq e)))
      (fun e => hn (Or.inr (UScalar.eq_of_val_eq (by rw [h8]; exact e))))⟩
  have hSW : ∀ b, (b = x ∨ b = wordOf x 8#u64) → SlotWd Z.th b := by
    rintro b (rfl | rfl)
    · exact ⟨x, hxs, 0#u64, Or.inl rfl, by rw [wordOf_zero]⟩
    · exact ⟨x, hxs, 8#u64, Or.inr (Or.inl rfl), rfl⟩
  have hcp : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y := fun y hy hne => by
    have h := capAt_frame2 hP hxs hy hne hfr
    rw [capAt_capV, capAt_capV] at h
    exact ok_inj h
  -- the spec's step: the CNode only
  have hoth : ∀ q, q ≠ pp.bv → σ'.kheap q = σ.kheap q := fun q hq => by simp [hσ', setCnodeSlot, hq]
  have hvpc : ∀ u ∈ V, u.bv ≠ pp.bv := fun u hu e => by
    obtain ⟨vx, hvx⟩ := Cv.vm.spec u hu
    rw [e, hkc] at hvx; cases hvx
  refine ⟨Cv.ofWG B B2 hW
      (fun y hy => by
        by_cases e : y = x
        · right
          rw [e, hcv2, hcv]
          exact ⟨rfl, trivial, fun _ _ _ h => by cases h⟩
        · exact Or.inl (hcp y hy e))
      (fun u hu b hb => B.slotWd_vcpu Cv.vm (hSW b hb) u hu)
      (fun b hb => B.slotWd_head (hSW b hb)) hv
      (fun u hu => hoth _ (hvpc u hu))
      (fun o ko' ho => by
        by_cases e : o = pp.bv
        · subst e
          simp only [hσ', setCnodeSlot, Function.update_self, Option.some.injEq] at ho
          subst ho
          exact ⟨_, hkc, rfl⟩
        · rw [hoth _ e] at ho; exact ⟨ko', ho, rfl⟩)
      (fun o x' ho hx => by
        have e : o ≠ pp.bv := fun e => by subst e; simp [hσ', setCnodeSlot] at ho
        rw [hoth _ e] at ho; exact ⟨x', ho, hx⟩)
      (fun q vs hq => by
        have e : q ≠ pp.bv := fun e => by subst e; simp [hσ', setCnodeSlot] at hq
        rw [hoth _ e] at hq; exact hq),
    C.slotRw hW (fun b hb => B.slotWd_ept C b (hSW b hb)) (by rw [hcv]; exact fun h => by cases h)
      (fun _ _ _ _ _ h => by rw [hcv] at h; cases h) (fun _ _ _ _ _ h => by rw [hcv2] at h; cases h)
      (by rw [hcv2]; trivial) (fun _ _ _ _ _ _ h => by rw [hcv2] at h; cases h) hcp
      (cnK_setCnodeSlot hkc hwf hidx _)⟩

/-- **The preemption point's words lie in the kernel-global area, apart from the VCPU list head** (P3/UtDom's
`ppw_val`; the core below 64, `JKern.csLt`). -/
theorem JAtZB.ppw_in {s : S} {a : A} {σ : Fl4Spec.State Unit} {Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {b : U64} (hb : P1.PPW st s b) :
    (L.ksb s).val + 40 ≤ b.val ∧ b.val + 8 ≤ (L.ksb s).val + 304384 ∧ b ≠ P1.vHeadA st s := by
  have hal := B.kern.ksbAl
  have hnf : (L.ksb s).val + 13568 + (L.cpu s).val * 4288 + 4288 ≤ 18446744073709551616 := by
    have h := B.kern.nodeFit
    have e : ((L.cpu s).val + 1) * 4288 = (L.cpu s).val * 4288 + 4288 := by ring
    rw [e] at h
    simpa only [Nat.reducePow, Nat.add_assoc] using h
  have hc64 := B.kern.csLt _ B.kern.cpuCs
  have hN : P1.NodePlaced st ∅ s (L.cpu s) :=
    ⟨by unfold P1.LawfulStore.nodeBase; omega, by unfold P1.LawfulStore.nodeBase; simp only [Nat.reducePow]; omega,
      fun _ h => h.elim⟩
  have hvh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
  have h := ppw_val hN hb
  refine ⟨by omega, by omega, fun e => ?_⟩
  rw [e, hvh] at h
  omega

/-- **The preemption point's `ResetQObl` obligation for `VcpuCore ∧ EptCore`** (module docstring). -/
theorem VmQ.pp {s s' : S} {a a' : A} {σ σ' : Fl4Spec.State Unit} {Ac Ac' : Set U64} {Lst Lst' : U64 → List U64}
    {D : Set U64} (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D s' a' σ')
    (hy : (.ok (), σ') ∈ ((Fl4Spec.preemptionPoint (Z := Unit)).run σ).1)
    (hSS : SlotsSame Z.th (L.mem s) (L.mem s')) (hw : P1.WritesIn st s s' (P1.PPW st s))
    (hv : VKeep (L := L) Z.th s s')
    (hQ : VcpuCore (L := L) V Z H s σ ∧ EptCore (L := L) X XL Z.th s σ) :
    VcpuCore (L := L) V Z H s' σ' ∧ EptCore (L := L) X XL Z.th s' σ' := by
  obtain ⟨hkh, -, -, har, -⟩ := pp_ksm' hy
  refine VmQ.ofSS B B' hw hSS hv (fun u hu b hb => ?_) (fun b hb => (B.ppw_in hb).2.2) (fun b hb t ht => ?_)
    hkh har hQ
  · obtain ⟨g1, g2, -⟩ := B.ppw_in hb
    rcases hQ.1.vm.ks u hu with h | h <;> omega
  · obtain ⟨g1, g2, -⟩ := B.ppw_in hb
    rcases hQ.2.ks t ht with h | h <;> omega

/-- **`ResetQObl` for `VcpuCore ∧ EptCore`** (the Architect's ruling item 1; module docstring). -/
theorem ResetQObl.vm {p sb pp : U64} {rs : Nat} {idx : List Bool} (hpf : p.val + 2 ^ sb.val ≤ 2 ^ 64) :
    ResetQObl (L := L) arI AR (fun s _ σ => VcpuCore (L := L) V Z H s σ ∧ EptCore (L := L) X XL Z.th s σ) Z H Cs
      p sb pp rs idx :=
  ⟨fun _ _ _ _ _ _ _ _ B B' hRC hSS hv hal hn8 h1 h2 hQ => VmQ.zero hpf B B' hRC hSS hv hal hn8 h1 h2 hQ,
    fun _ _ _ _ _ _ _ _ _ _ B B2 hkc hwf hcap hcap2 hks hcpu hfr hv _ hQ =>
      VmQ.setFi B B2 hkc hwf hcap hcap2 hks hcpu hfr hv hQ,
    fun _ _ _ _ _ _ _ _ _ _ _ B B' hy hSS _ _ _ hw hv _ hQ => VmQ.pp B B' hy hSS hw hv hQ⟩

set_option maxHeartbeats 4000000 in
/-- **FL4's `reset_untyped` at `VmEptState`** (the Architect's ruling item 3, the reset itself): P3/UtRetResetJM's
`JAtZB.reset_untypedQ` for `Q := VcpuCore ∧ EptCore` at the dropped sets (`XOff X p sb`, `V`, `XL`), its
obligations by `ResetQObl.vm`, `Q` at the spec's dropped state by P3/RetVmDrop's `VmEptState.drop`. Done: `JAtZB`
and `Q` at the reset state (so `VmEptState`); preempted: `ResetPostQ.vmPre`. -/
theorem VmEptState.reset_untyped {Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A}
    {σ : Fl4Spec.State Unit} {MR : A → Fl4Spec.MachineState → Prop}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1) (hMP : MachPlat arI MR)
    (hPA : PPPlatA arI AR) (hrcb : Fl4Spec.resetChunkBits = 16) (hc0 : Z.c = 0#u64) (hR0 : PPR0 σ)
    (hres : σ.schedulerAction ≠ .chooseNewThread)
    {pp : U64} {rs : Nat} {idx : List Bool} (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs)
    {p sb fi : U64} (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi false))
    (hnc : ¬ ∃ y, σ.cdt y = some (pp.bv, idx)) (hfi0 : fi.val ≠ 0)
    (hKR : KeptRefsP3 (L := L) H (P1.RegionD H p.val (p.val + 2 ^ sb.val)) s)
    (hDT : DbgTimerKept (L := L) H (P1.RegionD H p.val (p.val + 2 ^ sb.val)) Cs s)
    (hAF : ArchFitHyp H σ)
    {XP X4 X3 X2 X1 : Set U64} (hXP : XP ⊆ Z.P) (hX4 : X4 ⊆ Z.L4) (hX3 : X3 ⊆ Z.L3) (hX2 : X2 ⊆ Z.L2)
    (hX1 : X1 ⊆ Z.L1) (hM : Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s) (L.ksb s) XP X4 X3 X2 X1)
    (hXc : ∀ y, IsSlot Z.th y → ∀ k q, Vs.VNeed (capV (L.mem s) y) k q → q ∈ Vs.lvlSet XP X4 X3 X2 X1 k)
    (hMR : MR a σ.machineState) (hVT : ValidMachineTime σ) (hVIM : ValidIrqMasks σ) :
    untyped.reset_untyped st arI s a (cslotAddr (pp.bv, idx)) ⦃ res =>
      ResetPostQ (L := L) arI AR MR (fun s' _ σ' =>
          VcpuCore (L := L) V ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s))
            (H.drop (P1.RegionD H p.val (p.val + 2 ^ sb.val))) s' σ' ∧
          EptCore (L := L) (XOff X p sb) XL
            ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s)).th s' σ')
        ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s))
        (H.drop (P1.RegionD H p.val (p.val + 2 ^ sb.val))) Cs (L.ksb s) σ (L.mem s) pp idx p sb res ⦄ := by
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have U := J.1.1.utc _ p sb fi false hAs hcap rfl
  have hsb : sb.val < 64 := capAt_untyped_inv hcap
  obtain ⟨hSD, hcdt, horig, hrepr, hcdom, hdtime, hist, hinode, harch, hdl, hdsi, hum, -⟩ :=
    delSt_facts p sb hsb U.pfit σ
  have JD := J.drop hres hAs hcap hnc hKR hDT hAF hSD hcdt horig hrepr hcdom hdtime hist hinode harch hdl hdsi hum
    hXP hX4 hX3 hX2 hX1 hM hXc
  exact J.1.1.reset_untypedQ hAK hA hnd hMP hPA hrcb hc0 hR0 hres hpp hidx hcap hnc hfi0 hKR hDT hAF hXP hX4 hX3 hX2
    hX1 hM hXc hMR hVT hVIM (ResetQObl.vm U.pfit) ⟨JD.1.2, JD.2⟩

end

end

end Fl4Proofs.P3
