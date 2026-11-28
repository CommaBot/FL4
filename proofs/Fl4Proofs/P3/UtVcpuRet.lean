/-
P3 (line mmuAD, gen 42b29; the Architect's ruling 2026-11-28 20:45Z): **the VCPU retype (type 14) from a `VmState`**,
toward `JAtZB.utVcpuBodyJ` (the `.other 15` branch of the native skeleton, footprint P3/RetVm14's `RetWV`).

* **`JAtZB.vcpuPl`**: the placement facts FL4's VCPU retype lemmas take (P3/VirtRetFullV2 `retype_full_vcpu2`'s
  `hVf`/`hVV`/`hVreg`/`hhdV`/`hhdreg`/`hSV`/`hTV`), at `JAtZB` with `VcpuCore V` and a RAM untyped source: the VCPUs of
  `V` from `JExtVLay` (`JAtZB.jvLay`) and `JVm.ks`; the list head word `ksb + 80` against the source's region
  (`JAtZB.winFree`), against every slot (it is an `OObj` word, a slot word is a `VObj` word, `TopSR`'s `disj`) and
  every TCB's `VCPU` word (`VList.hd`: no `JW` word); a TCB's `VCPU` word (offset 3664) is an `OObj` word, so in no
  slot.
* **`JAtZB.retypeVcpu`**: FL4's whole VCPU retype from a `VmState` (`retype_full_vcpu2` and `retype_vcpu_frame`'s
  footprint `RetW` at once). `htop` (the source's region ends below `2^64`) is a hypothesis, as `retype_full_vcpu2`
  and its users P3/VirtUtInvV2 / VirtUtInvVR2 take it: no `JAtZB` fact gives it (`UtW` bounds only the base).
* **`JAtZB.xtopV`**: `XTopAt` across the VCPU retype's writes. The list head word is an `OObj` word (the low
  kernel-state block), so `XTopAt.addStepW` cannot take it: it is written first (P3/XTopJointFinVt's `XTopAt.vhead`,
  a `KsW` word), then the rest by `XTopAt.addStepW`.

Not yet here (handoff/mmuAD.md `# gen 42b29`): the body `JAtZB.utVcpuBodyJ` itself.

No named premise. New file.
-/
import Fl4Proofs.P3.RetVm14
import Fl4Proofs.P3.UtVcpuSpec
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1 Fl4Proofs.P3.Ipc
open VirtRetypeLoop VirtLoopFrame VirtRetypeInit VirtInitWalk VirtRetFullV2

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V : Set U64}

/-- **The VCPU retype's placement facts at a `VmState`** (module docstring). -/
theorem JAtZB.vcpuPl (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {sl : Fl4Spec.CslotPtr} {p sb fi : U64} (hAs : AbsSlot Z.th sl)
    (hcap : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped p sb fi false)) :
    (∀ w ∈ V, w.val % 32768 = 0 ∧ w.val + 32768 ≤ 2 ^ 64) ∧
    (∀ w ∈ V, ∀ w' ∈ V, w ≠ w' → w.val + 32768 ≤ w'.val ∨ w'.val + 32768 ≤ w.val) ∧
    (∀ w ∈ V, w.val + 32768 ≤ p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ w.val) ∧
    (∀ w ∈ V, (P1.vHeadA st s).val < w.val ∨ w.val + 32768 ≤ (P1.vHeadA st s).val) ∧
    ((P1.vHeadA st s).val + 8 ≤ p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ (P1.vHeadA st s).val) ∧
    (∀ y, IsSlot Z.th y → ((P1.vHeadA st s).val + 8 ≤ y.val ∨ y.val + 32 ≤ (P1.vHeadA st s).val) ∧
      ∀ w ∈ V, y.val + 32 ≤ w.val ∨ w.val + 32768 ≤ y.val) ∧
    (∀ t, Z.th t = some .tcb → P1.TcbAddr t ∧ tVcpuA t ≠ P1.vHeadA st s ∧
      (∀ w ∈ V, t.val + 4096 ≤ w.val ∨ w.val + 32768 ≤ t.val) ∧
      ∀ y, IsSlot Z.th y → ¬ (y.val ≤ (tVcpuA t).val ∧ (tVcpuA t).val < y.val + 32)) := by
  have Ly := B.jvLay C.vm
  have hPl : Placed Z.th := B.xtop.rel.1
  have hP := B.xtop.fin.1.2
  have hf := B.kern.ksbFit
  have hv : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val hf
  have hreg := (B.winFree hAs hcap le_rfl le_rfl).2.2
  have hal : (P1.vHeadA st s).val % 8 = 0 := C.vl.hd.1
  -- the head word is an `OObj` word, so in no slot
  have hdO : OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ (P1.vHeadA st s) :=
    Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩)
  have hdS : ∀ y, IsSlot Z.th y → ¬ ((y.val ≤ (P1.vHeadA st s).val ∧ (P1.vHeadA st s).val < y.val + 32)) :=
    fun y hy ⟨g1, g2⟩ => hP.disj _ hdO (vobj_of_slot hPl Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s) hy g1 g2)
  refine ⟨Ly.vfit, Ly.vv, B.winV C.vm hAs hcap le_rfl le_rfl, fun w hw => ?_, ?_, fun y hy => ⟨?_, fun w hw => ?_⟩,
    fun t ht => ⟨Ly.tA t ht, fun e => C.vl.hd.2.1 (Or.inr (Or.inl ⟨t, ht, e.symm⟩)), fun w hw => ?_, fun y hy => ?_⟩⟩
  · rcases C.vm.ks w hw with h | h <;> omega
  · rcases hreg with h | h <;> omega
  · have hya : y.val % 32 = 0 := hy.align hPl
    have := hdS y hy
    omega
  · obtain ⟨q, k, hq, h1, h2, -, -⟩ := lay_slot_in hPl hy
    rcases Ly.vap w hw q k hq with h | h <;> omega
  · rcases Ly.vap w hw t .tcb ht with h | h <;> (try simp only [objSize] at h) <;> omega
  · rintro ⟨g1, g2⟩
    have htT : t ∈ Z.T := B.thT t ht
    have e := Sched.tVcpuA_val B.ip.e.tcb htT
    have hO : OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ (tVcpuA t) :=
      Or.inr (Or.inr (Or.inl ⟨t, htT, by omega, by omega⟩))
    exact hP.disj _ hO (vobj_of_slot hPl Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s) hy g1 g2)


set_option maxHeartbeats 4000000 in
/-- **FL4's VCPU retype from a `VmState`** (module docstring): P3/VirtRetFullV2's `retype_full_vcpu2` and
P3/VirtRetFrameV's `retype_vcpu_frame` at once, their placement facts from `JAtZB.vcpuPl`; `htop` (the source's region
ends below `2^64`) as `retype_full_vcpu2` takes it. -/
theorem JAtZB.retypeVcpu (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    (hA : P0.ArchTotal arI) (hcA : VirtSanEq.CapAgree arI a) (hkA : VirtInitWalk.VirtCodeAgree arI a)
    {pp : U64} {rs : Nat} {idx : List Bool} (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs)
    {p sb fi : U64} (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi false))
    (htop : p.val + 2 ^ sb.val < 2 ^ 64)
    {nt us dest off win : U64} {t : Fl4Spec.ApiObjectType} {r : Nat} {reset : Bool} {fiv : U64}
    (hnt : nt.val = 14)
    (hctx : RetCtx (L := L) Z.th s σ (pp.bv, idx) sb fi false nt us dest off win t r reset fiv) (hfiv : fiv = fi) :
    untyped.retype st arI s a (cslotAddr (pp.bv, idx)) false
      ⟨Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)⟩ nt us dest off win false ⦃ res =>
      (res.1 = .Ok () ∧ res.2.2 = a ∧ ∃ σ' G',
        (Fl4Spec.fl4InvokeUntypedV (Z := Unit) (.retype (pp.bv, idx) false p.bv
          (Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)) (.archObject .vcpuObj) us.val
          (windowSlots dest r off.val win.val) false)).run σ = ({(.ok (), σ')}, False) ∧
        StateRel Z.th (L.mem res.2.1) σ' ∧ SlotsValid Z.th (L.mem res.2.1) ∧
        MdbLinks Z.th (L.mem res.2.1) G' ∧ CdtRel Z.th (L.mem res.2.1) σ' G' ∧ MdbInv (L.mem res.2.1) G' ∧
        (UtInv (L.mem res.2.1) G' ∧ MdbStep (L.mem s) Z.G (L.mem res.2.1) G') ∧
        ZeroRegion (L.mem res.2.1)
          ((Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)).toNat + win.val * 32768) (p.val + 2 ^ sb.val) ∧
        (FinInv Z.th (L.mem s) σ Z.G → FinInv Z.th (L.mem res.2.1) σ' G') ∧
        VList st (VsI V (Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)).toNat win.val) Z.th res.2.1 ∧
        JExtV2 (L := L) (VsI V (Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)).toNat win.val) Set.univ Z.th
          res.2.1 ∧
        ChSub Z.G G' ∧
        (∀ j, j < win.val →
          VRelAt (memW st res.2.1) σ' (vI (Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)).toNat j).bv) ∧
        ∃ dslot, RetExp Z.th Z.th (L.mem s) (L.mem res.2.1) Z.G G'
          (Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)).toNat 32768 win.val dslot
          (vcj (Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)).toNat) (cslotAddr (pp.bv, idx)) ∧
          ThX Z.th Z.th (Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)).toNat 32768 win.val nt.val us.val ∧
          DslotC Z.th dslot win.val) ∧
      P1.WritesIn st s res.2.1 (VirtRetFrameV.RetW V Z.th
        (Fl4Spec.alignUp (p.bv + fi.bv) (zOf nt.val us.val)).toNat win.val (P1.vHeadA st s)) ⦄ := by
  subst hfiv
  obtain ⟨hP, ⟨hSR, hV, hM, hC, hI⟩, -⟩ := B.xtop.rel
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hU := B.utc _ p sb fiv false hAs hcap rfl
  have hnd : Sched.NotDev (L.mem s) (cslotAddr (pp.bv, idx)) p sb fiv := Sched.notDev_ram (capV_of_capAt hcap)
  obtain ⟨hVf, hVV, hVreg, hhdV, hhdreg, hSV, hTV⟩ := B.vcpuPl C hAs hcap
  have hsb : sb.val < 64 := capAt_untyped_inv hcap
  have hz15 : zOf nt.val us.val = 15 := by rw [hnt]; simp [zOf]
  have hmem := hctx.memory
  rw [hz15] at hmem
  obtain ⟨hA1, hA2, hA3, -⟩ := retype_region p fiv sb.val 15 win.val hsb (by norm_num) hU.pal hU.pfit hU.fiLe
    hctx.window.1 hmem
  rw [show (2 : Nat) ^ 15 = 32768 by norm_num] at hA2 hA3
  have hhigh := hU.high hnd
  have hfull := VirtRetFullV2.retype_full_vcpu2 (L := L) arI a hA hcA hkA Z.th s σ Z.G hSR hV hP hM hC hI B.ut hpp hidx
    hcap hU.pal hU.pfit hU.fiLe hhigh htop nt us hnt hctx.cnode.1 hctx.cnode.2.1 off win hctx.window.2.2
    hctx.window.1 hctx.memory hctx.empty hU.free (hU.zero hnd) C.vl C.extv.toV2u hVf hVV hVreg hhdV hhdreg hSV hTV
  rw [hz15] at hfull ⊢
  set Aw := (Fl4Spec.alignUp (p.bv + fiv.bv) 15).toNat with hAw
  have hxG : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, _, hcap, by simp⟩
  have R : VirtRetypeLoop.RPl st V Aw win.val (P1.vHeadA st s) :=
    ⟨hA2, by omega, by omega, hVf, hVV, fun w hw => by rcases hVreg w hw with h | h <;> omega, hhdV,
      by rcases hhdreg with h | h <;> omega⟩
  have hSW : ∀ y, IsSlot Z.th y → (y.val + 32 ≤ Aw ∨ Aw + win.val * 32768 ≤ y.val) ∧
      ((P1.vHeadA st s).val + 8 ≤ y.val ∨ y.val + 32 ≤ (P1.vHeadA st s).val) ∧
      ∀ w ∈ V, y.val + 32 ≤ w.val ∨ w.val + 32768 ≤ y.val := by
    intro y hy
    refine ⟨?_, (hSV y hy).1, (hSV y hy).2⟩
    obtain ⟨q, k, hq, h1, h2, -⟩ := slot_in_object hP hy
    rcases hU.free q k hq with h | h <;> omega
  have hfr := VirtRetFrameV.retype_vcpu_frame (L := L) (ar := arI) (a := a) hA hcA hkA R rfl hP hSW hAs.isSlot hcap
    ((hM.next_mem hxG).imp id (fun h => ((hM.members _).1 h.1).1)) hctx.cnode.1 (le_of_lt hctx.cnode.2.1) off win rfl
    hctx.window.2.2 C.vl (fun w hw h1 h2 => Or.inl (hU.zero hnd w hw (by omega) (by omega))) nt us hnt
    ⟨Fl4Spec.alignUp (p.bv + fiv.bv) 15⟩ rfl false
  exact WP.spec_mono (VirtRetypeInit.spec_and2 hfull hfr) fun res h => ⟨h.1, h.2.2⟩


set_option maxHeartbeats 4000000 in
/-- **`XTopAt` across the VCPU retype's writes** (module docstring): slot words, words `Win` no relation reads (the
window, an old VCPU's `PREV` link) and the list head word. The head word (an `OObj` word of the low kernel-state block,
so not for `XTopAt.addStepW`) first, by `XTopAt.vhead` at the spec state before, to its final value; then the rest by
`XTopAt.addStepW` with the spec's fresh objects. -/
theorem JAtZB.xtopV (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {s' : S} {σB σ' : Fl4Spec.State Unit}
    {W : Fl4Spec.ObjRef → Prop} {o : Fl4Spec.ObjRef → Fl4Spec.KernelObject} {Win : U64 → Prop}
    (hw : P1.WritesIn st s s' (fun b => (Sched.SlotWd Z.th b ∨ Win b) ∨ b = P1.vHeadA st s))
    (hWin : ∀ b, Win b → ¬ OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b ∧
      ¬ VObj Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s) b)
    (hWk : ∀ b, Win b → ∀ o ∈ domOffs, b.val ≠ (L.ksb s).val + o.val)
    (hA : Sched.SpecAdd σ σB W o) (ho : ∀ p, W p → ∀ x n, o p ≠ .schedContext x n)
    (hcn : CnK σB σ') (hkc : KeepC σB σ') {G' : MdbGhost} (hCR : CRel Z.th (L.mem s') σ' G')
    (hFI : FinInv Z.th (L.mem s') σ' G') (hMO : MdbOKV (L.ksb s) (L.mem s') G')
    (hTS : ∀ t, Z.th t = some .tcb → ∀ p asid, capAt (L.mem s') (slotOf t 1) = ok (.Pml4 p true asid) →
      capAt (L.mem s) (slotOf t 1) = ok (.Pml4 p true asid)) :
    XTopAt (L := L) AR { Z with G := G' } s' a σ' := by
  have hf := B.kern.ksbFit
  have hv : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val hf
  have hal : P1.Aligned (P1.vHeadA st s) := by unfold P1.Aligned; rw [hv]; have := B.kern.ksbAl; omega
  set hd := P1.vHeadA st s with hhd
  set sh := L.wr s hd (L.mem s' hd) with hsh
  have hw0 : P1.WritesIn st s sh (· = hd) := P1.writesIn_wr hal
  have hX1 := B.xtop.vhead B.ks hf B.kern.ksbAl hw0
  have hks : L.ksb sh = L.ksb s := hw0.1
  have hdO : OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ hd := Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩)
  have hSS := B.xtop.slotsSame_of hw0 (fun b hb => hb ▸ hdO)
  have hw1 : P1.WritesIn st sh s' (fun b => Sched.SlotWd Z.th b ∨ Win b) := by
    refine ⟨hw.1.trans hks.symm, hw.2.1.trans hw0.2.1.symm, fun b hb hn => ?_⟩
    by_cases e : b = hd
    · subst e; rw [hsh, L.mem_wr_same hal]
    · rw [hw.2.2 b hb (fun h => h.elim hn e), hsh, L.mem_wr_ne hal hb (fun e' => e (UScalar.eq_of_val_eq e').symm)]
  have hO : ∀ b, OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c sh σ b ↔ OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b := by
    intro b; unfold OObj; simp only [P1.LawfulStore.nodeBase, hks]
  refine XTopAt.addStepW hX1 hw1 (fun b h => ⟨fun h' => (hWin b h).1 ((hO b).1 h'), by rw [hks]; exact (hWin b h).2⟩)
    (fun b h => by rw [hks]; exact hWk b h) hA ho hcn hkc hCR hFI (by rw [hks]; exact hMO) (fun t ht p asid hc => ?_)
  have hy : IsSlot Z.th (slotOf t 1) := ⟨t, 1, Or.inr ⟨ht, by decide⟩, rfl⟩
  have h0 := hTS t ht p asid hc
  rw [capAt_capV] at h0 ⊢
  rw [hSS.capV hy]; exact h0

end

end

end Fl4Proofs.P3
