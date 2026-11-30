/-
P3 (line mmuAD, gen 42b57, the Architect's ruling 02:11Z, steps 4-5): **the deletion loop's window invariant at the
record** (P3/DelW's `Wx`, between a finalisation with a removable remainder and its slot's `empty_slot`) and the two
caps whose finalisation leaves the record's loop invariant `WVE` for it: a final ASID pool cap and a final VCPU cap.

* **`VcpuFinWindow`** (the ruling's VCPU window): the state after `vcpu::finalise` of a final `Vcpu v` cap
  (P3/EptDelVcpu's `VmEptState.finVcpu` post): `v ∈ V`; a state `sd` (after the detach) with `JAtZB`, `VcpuCore V` and
  `v`'s `TCB` word `0`, from which the unlink wrote only `UnlW` words (no `JW` / `SW` word), the slots kept; `JAtZB`,
  `EptCore`, `VList (V \ {v})` and `VRel (V \ {v})` at the state; `NoSwitch`, `SpecGlob`, `PPR0`, the `ksb`. These are
  P3/EptDelRoot's `VmEptState.delVcpuStep` inputs from the finalisation on (its `hxv` / `hdc` come from the slot's
  `RdVcpuVE` and `VList (V \ {v})` at the emptying, its `hdead` is the window's).
* **`WxVE`** (the ruling's `Wx`, with `∃ E`, as P3/XTopJointWJLEmpty's native `WJLx`): at some exempt set `E` of the
  sets, the record's `WVE` or the VCPU window. `WVE` itself is unexempted (`WVE.x`: `E = Z.vx`). `E` is the native
  `JAtZB` / `vx` side only: `VcpuCore` / `EptCore` read no `vx` (P3/EptFinRoot's `VcpuCore.vxE`).
* **`FinPostVX`**: P3/DelW's `FinObjHypWRcZG finaliseCapVF` post at `WVE` / `WxVE` / `RdVE` / `RzVE` (`FinPostVE` with
  `WF WVE WxVE` after; **`FinPostVE.x`**: `FinPostVE` gives it, DelW's `WF.of`). Gen 42b58: both are P3/VmDelFin's
  `FinPostVG`, at `WVE` and at `WF WVE WxVE`.
* **`VmEptDelSt.finPoolL`** (step 4): a final ASID pool cap, by P3/VmDelFinVs's `VmEptState.finVsK` (the ASID table no
  longer names the pool: `VmEptState` after at the exempt set `finVsJb` gives, so `WxVE`'s first branch).
* **`VmEptDelSt.finVcpuL`** (step 5): a final VCPU cap, by `VmEptState.finVcpu` (so `WxVE`'s window branch); the slot's
  `RdVcpuVE` from `VList (V \ {v})` and the cap's being alone (P3/VirtVChunk's `vcpu_alone`, from FL4's finality);
  `PPR0` by **`ppr0_finaliseCapVF_vcpu`** (`getVcpu` keeps the state, then P3/VmDelFinSpec's `ppr0_vcpuDetachF`).

Premises: `ArchRefines` [P] (pool), `P0.ArchTotal` [P], `ZvVirtAgree` [P], `ARKeep` [P] (VCPU, as P3/EptDelVcpu). No
named premise added. New file (root import after P3/VmDelFinVs).
-/
import Fl4Proofs.P3.VmDelFinVs
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## The spec side: a final VCPU cap's finalisation keeps `PPR0` -/

section
open Fl4Spec

/-- **A final `Vcpu` cap's `finaliseCapVF` keeps `PPR0`** (module docstring). -/
theorem ppr0_finaliseCapVF_vcpu {v : U64} {σ : State Unit} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (finaliseCapVF (Z := Unit) (absCap (.Vcpu v)) true σ).1) (hP : PPR0 σ) : PPR0 x.2 := by
  have h : SInv.IK PPR0 (finaliseCapVF (Z := Unit) (absCap (.Vcpu v)) true) := by
    rw [finCapVF_vcpu_true]
    refine SInv.ik_bind (ik_of_keepSt (keepSt_getVcpu _) _) fun st0 => ?_
    dsimp only
    split
    · exact SInv.ik_bind (fun σ0 h0 y hy => ppr0_vcpuDetachF hy h0) fun _ => SInv.ik_pure _
    · exact SInv.ik_pure _
  exact h σ hP x hx

end

/-! ## The window, the window invariant and the post -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **The VCPU window** (module docstring). -/
def VcpuFinWindow (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64) (s : S) (a : A)
    (σ : Fl4Spec.State Unit) (G : MdbGhost) : Prop :=
  ∃ (V X : Set U64) (XL : U64 → Nat) (Vv : XVs) (Ac : Set U64) (Lst : U64 → List U64) (D : Set U64) (v : U64)
    (sd : S) (ad : A) (Acd : Set U64) (Lstd : U64 → List U64) (Dd : Set U64),
    v ∈ V ∧ JAtZB (L := L) arI AR (Z.mv G Vv) H Cs Acd Lstd Dd sd ad σ ∧ VcpuCore (L := L) V (Z.mv G Vv) H sd σ ∧
    L.mem sd (vTcbA v) = 0#u64 ∧ P1.WritesIn st sd s (UnlW st sd v) ∧
    (∀ b, UnlW st sd v b → ¬ JW V Z.th b ∧ ¬ SW Z.th b) ∧ SlotsSame Z.th (L.mem sd) (L.mem s) ∧
    JAtZB (L := L) arI AR (Z.mv G Vv) H Cs Ac Lst D s a σ ∧ EptCore (L := L) X XL Z.th s σ ∧
    VList st (V \ {v}) Z.th s ∧ VRel (V \ {v}) σ (L.mem s) ∧ NoSwitch σ ∧ SpecGlob σ ∧ PPR0 σ ∧ L.ksb s = kb

/-- **The deletion loop's window invariant at the record** (the ruling's `Wx`; module docstring). -/
def WxVE (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64) (s : S) (a : A)
    (σ : Fl4Spec.State Unit) (G : MdbGhost) : Prop :=
  ∃ E : Set U64, WVE (L := L) arI AR { Z with vx := E } H Cs kb s a σ G ∨
    VcpuFinWindow (L := L) arI AR { Z with vx := E } H Cs kb s a σ G

variable {AR : A → Fl4Spec.Cr3 → Prop}

/-- `WVE` gives the window invariant (unexempted, `E = Z.vx`). -/
theorem WVE.x {Z : XSets} {H : P1.Heap} {Cs : Set U64} {kb : U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    {G : MdbGhost} (h : WVE (L := L) arI AR Z H Cs kb s a σ G) : WxVE (L := L) arI AR Z H Cs kb s a σ G :=
  ⟨Z.vx, Or.inl h⟩

/-- **`FinObjHypWRcZG finaliseCapVF`'s post at the record** (module docstring; gen 42b58: P3/VmDelFin's `FinPostVG` at
`WF WVE WxVE`). -/
abbrev FinPostVX (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64)
    (s : S) (σ : Fl4Spec.State Unit) (G : MdbGhost) (sl : Fl4Spec.CslotPtr) (c : capability.Cap)
    (r : (capability.Cap × capability.Cap) × S × A) : Prop :=
  FinPostVG (L := L) (WF (WVE (L := L) arI AR Z H Cs kb) (WxVE (L := L) arI AR Z H Cs kb)) Z H Cs s σ G sl c r

/-- `FinPostVE` gives `FinPostVX` (DelW's `WF.of` with `WVE.x`). -/
theorem FinPostVE.x {Z : XSets} {H : P1.Heap} {Cs : Set U64} {kb : U64} {s : S} {σ : Fl4Spec.State Unit}
    {G : MdbGhost} {sl : Fl4Spec.CslotPtr} {c : capability.Cap} {r : (capability.Cap × capability.Cap) × S × A}
    (h : FinPostVE (L := L) arI AR Z H Cs kb s σ G sl c r) : FinPostVX (L := L) arI AR Z H Cs kb s σ G sl c r :=
  let ⟨h1, h2, h3, σ', G', h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  ⟨h1, h2, h3, σ', G', h4, h5, h6, h7, h8, WF.of (WVE.x arI) h9, h10, h11⟩

end

/-! ## A final ASID pool cap and a final VCPU cap -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **A final ASID pool cap's finalisation at the record** (module docstring). From `ArchRefines` [P]. -/
theorem VmEptDelSt.finPoolL [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR) {G : MdbGhost} {Vv : XVs}
    {kb : U64} (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {p bb : U64}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.AsidPool p bb))
    (hfin : Fl4Spec.isFinalCap' (absCap (.AsidPool p bb)) σ) :
    objects.finalise_cap st arI s a (.AsidPool p bb) (decide (Fl4Spec.isFinalCap' (absCap (.AsidPool p bb)) σ)) false
      ⦃ r => FinPostVX (L := L) arI AR Z H Cs kb s σ G sl (.AsidPool p bb) r ⦄ := by
  have B := J.st.1.1
  have hDS : DState (L := L) Z.th s σ G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  have hcv := capV_of_capAt hc
  have hv : VsK (.AsidPool p bb) := Or.inr (Or.inr (Or.inr (Or.inr ⟨p, bb, rfl⟩)))
  have hxm : cslotAddr sl ∈ G.chains.flatten :=
    (hDS.1.2.2.1.members _).2 ⟨hAs.isSlot, _, hc, fun h => by cases h⟩
  -- a final pool cap's key is no other slot's (`final_iff`)
  have hfinP : ∀ p' bb', capability.Cap.AsidPool p bb = .AsidPool p' bb' → ∀ y, IsSlot Z.th y →
      y ≠ cslotAddr sl → Vs.VKey (capV (L.mem s) y) ≠ Vs.VKey (.AsidPool p bb) := by
    intro _ _ _ y hy hyx he
    have hNF : NeedsFin (capability.Cap.AsidPool p bb) := Or.inl ⟨trivial, rfl⟩
    have hne : Fl4Spec.genObjRefs (absCap (capV (L.mem s) (cslotAddr sl))) ≠ ∅ := by
      rw [hcv]; exact needsFin_refs hNF
    have hf := (final_iff B.xtop.rel.1 hDS.1.1 hDS.1.2.2.1 hDS.2.2 hAs hne).1 (by rw [hcv]; exact hfin)
    have hy0 : capV (L.mem s) y ≠ .Null := fun h => by rw [h] at he; cases he
    have hyG : y ∈ G.chains.flatten := (hDS.1.2.2.1.members y).2 ⟨hy, _, capAt_capV _ _, hy0⟩
    exact hf y hyG hyx (by rw [hcv]; exact Vs.vkey_ovl he.symm (by simp [Vs.VKey]))
  have ed : decide (Fl4Spec.isFinalCap' (absCap (.AsidPool p bb)) σ) = true := decide_eq_true hfin
  rw [ed]
  refine WP.spec_mono (J.st.finVsK arI hA hDS hAs hc hfinP trivial ⟨_, rfl⟩ true
    (Or.inl ⟨Or.inl rfl, rfl, fun f l e => by cases e⟩)) ?_
  rintro r ⟨h1, h2, h3, σ1, hm, ⟨E, J1, -⟩, hPd, hSS, hks⟩
  have B1 := J1.1.1
  have hcv1 : capV (L.mem r.2.1) (cslotAddr sl) = .AsidPool p bb := by rw [hSS.capV hAs.isSlot, hcv]
  have hr1 : r.1.1 = .Null := h1
  have hmV : ((absCap r.1.1, absCap r.1.2), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap (.AsidPool p bb))
      (decide (Fl4Spec.isFinalCap' (absCap (.AsidPool p bb)) σ)) σ).1 := by
    rw [ed, VirtF13.finaliseCapVF_eq _ _ id]; exact hm
  refine ⟨by rw [ed]; exact h1, h2, h3, σ1, G, hmV, ⟨B1.xtop.rel.2.1, B1.del, B1.xtop.rel.2.2.1⟩, hcv1,
    fun y hy _ => Or.inl (hSS.capV hy), (MdbStep.refl hDS.1.2.2.1).same_right hDS.1.2.2.1 hSS,
    ⟨fun hn => absurd (Or.inl hr1) hn, fun _ => ⟨E, Or.inl ⟨V, X, XL, Vv, Ac, Lst, D,
      ⟨J1, ak_finaliseCapVF_ns hmV J.ns, SpecGlob.finVF hmV J.sg,
        ppr0_finaliseCapVF_arch (fun _ h => by cases h) hmV J.pp⟩, hks.trans hkb⟩⟩⟩,
    fun _ => ⟨⟨rdLO_noRefB arI (Z := { Z with vx := E }) (G := G) (V := Vv) B1 B1.live.1
        (B.vs_ready hxm hcv hv hcv1) (by rw [hcv1]; exact fun q h => h) (JAtZB.vs_tcbReady arI B hxm hcv hv hcv1), hPd⟩,
      ⟨fun _ _ _ _ h _ => (by rw [hcv1] at h; cases h), fun _ _ _ _ h _ => (by rw [hcv1] at h; cases h)⟩,
      ⟨fun _ h => (by rw [hcv1] at h; cases h), fun y hy _ w hw => ?_⟩, fun _ h => (by rw [hcv1] at h; cases h)⟩,
    fun _ _ _ e => by rw [hr1] at e; cases e⟩
  have h := J1.1.2.extv.cap y hy
  rw [hw] at h
  exact (J1.1.2.vl.hL w).2 h

set_option maxHeartbeats 4000000 in
/-- **A final VCPU cap's finalisation at the record** (module docstring). From `P0.ArchTotal`, `ZvVirtAgree` [P] and
`ARKeep` [P] (as P3/EptDelVcpu's `finVcpu`). -/
theorem VmEptDelSt.finVcpuL (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR) {G : MdbGhost}
    {Vv : XVs} {kb : U64} (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ)
    (hkb : L.ksb s = kb) {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {v : U64}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Vcpu v)) (hfin : Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ) :
    objects.finalise_cap st arI s a (.Vcpu v) (decide (Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ)) false
      ⦃ r => FinPostVX (L := L) arI AR Z H Cs kb s σ G sl (.Vcpu v) r ⦄ := by
  have B := J.st.1.1
  have C := J.st.1.2
  have hP := B.xtop.rel.1
  have hDS : DState (L := L) Z.th s σ G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  have hcv := capV_of_capAt hc
  have hvV : v ∈ V := by
    have h := C.extv.cap _ hAs.isSlot
    rw [hcv] at h; exact h
  have hM := hDS.1.2.2.1
  have hxm : cslotAddr sl ∈ G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, _, hc, fun h => by cases h⟩
  -- the final cap is the only slot naming `v` (FL4's finality, `VcpuChunked`)
  obtain ⟨fin, hfinF, hNF, -⟩ := finalHyp_full Z.th hP s σ G sl _ hDS hAs hc (fun h => by cases h)
  have ed : decide (Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ) = true := decide_eq_true hfin
  have hfe : fin = true := (hNF (Or.inl ⟨trivial, rfl⟩)).trans ed
  subst hfe
  have hfw : cdt.is_final_capability_with_cap st s (cslotAddr sl) (.Vcpu v) = ok true :=
    (is_final_with_cap_eq s _ _ hc).trans hfinF
  obtain ⟨hpn, hnn⟩ := VirtVFinal.isFinal_vcpu_true hfw
  have halone := VirtVChunk.vcpu_alone hP hM J.st.1.chunked hxm hcv hpn hnn
  obtain ⟨⟨s1, a1⟩, hr, σ1, sd, ad, Acd, Lstd, Ac1, Lst1, hfc, Jd, h0, hSSd0, hwU, hUj, B1, E1, Vl1, Vr1, hSS1,
    hks1⟩ := spec_exists (J.st.finVcpu hA hVA hK hvV)
  rw [ed, finCap_vcpu_ok hr]
  refine (WP.spec_ok _).2 ?_
  have hSS := hSSd0.trans hSS1
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = .Vcpu v := by rw [hSS.capV hAs.isSlot, hcv]
  have hmV : ((absCap capability.Cap.Null, absCap capability.Cap.Null), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit)
      (absCap (.Vcpu v)) (decide (Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ)) σ).1 := by
    rw [ed]; exact hfc
  have Jv1 : JVm (L := L) V H s1 σ1 :=
    ⟨Jd.1.2.vm.spec, Jd.1.2.vm.heap, fun u hu => by rw [hwU.1]; exact Jd.1.2.vm.ks u hu, Jd.1.2.vm.sep⟩
  refine ⟨rfl, trivial, trivial, σ1, G, hmV, ⟨B1.xtop.rel.2.1, B1.del, B1.xtop.rel.2.2.1⟩, hcv1,
    fun y hy _ => Or.inl (hSS.capV hy), (MdbStep.refl hDS.1.2.2.1).same_right hDS.1.2.2.1 hSS,
    ⟨fun hn => absurd (Or.inl rfl) hn, fun _ => ⟨Z.vx, Or.inr ⟨V, X, XL, Vv, Ac1, Lst1, D, v, sd, ad, Acd, Lstd, D,
      hvV, Jd.1.1, Jd.1.2, h0, hwU, hUj, hSS1, B1, E1, Vl1, fun u hu => Vr1 u hu.1, ak_finaliseCapVF_ns hmV J.ns,
      SpecGlob.finVF hmV J.sg, ppr0_finaliseCapVF_vcpu hfc J.pp, hks1.trans hkb⟩⟩⟩,
    fun _ => ⟨B1.rdOf hcv1 (Or.inr (JAtZB.vcpuApart arI B1 Jv1 hvV)) (fun q h => h) rfl,
      ⟨fun _ _ _ _ h _ => (by rw [hcv1] at h; cases h), fun _ _ _ _ h _ => (by rw [hcv1] at h; cases h)⟩,
      ⟨fun w h hl => ?_, fun y hy hyx w hw => ?_⟩, fun _ h => (by rw [hcv1] at h; cases h)⟩,
    fun _ _ _ e => by cases e⟩
  · rw [hcv1] at h
    cases h
    exact (((Vl1.hL v).1 hl).2 (Set.mem_singleton v)).elim
  · have h := Jd.1.2.extv.cap y hy
    rw [← hSS1.capV hy, hw] at h
    refine (Vl1.hL w).2 ⟨h, fun hwv => ?_⟩
    rw [Set.mem_singleton_iff] at hwv
    subst hwv
    have hcy : capV (L.mem s) y = .Vcpu w := by rw [← hSS.capV hy]; exact hw
    exact hyx (halone y ((hM.members y).2 ⟨hy, _, by rw [capAt_capV, hcy], fun h => by cases h⟩) hcy)

end

end

end Fl4Proofs.P3
