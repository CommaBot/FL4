/-
P1 (aarch64, gen 159): **Page Map and PageTable Map (Stage-1 and `HighVSpace`) to `ArmQIAt ∧ TabKeepOrZero`**
(Architect ruling of 15:01Z, item 4) on MdbArmQH's `ArmDecHyps.vs` / `ptKs` and MdbVsMapA's `Ex0NoEpt`.

Source (crates/fl4-core/src/arch/aarch64/vspace.rs): `decode_page_map` (731–785; extra slot 0's cap chooses
`ept::map_frame` — excluded by `Ex0NoEpt` —, `decode_high_page_map` 790–819 for a `HighVSpace`, else the Stage-1
path), `install_page` (854–869: at most two writes of the walk's slot), `decode_page_table` (1091–1144, the
`ARMPageTableMap` branch: `map_high_page_table` 1149–1164 for a `HighVSpace`, `ept::map_table` for an `Ept` cap —
excluded —, else the Stage-1 path). Each success leaf: the caller's restart, the invoked slot rewritten in place with
the mapped cap, then one or two writes of the slot `lookup_pt_slot` found from a level-0 root of `Tb`
(`check_vspace.ty` / `check_high_vspace.ty`, QueueS1Map).

* **`CapRt.rt_FrameA`**, **`CapRt.rt_PageTableA`** (the round trip of a mapped Stage-1 `Frame` / a `PageTable` cap
  with any ASID and address: the decode keeps the pointer and the other fields, the ASID / address are masked —
  as MdbAsidA's `rt_EptA`).
* **`frame_insC`** (MdbVsUnmQ's `frame_unm_insC` with any new `mapped` / `is_ept` / ASID / address),
  **`pt_insC`** (MdbInsL's `insC_of`).
* **`UnmMid.set_armQ`** (MdbVsUnmQ's `UnmMid.frU_armQ` with MdbVsUnmQ's `set_cap.sysLG` for any new cap with the
  per-cap facts), **`pgMap_set`** / **`ptMap_set1`** (the restart and the in-place `Frame` / `PageTable` write).
* **`vspace.install_page.ptw`** (a `WritesIn … (PtW Pt)` step; A64-S1A gen 30: the projection of
  **`vspace.install_page.slotE`**, which also exports the written value: the slot holds `e` at the end), **`pgMap_tailQ`**, **`ptMap_tailQ`** (closed by
  MdbVsMapA's `ArmQIAt.thenPtW`).
* **`vspace.decode_high_page_map.armQ`**, **`vspace.decode_page_map.armQ`**, top
  **`syscall.decode_invocation.pgMap_armQIAt`**; **`vspace.map_high_page_table.armQ`**, top
  **`syscall.decode_invocation.ptMap_armQIAt`**.

(A64-S1A gen 32, F3) The written values: `pgMap_set` / `ptMap_set1` also post the stretch's zero record
(`UnmMid.armVsZ`, `set_cap.armVsZ`), `ptMap_set1` the mapped cap (**`obj.Slot.set_cap.capEq`**); `pgMap_tailQ` takes
the descriptor's `DescTo e fp` (MdbArmVsV's `s1page_desc` at the walks, `install_page.slotE` for the slot's value:
`VsWr.leaf`), `ptMap_tailQ` the table's `DescTo` and `m = false` (the decode's mapped check; `VsWr.tab`). The
alignment of the mapped object: **`frame_al4k`** (a non-device frame, from the heap); a device frame's
and the table's are the gen-33 `ArmDecHyps` fields `frAl` / `ptCap` (Architect 00:25Z, G1 / G2).

(A64-S1A gen 37) the mapped cap's cap-source carry by `CapSrc.al` of the invoked slot's (`CapSrc.inv`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbVsMapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1

namespace CapRt

set_option maxHeartbeats 1000000 in
/-- **The round trip of a Stage-1 `Frame` cap with any ASID and address** (module docstring). -/
theorem rt_FrameA (p : U64) (sz : fl4_core_a64.capability.FrameSize) (r : U64) (dev m : Bool) (asid va : U64)
    (hp : Canonical p) (hr : r.val < 4) :
    ∃ a' v', decodeF (encodeF (.Frame p sz r dev m false asid va)).1 (encodeF (.Frame p sz r dev m false asid va)).2 =
      .Frame p sz r dev m false a' v' := by
  have h4 := codeF_hb sz
  have h1 := hb (k := 2) hr
  have htag := tag_gen (w := (encodeF (.Frame p sz r dev m false asid va)).1) (k := 13) (by bvext) (by decide)
  have hun := unpack_gen (encodeF (.Frame p sz r dev m false asid va)).1 p hp (by
    intro j hj hj'; simp only [encodeF, BitVec.getElem_or, tagF, packF, getElem_bF, BitVec.getElem_and, BitVec.getElem_shiftLeft, asidHiF]
    interval_cases j <;> simp [h4])
  have h58 : (encodeF (.Frame p sz r dev m false asid va)).1.getLsbD 58 = false := by
    simp only [encodeF]; fields
  simp only [decodeF, htag, hun, h58, Bool.false_eq_true, ↓reduceIte, ite_false]
  all_goals clear htag hun h58
  refine ⟨⟨asidF (encodeF (.Frame p sz r dev m false asid va)).1 54 (encodeF (.Frame p sz r dev m false asid va)).2⟩,
    ⟨unpackF (encodeF (.Frame p sz r dev m false asid va)).2⟩, ?_⟩
  simp only [encodeF]
  congr 1
  · apply frameSizeF_codeF; bvext
  all_goals fields

set_option maxHeartbeats 1000000 in
/-- **The round trip of a `PageTable` cap with any ASID and address** (module docstring). -/
theorem rt_PageTableA (p : U64) (m : Bool) (asid va : U64) (hp : Canonical p) :
    ∃ a' v', decodeF (encodeF (.PageTable p m asid va)).1 (encodeF (.PageTable p m asid va)).2 =
      .PageTable p m a' v' := by
  have htag := tag_gen (w := (encodeF (.PageTable p m asid va)).1) (k := 14) (by bvext) (by decide)
  have hun := unpack_gen (encodeF (.PageTable p m asid va)).1 p hp (by
    intro j hj hj'; simp only [encodeF, BitVec.getElem_or, tagF, packF, getElem_bF, BitVec.getElem_and, BitVec.getElem_shiftLeft, asidHiF]
    interval_cases j <;> simp)
  simp only [decodeF, htag, hun]
  clear htag hun
  refine ⟨⟨asidF (encodeF (.PageTable p m asid va)).1 49 (encodeF (.PageTable p m asid va)).2⟩,
    ⟨unpackF (encodeF (.PageTable p m asid va)).2⟩, ?_⟩
  simp only [encodeF]
  congr 1 <;> fields

end CapRt

open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {n : U64}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The new caps against the old -/

/-- **`InsC` of a frame cap against a frame cap of the same object, size, rights and device flag.** -/
theorem frame_insC (p : U64) (sz : capability.FrameSize) (r : U64) (d m e : Bool) (a v : U64) (m' e' : Bool)
    (a' v' : U64) : InsC (.Frame p sz r d m' e' a' v') (.Frame p sz r d m e a v) := by
  have hp : capability.Cap.ptr (.Frame p sz r d m' e' a' v') = capability.Cap.ptr (.Frame p sz r d m e a v) := by
    simp [capability.Cap.ptr]
  have hph : objects.cap_is_physical (.Frame p sz r d m' e' a' v') =
      objects.cap_is_physical (.Frame p sz r d m e a v) := by simp [objects.cap_is_physical]
  have hs : objects.cap_size_bits (.Frame p sz r d m' e' a' v') =
      objects.cap_size_bits (.Frame p sz r d m e a v) := by simp [objects.cap_size_bits]
  have ep := okinj ((ptrA_eq _).symm.trans (hp.trans (ptrA_eq _)))
  have eh := okinj ((physA_eq _).symm.trans (hph.trans (physA_eq _)))
  have es := okinj ((sizeA_eq _).symm.trans (hs.trans (sizeA_eq _)))
  refine { ub := ?_, al := ?_, nz := ?_, fe := ?_, ua := ?_, ut := rfl, nn := ?_ }
  · exact UB.of_not fun _ _ _ h => by cases h
  · refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩ <;> exact absurd h.2.2 (by simp [isFrA])
  · intro _ _ _ h; cases h
  · refine ⟨?_, ?_, ?_, fun _ => rfl⟩
    · intro _ _ _ _ _ _ _ _ h; cases h; exact ⟨r, m, e, a, v, rfl⟩
    · intro _ _ _ h; cases h
    · intro _ _ _ _ h; cases h
  · exact ⟨eh, ep, es, rfl, fun _ _ _ _ h => by cases h⟩
  · intro h; cases h

/-- **`InsC` of a page-table cap against a page-table cap of the same table.** -/
theorem pt_insC (p : U64) (m : Bool) (a v : U64) (m' : Bool) (a' v' : U64) :
    InsC (.PageTable p m' a' v') (.PageTable p m a v) :=
  insC_of (by first | rfl | simp [capability.Cap.ptr]) (by first | rfl | simp [objects.cap_is_physical])
    (by first | rfl | simp [objects.cap_size_bits]) rfl rfl rfl rfl rfl (fun _ _ _ e => by cases e)
    (by simp [kindA])

/-! ## The restart and the in-place write -/

set_option maxHeartbeats 2000000 in
/-- **The in-place write after the restart closes to `ArmQIAt`** (module docstring). -/
theorem UnmMid.set_armQ {s s1 : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) {c nc dc : capability.Cap} (hcs : capA st s slot = c)
    (M : UnmMid st H Cs OS Pt Ac s s1)
    (hdc : CapRt.decodeF (CapRt.encodeF nc).1 (CapRt.encodeF nc).2 = dc) (C : InsC dc c)
    (hnc : dc ≠ .Null) (hfr : FrP H dc) (hut : UtCP H dc) (hcn : CnOP H dc)
    (hid : ∀ s' : S, IdP (L.idleW s') (L.mem s' (scA (L.idleW s'))) dc) (hsc : ScCapP H.scs dc)
    (hct : CtOffP (L.ksb s) dc) (hfo : FrOffP Cs OS (L.ksb s) dc) (hvc : VcCapP Vc dc)
    (hxB : slot ∈ BufS H.tcbs → BufCap dc) (hxE : slot ∉ EptS H.tcbs ∨ EptCap dc)
    (hpo : ∀ p b, c ≠ .AsidPool p b) (hpn : ∀ p b, dc ≠ .AsidPool p b) :
    obj.Slot.set_cap st slot s1 nc ⦃ s2 => ArmQIAt st H Cs OS Vc ia ie s s2 ∧ TabKeepOrZero st s s2 ⦄ := by
  have hS := SysL.dfB P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _))
    (fun b hb => ⟨I.del.vr.om b (Or.inl hb), I.del.vr.sg b (Or.inl hb)⟩)
    (fun x hx b h1 h2 hv => I.del.vr.os b (Or.inl hv) ⟨x, hx, h1, h2⟩) B Y M.d
  have V2 : VcCap st Vc OS s1 := CapInv.keepO I.vcc M.k
  have hc2 : capA st s1 slot = c := by rw [M.k.capA P.src]; exact hcs
  have hk1 : L.ksb s1 = L.ksb s := M.tz.1
  have hO' := OSOK.inOS P.os
  refine WP.spec_mono (WP.spec_and (obj.Slot.set_cap.sysLG P.heap P.os M.blk.bxi hS.1 hS.2 V2 P.src hc2 hdc C hnc
    hfr hut hcn (hid s1) hsc (by rw [hk1]; exact hct) (by rw [hk1]; exact hfo) hvc hxB hxE)
    (obj.Slot.set_cap.capw (st := st) (s := s1) (c := nc) (hO'.slot slot P.src))) fun s3 ⟨⟨⟨B3, Y3, V3⟩, h3, ed, hk⟩, w⟩ => ?_
  have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s1) Pt := by rw [hk1]; exact I.del.vr
  have tk : TabKeep st s1 s3 := TabKeep.ofW hvr2 w (by
    rintro b (⟨t, ht, -⟩ | ⟨hb, -⟩) ha
    · exact absurd ht (Set.notMem_empty _)
    · exact hvr2.os _ (Or.inr ha) hb)
  have tz : TabKeepOrZero st s s3 := M.tz.trans tk.toDel
  have hcO : ∀ y ∈ OS, y ≠ slot → capA st s3 y = capA st s y := fun y hy e => (hk y hy e).trans (M.k.capA hy)
  refine ⟨⟨B3, Y3, ⟨Ac, h3⟩, fun _ => V3, PoolOff.ofTZ tz, PoolNamed.of_map tz ?_,
    fun _ hPI => PoolIdx.of_frame tz.1 tz.old ?_ hPI,
    CapSrc.inv (CapSrc.setc (CapSrc.refl s) ed (CapSrc.al (Or.inl C.al) C.fe (CapSrc.of_slot P.src hcs)) hcO),
    (ArmVsZ.thenOS (UnmMid.armVsZ I D P B M M.z) w fun b hb => by
      rcases hb with ⟨t, ht, -⟩ | ⟨hb, -⟩
      · exact absurd ht (Set.notMem_empty _)
      · exact hb).toVs⟩, tz⟩
  · intro y hy p' b' hc _ _
    by_cases e : y = slot
    · subst e; rw [hcs] at hc; exact absurd hc (hpo _ _)
    · exact ⟨y, hy, b', by rw [hcO y hy e]; exact hc⟩
  · intro y hy p' b' hc
    by_cases e : y = slot
    · subst e; rw [ed] at hc; exact absurd hc (hpn _ _)
    · exact ⟨y, hy, by rw [← hcO y hy e]; exact hc⟩

/-- (A64-S1A gen 32) **`set_cap` writes the decoded cap into the slot** (MdbSetCapG's `sysLG` text, that part). -/
theorem obj.Slot.set_cap.capEq (hO : OSOK H.tcbs H.omega H.frame OS) {s : S} {x : U64} (hx : x ∈ OS)
    {nc dc : capability.Cap} (hdc : CapRt.decodeF (CapRt.encodeF nc).1 (CapRt.encodeF nc).2 = dc) :
    obj.Slot.set_cap st x s nc ⦃ s' => capA st s' x = dc ⦄ := by
  rw [set_cap_eq (CapRt.encode_eq nc), WP.spec_ok]
  have hd : capability.Cap.decode ⟨(CapRt.encodeF nc).1⟩ ⟨(CapRt.encodeF nc).2⟩ = ok dc := by
    rw [CapRt.decode_eq]; exact congrArg ok hdc
  exact capA_wr2_self hO hx hd

/-- (A64-S1A gen 32) **A non-device frame cap of an `OS` slot names a 4 KiB-aligned object** (`SysL`'s `fr`, the
heap's alignment, `12 ≤ bits`). -/
theorem frame_al4k {s : S} (B : SysL st H Cs OS ia ie s) (hH : HeapOK H) {x : U64} (hx : x ∈ OS) {p r a v : U64}
    {sz : capability.FrameSize} {m e : Bool} (hc : capA st s x = .Frame p sz r false m e a v) :
    p.val % 4096 = 0 := by
  obtain ⟨bits, hb⟩ : ∃ bits : U64, sz.bits = ok bits := by cases sz <;> exact ⟨_, rfl⟩
  have hp : H p = some (.other bits.val) := B.sys.fr _ hx p sz r m e a v hc bits hb
  have h12 : 12 ≤ bits.val := by
    cases sz <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> simp
  have hal := hH.align p _ hp
  simp only [HKind.bits] at hal
  have hP : 2 ^ bits.val = 4096 * 2 ^ (bits.val - 12) := by
    rw [show (4096 : Nat) = 2 ^ 12 from rfl, ← Nat.pow_add]; congr 1; omega
  rw [hP] at hal
  have := Nat.mod_mul_right_mod p.val 4096 (2 ^ (bits.val - 12))
  rw [hal] at this; omega

set_option maxHeartbeats 2000000 in
/-- **The restart, then the mapped `Frame` cap in place** (module docstring; A64-S1A gen 32: with the zero record
of the stretch, `UnmMid.armVsZ` and `set_cap.armVsZ`). -/
theorem pgMap_set {s : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) {fp : U64} {fsz : capability.FrameSize} {fr : U64} {fd fm fe : Bool} {fa fv : U64}
    (hcs : capA st s slot = .Frame fp fsz fr fd fm fe fa fv) (asid vaddr : U64) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st slot s1 (.Frame fp fsz fr fd true false asid vaddr) ⦃ s2 =>
        (ArmQIAt st H Cs OS Vc ia ie s s2 ∧ TabKeepOrZero st s s2) ∧ ArmVsZ st H OS Vc s s2 ⦄ ⦄ := by
  have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
  rw [hcs] at hw
  have hp : CapRt.Canonical fp := by cases fe <;> exact hw.1
  have hr : fr.val < 4 := by cases fe <;> exact hw.2.1
  obtain ⟨a', v', hdc⟩ := CapRt.rt_FrameA fp fsz fr fd true asid vaddr hp hr
  have hfr0 := B.sys.fr slot P.src
  have hfo0 := B.fo slot P.src
  rw [hcs] at hfr0 hfo0
  refine WP.spec_mono (sched.set_thread_state.unmMid I D) fun s1 h1 => ?_
  refine WP.spec_and ?_ (obj.Slot.set_cap.armVsZ P.os P.src (UnmMid.armVsZ I D P B h1.1 h1.1.z) _)
  exact UnmMid.set_armQ I D P B Y hcs h1.1 hdc (frame_insC fp fsz fr fd fm fe fa fv true false a' v')
    (fun h => by cases h)
    (fun _ _ _ _ _ _ _ h => by cases h; exact hfr0 _ _ _ _ _ _ _ rfl)
    (fun _ _ _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    (fun _ => ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩) (fun _ _ h => by cases h)
    ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    (fun _ _ _ _ _ _ _ h => by cases h; exact hfo0 _ _ _ _ _ _ _ rfl) (fun _ h => by cases h)
    (fun hB => by
      rcases B.bh slot P.src hB with h | ⟨_, _, _, _, _, _, _, h⟩ <;> rw [hcs] at h <;> cases h
      exact Or.inr ⟨_, _, _, _, _, _, _, rfl⟩)
    (Or.inl fun hE => by
      rcases B.ep slot P.src hE with h | ⟨_, _, _, _, _, h⟩ <;> rw [hcs] at h <;> cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

set_option maxHeartbeats 2000000 in
/-- **The mapped `PageTable` cap in place after the restart** (module docstring). -/
theorem ptMap_set1 {s : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) {ptr : U64} {m : Bool} {ma mv : U64}
    (hcs : capA st s slot = .PageTable ptr m ma mv) {s1 : S} (M : UnmMid st H Cs OS Pt Ac s s1)
    (asid base : U64) :
    obj.Slot.set_cap st slot s1 (.PageTable ptr true asid base) ⦃ s2 =>
      (ArmQIAt st H Cs OS Vc ia ie s s2 ∧ TabKeepOrZero st s s2) ∧ ArmVsZ st H OS Vc s s2 ∧
        ∃ a' v', capA st s2 slot = .PageTable ptr true a' v' ⦄ := by
  have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
  rw [hcs] at hw
  obtain ⟨a', v', hdc⟩ := CapRt.rt_PageTableA ptr true asid base hw.1
  refine WP.spec_and ?_ (WP.spec_and (obj.Slot.set_cap.armVsZ P.os P.src (UnmMid.armVsZ I D P B M M.z) _)
    (WP.spec_mono (obj.Slot.set_cap.capEq P.os P.src hdc) fun _ h => ⟨a', v', h⟩))
  exact UnmMid.set_armQ I D P B Y hcs M hdc (pt_insC ptr m ma mv true a' v')
    (fun h => by cases h)
    (fun _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    (fun _ => ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩) (fun _ _ h => by cases h)
    ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    (fun _ _ _ _ _ _ _ h => by cases h) (fun _ h => by cases h)
    (fun hB => by
      rcases B.bh slot P.src hB with h | ⟨_, _, _, _, _, _, _, h⟩ <;> rw [hcs] at h <;> cases h)
    (Or.inl fun hE => by
      rcases B.ep slot P.src hE with h | ⟨_, _, _, _, _, h⟩ <;> rw [hcs] at h <;> cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-! ## The descriptor writes -/

set_option maxHeartbeats 4000000 in
/-- (A64-S1A gen 30) **`install_page` writes only the walk's slot, last with the descriptor `e`** (the body of `ptw`,
moved; `ptw` its projection, statement unchanged): Page Map's written value, for MdbArmVs's `leaf` record. -/
theorem vspace.install_page.slotE (hA : P0.ArchTotal ar) {lu : vspace.PtSlot} (hal : Aligned lu.slot)
    (s : S) (a : A) (e root asid vaddr : U64) (f : vspace.FrameCap) (attr : U64) (high : Bool) :
    vspace.install_page st ar s a lu e root asid vaddr f attr high ⦃ r =>
      WritesIn st s r.1 (· = lu.slot) ∧ L.mem r.1 lu.slot = e ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have W : ∀ (s0 : S) (v : U64), WritesIn st s0 (L.wr s0 lu.slot v) (· = lu.slot) :=
    fun s0 v => writesIn_wr hal
  have V : ∀ (s0 : S) (v : U64), L.mem (L.wr s0 lu.slot v) lu.slot = v := fun s0 v => L.mem_wr_same hal
  unfold vspace.install_page
  refine WP.spec_bind (LawfulStore.read_spec s lu.slot) fun old _ => ?_
  refine WP.spec_bind (P0.vspace.is_page.p0 old lu.shift) fun b _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind P0.vspace.BBM_MASK.p0 fun mk _ => ?_
    refine spec_ite (fun _ => ?_) (fun _ => ?_)
    · refine WP.spec_bind (LawfulStore.write_spec s lu.slot e) fun s1 e1 => ?_
      refine WP.spec_bind (P0.vspace.invalidate_mapping.p0 ar a high asid vaddr hA) fun a1 _ => ?_
      subst e1
      exact (WP.spec_ok _).2 ⟨W s e, V s e⟩
    · refine WP.spec_bind (LawfulStore.write_spec s lu.slot 0#u64) fun s1 e1 => ?_
      refine WP.spec_bind (P0.vspace.invalidate_mapping.p0 ar a high asid vaddr hA) fun a1 _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by copT) fun a2 _ => ?_
      refine WP.spec_bind (LawfulStore.write_spec s1 lu.slot e) fun s2 e2 => ?_
      subst e1 e2
      exact (WP.spec_ok _).2 ⟨(W s 0#u64).trans1 (W _ e), V _ e⟩
  · refine WP.spec_bind (Pₘ := fun _ => True) (by copT) fun a1 _ => ?_
    refine WP.spec_bind (LawfulStore.write_spec s lu.slot e) fun s1 e1 => ?_
    subst e1
    exact (WP.spec_ok _).2 ⟨W s e, V s e⟩

/-- **`install_page`** writes only the walk's slot (at most twice; A64-S1A gen 30: `slotE`'s projection). -/
theorem vspace.install_page.ptw (hA : P0.ArchTotal ar) {lu : vspace.PtSlot} (hal : Aligned lu.slot)
    (hx : PtW Pt lu.slot) (s : S) (a : A) (e root asid vaddr : U64) (f : vspace.FrameCap) (attr : U64)
    (high : Bool) :
    vspace.install_page st ar s a lu e root asid vaddr f attr high ⦃ r => WritesIn st s r.1 (PtW Pt) ⦄ :=
  WP.spec_mono (vspace.install_page.slotE hA hal s a e root asid vaddr f attr high) fun _ h =>
    h.1.mono fun b' e => by rw [e]; exact hx

/-- **Page Map's tail** (module docstring). -/
theorem pgMap_tailQ (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hpk : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) {fp : U64} {fsz : capability.FrameSize}
    {fr : U64} {fd fm fe : Bool} {fa fv : U64} (hcs : capA st s slot = .Frame fp fsz fr fd fm fe fa fv)
    {lu : vspace.PtSlot} (hx : PtW Pt lu.slot) (a : A) (asid vaddr : U64) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st slot s1 (.Frame fp fsz fr fd true false asid vaddr) ⦃ s2 =>
        ∀ (e root : U64) (f : vspace.FrameCap) (attr : U64) (high : Bool), DescTo e fp →
          vspace.install_page st ar s2 a lu e root asid vaddr f attr high ⦃ r =>
            ArmQIAt st H Cs OS Vc ia ie s r.1 ∧ TabKeepOrZero st s r.1 ⦄ ⦄ ⦄ :=
  WP.spec_mono (pgMap_set I D P B Y hcs asid vaddr) fun _ h1 => WP.spec_mono h1 fun s2 h2 e root f attr high he =>
    WP.spec_mono (vspace.install_page.slotE hA (I.del.vr.al _ (Or.inl hx)) s2 a e root asid vaddr f attr high)
      fun _ w => ArmQIAt.thenPtW I P.heap P.os hpk h2.1 h2.2 hx w.1
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨slot, P.src, fp, fsz, fr, fd, fm, fe, fa, fv, hcs, by rw [w.2]; exact he⟩))))

/-- **PageTable Map's tail** (module docstring). -/
theorem ptMap_tailQ {s : S} {cap : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hpk : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) {ptr : U64} {m : Bool} {ma mv : U64}
    (hcs : capA st s slot = .PageTable ptr m ma mv) (hm : m = false) {b : U64} (hx : PtW Pt b) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 => ∀ asid base : U64,
      obj.Slot.set_cap st slot s1 (.PageTable ptr true asid base) ⦃ s2 => ∀ v : U64, DescTo v ptr →
        st.write s2 b v ⦃ s3 => ArmQIAt st H Cs OS Vc ia ie s s3 ∧ TabKeepOrZero st s s3 ⦄ ⦄ ⦄ :=
  WP.spec_mono (sched.set_thread_state.unmMid I D) fun s1 h1 asid base =>
    WP.spec_mono (ptMap_set1 I D P B Y hcs h1.1 asid base) fun s2 h2 v hv =>
    WP.spec_mono (LawfulStore.write_spec s2 b v) fun s3 e => by
      subst e hm
      have hal := I.del.vr.al _ (Or.inl hx)
      obtain ⟨a', v', hc2⟩ := h2.2.2
      have k : OSKeep st OS s2 (L.wr s2 b v) := OSKeep.of_in P.os (writesIn_wr hal) fun y hy b' _ h1 h2 hF =>
        I.del.vr.os b' (Or.inl (hF ▸ hx)) ⟨y, hy, h1, h2⟩
      have hc3 : capA st (L.wr s2 b v) slot = .PageTable ptr true a' v' := by rw [k.capA P.src]; exact hc2
      exact ArmQIAt.thenPtW I P.heap P.os hpk h2.1 h2.2.1 hx (writesIn_wr hal)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨slot, P.src, ptr, Or.inl ⟨⟨ma, mv, hcs⟩, ⟨a', v', hc3⟩⟩,
          by rw [L.mem_wr_same hal]; exact hv⟩)))))

/-! ## Page Map -/

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, lift,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg, vspace.failed_lookup]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

set_option hygiene false in
/-- A page map's tail, from the walk on (`hrT` / `hr0`: the root a level-0 table of `Tb`). -/
local macro "pmTailQ" : tactic => `(tactic| (
  refine WP.spec_bind (vspace.lookup_pt_slot.ty hvs.ty hrT hr0 _) fun lu hlu => ?_
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (P0.vspace.rights_readable.p0 _) fun _ _ => ?_
  refine WP.spec_bind (paddr_spec _) fun pa hpa => ?_
  subst hpa
  refine WP.spec_bind (s1page_desc hfpC hfa _ _ _ _) fun en hen => ?_
  refine WP.spec_bind (pgMap_tailQ hA I D P B Y Hy.ptKs hcs (ptw_mono hTb hlu) a asid vaddr) fun s1 h1 => ?_
  refine WP.spec_bind h1 fun s2 h2 => ?_
  refine WP.spec_bind (h2 _ _ _ _ _ hen) ?_
  rintro ⟨s3, a1⟩ h3
  first
    | exact (WP.spec_ok _).2 h3
    | (simp only [WP.uncurry'_pair]; exact (WP.spec_ok _).2 h3)))

set_option maxHeartbeats 4000000 in
/-- **ARMPageMap into a `HighVSpace`** (module docstring). -/
theorem vspace.decode_high_page_map.armQ (hA : P0.ArchTotal ar) {s : S} {cap0 : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap0 extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt n s cap0) {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm fe : Bool} {fa fv : U64} (hcs : capA st s slot = .Frame fp fsz fr fd fm fe fa fv)
    (hfa : fp.val % 4096 = 0) (a : A)
    (vcap : capability.Cap) (vaddr vm attr : U64) :
    vspace.decode_high_page_map st ar s a slot ⟨fp, fsz, fr, fd, fm, fe, fa, fv⟩ vcap vaddr vm attr ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hfpC : CapRt.Canonical fp := by
    have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
    rw [hcs] at hw; cases fe <;> exact hw.1
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  obtain ⟨Pp, Tb, Lv, hPp, hTb, hvs⟩ := Hy.vs1
  unfold vspace.decode_high_page_map
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (vspace.check_high_vspace.ty hvs.ty rfl vcap 1#u64) fun r hr => ?_
  rcases r with ⟨root, asid⟩ | e
  swap
  · errQ
  obtain ⟨hrT, hr0⟩ := hr _ rfl
  dsimp only at hrT hr0
  simp only [irq_branch_ok, bind_ok, lift]
  refine WP.spec_bind (P0.vspace.page_shift.p0 _) fun shift _ => ?_
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
    try simp only [lift, bind_ok]
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    pmTailQ
  · refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
    try simp only [lift, bind_ok]
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    pmTailQ

set_option hygiene false in
/-- The Stage-1 arm of ARMPageMap (`check_vspace.ty`). -/
local macro "s1MapQ" : tactic => `(tactic| (
  refine WP.spec_bind (vspace.check_vspace.ty hvs.ty rfl vcap 1#u64) fun r hr => ?_
  rcases r with ⟨root, asid⟩ | e
  swap
  · errQ
  obtain ⟨hrT, hr0⟩ := hr _ rfl
  dsimp only at hrT hr0
  simp only [irq_branch_ok, bind_ok, lift]
  refine WP.spec_bind (P0.vspace.page_shift.p0 _) fun shift _ => ?_
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    pmTailQ
  · refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
    try simp only [lift, bind_ok]
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    pmTailQ))

set_option maxHeartbeats 4000000 in
/-- **ARMPageMap (Stage-1 / `HighVSpace`, extra slot 0 not an `Ept` cap)** (module docstring). -/
theorem vspace.decode_page_map.armQ (hA : P0.ArchTotal ar) {s : S} {cap0 : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap0 extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt n s cap0) {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm fe : Bool} {fa fv : U64} (hcs : capA st s slot = .Frame fp fsz fr fd fm fe fa fv)
    (hEx : Ex0NoEpt st s extra) (hfa : fp.val % 4096 = 0) (a : A) (len buf : U64) :
    vspace.decode_page_map st ar s a len slot ⟨fp, fsz, fr, fd, fm, fe, fa, fv⟩ buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hfpC : CapRt.Canonical fp := by
    have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
    rw [hcs] at hw; cases fe <;> exact hw.1
  have hS : P0.StoreTotal st := L.total
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  obtain ⟨Pp, Tb, Lv, hPp, hTb, hvs⟩ := Hy.vs1
  unfold vspace.decode_page_map
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  obtain ⟨o, ho⟩ := DPF.spec_tot (P0.vspace.extra.p0 extra 0#usize)
  rw [ho, bind_ok]
  rcases o with _ | x
  · errQ
  try dsimp only
  by_cases hl3 : len ≥ 3#u64
  swap
  · rw [if_neg hl3]; errQ
  rw [if_pos hl3]
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun vaddr _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun _ _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun attr _ => ?_
  refine WP.spec_bind (P0.capability.Rights.from_word.p0 _) fun _ _ => ?_
  refine WP.spec_bind (P0.capability.mask_vm_rights.p0 _ _) fun vm _ => ?_
  obtain ⟨vcap, hvc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st x s hS)
  rw [hvc, bind_ok]
  refine WP.spec_bind (Pₘ := fun b => b = true → ∃ a1 a2 a3 a4 a5, vcap = .Ept a1 a2 a3 a4 a5)
    (by split <;> first
      | exact (WP.spec_ok _).2 (fun h => absurd h Bool.false_ne_true)
      | exact (WP.spec_ok _).2 (fun _ => ⟨_, _, _, _, _, rfl⟩)) fun b hb => ?_
  refine spec_ite (fun hbt => ?_) (fun _ => ?_)
  · obtain ⟨a1, a2, a3, a4, a5, rfl⟩ := hb hbt
    exact absurd rfl (hEx x ho _ hvc a1 a2 a3 a4 a5)
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun b1 _ => ?_
    refine spec_ite (fun _ => ?_) (fun _ => ?_)
    · exact vspace.decode_high_page_map.armQ hA I D P B Y Hy hcs hfa a vcap vaddr vm attr
    s1MapQ
  · refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun b1 _ => ?_
    refine spec_ite (fun _ => ?_) (fun _ => ?_)
    · exact vspace.decode_high_page_map.armQ hA I D P B Y Hy hcs hfa a vcap vaddr vm attr
    s1MapQ

/-- **A `Frame` cap at `ARMPageMap` (extra slot 0 not an `Ept` cap) to `ArmQIAt ∧ TabKeepOrZero`** (module
docstring). -/
theorem syscall.decode_invocation.pgMap_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm fe : Bool} {fa fv : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame fp fsz fr fd fm fe fa fv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt n s (.Frame fp fsz fr fd fm fe fa fv))
    (hcap : obj.Slot.cap st slot s = ok (.Frame fp fsz fr fd fm fe fa fv)) (hEx : Ex0NoEpt st s extra)
    (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.ARMPageMap)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp fsz fr fd fm fe fa fv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hcs : capA st s slot = .Frame fp fsz fr fd fm fe fa fv := okinj ((capA_eq s slot).symm.trans hcap)
  have hfa : fp.val % 4096 = 0 := by
    cases fd
    · exact frame_al4k B P.heap P.src hcs
    · exact Hy.frAl fp fsz fr fm fe fa fv rfl
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vspace.decode
  step with sched.cur_thread.spec as ⟨ct', _⟩
  try dsimp only
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok]
  step with sched.cur_thread.spec as ⟨ct'', _⟩
  refine spec_ite (fun _ => ?_) (fun hc => absurd hl hc)
  exact vspace.decode_page_map.armQ hA I D P B Y Hy hcs hEx hfa a len buf

/-! ## PageTable Map -/

set_option hygiene false in
/-- A table map's tail, from the walk on. -/
local macro "ptTailQ" : tactic => `(tactic| (
  refine WP.spec_bind (vspace.lookup_pt_slot.ty hvs.ty hrT hr0 _) fun lu hlu => ?_
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (LawfulStore.read_spec s lu.slot) fun _ _ => ?_
  refine WP.spec_bind P0.vspace.D_VALID.p0 fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (ptMap_tailQ I D P B Y Hy.ptKs hcs hm (ptw_mono hTb hlu)) fun s1 h1 => ?_
  refine WP.spec_bind (h1 _ _) fun s2 h2 => ?_
  refine WP.spec_bind (paddr_spec _) fun pa hpa => ?_
  subst hpa
  refine WP.spec_bind (s1tab_desc hptC hpa4) fun tv htv => ?_
  refine WP.spec_bind (h2 _ htv) fun s3 h3 => ?_
  first
    | exact (WP.spec_ok _).2 h3
    | (simp only [WP.uncurry'_pair]; exact (WP.spec_ok _).2 h3)))

set_option maxHeartbeats 4000000 in
/-- **`map_high_page_table` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem vspace.map_high_page_table.armQ {s : S} {cap0 : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap0 extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt n s cap0) {ptr : U64} {m : Bool} {ma mv : U64}
    (hcs : capA st s slot = .PageTable ptr m ma mv) (hm : m = false) (hpa4 : ptr.val % 4096 = 0)
    (vcap : capability.Cap) (vaddr : U64) :
    vspace.map_high_page_table st s slot ptr vcap vaddr ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2 ∧ TabKeepOrZero st s r.2 ⦄ := by
  have hptC : CapRt.Canonical ptr := by
    have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
    rw [hcs] at hw; exact hw.1
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  obtain ⟨Pp, Tb, Lv, hPp, hTb, hvs⟩ := Hy.vs1
  unfold vspace.map_high_page_table
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (vspace.check_high_vspace.ty hvs.ty rfl vcap 1#u64) fun r hr => ?_
  rcases r with ⟨root, asid⟩ | e
  swap
  · errQ
  obtain ⟨hrT, hr0⟩ := hr _ rfl
  dsimp only at hrT hr0
  simp only [irq_branch_ok, bind_ok, lift]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (vspace.lookup_pt_slot.ty hvs.ty hrT hr0 _) fun lu hlu => ?_
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (LawfulStore.read_spec s lu.slot) fun _ _ => ?_
  refine WP.spec_bind P0.vspace.D_VALID.p0 fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (ptMap_tailQ I D P B Y Hy.ptKs hcs hm (ptw_mono hTb hlu)) fun s1 h1 => ?_
  refine WP.spec_bind (h1 _ _) fun s2 h2 => ?_
  refine WP.spec_bind (paddr_spec _) fun pa hpa => ?_
  subst hpa
  refine WP.spec_bind (s1tab_desc hptC hpa4) fun tv htv => ?_
  refine WP.spec_bind (h2 _ htv) fun s3 h3 => ?_
  exact (WP.spec_ok _).2 h3

set_option hygiene false in
local macro "lbl_neM" : tactic => `(tactic| exact lbl_ne_of_val (by
  subst hl
  simp [fl4_abi.label.ARMPageTableMap, fl4_abi.label.ARMPageTableUnmap]))

set_option maxHeartbeats 4000000 in
/-- **A `PageTable` cap at `ARMPageTableMap` (extra slot 0 not an `Ept` cap) to `ArmQIAt ∧ TabKeepOrZero`**
(module docstring). -/
theorem syscall.decode_invocation.ptMap_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {ptr : U64} {mp : Bool} {ma mv : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr mp ma mv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt n s (.PageTable ptr mp ma mv))
    (hcap : obj.Slot.cap st slot s = ok (.PageTable ptr mp ma mv)) (hEx : Ex0NoEpt st s extra)
    (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.ARMPageTableMap)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.PageTable ptr mp ma mv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  have hcs : capA st s slot = .PageTable ptr mp ma mv := okinj ((capA_eq s slot).symm.trans hcap)
  have hpa4 : ptr.val % 4096 = 0 := (Hy.ptCap ptr mp ma mv rfl).2.2
  have hptC : CapRt.Canonical ptr := by
    have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
    rw [hcs] at hw; exact hw.1
  have h1 : lbl ≠ fl4_abi.label.ARMPageTableUnmap := by lbl_neM
  obtain ⟨Pp, Tb, Lv, hPp, hTb, hvs⟩ := Hy.vs1
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vspace.decode
  step with sched.cur_thread.spec as ⟨ct', _⟩
  try dsimp only
  unfold vspace.decode_page_table
  step with sched.cur_thread.spec as ⟨ct'', ect⟩
  have e : ct'' = L.curW s := ect
  subst e
  try dsimp only
  refine spec_ite (fun hc => absurd hc h1) (fun _ => ?_)
  refine spec_ite (fun hc => by subst hl; simp at hc) (fun _ => ?_)
  obtain ⟨o, ho⟩ := DPF.spec_tot (P0.vspace.extra.p0 extra 0#usize)
  rw [ho, bind_ok]
  rcases o with _ | x
  · errQ
  try dsimp only
  refine spec_ite (fun _ => ?_) (fun _ => by errQ)
  refine spec_ite (fun _ => by errQ) (fun hmp => ?_)
  have hm : mp = false := by simpa using hmp
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun vaddr1 _ => ?_
  obtain ⟨vcap, hvc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st x s hS)
  rw [hvc, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun b _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (vspace.map_high_page_table.armQ I D P B Y Hy hcs hm hpa4 vcap vaddr1) ?_
    rintro ⟨r, s1⟩ h1
    exact (WP.spec_ok _).2 h1
  refine WP.spec_bind (P0.vspace.is_valid_vtable_root.p0 vcap) fun b1 _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => by errQ)
  refine WP.spec_bind (Pₘ := fun b => b = true → ∃ a1 a2 a3 a4 a5, vcap = .Ept a1 a2 a3 a4 a5)
    (by split <;> first
      | exact (WP.spec_ok _).2 (fun h => absurd h Bool.false_ne_true)
      | exact (WP.spec_ok _).2 (fun _ => ⟨_, _, _, _, _, rfl⟩)) fun b2 hb2 => ?_
  refine spec_ite (fun hbt => ?_) (fun _ => ?_)
  · obtain ⟨a1, a2, a3, a4, a5, rfl⟩ := hb2 hbt
    exact absurd rfl (hEx x ho _ hvc a1 a2 a3 a4 a5)
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (vspace.check_vspace.ty hvs.ty rfl vcap 1#u64) fun r hr => ?_
  rcases r with ⟨root, asid1⟩ | e
  swap
  · errQ
  obtain ⟨hrT, hr0⟩ := hr _ rfl
  dsimp only at hrT hr0
  simp only [irq_branch_ok, bind_ok]
  ptTailQ

end ST
end R
end W7

end

end Fl4ProofsA64.P1
