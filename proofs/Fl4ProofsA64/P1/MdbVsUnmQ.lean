/-
P1 (aarch64, gen 158): **Page Unmap (a Stage-1 frame cap) to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling of 14:29Z,
item 3) on MdbArmQH's `ArmDecHyps.vs` (the VSpace typing at the decode state).

Source (crates/fl4-core/src/arch/aarch64/vspace.rs, `decode_frame` 687–728, `unmap_page` 449–466, `unmapped_frame`
659): the caller's restart; if the cap is mapped with a nonzero ASID, `unmap_page` (one page-table slot written `0`,
found from the ASID's root, `is_ept = false`); then the invoked slot is rewritten in place with the same frame,
unmapped (`mapped = false`, `is_ept = false`, `asid = 0`, `vaddr = 0`).

* **`obj.Slot.set_cap.sysLG`**: MdbAsidA's `set_cap.sysLA` (in-place `set_cap` keeps `SysL ∧ SymL ∧ VcCap` and
  `BlkOK`) with its `VsRootK` hypothesis replaced by the per-cap facts the body reads of the new cap (`FrP`, `UtCP`,
  `CnOP`, `IdP`, `ScCapP`, `CtOffP`, `FrOffP`, `VcCapP`, the `BufCap` of a buffer slot, the `EptCap` of an EPT slot);
  the body is `sysLA`'s, adapted (gen 159: moved to MdbSetCapG, upstream of MdbAsidA; `sysLA` is now its projection).
* **`frame_unm_insC`**, **`obj.Slot.set_cap.frU`**: the unmapped frame against the frame it replaces (`InsC`, the
  round trip `CapRt.rt_Frame` with `decodeF_encWf`; `FrP` / `FrOffP` / `BufCap` carried from the old cap, which has
  the same object, size and device flag), so `sysLG` applies at any `OS` slot holding a frame cap.
* **`UnmMid`** (the carry from the decode's state to the in-place write: `BlkOK`, a `DFB (curW s0) ∅ (PtW Pt)`
  footprint, `OSKeep`, `TabKeepOrZero`), **`sched.set_thread_state.unmMid`** (the restart: MdbLiveX `dfR`, QueueSlotTyDec
  `sts_fine`, MdbDelIn `vsk_sts` for the `VsR` words), **`UnmMid.wr0`** (a QueueVsTy `Wr0 Pt` step: the zero write's
  word is a `PtW Pt` word of `Ω \ Sg` off the `OS` slots by `DelIn.del.vr`; an ASID-table word, if it is one, is
  zeroed, which `TabKeepOrZero` allows), **`unmMid_unmap`** (the conditional `unmap_page` by QueueVsTy's
  `vspace.unmap_page.z` and `VsTy.ptWalk`, `VsTy` carried to the restart's state by `VsTy.keepZ`).
* **`UnmMid.frU_armQ`** (close: `SysL.dfB` with `Bw := PtW Pt`, `frU`, the table frame of `set_cap` through
  `OSOK.inOS`, and the pool facts by MdbPoolDelR's `PoolOff.ofTZ` / `PoolNamed.of_map` / MdbPoolN's
  `PoolIdx.of_frame`).
* Top **`syscall.decode_invocation.pgUnmap_armQIAt`** (a `Frame … false …` cap, i.e. `is_ept = false`, at
  `ARMPageUnmap`). A Stage-2 (`is_ept`) frame goes to `ept::unmap` and stays stop-first (ruling item 4).

(A64-S1A gen 32, F3) `UnmMid` gains the field **`z : PtZ st Pt s0 s`** (every `PtW Pt` word kept or zeroed: `unmMid`
by `PtZ.ofKeep`, `wr0` by `PtZ.wr0`, MdbVsMapC's `zr` by `PtZ.zr`); **`UnmMid.armVsZ`**,
**`sched.set_thread_state.unmMidZ`**, **`obj.Slot.set_cap.armVsZ`** moved here from MdbArmVsW (texts unchanged);
`frU_armQ` closes the `ArmVs` clause by `ArmVsZ.thenOS`.

(A64-S1A gen 37) the unmapped frame cap's cap-source carry by `CapSrc.remap` (`CapMeta`: same base, size, rights,
device bit).

Named premises: none. Case facts: none new (`ArmDecHyps.vs` is the gen-158 ruled field).
-/
import Fl4ProofsA64.P1.MdbVsGaQ
import Fl4ProofsA64.P1.MdbArmQH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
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

/-! ## The in-place `set_cap`, generic: `obj.Slot.set_cap.sysLG` (gen 159: moved to MdbSetCapG, upstream of
 MdbAsidA) -/

/-! ## The unmapped frame against the frame it replaces -/

/-- **`InsC` of the unmapped frame against the frame** (module docstring). -/
theorem frame_unm_insC (p : U64) (sz : capability.FrameSize) (r : U64) (d m e : Bool) (a v : U64) :
    InsC (.Frame p sz r d false false 0#u64 0#u64) (.Frame p sz r d m e a v) := by
  have hp : capability.Cap.ptr (.Frame p sz r d false false 0#u64 0#u64) =
      capability.Cap.ptr (.Frame p sz r d m e a v) := by simp [capability.Cap.ptr]
  have hph : objects.cap_is_physical (.Frame p sz r d false false 0#u64 0#u64) =
      objects.cap_is_physical (.Frame p sz r d m e a v) := by simp [objects.cap_is_physical]
  have hs : objects.cap_size_bits (.Frame p sz r d false false 0#u64 0#u64) =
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

set_option maxHeartbeats 2000000 in
/-- **The in-place write of the unmapped frame** over a frame cap of an `OS` slot (module docstring). -/
theorem obj.Slot.set_cap.frU (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x p r a v : U64} {sz : capability.FrameSize} {d m e : Bool} (hx : x ∈ OS)
    (hc : capA st s x = .Frame p sz r d m e a v) :
    obj.Slot.set_cap st x s (.Frame p sz r d false false 0#u64 0#u64) ⦃ s' =>
      (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s') ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      capA st s' x = .Frame p sz r d false false 0#u64 0#u64 ∧ ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y ⦄ := by
  have hw : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
  rw [hc] at hw
  have hw' : CapRt.EncWf (.Frame p sz r d false false 0#u64 0#u64) := by
    cases e
    · exact ⟨hw.1, hw.2.1, by simp, canon0⟩
    · exact ⟨hw.1, hw.2.1, by simp, canon0⟩
  have hfr0 := B.sys.fr x hx
  have hfo0 := B.fo x hx
  rw [hc] at hfr0 hfo0
  exact obj.Slot.set_cap.sysLG hH hO hb B Y V hx hc (CapRt.rt_Frame _ _ _ _ _ _ _ _ hw')
    (frame_unm_insC p sz r d m e a v) (fun h => by cases h)
    (fun _ _ _ _ _ _ _ h => by cases h; exact hfr0 _ _ _ _ _ _ _ rfl)
    (fun _ _ _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩ (fun _ _ h => by cases h)
    ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    (fun _ _ _ _ _ _ _ h => by cases h; exact hfo0 _ _ _ _ _ _ _ rfl) (fun _ h => by cases h)
    (fun hB => by
      rcases B.bh x hx hB with h | ⟨_, _, _, _, _, _, _, h⟩ <;> rw [hc] at h <;> cases h
      exact Or.inr ⟨_, _, _, _, _, _, _, rfl⟩)
    (Or.inl fun hE => by
      rcases B.ep x hx hE with h | ⟨_, _, _, _, _, h⟩ <;> rw [hc] at h <;> cases h)

/-! ## The carry to the in-place write -/

/-- **The carry from the decode's state `s0` to the in-place write** (module docstring). -/
structure UnmMid (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Pt Ac : Set U64) (s0 s : S) :
    Prop where
  blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
  d : DFB st H Cs (L.curW s0) ∅ (PtW Pt) s0 s
  k : OSKeep st OS s0 s
  tz : TabKeepOrZero st s0 s
  /-- (A64-S1A gen 32, F3) every `PtW Pt` word kept or zeroed (MdbArmVsG's `PtZ`). -/
  z : PtZ st Pt s0 s

/-- **The caller's restart is an `UnmMid` step keeping the `VsR` words** (module docstring). -/
theorem sched.set_thread_state.unmMid {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      UnmMid st H Cs OS Pt Ac s s1 ∧ VsKeep st (L.ksb s) Pt s s1 ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have q0 := D.bxi.blk.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.dfR s (L.curW s) D.bxi.blk hct D.run)
    (sts_fine s _ sched.TS_RESTART (q0.nodes _ q0.cur) (q0.tcbs _ hct))) fun s1 ⟨⟨h1, fw, l⟩, w1⟩ => ?_
  have df : DF st H Cs (L.curW s) ∅ s s1 := DF.ofKL fw l (tc_le _ _)
  have vk1 := vsk_sts I.del.vr q0 hct w1
  exact ⟨⟨h1, DFB.ofDF df, RunW.osk I D.bxi.blk (df.w.mono fun b hb => dfbv_runW (Vc := Vc) (sd := s) (Or.inl hb)),
    TabKeepOrZero.ofOld w1.1 fun j => Or.inl (vk1 _ (Or.inr (asW_at _ j))), PtZ.ofKeep vk1⟩, vk1⟩

/-- **A `Wr0 Pt` step keeps `UnmMid`** (module docstring). -/
theorem UnmMid.wr0 {s0 s s' : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (M : UnmMid st H Cs OS Pt Ac s0 s)
    (h : Wr0 st Pt s s') : UnmMid st H Cs OS Pt Ac s0 s' := by
  have hal : ∀ b, PtW Pt b → Aligned b := fun b hb => I.del.vr.al b (Or.inl hb)
  have w := Wr0.w hal h
  have hBw : ∀ b, PtW Pt b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb =>
    ⟨I.del.vr.om b (Or.inl hb), I.del.vr.sg b (Or.inl hb)⟩
  have k : OSKeep st OS s s' := OSKeep.of_in I.del.os w fun x hx b _ h1 h2 hF =>
    I.del.vr.os b (Or.inl hF) ⟨x, hx, h1, h2⟩
  have tz : TabKeepOrZero st s s' := by
    rcases h with rfl | ⟨b, hb, rfl⟩
    · exact TabKeepOrZero.refl _
    · refine TabKeepOrZero.ofOld (L.ksb_wr _ _ _) fun j => ?_
      have ha := hal b hb
      by_cases e : b = wa (L.ksb s) (AtOff j)
      · rw [← e]; exact Or.inr (L.mem_wr_same ha)
      · have hj : Aligned (wa (L.ksb s) (AtOff j)) := by
          rw [M.tz.1]; exact I.del.vr.al _ (Or.inr (asW_at _ j))
        exact Or.inl (L.mem_wr_ne ha hj (fun hv => e (UScalar.eq_of_val_eq hv)))
  exact ⟨by
      rcases h with rfl | ⟨b, hb, rfl⟩
      · exact M.blk
      · exact blk_capw_wr M.blk (hal b hb) (Or.inr (hBw b hb)),
    M.d.trans (DFB.ofBw (LvC.of_blk M.blk) w hBw), OSKeep.trans' M.k k, M.tz.trans tz, M.z.trans (PtZ.wr0 hal h)⟩

/-- (A64-S1A gen 28; gen 32: moved here from MdbArmVsW) **An `UnmMid` stretch with its `PtW Pt` words kept or zeroed
is a zero step** (MdbArmVsG's `ArmVsZ.ofDZ`; the `DfW` half's `¬ AsW` by MdbArmTab's `DfW.notAsW`). -/
theorem UnmMid.armVsZ {s s1 : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (M : UnmMid st H Cs OS Pt Ac s s1) (Z : PtZ st Pt s s1) : ArmVsZ st H OS Vc s s1 := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have F : TabF st H Cs OS s := TabF.of I.del.vr q B.ly.ksw P.core0
  exact ArmVsZ.ofDZ q M.d.w (fun b hd => DfW.notAsW P.heap F I.del.vr (fun c hc => q.nodes c hc) hd) Z

/-- (A64-S1A gen 28; gen 32: moved here from MdbArmVsW) **The caller's restart gives `UnmMid ∧ PtZ`**
(`PtZ.ofKeep`). -/
theorem sched.set_thread_state.unmMidZ {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      UnmMid st H Cs OS Pt Ac s s1 ∧ PtZ st Pt s s1 ⦄ :=
  WP.spec_mono (sched.set_thread_state.unmMid I D) fun _ h => ⟨h.1, PtZ.ofKeep h.2⟩

/-- (A64-S1A gen 28; gen 32: moved here from MdbArmVsW) **The in-place cap write of an `OS` slot keeps a zero
stretch** (`ArmVsZ.thenOS`: `CapW` words of an `OS` slot). -/
theorem obj.Slot.set_cap.armVsZ {s0 s : S} {slot : U64} (hO : OSOK H.tcbs H.omega H.frame OS) (hs : slot ∈ OS)
    (h : ArmVsZ st H OS Vc s0 s) (nc : capability.Cap) :
    obj.Slot.set_cap st slot s nc ⦃ s' => ArmVsZ st H OS Vc s0 s' ⦄ :=
  WP.spec_mono (obj.Slot.set_cap.capw (st := st) (s := s) (c := nc) ((OSOK.inOS hO).slot slot hs)) fun _ w =>
    ArmVsZ.thenOS h w (by
      rintro b (⟨t, ht, -⟩ | ⟨hb, -⟩)
      · exact absurd ht (Set.notMem_empty _)
      · exact hb)

set_option maxHeartbeats 2000000 in
/-- **The in-place write closes the arm** (module docstring). -/
theorem UnmMid.frU_armQ {s s2 : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) {p r a v : U64} {sz : capability.FrameSize} {d m e : Bool}
    (hcs : capA st s slot = .Frame p sz r d m e a v) (M : UnmMid st H Cs OS Pt Ac s s2) :
    obj.Slot.set_cap st slot s2 (.Frame p sz r d false false 0#u64 0#u64) ⦃ s3 =>
      ArmQIAt st H Cs OS Vc ia ie s s3 ∧ TabKeepOrZero st s s3 ⦄ := by
  have hS := SysL.dfB P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _))
    (fun b hb => ⟨I.del.vr.om b (Or.inl hb), I.del.vr.sg b (Or.inl hb)⟩)
    (fun x hx b h1 h2 hv => I.del.vr.os b (Or.inl hv) ⟨x, hx, h1, h2⟩) B Y M.d
  have V2 : VcCap st Vc OS s2 := CapInv.keepO I.vcc M.k
  have hc2 : capA st s2 slot = .Frame p sz r d m e a v := by rw [M.k.capA P.src]; exact hcs
  have hO' := OSOK.inOS P.os
  refine WP.spec_mono (WP.spec_and (obj.Slot.set_cap.frU P.heap P.os M.blk.bxi hS.1 hS.2 V2 P.src hc2)
    (obj.Slot.set_cap.capw (st := st) (s := s2) (c := .Frame p sz r d false false 0#u64 0#u64)
      (hO'.slot slot P.src))) fun s3 ⟨⟨⟨B3, Y3, V3⟩, h3, ed, hk⟩, w⟩ => ?_
  have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s2) Pt := by rw [M.tz.1]; exact I.del.vr
  have tk : TabKeep st s2 s3 := TabKeep.ofW hvr2 w (by
    rintro b (⟨t, ht, -⟩ | ⟨hb, -⟩) ha
    · exact absurd ht (Set.notMem_empty _)
    · exact hvr2.os _ (Or.inr ha) hb)
  have tz : TabKeepOrZero st s s3 := M.tz.trans tk.toDel
  have hcO : ∀ y ∈ OS, y ≠ slot → capA st s3 y = capA st s y := fun y hy e => (hk y hy e).trans (M.k.capA hy)
  refine ⟨⟨B3, Y3, ⟨Ac, h3⟩, fun _ => V3, PoolOff.ofTZ tz, PoolNamed.of_map tz ?_,
    fun _ hPI => PoolIdx.of_frame tz.1 tz.old ?_ hPI,
    CapSrc.inv (CapSrc.setc (CapSrc.refl s) ed
      (CapSrc.remap (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩) (CapSrc.of_slot P.src hcs)) hcO),
    (ArmVsZ.thenOS (UnmMid.armVsZ I D P B M M.z) w fun b hb => by
      rcases hb with ⟨t, ht, -⟩ | ⟨hb, -⟩
      · exact absurd ht (Set.notMem_empty _)
      · exact hb).toVs⟩, tz⟩
  · intro y hy p' b' hc _ _
    by_cases e : y = slot
    · subst e; rw [hcs] at hc; cases hc
    · exact ⟨y, hy, b', by rw [hcO y hy e]; exact hc⟩
  · intro y hy p' b' hc
    by_cases e : y = slot
    · subst e; rw [ed] at hc; cases hc
    · exact ⟨y, hy, by rw [← hcO y hy e]; exact hc⟩

set_option hygiene false in
local macro "lbl_neU" : tactic => `(tactic| exact lbl_ne_of_val (by
  subst hl
  simp [fl4_abi.label.ARMPageMap, fl4_abi.label.ARMPageUnmap]))

set_option maxHeartbeats 4000000 in
/-- **A Stage-1 `Frame` cap at `ARMPageUnmap` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.pgUnmap_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm : Bool} {fa fv : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame fp fsz fr fd fm false fa fv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt n s (.Frame fp fsz fr fd fm false fa fv))
    (hcap : obj.Slot.cap st slot s = ok (.Frame fp fsz fr fd fm false fa fv)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMPageUnmap)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp fsz fr fd fm false fa fv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have h1 : lbl ≠ fl4_abi.label.ARMPageMap := by lbl_neU
  obtain ⟨Pp, Tb, Lv, hPp, hTb, hvs⟩ := Hy.vs1
  have hcs : capA st s slot = .Frame fp fsz fr fd fm false fa fv := okinj ((capA_eq s slot).symm.trans hcap)
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vspace.decode
  step with sched.cur_thread.spec as ⟨ct', _⟩
  try dsimp only
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok]
  step with sched.cur_thread.spec as ⟨ct'', ect⟩
  have e : ct'' = L.curW s := ect
  subst e
  refine spec_ite (fun hc => absurd hc h1) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun hc => absurd hl hc)
  refine WP.spec_bind (sched.set_thread_state.unmMid I D) fun s1 ⟨M1, vk1⟩ => ?_
  refine WP.spec_bind (Pₘ := fun r => UnmMid st H Cs OS Pt Ac s r.1) ?_ fun r M2 => ?_
  · have hv1 : VsTy st (L.ksb s) Pp Tb Lv s1 := VsTy.keepZ hPp hTb hvs.ty vk1.vsz
    have hk1 : L.ksb s1 = L.ksb s := M1.tz.1
    refine spec_ite (fun _ => spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 M1)) (fun _ => (WP.spec_ok _).2 M1)
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact WP.spec_mono (vspace.unmap_page.z hA s1 a fsz fa fv fp (VsTy.ptWalk hTb hv1 hk1 fa fv))
      fun r h => M1.wr0 I h
  · rcases r with ⟨s2, a1⟩
    simp only [vspace.unmapped_frame, bind_ok]
    refine WP.spec_bind (UnmMid.frU_armQ I D P B Y hcs M2) fun s3 h3 => ?_
    first
      | exact (WP.spec_ok _).2 h3
      | (simp only [WP.uncurry'_pair]; exact (WP.spec_ok _).2 h3)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
