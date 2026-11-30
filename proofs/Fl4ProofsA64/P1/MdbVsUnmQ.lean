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
  the body is `sysLA`'s, adapted (`sysLA` itself untouched).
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
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The in-place `set_cap`, generic -/

set_option maxHeartbeats 4000000 in
/-- **`set_cap` in place keeps `SysL ∧ SymL ∧ VcCap` and `BlkOK`** for any new cap with the per-cap facts the
invariants read (module docstring; MdbAsidA's `sysLA` body). -/
theorem obj.Slot.set_cap.sysLG (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x : U64} {c nc dc : capability.Cap} (hx : x ∈ OS) (hc : capA st s x = c)
    (hdc : CapRt.decodeF (CapRt.encodeF nc).1 (CapRt.encodeF nc).2 = dc) (C : InsC dc c)
    (hnc : dc ≠ .Null) (hfr : FrP H dc) (hut : UtCP H dc) (hcn : CnOP H dc)
    (hid : IdP (L.idleW s) (L.mem s (scA (L.idleW s))) dc) (hsc : ScCapP H.scs dc)
    (hct : CtOffP (L.ksb s) dc) (hfo : FrOffP Cs OS (L.ksb s) dc) (hvc : VcCapP Vc dc)
    (hxB : x ∈ BufS H.tcbs → BufCap dc) (hxE : x ∉ EptS H.tcbs ∨ EptCap dc) :
    obj.Slot.set_cap st x s nc ⦃ s' => (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s') ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ capA st s' x = dc ∧
      ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y ⦄ := by
  obtain ⟨Q, Rq, q⟩ := hb.1
  have w0 := obj.Slot.set_cap.capw (st := st) (s := s) (c := nc) (hO.slot x hx)
  rw [set_cap_eq (CapRt.encode_eq nc), WP.spec_ok] at w0 ⊢
  generalize hs' : L.wr (L.wr s x ⟨(CapRt.encodeF nc).1⟩) (wa x 8#u64) ⟨(CapRt.encodeF nc).2⟩ = s' at w0
  have hd : capability.Cap.decode ⟨(CapRt.encodeF nc).1⟩ ⟨(CapRt.encodeF nc).2⟩ = ok dc := by
    rw [CapRt.decode_eq]; exact congrArg ok hdc
  have ed : capA st s' x = dc := by rw [← hs']; exact capA_wr2_self hO hx hd
  have hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y := fun y hy e => by
    rw [← hs']; exact capA_wr2_other hO hx hy e
  have hc0 : capA st s x ≠ .Null := by rw [hc]; exact C.nn
  have hkey : RngKeyA dc ↔ RngKeyA (capA st s x) := by rw [hc]; exact C.al.1
  have hcl : RngKeyA (capA st s x) → clsA dc = clsA (capA st s x) := fun h => by rw [hc] at h ⊢; exact (C.al.2 h).1
  have hpk : RngKeyA (capA st s x) → ptrA dc = ptrA (capA st s x) ∧ kindA dc = kindA (capA st s x) := fun h =>
    ⟨ptrA_of_cls (hcl h), by rw [hc] at h ⊢; exact (C.al.2 h).2⟩
  have hua : UA dc (capA st s x) := by rw [hc]; exact C.ua
  -- the cap map and the frame
  have u : UBm st OS s s' := fun y hy => by
    by_cases e : y = x
    · subst e; exact ⟨y, hy, by rw [ed, hc]; exact C.ub⟩
    · exact ⟨y, hy, by rw [hk y hy e]; exact UB.refl _⟩
  have g : LiveAg st H Cs s s' := LiveAg.ofCwN hb.blk w0 fun _ _ hb' => Or.inl hb'
  obtain ⟨y', vr', ly'⟩ := SVL.cw hb.blk ⟨Y, B.vr, B.ly⟩ w0 (fun _ _ hb' => Or.inl hb') u
  have ksk : L.ksb s' = L.ksb s := w0.1
  -- the MDB
  obtain ⟨⟨hm, hR, hV, hZ, hCA⟩, hz, hks⟩ := B.sys.stz
  obtain ⟨G, par, hM, hRO, hKd, hN, hC, hT, hU⟩ := hm
  have hG : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have hT' := TreeA.set_cap hO (⟨hM, hT, hU⟩ : TreeA st OS G par s) hx hd hnc hc0 hua
  rw [hs'] at hT'
  have hm' : MdbST st OS s' := by
    rw [← hs']
    exact ⟨G, par, hM.set_cap hO hx hd hnc hc0, hRO.set_cap hO hG hx hd hkey hcl, hKd.set_cap hO hx hd hkey hpk,
      hN.set_cap hO hx hd hnc, hC.set_cap hO hx hd hkey hcl, hT, by rw [hs']; exact hT'.ut⟩
  have hR' : UtRev st OS s' := fun v hv hcv => by
    have e24 := (set_cap_links (st := st) (s := s) (w0 := ⟨(CapRt.encodeF nc).1⟩)
      (w1 := ⟨(CapRt.encodeF nc).2⟩) hO hx v hv).2
    rw [hs'] at e24
    rw [revocable_congr e24]
    by_cases e : v = x
    · rw [e, ed, C.ua.isut, C.ut] at hcv; cases hcv
    · rw [hk v hv e] at hcv; exact hR v hv hcv
  -- the covers
  have stepR : ∀ {R : capability.Cap → U64 → Prop}, (∀ y, R c y → R dc y) → CoverR R st OS s → CoverR R st OS s' :=
    fun hRc h => CoverR.stepG h ksk (fun z hz _ => ⟨z, hz, fun y hy => by
        by_cases e : z = x
        · subst e; rw [ed]; rw [hc] at hy; exact hRc y hy
        · rw [hk z hz e]; exact hy⟩)
      (fun y hy _ _ => Or.inl (by
        by_cases e : y = x
        · subst e; exact hc0
        · rw [← hk y hy e]; assumption))
  have hCA' : CoverA st OS s' := stepR (fun y h => CovBy.ua C.ua h) hCA
  have hcz' : CoverZ st OS s' := stepR (fun y h => CovZ.uaF C.ua C.fe C.al h) B.sys.cz
  -- `ZombiesFinal`
  have hz' : ZombiesFinal st OS s' := by
    intro z hzO p t n hcz v hv hvz hkv
    have hzx : z ≠ x := fun e => by rw [e, ed] at hcz; exact C.nz p t n hcz
    rw [hk z hzO hzx] at hcz
    by_cases e : v = x
    · subst e
      rw [ed] at hkv ⊢
      have hk0 := hkey.1 hkv
      rw [(hpk hk0).1]
      exact hz z hzO p t n hcz v hv hvz hk0
    · rw [hk v hv e] at hkv ⊢; exact hz z hzO p t n hcz v hv hvz hkv
  -- the cap-predicate fields
  have hP : ∀ {P : capability.Cap → Prop}, P dc → ∀ {s1 : S}, CapInv st P OS s1 →
      (capA st s' x = dc ∧ ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s1 y) → CapInv st P OS s' :=
    fun hp _ h e => CapInv.ins h hp e.1 e.2
  have e0 : capA st s' x = dc ∧ ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y := ⟨ed, hk⟩
  have bi : BufInv st H OS s' := fun y hy => by
    by_cases e : y = x
    · subst e; rw [ed]; exact ⟨hcn, hxB⟩
    · rw [hk y hy e]; exact BufInv.of B.cn B.bh y hy
  have ep' : EptSlot st H OS s' := fun y hy hE => by
    by_cases e : y = x
    · subst e; rw [ed]; exact hxE.resolve_left (fun h => h hE)
    · rw [hk y hy e]; exact B.ep y hy hE
  refine ⟨⟨⟨⟨⟨⟨hm', hR', (vzW hH ⟨hV, hZ⟩ w0 u).1, (vzW hH ⟨hV, hZ⟩ w0 u).2, hCA'⟩, hz', hks.of_ub ksk u⟩,
      hP (P := FrP H) hfr B.sys.fr e0, hcz', hP (P := UtCP H) hut B.sys.ur e0⟩,
    B.ln.ag g (NamesKept.of_alike fun z hzO _ => ⟨z, hzO, by
      by_cases e : z = x
      · subst e; rw [ed, hc]; exact C.al
      · rw [hk z hzO e]; exact AlikeA.refl _⟩), vr', ly', bi.cn, bi.bh,
    (hP hid B.ci e0).idleMv g.idle (g.idleSc q.idleT),
    hP hsc B.sc e0,
    CtOff.ks ksk (hP hct B.ct e0),
    FrOff.ks ksk (hP hfo B.fo e0),
    ep', B.ipc.keep (IbK.of_w q.tcbs w0 fun y hy => ib_not_cw q hy)⟩, y',
    hP hvc V e0⟩,
    (blk_of_capw hb.blk w0 fun _ h => h).1, ed, hk⟩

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
    · intro _ _ _ _ _ _ _ h; cases h; exact ⟨r, m, e, a, v, rfl⟩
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
  exact ⟨⟨h1, DFB.ofDF df, RunW.osk I D.bxi.blk (df.w.mono fun b hb => dfbv_runW (Vc := Vc) (Or.inl hb)),
    TabKeepOrZero.ofOld w1.1 fun j => Or.inl (vk1 _ (Or.inr (asW_at _ j)))⟩, vk1⟩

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
    M.d.trans (DFB.ofBw (LvC.of_blk M.blk) w hBw), OSKeep.trans' M.k k, M.tz.trans tz⟩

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
    fun _ hPI => PoolIdx.of_frame tz.1 tz.old ?_ hPI⟩, tz⟩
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
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt s (.Frame fp fsz fr fd fm false fa fv))
    (hcap : obj.Slot.cap st slot s = ok (.Frame fp fsz fr fd fm false fa fv)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMPageUnmap)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp fsz fr fd fm false fa fv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have h1 : lbl ≠ fl4_abi.label.ARMPageMap := by lbl_neU
  obtain ⟨Pp, Tb, Lv, hPp, hTb, hvs⟩ := Hy.vs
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
