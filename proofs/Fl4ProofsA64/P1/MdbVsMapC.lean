/-
P1 (aarch64, gen 159): **PageTable Unmap (non-Stage-2)** (Architect ruling of 15:01Z, items 3–4) on MdbArmQH's
`ArmDecHyps.vs` (`VsDecTy`: `noTag3`, `high511`) and MdbVsMapA's `NoS2At`.

Source (crates/fl4-core/src/arch/aarch64/vspace.rs, `decode_page_table` 1091–1107, `unmap_page_table` 474–517): for
a final cap, the caller's restart; if mapped, `unmap_page_table` (the pool entry's tag: 1 → `ept::unmap_table`,
excluded by `NoS2At`; 2 → the walk from `table_of(root[511])` at level 1; otherwise from the root at level 0; the found
slot written `0`) and `zero(ptr, 4096)`; then the slot rewritten with the unmapped `PageTable` cap.

* **`vspace.unmap_page_table.zD`**: QueuePtTy's `vspace.unmap_page_table.z` at a `VsDecTy` state with the ASID's
  entry not tag 1 (`noTag3` + `NoS2At` give tag 0 or 2, `high511` the level-1 table), delegating to QueuePtTy's
  `unmap_page_table_loop.z` (which takes `VsTy`).
* **`ptw_of_range`**, **`UnmMid.zr`** (`zero(ptr, 4096)` of a table of `Pt`, not wrapping: `PtW Pt` words made `0`).
* **`syscall.decode_invocation.ptUnmap_armQIAt`** (a `PageTable` cap at `ARMPageTableUnmap`, the ASID's entry not
  tag 1 when mapped).

**Stop-first (not in `DecArmQH`)**: the `zero(ptr, 4096)` step needs `ptr.val + 4096 ≤ 2^64` (the store's `zero` is
specified for non-wrapping ranges only, `LawfulStore.mem_zr`), which neither `ptCap` (`ptr ∈ Pt`) nor `VrOK`
gives. The top takes it as the explicit hypothesis `hpw` (pending the Architect's call: e.g. `ptCap` widened to
`H ptr = some (.other 12)`, which gives it by `HeapOK.fits`); `armQHAt` does not dispatch this arm yet.

Named premises: none. Case facts: none new (`hpw` is the pending hypothesis of the stop-first finding above).
-/
import Fl4ProofsA64.P1.MdbVsMapB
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

set_option maxHeartbeats 4000000 in
/-- **`unmap_page_table` at a `VsDecTy` state, the entry not tag 1**: unchanged, or one `PtW Tb` word written `0`. -/
theorem vspace.unmap_page_table.zD (hA : P0.ArchTotal ar) {kb : U64} {Pp Tb : Set U64} {Lv : U64 → Nat} {s : S}
    (h : VsDecTy st kb Pp Tb Lv s) (hk : L.ksb s = kb) (a : A) (asid vaddr pt : U64) (hn : NoS2At st s asid) :
    vspace.unmap_page_table st ar s a asid vaddr pt ⦃ r => Wr0 st Tb s r.1 ⦄ := by
  obtain ⟨r, hr⟩ := DPF.spec_tot (P0.vspace.find_asid_raw.p0 st s asid L.total)
  have hty := vspace.find_asid_raw.ty h.ty hk asid
  rw [hr, WP.spec_ok] at hty
  unfold vspace.unmap_page_table
  rw [hr, bind_ok]
  rcases r with r1 | e
  · obtain ⟨p, hp, o, ho, h8, er, hr0⟩ := hty r1 rfl
    have hpl := h.ty.pool p hp o ho h8 (by rw [← er]; exact hr0)
    have hn3 := h.noTag3 p hp o ho h8 (by rw [← er]; exact hr0)
    have hhi := h.high511 p hp o ho h8 (by rw [← er]; exact hr0)
    rw [← er] at hpl hn3 hhi
    have hn1 : (r1 &&& 3#u64) ≠ 1#u64 := hn r1 hr
    have htg : (r1 &&& 3#u64) = 0#u64 ∨ (r1 &&& 3#u64) = 2#u64 := by
      have hle : (r1 &&& 3#u64).val ≤ 3 := by
        rw [UScalar.val_and]; exact Nat.le_trans Nat.and_le_right (by simp)
      have n1 : (r1 &&& 3#u64).val ≠ 1 := fun e => hn1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have n3 : (r1 &&& 3#u64).val ≠ 3 := fun e => hn3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rcases (by omega : (r1 &&& 3#u64).val = 0 ∨ (r1 &&& 3#u64).val = 2) with e | e
      · exact Or.inl (UScalar.eq_of_val_eq (by rw [e]; rfl))
      · exact Or.inr (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [lift, bind_ok, rtag, rs2, rhigh]
    split
    · rename_i h1
      exfalso
      rcases htg with e | e <;> rw [e] at h1 <;> exact absurd h1 (by decide)
    · refine WP.spec_bind (Pₘ := fun x : U64 × U64 × U64 => UpI Tb Lv x) ?_ ?_
      · split
        · rename_i h2
          obtain ⟨hrT, hr0'⟩ := hpl.2 h2
          have he := hhi h2
          step as ⟨i1, hi1⟩
          have e1 : i1 = 4088#u64 := UScalar.eq_of_val_eq (by scalar_tac)
          subst e1
          simp only [lift, bind_ok, L.read_eq, vspace.table_of, layout.pptr]
          obtain ⟨hT1, hL1⟩ := h.ty.desc _ hrT (by omega) 4088#u64 (by simp) (by simp) he
          rw [WP.spec_ok]
          refine ⟨by simp, fun _ => ⟨hT1, ?_⟩⟩
          simp only; rw [hL1, hr0']; simp
        · rename_i h2
          have h0 : (r1 &&& 3#u64) = 0#u64 := htg.resolve_right h2
          rw [WP.spec_ok]
          refine ⟨by simp, fun _ => ?_⟩
          simp only
          rw [and_not_of r1 3#u64 h0]
          obtain ⟨hT0, hL0⟩ := hpl.1 h0
          exact ⟨hT0, by rw [hL0]; simp⟩
      · rintro ⟨t, sh, lv⟩ hi
        try dsimp only
        refine WP.spec_bind (vspace.unmap_page_table_loop.z h.ty vaddr pt t sh lv hi) fun found hf => ?_
        rcases found with _ | sl
        · exact (WP.spec_ok _).2 (Wr0.refl _)
        · try dsimp only
          step with LawfulStore.write_spec as ⟨s1, e1⟩
          split
          · refine WP.spec_bind (hA.invalidate_high_vspace a _) fun a1 _ => ?_
            rw [WP.spec_ok, e1]; exact Or.inr ⟨_, hf sl rfl, rfl⟩
          · refine WP.spec_bind (hA.invalidate_asid a asid) fun a1 _ => ?_
            rw [WP.spec_ok, e1]; exact Or.inr ⟨_, hf sl rfl, rfl⟩
  · exact (WP.spec_ok _).2 (Wr0.refl _)

/-- An aligned word of `[p, p + 4096)`, `p` an aligned table of `Pt`, is a `PtW Pt` word. -/
theorem ptw_of_range {p b : U64} (hp : p ∈ Pt) (ha : Aligned p) (hb : Aligned b) (h1 : p.val ≤ b.val)
    (h2 : b.val < p.val + 4096) : PtW Pt b := by
  have hx : b.val ≤ 18446744073709551615 := by scalar_tac
  have ho : (core.num.U64.wrapping_sub b p).val = b.val - p.val := by
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  refine ⟨p, hp, core.num.U64.wrapping_sub b p, by rw [ho]; omega, by rw [ho]; unfold Aligned at ha hb; omega, ?_⟩
  apply UScalar.eq_of_val_eq
  rw [wadd_val (by rw [ho]; omega), ho]; omega

/-- **`zero(p, 4096)` of a table of `Pt` (not wrapping) keeps `UnmMid`** (module docstring). -/
theorem UnmMid.zr {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (M : UnmMid st H Cs OS Pt Ac s0 s)
    {p : U64} (hp : p ∈ Pt) (hw : p.val + 4096 ≤ 2 ^ 64) : UnmMid st H Cs OS Pt Ac s0 (L.zr s p 4096#u64) := by
  have hal : ∀ b, PtW Pt b → Aligned b := fun b hb => I.del.vr.al b (Or.inl hb)
  have e0 : p = wa p 0#u64 := UScalar.eq_of_val_eq (by rw [wadd_val (by simp; omega)]; simp)
  have ha : Aligned p := hal p ⟨p, hp, 0#u64, by simp, by simp, e0⟩
  have h4096 : (4096#u64).val % 8 = 0 := by simp
  have hw' : p.val + (4096#u64).val ≤ 2 ^ 64 := by simpa using hw
  have w0 := writesIn_zrV (st := st) (s := s) ha h4096 hw'
  have w : WritesIn st s (L.zr s p 4096#u64) (PtW Pt) :=
    ⟨w0.1, w0.2.1, fun b hb hn => w0.2.2 b hb fun h => hn (ptw_of_range hp ha hb h.1 (by simpa using h.2))⟩
  have hBw : ∀ b, PtW Pt b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb =>
    ⟨I.del.vr.om b (Or.inl hb), I.del.vr.sg b (Or.inl hb)⟩
  have k : OSKeep st OS s (L.zr s p 4096#u64) := OSKeep.of_in I.del.os w fun x hx b _ h1 h2 hF =>
    I.del.vr.os b (Or.inl hF) ⟨x, hx, h1, h2⟩
  have tz : TabKeepOrZero st s (L.zr s p 4096#u64) := by
    refine TabKeepOrZero.ofOld (L.ksb_zr _ _ _) fun j => ?_
    have hj : Aligned (wa (L.ksb s) (AtOff j)) := by
      rw [M.tz.1]; exact I.del.vr.al _ (Or.inr (asW_at _ j))
    rw [L.mem_zr _ _ _ _ ha h4096 hw' hj]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact ⟨(blk_of_capw M.blk w fun b hb => Or.inr (hBw b hb)).1,
    M.d.trans (DFB.ofBw (LvC.of_blk M.blk) w hBw), OSKeep.trans' M.k k, M.tz.trans tz⟩

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, lift,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg, vspace.failed_lookup]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

set_option maxHeartbeats 4000000 in
/-- **A `PageTable` cap at `ARMPageTableUnmap` (entry not tag 1; `hpw` pending) to `ArmQIAt ∧ TabKeepOrZero`**
(module docstring). -/
theorem syscall.decode_invocation.ptUnmap_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {ptr : U64} {mp : Bool} {ma mv : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr mp ma mv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt s (.PageTable ptr mp ma mv))
    (hcap : obj.Slot.cap st slot s = ok (.PageTable ptr mp ma mv)) (hn : mp = true → NoS2At st s ma)
    (hpw : ptr.val + 4096 ≤ 2 ^ 64) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMPageTableUnmap)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.PageTable ptr mp ma mv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s)
  have hcs : capA st s slot = .PageTable ptr mp ma mv := okinj ((capA_eq s slot).symm.trans hcap)
  have hpt : ptr ∈ Pt := Hy.ptCap ptr mp ma mv rfl
  obtain ⟨Pp, Tb, Lv, hPp, hTb, hvs⟩ := Hy.vs
  have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
  rw [hcs] at hw
  obtain ⟨a', v', hdc⟩ := CapRt.rt_PageTableA ptr false 0#u64 0#u64 hw.1
  have fin : ∀ s2, UnmMid st H Cs OS Pt Ac s s2 →
      obj.Slot.set_cap st slot s2 (.PageTable ptr false 0#u64 0#u64) ⦃ s3 =>
        ArmQIAt st H Cs OS Vc ia ie s s3 ∧ TabKeepOrZero st s s3 ⦄ := fun s2 M =>
    UnmMid.set_armQ I D P B Y hcs M hdc (pt_insC ptr mp ma mv false a' v')
      (fun h => by cases h)
      (fun _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      (fun _ => ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
      (fun _ _ h => by cases h)
      ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      (fun _ _ _ _ _ _ _ h => by cases h) (fun _ h => by cases h)
      (fun hB => by
        rcases B.bh slot P.src hB with h | ⟨_, _, _, _, _, _, _, h⟩ <;> rw [hcs] at h <;> cases h)
      (Or.inl fun hE => by
        rcases B.ep slot P.src hE with h | ⟨_, _, _, _, _, h⟩ <;> rw [hcs] at h <;> cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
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
  refine spec_ite (fun _ => ?_) (fun hc => absurd hl hc)
  refine WP.spec_bind (P0.cdt.is_final_capability.p0 st s slot hS) fun b _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => by errQ)
  refine WP.spec_bind (sched.set_thread_state.unmMid I D) fun s1 ⟨M1, vk1⟩ => ?_
  refine WP.spec_bind (Pₘ := fun r => UnmMid st H Cs OS Pt Ac s r.1) ?_ fun r M2 => ?_
  · have hk1 : L.ksb s1 = L.ksb s := M1.tz.1
    split
    · rename_i hm
      have hv1 : VsDecTy st (L.ksb s) Pp Tb Lv s1 := VsDecTy.keep hPp hTb hvs vk1
      have hn1 : NoS2At st s1 ma := NoS2At.keep hPp hvs.ty rfl hk1 vk1 (hn hm)
      refine WP.spec_bind (vspace.unmap_page_table.zD hA hv1 hk1 a ma mv ptr hn1) ?_
      rintro ⟨s3, a2⟩ w3
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (LawfulStore.zero_spec s3 ptr 4096#u64) fun s4 e4 => ?_
      subst e4
      exact (WP.spec_ok _).2 ((M1.wr0 I (Wr0.mono hTb w3)).zr I hpt hpw)
    · exact (WP.spec_ok _).2 M1
  · rcases r with ⟨s2, a1⟩
    try simp only [uncurry_apply_pair]
    refine WP.spec_bind (fin s2 M2) fun s3 h3 => ?_
    first
      | exact (WP.spec_ok _).2 h3
      | (simp only [WP.uncurry'_pair]; exact (WP.spec_ok _).2 h3)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
