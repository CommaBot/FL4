/-
P1 (aarch64, gen 161): **Stage-2 unmaps to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling of 16:46Z, item 2):
Page Unmap of a Stage-2 frame (`is_ept = true`, `ept::unmap`) and PageTable Unmap of a table in a Stage-2 VSpace
(the pool entry's tag 1, `ept::unmap_table`), on MdbEptQ's Stage-2 typing `S2DecTy`.

Source (crates/fl4-core/src/arch/aarch64/vspace.rs `decode_frame` 687–728, `decode_page_table` 1091–1107,
`unmap_page_table` 474–517; ept.rs `unmap` 319–334, `unmap_table` 200–232): the same steps as the Stage-1 arms
(MdbVsUnmQ's `pgUnmap_armQIAt`, MdbVsMapC's `ptUnmap_armQIAt`) with the Stage-2 walk in place of the Stage-1 one;
each walk writes at most one `0` into a word of a granule of `Te ⊆ Pt` (`UnmMid.wr0`).

* **`VsDecS2 st Pt n s`**: MdbArmQH's `VsDecTy` (pools `Pp`, tables `Tb`, inside `Pt`) together with MdbEptQ's
  `S2DecTy` at geometry `n` over granules `Te ⊆ Pt` — the form proposed for `ArmDecHyps.vs` (finding F4 below).
* **`syscall.decode_invocation.pgUnmapE_armQIAt`** (a `Frame … true …` cap at `ARMPageUnmap`) and
  **`syscall.decode_invocation.ptUnmapS_armQIAt`** (a `PageTable` cap at `ARMPageTableUnmap`, every pool tag; no
  `NoS2At`). Both take QueueS2Ty's [P] `hPl : ArchPlat ar` and `VsDecS2 st Pt hPl.ipa s` as hypotheses and are
  **not dispatched** by `armQHAt` (stop-first finding F4 of gen 161): `ArmDecHyps` / `VsDecTy` see neither the arch
  nor the IPA width, so the Stage-2 clause cannot be stated at the geometry the walk reads without a statement
  change outside `VsDecTy` (the arch's constant reaching `armQHAt`, and the clause tied to it).

Named premises: QueueS2Ty's [P] `ArchPlat.s2_ipa_bits_const` (existing, as `hPl`). Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbEptQ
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

/-- **`VsDecTy` with the Stage-2 clause at geometry `n`** (module docstring; the form proposed for
`ArmDecHyps.vs`). -/
def VsDecS2 (st : machine.Store S) [L : LawfulStore st] (Pt : Set U64) (n : U64) (s : S) : Prop :=
  ∃ (Pp Tb : Set U64) (Lv : U64 → Nat) (Te : Set U64) (Re : U64 → Nat), Pp ⊆ Pt ∧ Tb ⊆ Pt ∧ Te ⊆ Pt ∧
    VsDecTy st (L.ksb s) Pp Tb Lv s ∧ S2DecTy st Pp Te Re n s

set_option hygiene false in
local macro "lbl_neU" : tactic => `(tactic| exact lbl_ne_of_val (by
  subst hl
  simp [fl4_abi.label.ARMPageMap, fl4_abi.label.ARMPageUnmap]))

set_option maxHeartbeats 4000000 in
/-- **A Stage-2 `Frame` cap (`is_ept = true`) at `ARMPageUnmap` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring;
MdbVsUnmQ's `pgUnmap_armQIAt` with `ept.unmap.zD`). -/
theorem syscall.decode_invocation.pgUnmapE_armQIAt (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm : Bool} {fa fv : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame fp fsz fr fd fm true fa fv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hV : VsDecS2 st Pt hPl.ipa s)
    (hcap : obj.Slot.cap st slot s = ok (.Frame fp fsz fr fd fm true fa fv)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMPageUnmap)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp fsz fr fd fm true fa fv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have h1 : lbl ≠ fl4_abi.label.ARMPageMap := by lbl_neU
  obtain ⟨Pp, Tb, Lv, Te, Re, hPp, hTb, hTe, hvs, h2⟩ := hV
  have hcs : capA st s slot = .Frame fp fsz fr fd fm true fa fv := okinj ((capA_eq s slot).symm.trans hcap)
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
    have h21 : S2DecTy st Pp Te Re hPl.ipa s1 := S2DecTy.keep hPp hTe h2 vk1
    have hk1 : L.ksb s1 = L.ksb s := M1.tz.1
    refine spec_ite (fun _ => spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 M1)) (fun _ => (WP.spec_ok _).2 M1)
    first | rw [if_pos rfl] | simp only [↓reduceIte, if_true, eq_self_iff_true]
    refine WP.spec_bind (P0.capability.FrameSize.bits.p0 fsz) fun i _ => ?_
    exact WP.spec_mono (ept.unmap.zD hA hPl hv1 h21 hk1 a fa fv fp i false)
      fun r h => M1.wr0 I (Wr0.mono hTe h)
  · rcases r with ⟨s2, a1⟩
    simp only [vspace.unmapped_frame, bind_ok]
    refine WP.spec_bind (UnmMid.frU_armQ I D P B Y hcs M2) fun s3 h3 => ?_
    first
      | exact (WP.spec_ok _).2 h3
      | (simp only [WP.uncurry'_pair]; exact (WP.spec_ok _).2 h3)

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, lift,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg, vspace.failed_lookup]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

set_option maxHeartbeats 4000000 in
/-- **A `PageTable` cap at `ARMPageTableUnmap`, every pool tag, to `ArmQIAt ∧ TabKeepOrZero`** (module docstring;
MdbVsMapC's `ptUnmap_armQIAt` with `vspace.unmap_page_table.zS` in place of `zD`, so no `NoS2At`). -/
theorem syscall.decode_invocation.ptUnmapS_armQIAt (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {ptr : U64} {mp : Bool} {ma mv : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr mp ma mv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt s (.PageTable ptr mp ma mv)) (hV : VsDecS2 st Pt hPl.ipa s)
    (hcap : obj.Slot.cap st slot s = ok (.PageTable ptr mp ma mv)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMPageTableUnmap)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.PageTable ptr mp ma mv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s)
  have hcs : capA st s slot = .PageTable ptr mp ma mv := okinj ((capA_eq s slot).symm.trans hcap)
  obtain ⟨hpt, hpw⟩ := Hy.ptCap ptr mp ma mv rfl
  obtain ⟨Pp, Tb, Lv, Te, Re, hPp, hTb, hTe, hvs, h2⟩ := hV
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
    · have hv1 : VsDecTy st (L.ksb s) Pp Tb Lv s1 := VsDecTy.keep hPp hTb hvs vk1
      have h21 : S2DecTy st Pp Te Re hPl.ipa s1 := S2DecTy.keep hPp hTe h2 vk1
      refine WP.spec_bind (vspace.unmap_page_table.zS hA hPl hv1 h21 hk1 a ma mv ptr) ?_
      rintro ⟨s3, a2⟩ w3
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (LawfulStore.zero_spec s3 ptr 4096#u64) fun s4 e4 => ?_
      subst e4
      exact (WP.spec_ok _).2 ((M1.wr0 I (Wr0.mono (Set.union_subset hTb hTe) w3)).zr I hpt hpw)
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
