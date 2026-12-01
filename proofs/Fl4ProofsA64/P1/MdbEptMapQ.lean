/-
P1 (aarch64, gen 162): **Stage-2 maps to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling of 17:09Z, item 2): Page Map
of a frame into a Stage-2 VSpace (`ept::map_frame` with `install_s2_leaf`) and PageTable Map of a table into a
Stage-2 VSpace (`ept::map_table`), on `ArmDecHyps.vs`'s Stage-2 typing `S2DecTy` at the platform's IPA width.

Source (crates/fl4-core/src/arch/aarch64/vspace.rs `decode_page_map` 731–788, `decode_page_table` 1091–1135;
ept.rs `root` 153–164, `map_table` 174–197, `map_frame` 236–287, `install_s2_leaf` 290–316): extra slot 0 holds an
`Ept` cap; `ept::root` checks it against its ASID's tag-1 pool entry; the walk `lookup_slot` from that root finds a
word of a granule of `Te ⊆ Pt` (MdbEptQ's `ept.lookup_slot.d`); every error leaves the state unchanged; the success
leaf restarts the caller, rewrites the invoked slot in place with the mapped cap (`Frame … (e ≠ 0) (e ≠ 0) …`, resp.
`PageTable pt true asid base`), then writes the found slot (`install_s2_leaf`: at most twice, break-before-make;
`map_table`: once). The written words are `PtW Pt` words, off the ASID table by `ArmDecHyps.ptKs`, so the in-place
cap write closes by MdbVsMapB's `UnmMid.set_armQ` and the descriptor writes by MdbVsMapA's `ArmQIAt.thenPtW`.

* `CapRt.rt_FrameE` (the round trip of a Stage-2 mapped `Frame` cap, `is_ept = true`, any ASID / address; as
  MdbVsMapB's `rt_FrameA`), `CapRt.rt_FrameB` (either flag).
* **`pgMapE_set`** (the in-place `Frame` cap with any `mapped` / `is_ept` / ASID / address; MdbVsMapB's `pgMap_set`
  after the restart), **`ept.install_s2_leaf.ptw`** (a `WritesIn … (PtW Pt)` step, by QueueS2Frm's
  `install_s2_leaf.inv`), **`pgMapE_tailQ`**.
* **`ept.root.d`** (QueueS2Unm's `ept.root.ty` on `S2DecTy`: the root and its second granule in `Te` at depth
  `s2lv n − 1`).
* **`ept.map_frame.armQ`**, **`ept.map_table.armQ`** (the whole functions at the platform's geometry, QueueS2Ty's [P]
  `ArchPlat`).
* Tops **`syscall.decode_invocation.pgMapS_armQIAt`** (a `Frame` cap at `ARMPageMap`, any extra cap: an `Ept` cap in
  extra slot 0 by `ept.map_frame.armQ`, else MdbVsMapB's `pgMap_armQIAt`) and
  **`syscall.decode_invocation.ptMapS_armQIAt`** (a `PageTable` cap at `ARMPageTableMap`, any extra cap: an `Ept` cap
  by `ept.map_table.armQ`, else MdbVsMapB's `ptMap_armQIAt`). Both take `hPl : ArchPlat ar` and
  `ArmDecHyps st H Pt hPl.ipa s cap`; MdbArmQHD dispatches them, lifting `Ex0NoEpt` out of `DecArmQH`.

(A64-S1A gen 32, F3) **`ept.install_s2_leaf.slotE`** (the slot ends unchanged, `0` or `e`), `pgMapE_tailQ` with
`e = 0 ∨ DescTo e fp` (MdbArmVsV's `s2leaf_desc`), `map_table` with `s2tab_desc`; the tops read the
alignments from the gen-33 `ArmDecHyps` fields `frAl` / `ptCap` (Architect 00:25Z, G1 / G2).

Named premises: QueueS2Ty's [P] `ArchPlat.s2_ipa_bits_const` (existing, as `hPl`). Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbEptUnmQ
import Fl4ProofsA64.P1.QueueS2Frm
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1

namespace CapRt

set_option maxHeartbeats 1000000 in
/-- **The round trip of a Stage-2 mapped `Frame` cap (`is_ept = true`) with any ASID and address** (module
docstring). -/
theorem rt_FrameE (p : U64) (sz : fl4_core_a64.capability.FrameSize) (r : U64) (dev m : Bool) (asid va : U64)
    (hp : Canonical p) (hr : r.val < 4) :
    ∃ a' v', decodeF (encodeF (.Frame p sz r dev m true asid va)).1 (encodeF (.Frame p sz r dev m true asid va)).2 =
      .Frame p sz r dev m true a' v' := by
  have h4 := codeF_hb sz
  have h1 := hb (k := 2) hr
  have htag := tag_gen (w := (encodeF (.Frame p sz r dev m true asid va)).1) (k := 13) (by bvext) (by decide)
  have hun := unpack_gen (encodeF (.Frame p sz r dev m true asid va)).1 p hp (by
    intro j hj hj'; simp only [encodeF, BitVec.getElem_or, tagF, packF, getElem_bF, BitVec.getElem_and, BitVec.getElem_shiftLeft, asidHiF]
    interval_cases j <;> simp [h4])
  have h58 : (encodeF (.Frame p sz r dev m true asid va)).1.getLsbD 58 = true := by
    simp only [encodeF]; fields
  simp only [decodeF, htag, hun, h58, ↓reduceIte, ite_true]
  all_goals clear htag hun h58
  refine ⟨⟨asidF (encodeF (.Frame p sz r dev m true asid va)).1 54 (encodeF (.Frame p sz r dev m true asid va)).2⟩,
    ⟨(encodeF (.Frame p sz r dev m true asid va)).2 &&& M48⟩, ?_⟩
  simp only [encodeF]
  congr 1
  · apply frameSizeF_codeF; bvext
  all_goals fields

/-- **The round trip of a mapped `Frame` cap with either `is_ept` flag** (`rt_FrameA` / `rt_FrameE`). -/
theorem rt_FrameB (p : U64) (sz : fl4_core_a64.capability.FrameSize) (r : U64) (dev m e : Bool) (asid va : U64)
    (hp : Canonical p) (hr : r.val < 4) :
    ∃ a' v', decodeF (encodeF (.Frame p sz r dev m e asid va)).1 (encodeF (.Frame p sz r dev m e asid va)).2 =
      .Frame p sz r dev m e a' v' := by
  cases e
  · exact rt_FrameA p sz r dev m asid va hp hr
  · exact rt_FrameE p sz r dev m asid va hp hr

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
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The in-place frame cap and the leaf writes -/

set_option maxHeartbeats 2000000 in
/-- **The mapped `Frame` cap in place after the restart, any `mapped` / `is_ept` / ASID / address** (module
docstring; MdbVsMapB's `pgMap_set`). -/
theorem pgMapE_set {s : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) {fp : U64} {fsz : capability.FrameSize} {fr : U64} {fd fm fe : Bool} {fa fv : U64}
    (hcs : capA st s slot = .Frame fp fsz fr fd fm fe fa fv) {s1 : S} (M : UnmMid st H Cs OS Pt Ac s s1)
    (m' e' : Bool) (asid vaddr : U64) :
    obj.Slot.set_cap st slot s1 (.Frame fp fsz fr fd m' e' asid vaddr) ⦃ s2 =>
      (ArmQIAt st H Cs OS Vc ia ie s s2 ∧ TabKeepOrZero st s s2) ∧ ArmVsZ st H OS Vc s s2 ⦄ := by
  have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
  rw [hcs] at hw
  have hp : CapRt.Canonical fp := by cases fe <;> exact hw.1
  have hr : fr.val < 4 := by cases fe <;> exact hw.2.1
  obtain ⟨a', v', hdc⟩ := CapRt.rt_FrameB fp fsz fr fd m' e' asid vaddr hp hr
  have hfr0 := B.sys.fr slot P.src
  have hfo0 := B.fo slot P.src
  rw [hcs] at hfr0 hfo0
  refine WP.spec_and ?_ (obj.Slot.set_cap.armVsZ P.os P.src (UnmMid.armVsZ I D P B M M.z) _)
  exact UnmMid.set_armQ I D P B Y hcs M hdc (frame_insC fp fsz fr fd fm fe fa fv m' e' a' v')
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

/-- **`install_s2_leaf`** writes only the walk's slot (QueueS2Frm's `install_s2_leaf.inv`). -/
theorem ept.install_s2_leaf.ptw (hA : P0.ArchTotal ar) {lu : ept.S2Slot} (hal : Aligned lu.slot)
    (hx : PtW Pt lu.slot) (s : S) (a : A) (e root asid ipa ptr : U64) (dev : Bool) (attr : U64) :
    ept.install_s2_leaf st ar s a lu e root asid ipa ptr dev attr ⦃ r => WritesIn st s r.1 (PtW Pt) ⦄ :=
  ept.install_s2_leaf.inv hA (P := fun s3 => WritesIn st s s3 (PtW Pt)) (WritesIn.refl s _) a lu e
    (fun s1 v _ h1 => h1.trans1 ((writesIn_wr hal).mono fun b eb => by rw [eb]; exact hx)) root asid ipa ptr dev attr

/-- (A64-S1A gen 32, F3) **`install_s2_leaf` writes only the walk's slot, which ends unchanged, `0` or `e`**
(QueueS2Frm's `install_s2_leaf.inv`). -/
theorem ept.install_s2_leaf.slotE (hA : P0.ArchTotal ar) {lu : ept.S2Slot} (hal : Aligned lu.slot) (s : S) (a : A)
    (e root asid ipa ptr : U64) (dev : Bool) (attr : U64) :
    ept.install_s2_leaf st ar s a lu e root asid ipa ptr dev attr ⦃ r => WritesIn st s r.1 (· = lu.slot) ∧
      (L.mem r.1 lu.slot = L.mem s lu.slot ∨ L.mem r.1 lu.slot = 0#u64 ∨ L.mem r.1 lu.slot = e) ⦄ :=
  ept.install_s2_leaf.inv hA (P := fun s3 => WritesIn st s s3 (· = lu.slot) ∧
      (L.mem s3 lu.slot = L.mem s lu.slot ∨ L.mem s3 lu.slot = 0#u64 ∨ L.mem s3 lu.slot = e))
    ⟨WritesIn.refl s _, Or.inl rfl⟩ a lu e
    (fun s1 v hv h1 => ⟨h1.1.trans1 (writesIn_wr hal), Or.inr (by rw [L.mem_wr_same hal]; exact hv)⟩)
    root asid ipa ptr dev attr

/-- **Stage-2 Page Map's tail** (module docstring): the restart, the in-place `Frame` cap, the leaf writes. -/
theorem pgMapE_tailQ (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hpk : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) {fp : U64} {fsz : capability.FrameSize}
    {fr : U64} {fd fm fe : Bool} {fa fv : U64} (hcs : capA st s slot = .Frame fp fsz fr fd fm fe fa fv)
    {lu : ept.S2Slot} (hx : PtW Pt lu.slot) (a : A) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 => ∀ (m' e' : Bool) (asid' va' : U64),
      obj.Slot.set_cap st slot s1 (.Frame fp fsz fr fd m' e' asid' va') ⦃ s2 =>
        ∀ (e root asid ipa ptr : U64) (dev : Bool) (attr : U64), (e = 0#u64 ∨ DescTo e fp) →
          ept.install_s2_leaf st ar s2 a lu e root asid ipa ptr dev attr ⦃ r =>
            ArmQIAt st H Cs OS Vc ia ie s r.1 ∧ TabKeepOrZero st s r.1 ⦄ ⦄ ⦄ :=
  WP.spec_mono (sched.set_thread_state.unmMid I D) fun s1 h1 m' e' asid' va' =>
    WP.spec_mono (pgMapE_set I D P B Y hcs h1.1 m' e' asid' va') fun s2 h2 e root asid ipa ptr dev attr he =>
      WP.spec_mono (ept.install_s2_leaf.slotE hA (I.del.vr.al _ (Or.inl hx)) s2 a e root asid ipa ptr dev attr)
        fun _ w => ArmQIAt.thenPtW I P.heap P.os hpk h2.1 h2.2 hx w.1 (by
          rcases w.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · rcases he with h0 | hd
            · exact Or.inr (Or.inl (h.trans h0))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨slot, P.src, fp, fsz, fr, fd, fm, fe, fa, fv, hcs,
                by rw [h]; exact hd⟩))))

/-! ## The root and the walks -/

section s2
variable {kb n : U64} {Pp Tb Te : Set U64} {Lv Re : U64 → Nat}

set_option maxHeartbeats 2000000 in
/-- **`ept::root` returns a Stage-2 root both of whose granules are in `Te`** (QueueS2Unm's `ept.root.ty` on
`S2DecTy`). -/
theorem ept.root.d {s : S} (h : VsTy st kb Pp Tb Lv s) (h2 : S2DecTy st Pp Te Re n s) (hk : L.ksb s = kb)
    (c : capability.Cap) (arg : U64) :
    ept.root st s c arg ⦃ r => ∀ v, r = .Ok v → v.1 ∈ Te ∧ Re v.1 + 1 = s2lv n ∧ wa v.1 4096#u64 ∈ Te ∧
      Re (wa v.1 4096#u64) + 1 = s2lv n ⦄ := by
  unfold ept.root
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun v e => by cases e)
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun v e => by cases e)
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun v e => by cases e)
  refine WP.spec_bind (ept.find.d h h2 hk _) fun r hr => ?_
  refine WP.spec_bind (root_map_ok (st := st) r) fun r1 hr1 => ?_
  rcases r1 with v | e
  · have hv := hr v (hr1 v rfl)
    simp only [irq_branch_ok, bind_ok]
    split
    · simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun w e => by cases e
    · exact (WP.spec_ok _).2 fun w e => by cases e; exact hv
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 fun w e => by cases e

end s2

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, lift,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg, vspace.failed_lookup]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

section maps
variable {Pp Te : Set U64} {Re : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **`ept::map_frame` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring; the whole function at the platform's
geometry, both the fresh map and the remap path). -/
theorem ept.map_frame.armQ (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {cap : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hpk : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) {fp : U64} {fsz : capability.FrameSize}
    {fr : U64} {fd fm fe : Bool} {fa fv : U64} (hcs : capA st s slot = .Frame fp fsz fr fd fm fe fa fv)
    (hTe : Te ⊆ Pt) (h2 : S2DecTy st Pp Te Re hPl.ipa s) {root : U64} (hr : root ∈ Te)
    (hre : Re root + 1 = s2lv hPl.ipa) (hr2 : wa root 4096#u64 ∈ Te)
    (hre2 : Re (wa root 4096#u64) + 1 = s2lv hPl.ipa) (hfa : fp.val % 4096 = 0) (a : A)
    (asid ipa vm attr masid mvaddr : U64) :
    ept.map_frame st ar s a root asid ipa vm attr fp fsz fr fd masid mvaddr slot ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hfpC : CapRt.Canonical fp := by
    have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
    rw [hcs] at hw; cases fe <;> exact hw.1
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  unfold ept.map_frame
  refine WP.spec_bind (P0.capability.FrameSize.bits.p0 fsz) fun shift _ => ?_
  rw [hPl.ipa_eq a, bind_ok]
  try simp only [lift, bind_ok]
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  all_goals
    repeat' (first
      | (refine spec_ite (fun _ => by errQ) (fun _ => ?_))
      | (refine WP.spec_bind (shl_and63u _) fun _ _ => ?_)
      | (refine WP.spec_bind (P0.ept.ipa_limit.p0 _) fun _ _ => ?_)
      | (simp only [lift, bind_ok]))
    refine WP.spec_bind (ept.lookup_slot.d h2 hr hre hr2 hre2 ipa) fun lu hlu => ?_
    refine spec_ite (fun _ => by errQ) (fun _ => ?_)
    refine WP.spec_bind (P0.vspace.rights_readable.p0 _) fun cr _ => ?_
    refine WP.spec_bind (paddr_spec fp) fun pa hpa => ?_
    subst hpa
    refine WP.spec_bind (s2leaf_desc hfpC hfa vm cr attr shift) fun e he => ?_
    refine WP.spec_bind (sched.cur_thread.spec s) fun ct ect => ?_
    have ec : ct = L.curW s := ect
    subst ec
    refine WP.spec_bind (pgMapE_tailQ hA I D P B Y hpk hcs (ptw_mono hTe hlu) a) fun s1 h1 => ?_
    repeat' (refine spec_ite (fun _ => ?_) (fun _ => ?_))
    all_goals
      refine WP.spec_bind (h1 _ _ _ _) fun s2 h2' => ?_
      refine WP.spec_bind (h2' _ _ _ _ _ _ _ he) ?_
      rintro ⟨s3, a1⟩ h3
      first
        | exact (WP.spec_ok _).2 h3
        | (simp only [WP.uncurry'_pair]; exact (WP.spec_ok _).2 h3)

set_option maxHeartbeats 4000000 in
/-- **`ept::map_table` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring; the whole function at the platform's
geometry). -/
theorem ept.map_table.armQ (hPl : ArchPlat ar) {s : S} {cap : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hpk : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) {ptr : U64} {m : Bool} {ma mv : U64}
    (hcs : capA st s slot = .PageTable ptr m ma mv) (hm : m = false) (hpa4 : ptr.val % 4096 = 0)
    (hTe : Te ⊆ Pt) (h2 : S2DecTy st Pp Te Re hPl.ipa s) {root : U64} (hr : root ∈ Te)
    (hre : Re root + 1 = s2lv hPl.ipa) (hr2 : wa root 4096#u64 ∈ Te)
    (hre2 : Re (wa root 4096#u64) + 1 = s2lv hPl.ipa) (a : A) (asid ipa : U64) :
    ept.map_table st ar s a root asid ipa ptr slot ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hptC : CapRt.Canonical ptr := by
    have hw : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
    rw [hcs] at hw; exact hw.1
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  unfold ept.map_table
  rw [hPl.ipa_eq a, bind_ok]
  refine WP.spec_bind (P0.ept.ipa_limit.p0 _) fun _ _ => ?_
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (ept.lookup_slot.d h2 hr hre hr2 hre2 ipa) fun lu hlu => ?_
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (LawfulStore.read_spec s lu.slot) fun _ _ => ?_
  refine WP.spec_bind P0.ept.D_VALID.p0 fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (sched.cur_thread.spec s) fun ct ect => ?_
  have ec : ct = L.curW s := ect
  subst ec
  refine WP.spec_bind (ptMap_tailQ I D P B Y hpk hcs hm (ptw_mono hTe hlu)) fun s1 h1 => ?_
  refine WP.spec_bind (h1 _ _) fun s2 h2' => ?_
  refine WP.spec_bind (paddr_spec _) fun pa hpa => ?_
  subst hpa
  refine WP.spec_bind (s2tab_desc hptC hpa4) fun tv htv => ?_
  refine WP.spec_bind (h2' _ htv) fun s3 h3 => ?_
  exact (WP.spec_ok _).2 h3

end maps

/-! ## The decode tops -/

/-- An extra slot 0 that is not `Ex0NoEpt` holds an `Ept` cap. -/
theorem ex0_ept {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} (h : ¬ Ex0NoEpt st s extra) :
    ∃ x, vspace.extra extra 0#usize = ok (some x) ∧ ∃ p l m ad v, obj.Slot.cap st x s = ok (.Ept p l m ad v) := by
  simp only [Ex0NoEpt, NotEptC, not_forall, not_not] at h
  obtain ⟨x, hx, c, hc, p, l, m, ad, v, rfl⟩ := h
  exact ⟨x, hx, p, l, m, ad, v, hc⟩

set_option maxHeartbeats 4000000 in
/-- **A `Frame` cap at `ARMPageMap`, any extra cap, to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.pgMapS_armQIAt (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm fe : Bool} {fa fv : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame fp fsz fr fd fm fe fa fv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt hPl.ipa s (.Frame fp fsz fr fd fm fe fa fv))
    (hcap : obj.Slot.cap st slot s = ok (.Frame fp fsz fr fd fm fe fa fv))
    (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.ARMPageMap)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp fsz fr fd fm fe fa fv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  by_cases hEx : Ex0NoEpt st s extra
  · exact syscall.decode_invocation.pgMap_armQIAt hA I D P B Y Hy hcap hEx a hl len blk call don fp' buf
  obtain ⟨x, hx0, p0, l0, m0, as0, va0, hxc⟩ := ex0_ept hEx
  have hS : P0.StoreTotal st := L.total
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  have hcs : capA st s slot = .Frame fp fsz fr fd fm fe fa fv := okinj ((capA_eq s slot).symm.trans hcap)
  have hfa : fp.val % 4096 = 0 := by
    cases fd
    · exact frame_al4k B P.heap P.src hcs
    · exact Hy.frAl fp fsz fr fm fe fa fv rfl
  obtain ⟨Pp, Tb, Lv, Te, Re, hPp, hTb, hTe, hvs, h2⟩ := Hy.vs
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vspace.decode
  step with sched.cur_thread.spec as ⟨ct', _⟩
  try dsimp only
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok]
  step with sched.cur_thread.spec as ⟨ct'', _⟩
  refine spec_ite (fun _ => ?_) (fun hc => absurd hl hc)
  unfold vspace.decode_page_map
  step with sched.cur_thread.spec as ⟨ct3, _⟩
  rw [hx0, bind_ok]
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
  refine WP.spec_bind (show obj.Slot.cap st x s ⦃ c => c = .Ept p0 l0 m0 as0 va0 ⦄ by
    rw [hxc]; exact (WP.spec_ok _).2 rfl) fun vcap hv => ?_
  subst hv
  refine WP.spec_bind (Pₘ := fun b => b = true) ((WP.spec_ok _).2 rfl) fun b hb => ?_
  refine spec_ite (fun _ => ?_) (fun h => absurd hb h)
  refine WP.spec_bind (ept.root.d hvs.ty h2 rfl _ 1#u64) fun r hr => ?_
  rcases r with ⟨root, asid1⟩ | e
  swap
  · errQ
  obtain ⟨hrT, hre, hrT2, hre2⟩ := hr _ rfl
  dsimp only at hrT hre hrT2 hre2
  simp only [irq_branch_ok, bind_ok]
  have mf := fun ma mv => ept.map_frame.armQ hA hPl I D P B Y Hy.ptKs hcs hTe h2 hrT hre hrT2 hre2 hfa a asid1 vaddr
    vm attr ma mv
  refine spec_ite (fun _ => ?_) (fun _ => mf _ _)
  refine spec_ite (fun _ => mf _ _) (fun _ => by errQ)

set_option hygiene false in
local macro "lbl_neM2" : tactic => `(tactic| exact lbl_ne_of_val (by
  subst hl
  simp [fl4_abi.label.ARMPageTableMap, fl4_abi.label.ARMPageTableUnmap]))

set_option maxHeartbeats 4000000 in
/-- **A `PageTable` cap at `ARMPageTableMap`, any extra cap, to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.ptMapS_armQIAt (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {ptr : U64} {mp : Bool} {ma mv : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr mp ma mv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt hPl.ipa s (.PageTable ptr mp ma mv))
    (hcap : obj.Slot.cap st slot s = ok (.PageTable ptr mp ma mv)) (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.ARMPageTableMap)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.PageTable ptr mp ma mv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  by_cases hEx : Ex0NoEpt st s extra
  · exact syscall.decode_invocation.ptMap_armQIAt hA I D P B Y Hy hcap hEx a hl len blk call don fp' buf
  obtain ⟨x, hx0, p0, l0, m0, as0, va0, hxc⟩ := ex0_ept hEx
  have hS : P0.StoreTotal st := L.total
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  have hcs : capA st s slot = .PageTable ptr mp ma mv := okinj ((capA_eq s slot).symm.trans hcap)
  have hpa4 : ptr.val % 4096 = 0 := (Hy.ptCap ptr mp ma mv rfl).2.2
  have h1 : lbl ≠ fl4_abi.label.ARMPageTableUnmap := by lbl_neM2
  obtain ⟨Pp, Tb, Lv, Te, Re, hPp, hTb, hTe, hvs, h2⟩ := Hy.vs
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
  rw [hx0, bind_ok]
  try dsimp only
  refine spec_ite (fun _ => ?_) (fun _ => by errQ)
  refine spec_ite (fun _ => by errQ) (fun hmp => ?_)
  have hm : mp = false := by simpa using hmp
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun vaddr1 _ => ?_
  refine WP.spec_bind (show obj.Slot.cap st x s ⦃ c => c = .Ept p0 l0 m0 as0 va0 ⦄ by
    rw [hxc]; exact (WP.spec_ok _).2 rfl) fun vcap hv => ?_
  subst hv
  refine WP.spec_bind (Pₘ := fun b => b = false) ((WP.spec_ok _).2 rfl) fun b hb => ?_
  refine spec_ite (fun h => absurd (hb.symm.trans h) Bool.false_ne_true) (fun _ => ?_)
  refine WP.spec_bind (P0.vspace.is_valid_vtable_root.p0 _) fun b1 _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => by errQ)
  refine WP.spec_bind (Pₘ := fun b => b = true) ((WP.spec_ok _).2 rfl) fun b2 hb2 => ?_
  refine spec_ite (fun _ => ?_) (fun h => absurd hb2 h)
  refine WP.spec_bind (ept.root.d hvs.ty h2 rfl _ 1#u64) fun r hr => ?_
  rcases r with ⟨root, asid1⟩ | e
  swap
  · errQ
  obtain ⟨hrT, hre, hrT2, hre2⟩ := hr _ rfl
  dsimp only at hrT hre hrT2 hre2
  simp only [irq_branch_ok, bind_ok]
  exact ept.map_table.armQ hPl I D P B Y Hy.ptKs hcs hm hpa4 hTe h2 hrT hre hrT2 hre2 a asid1 vaddr1

end ST
end R
end W7

end

end Fl4ProofsA64.P1
