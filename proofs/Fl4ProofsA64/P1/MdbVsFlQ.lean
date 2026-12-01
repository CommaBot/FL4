/-
P1 (aarch64, gen 156): **the read-only page-table arms to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling of 13:43Z,
item 2): the AArch64 MMU decode's arms whose only store write is the caller's restart.

* **`sched.set_thread_state.restart_armQ`**: the caller's restart from the decode's state is a MdbLiveX
  `DFB (curW s) ∅ (VcW Vc)` step (`set_thread_state.dfR`, `DF.ofKL`), closed by MdbVcArmQ's `ArmQIAt.ofDFBv`.
* **`vspace.decode_vspace_flush.armQ`** (VSpace `Clean_Data` … `Unify_Instruction`: `find_vspace_for_asid`,
  `lookup_pt_slot`, a descriptor read, the restart, the arch's `cache_op`) and **`vspace.decode_page_flush.armQ`**
  (Page `Clean_Data` … `Unify_Instruction`: the frame's root / descriptor or `ept::flush_frame`'s walk, the restart,
  `cache_op`): QueueDecVs's `decode_vspace_flush.dec` / `decode_page_flush.dec` walks (its `rdT` steps) with the
  `Cur0` restart replaced by `restart_armQ`. The walks only read, so no VSpace placement fact is read (QueueDecVs's
  [J] `VsPlaceA` is not used).
* Tops: **`syscall.decode_invocation.vsFl_armQIAt`** (a `Pml4` cap, every label: the four flushes or an error),
  **`syscall.decode_invocation.pgFl_armQIAt`** (a `Frame` cap at the four page cache labels),
  **`syscall.decode_invocation.pdInv_armQIAt`** (a `PageDirectory` / `Pdpt` cap: `vspace.decode` rejects it, state
  unchanged).

(A64-S1A gen 40, Architect ruling for gen 40, R3) `restart_armQ`, the two flush walks and `vsFl_armQIAt` /
`pgFl_armQIAt` / `pdInv_armQIAt` also post `ArmVsK` (last conjunct; MdbVcArmQ's `ofDFBv`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbVcArmQ
import Fl4ProofsA64.P1.QueueDecVs
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The caller's restart to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem sched.set_thread_state.restart_armQ {s : S} {cap : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ArmQIAt st H Cs OS Vc ia ie s s1 ∧ TabKeepOrZero st s s1 ∧ ArmVsK st H OS Vc s s1 ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  refine WP.spec_mono (sched.set_thread_state.dfR s (L.curW s) D.bxi.blk hct D.run) fun s1 h => ?_
  obtain ⟨h1, fw, l⟩ := h
  exact ArmQIAt.ofDFBv I D P B Y hks (DFB.ofDF (DF.ofKL fw l (tc_le _ _))) h1

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, lift,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg, vspace.failed_lookup]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

/-- One committed step of a flush's walk (QueueDecVs's `rdOne` with the restart to `ArmQIAt`). -/
syntax "rdOneQ" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rdOneQ) => `(tactic| first
      | refine WP.spec_bind rst fun s1 h1 => ?_
      | refine spec_ite (fun _ => ?_) (fun _ => ?_)
      | (step with sched.cur_thread.spec as ⟨ct, ect⟩
         have e : ct = L.curW s := ect
         subst e)
      | (refine WP.spec_bind (P0.vspace.find_vspace_for_asid.p0 st s _ hS) fun r _ => ?_
         rcases r with _ | _ <;> (try simp only [irq_branch_ok, bind_ok]))
      | (refine WP.spec_bind (P0.vspace.frame_root.p0 st s _ hS) fun r _ => ?_
         rcases r with ⟨_, _⟩ | _ <;> (try simp only [irq_branch_ok, bind_ok]))
      | (refine WP.spec_bind (P0.vspace.mapped_entry.p0 st s _ _ hS) fun o _ => ?_
         rcases o with _ | _ <;> (try simp only [irq_branch_ok, bind_ok]))
      | (refine WP.spec_bind (P0.flush_frame_map_total st ar _) fun r _ => ?_
         rcases r with _ | _ <;> (try simp only [irq_branch_ok, bind_ok]))
      | refine WP.spec_bind (Pₘ := fun _ => True) (by rdT) fun _ _ => ?_)

/-- A flush's walk to `ArmQIAt`: error leaves, the restarted leaf, or one step and on. -/
syntax "rdWQ" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rdWQ) => `(tactic| first
      | exact (WP.spec_ok _).2 h1
      | errQ
      | (rdOneQ <;> rdWQ))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **VSpace `Clean_Data` … `Unify_Instruction` to `ArmQIAt`** (module docstring). -/
theorem vspace.decode_vspace_flush.armQ (hA : P0.ArchTotal ar) {s : S} {cap0 : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap0 extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) (lbl len ptr : U64) (m : Bool)
    (asid buf : U64) :
    vspace.decode_vspace_flush st ar s a lbl len (.Pml4 ptr m asid) buf ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s :=
    (fun h => ⟨h.1, h.2, ArmVsK.refl s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s))
  have rst := sched.set_thread_state.restart_armQ I D P B Y hks
  unfold vspace.decode_vspace_flush
  try simp only [lift, bind_ok]
  rdWQ

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Page `Clean_Data` … `Unify_Instruction` to `ArmQIAt`** (module docstring). -/
theorem vspace.decode_page_flush.armQ (hA : P0.ArchTotal ar) {s : S} {cap0 : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap0 extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) (lbl len : U64) (f : vspace.FrameCap)
    (buf : U64) :
    vspace.decode_page_flush st ar s a lbl len f buf ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s :=
    (fun h => ⟨h.1, h.2, ArmVsK.refl s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s))
  have rst := sched.set_thread_state.restart_armQ I D P B Y hks
  unfold vspace.decode_page_flush ept.flush_frame
  try simp only [lift, bind_ok]
  rdWQ

/-! ## The tops -/

/-- **A `Pml4` cap, every label, to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.vsFl_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {ptr : U64} {m : Bool} {asid : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Pml4 ptr m asid) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Pml4 ptr m asid) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s :=
    (fun h => ⟨h.1, h.2, ArmVsK.refl s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s))
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vspace.decode
  step with sched.cur_thread.spec as ⟨ct', _⟩
  try dsimp only
  iterate 4
    refine spec_ite (fun _ => vspace.decode_vspace_flush.armQ hA I D P B Y hks a lbl len ptr m asid buf)
      (fun _ => ?_)
  errQ

/-- The four page cache labels are cache labels. -/
theorem vspace.is_cache_label.of {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMPageClean_Data ∨ lbl = fl4_abi.label.ARMPageInvalidate_Data ∨
      lbl = fl4_abi.label.ARMPageCleanInvalidate_Data ∨ lbl = fl4_abi.label.ARMPageUnify_Instruction) :
    vspace.is_cache_label lbl = ok true := by
  unfold vspace.is_cache_label
  rcases hl with rfl | rfl | rfl | rfl <;>
    simp [fl4_abi.label.ARMPageClean_Data, fl4_abi.label.ARMPageInvalidate_Data,
      fl4_abi.label.ARMPageCleanInvalidate_Data, fl4_abi.label.ARMPageUnify_Instruction]

set_option hygiene false in
local macro "lbl_neP" : tactic => `(tactic| exact lbl_ne_of_val (by
  rcases hl with rfl | rfl | rfl | rfl <;>
    simp [fl4_abi.label.ARMPageClean_Data, fl4_abi.label.ARMPageInvalidate_Data,
      fl4_abi.label.ARMPageCleanInvalidate_Data, fl4_abi.label.ARMPageUnify_Instruction,
      fl4_abi.label.ARMPageMap, fl4_abi.label.ARMPageUnmap]))

/-- **A `Frame` cap at the page cache labels to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.pgFl_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm fe : Bool} {fa fv : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame fp fsz fr fd fm fe fa fv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMPageClean_Data ∨ lbl = fl4_abi.label.ARMPageInvalidate_Data ∨
      lbl = fl4_abi.label.ARMPageCleanInvalidate_Data ∨ lbl = fl4_abi.label.ARMPageUnify_Instruction)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp fsz fr fd fm fe fa fv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  have h1 : lbl ≠ fl4_abi.label.ARMPageMap := by lbl_neP
  have h2 : lbl ≠ fl4_abi.label.ARMPageUnmap := by lbl_neP
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vspace.decode
  step with sched.cur_thread.spec as ⟨ct', _⟩
  try dsimp only
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok]
  step with sched.cur_thread.spec as ⟨ct'', _⟩
  refine spec_ite (fun hc => absurd hc h1) (fun _ => ?_)
  refine spec_ite (fun hc => absurd hc h2) (fun _ => ?_)
  rw [vspace.is_cache_label.of hl, bind_ok]
  refine spec_ite (fun _ => vspace.decode_page_flush.armQ hA I D P B Y hks a lbl len _ buf)
    (fun hc => absurd rfl hc)

/-- **A `PageDirectory` / `Pdpt` cap (no AArch64 object) to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.pdInv_armQIAt {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (a : A)
    (hc : (∃ p m x v, cap = .PageDirectory p m x v) ∨ (∃ p m x v, cap = .Pdpt p m x v))
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s :=
    (fun h => ⟨h.1, h.2, ArmVsK.refl s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s))
  rcases hc with ⟨p, m, x, v, rfl⟩ | ⟨p, m, x, v, rfl⟩ <;>
  · unfold syscall.decode_invocation
    step with sched.cur_thread.spec as ⟨ct, _⟩
    unfold vspace.decode
    step with sched.cur_thread.spec as ⟨ct', _⟩
    try dsimp only
    errQ

end ST
end R
end W7

end

end Fl4ProofsA64.P1
