/-
P1 (aarch64, gen 157): **Page GetAddress to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling of 14:12Z, item 2) and the
**DeriveSubframe finding** (`FrameOK` is exact-size, so a subframe cap cannot sit beside its source).

* **`vspace.reply1_eq`**: `vspace.reply1` and `vcpu.reply1` have the same body (vspace.rs / vcpu.rs: the optional
  `BADGE`, message register 0, `MSG_INFO`, then `RUNNING`).
* **`sched.set_thread_state.restart_reply_armQ`**: the caller's restart (QueueInvoke's `restart_blk` for the
  `TS_RESTART` word, MdbLiveX's `set_thread_state.dfR`) followed by `reply1` of any value is one `DF (curW s) ∅` step
  from the decode's state (MdbVcRdL's `vcpu.reply1.dfK`), closed by MdbVcArmQ's `ArmQIAt.ofDFBv`.
* Top **`syscall.decode_invocation.getAddr_armQIAt`** (a `Frame` cap at `ARMPageGetAddress`: `decode_frame`'s label
  chain, the restart, `layout::paddr`, the reply).
* **DeriveSubframe finding (history):** with the exact-size `FrObj`, a subframe cap beside its source made `ArmQIAt` false
  (four `sub_false` lemmas, removed in Stage 5 E0.1: they were unused). `FrameOK` now reads a frame range through the
  `FrAt` accessors, so E0.2 can swap in containment in an `.other b` object and DeriveSubframe joins `DecArmQH`.

(A64-S1A gen 40, Architect ruling for gen 40, R3) `restart_reply_armQ` and `getAddr_armQIAt` also post `ArmVsK` (last
conjunct; MdbVcArmQ's `ofDFBv`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbVsFlQ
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

/-- `vspace.reply1` is `vcpu.reply1` (the same body). -/
theorem vspace.reply1_eq (s : S) (t : U64) (call : Bool) (v : U64) :
    vspace.reply1 st s t call v = vcpu.reply1 st s t call v := by
  unfold vspace.reply1 vcpu.reply1; rfl

/-- **`restart_reply_armQ` exporting the slot fact** (A64-S1A gen 41). -/
theorem sched.set_thread_state.restart_reply_armS {s : S} {cap : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (call : Bool) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 => ∀ v,
      vspace.reply1 st s1 (L.curW s) call v ⦃ s2 =>
        ArmQIAt st H Cs OS Vc ia ie s s2 ∧ TabKeepOrZero st s s2 ∧ ArmVsK st H OS Vc s s2 ∧
          OSKeep st OS s s2 ⦄ ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hb := D.bxi.blk
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.restart_blk (Es := ∅) s (L.curW s) hb hct
    (runnable_ok D.run).1 (runnable_ok D.run).2) (sched.set_thread_state.dfR s (L.curW s) hb hct D.run)) ?_
  rintro s1 ⟨⟨-, -, e1, -⟩, h1, fw, l⟩ v
  rw [vspace.reply1_eq]
  refine WP.spec_mono (vcpu.reply1.dfK (Ko := ∅) h1 hct e1 call v) fun s2 h2 => ?_
  have d := (DF.ofKL fw l (tc_le _ _)).trans h2.1
  have arm := ArmQIAt.ofDFBv I D P B Y hks (DFB.ofDF d) h2.2
  exact ⟨arm.1, arm.2.1, arm.2.2, DF.osk P D.bxi (fun _ h => absurd h (Set.notMem_empty _)) d⟩

/-- **The caller's restart, then a reply, to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem sched.set_thread_state.restart_reply_armQ {s : S} {cap : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (call : Bool) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 => ∀ v,
      vspace.reply1 st s1 (L.curW s) call v ⦃ s2 =>
        ArmQIAt st H Cs OS Vc ia ie s s2 ∧ TabKeepOrZero st s s2 ∧ ArmVsK st H OS Vc s s2 ⦄ ⦄ :=
  WP.spec_mono (sched.set_thread_state.restart_reply_armS I D P B Y hks call) fun _ h v =>
    WP.spec_mono (h v) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

set_option hygiene false in
local macro "lbl_neG" : tactic => `(tactic| exact lbl_ne_of_val (by
  subst hl
  simp [fl4_abi.label.ARMPageGetAddress, fl4_abi.label.ARMPageMap, fl4_abi.label.ARMPageUnmap,
    fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageDeriveSubframe]))

/-- `ARMPageGetAddress` is not a cache label. -/
theorem vspace.is_cache_label.getAddr :
    vspace.is_cache_label fl4_abi.label.ARMPageGetAddress = ok false := by
  unfold vspace.is_cache_label
  simp [fl4_abi.label.ARMPageGetAddress, fl4_abi.label.ARMPageClean_Data, fl4_abi.label.ARMPageInvalidate_Data,
    fl4_abi.label.ARMPageCleanInvalidate_Data, fl4_abi.label.ARMPageUnify_Instruction]

/-- **`getAddr_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.getAddr_armSAt {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm fe : Bool} {fa fv : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame fp fsz fr fd fm fe fa fv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMPageGetAddress)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp fsz fr fd fm fe fa fv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        OSKeep st OS s s' ⦄ := by
  have h1 : lbl ≠ fl4_abi.label.ARMPageMap := by lbl_neG
  have h2 : lbl ≠ fl4_abi.label.ARMPageUnmap := by lbl_neG
  have rst := sched.set_thread_state.restart_reply_armS I D P B Y hks call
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
  refine spec_ite (fun hc => absurd hc h2) (fun _ => ?_)
  rw [hl, vspace.is_cache_label.getAddr, bind_ok]
  refine spec_ite (fun hc => absurd hc Bool.false_ne_true) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun hc => absurd rfl hc)
  refine WP.spec_bind rst fun s1 hs1 => ?_
  refine WP.spec_bind (P0.layout.paddr.p0 _) fun v _ => ?_
  refine WP.spec_bind (hs1 v) fun s2 hs2 => ?_
  first
    | exact (WP.spec_ok _).2 hs2
    | (simp only [WP.uncurry'_pair]; exact (WP.spec_ok _).2 hs2)

/-- **A `Frame` cap at `ARMPageGetAddress` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.getAddr_armQIAt {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm fe : Bool} {fa fv : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame fp fsz fr fd fm fe fa fv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMPageGetAddress)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp fsz fr fd fm fe fa fv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.getAddr_armSAt I D P B Y hks a hl len blk call don fp' buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
