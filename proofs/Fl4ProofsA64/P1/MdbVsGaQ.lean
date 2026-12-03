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
* **Finding (DeriveSubframe, ruling item 2 expected 0 new premises):** `derive_subframe` (vspace.rs:1012–1041, 1071–1087)
  inserts non-device `Frame (ptr + offset + (i << 12)) Small …` caps under a non-device `Large` RAM frame cap `Frame ptr
  Large …` that stays in the invoked slot. MdbNHO's `FrameOK` (in `SysL.sys.fr`) asks every non-device frame cap of
  `OS` to name a heap object **of its own size at its base** (`FrObj H ptr size`), so with `offset = 0` the source and
  the first subframe ask `H ptr = other 21` and `H ptr = other 12` at once. **`FrameOK.sub_false`**,
  **`SysL.sub_false`**, **`ArmQIAt.sub_false`**, **`ArmQI.sub_false`** mechanise this: no heap `H'` and slot set
  containing both slots satisfies `SysL`, so `ArmQIAt` (and `ArmQI`) is false after a successful DeriveSubframe at
  offset 0 into a CNode slot of `OS`. Not added to `DecArmQH`.
* (gen 158, Architect 14:29Z, ruling item 2, option (b)) **DeriveSubframe (an FL4 extension) is excluded from
  `DecArmQH` / `armQHAt`**: the exact-size `FrObj` of `FrameOK` cannot hold for a subframe beside its source (the four
  lemmas below). The follow-up — generalising `FrObj` to containment inside an `.other b` heap object at a
  size-aligned offset — is scheduled after the VSpace closure; it is not started.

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

/-! ## DeriveSubframe: the finding -/

/-- **`FrameOK` holds no non-device `Large` frame cap beside a non-device `Small` one at the same base**
(module docstring). DeriveSubframe (FL4 extension) is excluded from `DecArmQH` / `armQHAt` because the exact-size `FrObj` cannot hold for
subframes (gen 158, ruling item 2 (b)); the follow-up (`FrObj` as containment in an `.other b` object) is scheduled
after the VSpace closure. -/
theorem FrameOK.sub_false {OS' : Set U64} {H' : Heap} {s : S} (h : FrameOK st H' OS' s) {y1 y2 p r1 r2 x1 x2 : U64}
    {m1 e1 m2 e2 : Bool} {v1 v2 : U64} (hy1 : y1 ∈ OS') (hy2 : y2 ∈ OS')
    (c1 : capA st s y1 = .Frame p .Large r1 false m1 e1 x1 v1)
    (c2 : capA st s y2 = .Frame p .Small r2 false m2 e2 x2 v2) : False := by
  have k1 := h y1 hy1 _ _ _ _ _ _ _ c1 21#u64 (by simp [capability.FrameSize.bits])
  have k2 := h y2 hy2 _ _ _ _ _ _ _ c2 12#u64 (by simp [capability.FrameSize.bits])
  rw [k1] at k2
  simp at k2

/-- `SysL` at any heap and slot set excludes the pair (`SysL.sys.fr`). DeriveSubframe (FL4 extension) is excluded from `DecArmQH` / `armQHAt` because the exact-size `FrObj` cannot hold for
subframes (gen 158, ruling item 2 (b)); the follow-up (`FrObj` as containment in an `.other b` object) is scheduled
after the VSpace closure. -/
theorem SysL.sub_false {OS' : Set U64} {H' : Heap} {s : S} (B : SysL st H' Cs OS' ia ie s)
    {y1 y2 p r1 r2 x1 x2 : U64} {m1 e1 m2 e2 : Bool} {v1 v2 : U64} (hy1 : y1 ∈ OS') (hy2 : y2 ∈ OS')
    (c1 : capA st s y1 = .Frame p .Large r1 false m1 e1 x1 v1)
    (c2 : capA st s y2 = .Frame p .Small r2 false m2 e2 x2 v2) : False :=
  B.sys.fr.sub_false hy1 hy2 c1 c2

/-- **`ArmQIAt` is false at a state holding the pair in two `OS` slots** (module docstring). DeriveSubframe (FL4 extension) is excluded from `DecArmQH` / `armQHAt` because the exact-size `FrObj` cannot hold for
subframes (gen 158, ruling item 2 (b)); the follow-up (`FrObj` as containment in an `.other b` object) is scheduled
after the VSpace closure. -/
theorem ArmQIAt.sub_false {s0 s : S} (h : ArmQIAt st H Cs OS Vc ia ie s0 s)
    {y1 y2 p r1 r2 x1 x2 : U64} {m1 e1 m2 e2 : Bool} {v1 v2 : U64} (hy1 : y1 ∈ OS) (hy2 : y2 ∈ OS)
    (c1 : capA st s y1 = .Frame p .Large r1 false m1 e1 x1 v1)
    (c2 : capA st s y2 = .Frame p .Small r2 false m2 e2 x2 v2) : False :=
  h.1.sub_false hy1 hy2 c1 c2

/-- **`ArmQI` is false at a state holding the pair in two slots of its end slot set** (`∀ H' OS'`). DeriveSubframe (FL4 extension) is excluded from `DecArmQH` / `armQHAt` because the exact-size `FrObj` cannot hold for
subframes (gen 158, ruling item 2 (b)); the follow-up (`FrObj` as containment in an `.other b` object) is scheduled
after the VSpace closure. -/
theorem ArmQI.sub_false {s0 s : S}
    {y1 y2 p r1 r2 x1 x2 : U64} {m1 e1 m2 e2 : Bool} {v1 v2 : U64}
    (c1 : capA st s y1 = .Frame p .Large r1 false m1 e1 x1 v1)
    (c2 : capA st s y2 = .Frame p .Small r2 false m2 e2 x2 v2) :
    ¬ ∃ (H' : Heap) (OS' : Set U64), y1 ∈ OS' ∧ y2 ∈ OS' ∧ ArmQIEnd st H Cs OS Vc ia ie s0 H' OS' s := by
  rintro ⟨H', OS', hy1, hy2, h⟩
  exact h.1.sub_false hy1 hy2 c1 c2

end ST
end R
end W7

end

end Fl4ProofsA64.P1
