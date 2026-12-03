/-
P1 (aarch64, A64-P1 completion, Stage 2 D11, Architect rulings of 06:43Z / 06:45Z): **the entry facts after a decode
arm** (`S1aStepEnt`, a pure-P1 sibling of `S1aStepR2K`; P2's `EntryInvA` and P3's `SysInvA` spelled in P1 terms).

* **`S1aStepEnt H Cs OS U ia ie s'`**: at the decode's own heap `H` and slot set `OS`: `SysL`, `HeapOK H`, `BXI` for
  some `Ac'`, `OSOK`, `UserOK U` (the entry's user words, kept), `VsTy` over some `Pp' Tb' Lv'`, and the state block's
  `ks::SIZE` width (`A64Layout.ksw`). These are the fields of `EntryInvA` and `SysInvA.sysl`.
* **`VsTyR.toVsTy`**: the narrowed Stage-1 typing is the full typing of the reachable tables (`VsRt`: `VsReach`'s
  `root0` / `root2` / `step` close the set under `pool` and `desc`); **`S1aStepR2K.vsTy`**: so every `S1aStepR2K`
  state has a `VsTy` (`S1aR2Core.stage1`).
* **`DecArmS1aEnt`**: the arms of `DecArmS1aAll` that keep the heap: `DecArmQH`, `DecArmQZ2`, ASIDPool Assign and
  `DecArmS1aC`. **`syscall.decode_invocation.fixHeap`**: on them, `SysL` at `H` / `OS`, `BlkOK` and the state
  block kept (each arm's `ArmQIAt ∧ TabKeepOrZero`, or `AsgPost`).
* **`syscall.decode_invocation.s1aStepEntAll`**: `s1aStepR2All`'s hypotheses and post, and `S1aStepEnt` (sibling;
  `s1aStepR2K` / `s1aStepR2All` unchanged).

Not covered (ruling (A) of 06:45Z): Untyped Retype and ASIDControl MakePool, the arms that grow the heap. P1's
`UserOK` leaves the user words an arbitrary set disjoint from the heap objects (`OutsideObjs`, `∉ Ω`, off the
endpoints); no fact ties them to frame caps (`DelIn.fu` / `FrUb` says the frames' words are in `Ub`, not that `U`'s
words are frame words), so `UserOK` over the grown heap does not follow (the gap S1aRetype records).

Named premises: those of `s1aStepR2All`. No new premise.
-/
import Fl4ProofsA64.P1.S1aCReplyErr
import Fl4ProofsA64.P1.S1aCAll

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st) in
/-- **The entry facts after a step** (module docstring). -/
def S1aStepEnt (H : Heap) (Cs OS U : Set U64) (ia ie : Nat) (s : S) : Prop :=
  SysL st H Cs OS ia ie s ∧ HeapOK H ∧
    (∃ Ac', BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s) ∧
    OSOK H.tcbs H.omega H.frame OS ∧ UserOK st H.tcbs Cs H.omega H U s ∧
    (∃ (Pp' Tb' : Set U64) (Lv' : U64 → Nat), VsTy st (L.ksb s) Pp' Tb' Lv' s) ∧
    (L.ksb s).val + 788736 ≤ 2 ^ 64

/-- **The narrowed Stage-1 typing is the full typing of the reachable tables.** -/
theorem VsTyR.toVsTy {kb : U64} {Pp' Hr' Tb' : Set U64} {Lv' : U64 → Nat} {s : S}
    (h : VsTyR st kb Pp' Hr' Tb' Lv' s) : VsTy st kb Pp' (VsRt st Pp' Hr' Tb' Lv' s) Lv' s :=
  ⟨h.tbl, fun p hp o ho h8 h0 =>
    ⟨fun e => ⟨⟨((h.pool p hp o ho h8 h0).1 e).1, VsReach.root0 hp ho h8 h0 e⟩, ((h.pool p hp o ho h8 h0).1 e).2⟩,
     fun e => ⟨⟨((h.pool p hp o ho h8 h0).2 e).1, VsReach.root2 hp ho h8 e⟩, ((h.pool p hp o ho h8 h0).2 e).2⟩⟩,
   fun p hp hl o ho h8 e =>
    ⟨⟨(h.desc p hp.1 hp.2 hl o ho h8 e).1, VsReach.step hp.2 hl ho h8 e⟩, (h.desc p hp.1 hp.2 hl o ho h8 e).2⟩⟩

/-- **Every `S1aStepR2K` state has a Stage-1 typing** (`S1aR2Core.stage1`, `VsTyR.toVsTy`). -/
theorem S1aStepR2K.vsTy {s : S} (h : S1aStepR2K st Cs Ub Kt KLv ia ie n s) :
    ∃ (Pp' Tb' : Set U64) (Lv' : U64 → Nat), VsTy st (L.ksb s) Pp' Tb' Lv' s := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, R⟩, _⟩ := h
  exact ⟨_, _, _, R.core.stage1.toVsTy⟩

/-- **The decode arms that keep the heap** (module docstring). -/
def DecArmS1aEnt (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmQH cap lbl ∨ DecArmQZ2 cap lbl ∨
    (∃ pp ab, cap = .AsidPool pp ab ∧ lbl = fl4_abi.label.ARMASIDPoolAssign) ∨ DecArmS1aC cap lbl

theorem DecArmS1aEnt.all {cap : capability.Cap} {lbl : U64} (h : DecArmS1aEnt cap lbl) : DecArmS1aAll cap lbl := by
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr h

set_option maxHeartbeats 4000000 in
/-- **On the heap-keeping arms: `SysL` at `H` / `OS`, `BlkOK`, the state block kept** (module docstring). -/
theorem syscall.decode_invocation.fixHeap (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (C : S1aArmCol st H Cs OS Vc Ub s) (a : A)
    {lbl : U64} (hc : DecArmS1aEnt cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hScC : ∀ cpu, cap = .SchedControl cpu → cpu ∈ Cs ∧
      ∀ x ∈ extra.val, x ≠ 0#u64 → ∀ p sz, capA st s x = .SchedContext p sz → sz.val = H.scBits p)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (Df : DevFrAl st OS s) (KC : S1aHiK st OS Kt KLv s) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      SysL st H Cs OS ia ie s' ∧
        (∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') ∧
        L.ksb s' = L.ksb s ⦄ := by
  have hSA : ScApart H.scs H.scBits OS := I.del.sca
  have keepF : ∀ {m : Result ((core.result.Result Unit error.Exc) × S × A)},
      m ⦃ _ s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        OSKeep st OS s s' ⦄ →
      m ⦃ _ s' _ => SysL st H Cs OS ia ie s' ∧
        (∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') ∧
        L.ksb s' = L.ksb s ⦄ := fun t =>
    WP.spec_mono t fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact ⟨d.1.1, d.1.2.2.1, d.2.1.1⟩
  have QH : DecArmQH cap lbl → syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      SysL st H Cs OS ia ie s' ∧
        (∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') ∧
        L.ksb s' = L.ksb s ⦄ := fun hq => by
    replace R := R.relabel I.del.heap KC
    have W := HiDelTyR.ofR2 R
    replace R := R.activePools
    have J := I.forHiDelR hPl W
    have z := W.finKZ (hPl := hPl) I
    obtain ⟨pools, tables, level, _, stage2, depth, width, hp, ht, he, ty, no3, hi, ty2, place2, heap2⟩ :=
      R.core.hvs W.pools W.tables W.granules W.stage2
    have dec := S1aDecHyps.of mcp cs fh
      ⟨pools, tables, level, Gran stage2 width, s2gRe stage2 depth, hp, ht, he, ty, no3, hi,
        S2DecTy.ofTeH P.heap ty2 place2 heap2⟩ ⟨R.pageTables, R.footprint, R.highHeaders⟩ P B hks hcap Df
    exact WP.spec_mono (syscall.decode_invocation.armQH_s1a (Vc := Vc) (Ub := Ub) hA hM hPl J z hPI D P B Y hcap hks
        a hq hIq hSC dec len blk call don fp buf) fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact ⟨d.1.1, d.1.2.2.1, d.2.1.1⟩
  rcases hc with hq | hc | ⟨pp, ab, rfl, hl⟩ | hc
  · exact QH hq
  · exact QH (Or.inl (hc.imp id Or.inl))
  · subst lbl
    exact WP.spec_mono (syscall.decode_invocation.assignLW D P B Y C.case.po a rfl len blk call don fp buf)
      fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact ⟨d.1.1, ⟨Ac, d.2.1⟩, d.2.2.ksb⟩
  · rcases hc with hr | ⟨t, rfl, hl⟩ | ⟨p, b, rfl, hl⟩ | ⟨t, rfl, hl | hl | hl | hl | hl | hl⟩ | ⟨hf, hl⟩ |
      ⟨p, b, rfl, hl | hl⟩ | ⟨cpu, rfl⟩ | ⟨p, g, rfl⟩
    · refine WP.spec_mono (syscall.decode_invocation.rejected_eq hA hcap P.src B a hr len blk call don fp buf)
        fun r e => ?_
      obtain ⟨_, s', _⟩ := r
      have e' : s' = s := e
      subst e'
      exact ⟨B, ⟨Ac, D.bxi.blk⟩, rfl⟩
    · exact keepF (syscall.decode_invocation.unknownTcb_armS hA I D P B Y a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.unknownSc_armS hA I D P B Y a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.writeFpu_armS hA I D P B Y a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.setTimer_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.bindN_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.resume_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.writeRegs_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.copyRegs_armS hA I D P B Y hks hcap a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.cbs_armS I D P B Y hks hSA hcap hf a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.scBind_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keepF (syscall.decode_invocation.scYieldTo_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · obtain ⟨hcpu, hsz⟩ := hScC cpu rfl
      exact keepF (syscall.decode_invocation.schedControl_armS hA I D P B Y hks hcpu hsz a lbl len blk call don fp buf)
    · exact WP.spec_mono (syscall.decode_invocation.reply_armS hA I D P B Y hks a lbl len blk call don fp buf)
        fun r d => by
          obtain ⟨_, _, _⟩ := r
          exact ⟨d.1.1, d.1.2.2.1, d.2.1.1⟩

set_option maxHeartbeats 4000000 in
/-- **The S1a step and the entry facts over the heap-keeping arms** (module docstring): `s1aStepR2All`'s hypotheses;
its post and `S1aStepEnt` at the decode's `H` / `OS` and the entry's user words `U`. -/
theorem syscall.decode_invocation.s1aStepEntAll (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (KT : KTab ar Kt KLv) {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hfm : A64FrameMasks st s) (hPN : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b) (a : A)
    {lbl : U64} (hc : DecArmS1aEnt cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hScC : ∀ cpu, cap = .SchedControl cpu → cpu ∈ Cs ∧
      ∀ x ∈ extra.val, x ≠ 0#u64 → ∀ p sz, capA st s x = .SchedContext p sz → sz.val = H.scBits p)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s)
    (Df : DevFrAl st OS s) (KC : S1aHiK st OS Kt KLv s) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepR2K st Cs Ub Kt KLv ia ie hPl.ipa s' ∧ S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and
    (syscall.decode_invocation.s1aStepR2All hA hM hPl KT I hPI D P B Y hcap hks hfm hPN C Kc hal a hc.all hIq hSC
      mcp cs fh hScC R sep Df KC len blk call don fp buf)
    (syscall.decode_invocation.fixHeap hA hM hPl I hPI D P B Y hcap hks C a hc hIq hSC mcp cs fh hScC R Df KC
      len blk call don fp buf)) fun r h => by
    obtain ⟨_, s', _⟩ := r
    obtain ⟨k, sl, ⟨Ac', bk⟩, ek⟩ := h
    exact ⟨k, ⟨sl, I.del.heap, ⟨Ac', BlkOK.bxi bk⟩, I.del.os, D.user.ksb ek, k.vsTy, sl.ly.ksw⟩⟩

end Fl4ProofsA64.P1.W7.R.ST
