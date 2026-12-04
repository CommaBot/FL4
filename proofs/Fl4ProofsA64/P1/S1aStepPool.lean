/-
P1 (aarch64, A64-P3 Stage 3, T3 step 2): **`PoolNamed` across the heap-keeping decode arms** (`DecArmS1aEnt`).

`S1aStepFix` / `S1aStepEnt` do not export `PoolNamed`, which A64-P3's `J7A` carries at the post state. This sibling of
`syscall.decode_invocation.fixHeap` (same hypotheses, plus the entry's `PoolNamed`) reads it off each arm's
`ArmQIAt` (or `AsgPost`). No existing statement changed. Named premises: those of `fixHeap`.
-/
import Fl4ProofsA64.P1.S1aCEnt

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 4000000 in
/-- **On the heap-keeping arms `PoolNamed` is kept** (module docstring). -/
theorem syscall.decode_invocation.poolNamedFix (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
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
    (Df : DevFrAl st OS s) (KC : S1aHiK st OS Kt KLv s) (hPN : PoolNamed st OS s) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      PoolNamed st OS s' ⦄ := by
  have hSA : ScApart H.scs H.scBits OS := I.del.sca
  have keepF : ∀ {m : Result ((core.result.Result Unit error.Exc) × S × A)},
      m ⦃ _ s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        OSKeep st OS s s' ⦄ →
      m ⦃ _ s' _ => PoolNamed st OS s' ⦄ := fun t =>
    WP.spec_mono t fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact d.1.2.2.2.2.2.1 hPN
  have QH : DecArmQH cap lbl → syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      PoolNamed st OS s' ⦄ := fun hq => by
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
      exact d.1.2.2.2.2.2.1 hPN
  rcases hc with hq | hc | ⟨pp, ab, rfl, hl⟩ | hc
  · exact QH hq
  · exact QH (Or.inl (hc.imp id Or.inl))
  · subst lbl
    exact WP.spec_mono (syscall.decode_invocation.assignLW D P B Y C.case.po a rfl len blk call don fp buf)
      fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact d.2.2.poolNamed I.del.vr hPN
  · rcases hc with hr | ⟨t, rfl, hl⟩ | ⟨p, b, rfl, hl⟩ | ⟨t, rfl, hl | hl | hl | hl | hl | hl⟩ | ⟨hf, hl⟩ |
      ⟨p, b, rfl, hl | hl⟩ | ⟨cpu, rfl⟩ | ⟨p, g, rfl⟩
    · refine WP.spec_mono (syscall.decode_invocation.rejected_eq hA hcap P.src B a hr len blk call don fp buf)
        fun r e => ?_
      obtain ⟨_, s', _⟩ := r
      have e' : s' = s := e
      subst e'
      exact hPN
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
          exact d.1.2.2.2.2.2.1 hPN

end Fl4ProofsA64.P1.W7.R.ST
