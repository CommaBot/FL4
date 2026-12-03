/-
A64-S1A gen 41: dispatcher coverage for the reserved HighVSpace word.
The deletion and VSpace cases use the shared typing witness HiDelTy.
Named premises: none new.
-/
import Fl4ProofsA64.P1.S1aHiK
import Fl4ProofsA64.P1.S1aHiDelDec
import Fl4ProofsA64.P1.S1aHiVs

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Pt U Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop} {s : S} {cap : capability.Cap}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {lbl : U64}

set_option maxHeartbeats 2000000 in
/-- The keeping arms of the smaller dispatcher, including the non-deleting CNode operations. -/
theorem syscall.decode_invocation.armKQ2_hi (hA : P0.ArchTotal ar)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (Hv : HvPt st Pt OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (a : A) (hc : DecArmKQ2 cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      HiCap511 st OS s → HiCap511 st OS s' ⦄ := by
  by_cases h : capFam cap = .cnode ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨
      lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
  · exact WP.spec_mono (syscall.decode_invocation.cnode_armQIKAt D P B Y I.del.vr a len blk call don fp buf h.2 h.1 hcap)
      fun _ d => HiCap511.ofK I Hv d.1 d.2.2
  · exact WP.spec_mono (syscall.decode_invocation.armKKAt hA I D P B Y hcap hks a ⟨hc, h⟩ len blk call don fp buf)
      fun _ d => HiCap511.ofK I Hv d.1 d.2.2.2

/-- The smaller S1A dispatcher uses the typed deletion family and the exact keeping family. -/
theorem syscall.decode_invocation.armQZ2_hi {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (Hv : HvPt st Pt OS s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (a : A) (hc : DecArmQZ2 cap lbl)
    (hIq : ∀ i, cap = .IrqHandler i →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → i.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      HiCap511 st OS s → HiCap511 st OS s' ⦄ := by
  rcases hc with hd | hk
  · exact syscall.decode_invocation.delOnly_hi hA hPl I W hPI D P B Y hcap a hd hIq hSC len blk call don fp buf
  · exact syscall.decode_invocation.armKQ2_hi hA I Hv D P B Y hcap hks a hk len blk call don fp buf

local macro "selectKeepingArm" n:num h:term : tactic => `(tactic| (
  unfold DecArmQHK
  iterate $n:num
    right
  exact Or.inl $h))

private theorem splitHighArms (hc : DecArmQH cap lbl) :
    (DecArmDelQ cap lbl ∨ (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetSchedParams)) ∨
      DecArmKQ3 cap lbl ∨ DecArmQHK cap lbl ∨ DecArmQHV cap lbl := by
  rcases hc with (hd | hk) | hs | hi | hn | he | ht | hr | hv1 | hv2 | hv3 | hv4 | hv5 | hpm | hf | hp | ha |
    ⟨p, z, rg, d, m, e, asid, va, eq, hu⟩ | ⟨p, z, rg, d, m, e, asid, va, eq, htc⟩ |
    ⟨p, z, rg, d, m, e, asid, va, eq, hm⟩ | ⟨p, m, asid, va, eq, hm⟩ | ⟨p, m, asid, va, eq, hu⟩ | hep
  · exact Or.inl (Or.inl hd)
  · exact Or.inr (Or.inl hk)
  · exact Or.inl (Or.inr hs)
  · exact Or.inr (Or.inr (Or.inl (Or.inl hi)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 1 hn)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 2 he)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 3 ht)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 4 hr)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 5 hv1)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 6 hv2)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 7 hv3)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 8 hv4)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 9 hv5)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 10 hpm)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 11 hf)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 12 hp)))
  · exact Or.inr (Or.inr (Or.inl (by selectKeepingArm 13 ha)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, z, rg, d, m, e, asid, va, eq, Or.inl hu⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, z, rg, d, m, e, asid, va, eq, Or.inr (Or.inl htc)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, z, rg, d, m, e, asid, va, eq, Or.inr (Or.inr hm)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, m, asid, va, eq, Or.inl hm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, m, asid, va, eq, Or.inr hu⟩)))
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold DecArmQHK
    iterate 14
      right
    exact hep

set_option maxHeartbeats 2000000 in
/-- Every covered AArch64 decode preserves the reserved word on every returned HighVSpace cap. -/
theorem syscall.decode_invocation.armQH_hi {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (Hv : HvPt st Pt OS s) (Cp : PtHG H Pt)
    (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (Hy : ArmDecHyps st H Pt hPl.ipa s cap) (a : A) (hc : DecArmQH cap lbl)
    (hIq : ∀ i, cap = .IrqHandler i →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → i.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      HiCap511 st OS s → HiCap511 st OS s' ⦄ := by
  rcases splitHighArms hc with hd | (hk | hp) | hh | hw
  · exact syscall.decode_invocation.armDel_hi hA hPl I W hPI D P B Y hcap hks Hy a hd hIq hSC
      len blk call don fp buf
  · exact syscall.decode_invocation.armKQ2_hi hA I Hv D P B Y hcap hks a hk len blk call don fp buf
  · exact syscall.decode_invocation.armKK3_hi hA I Hv D P B Y hcap hks Hy.mcp Hy.cs a (Or.inr hp)
      len blk call don fp buf
  · exact syscall.decode_invocation.armQHK_hi hA hM I Hv D P B Y hcap hks a hh len blk call don fp buf
  · exact syscall.decode_invocation.armVs_hi hA hPl I D P B Y Hy W Cp hcap a hw len blk call don fp buf

end Fl4ProofsA64.P1.W7.R.ST
