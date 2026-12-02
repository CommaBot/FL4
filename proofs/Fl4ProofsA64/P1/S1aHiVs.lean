/-
P1 (aarch64, A64-S1A gen 41): preserve HiCap511 on the VSpace decode arms
from the concrete entry-511 memory frame and the existing cap-source post.
-/
import Fl4ProofsA64.P1.S1aHiMap
import Fl4ProofsA64.P1.S1aHiTca
import Fl4ProofsA64.P1.S1aHiUnm

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {s : S}
  {Cs OS Vc Ub Pt Pp Tb Hr Te Ac U : Set U64} {Lv Re bits : U64 → Nat} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- The DecArmQH cases that can write a VSpace descriptor. -/
def DecArmQHV (cap : capability.Cap) (lbl : U64) : Prop :=
  (∃ p sz rg d m e a v, cap = .Frame p sz rg d m e a v ∧
    (lbl = fl4_abi.label.ARMPageUnmap ∨ lbl = fl4_abi.label.ARMPageTestAndClearAccessed ∨
      lbl = fl4_abi.label.ARMPageMap)) ∨
  (∃ p m a v, cap = .PageTable p m a v ∧ (lbl = fl4_abi.label.ARMPageTableMap ∨
    lbl = fl4_abi.label.ARMPageTableUnmap))

set_option hygiene false in
local macro "enterVs" : tactic => `(tactic| (
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  try dsimp only))

set_option hygiene false in
local macro "enterFrame" : tactic => `(tactic| (
  enterVs
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok, cur_thread_ok]))

set_option maxHeartbeats 4000000 in
theorem syscall.decode_invocation.armVs_hi (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt hPl.ipa s cap)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (Cp : PtHG H Pt)
    (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl : U64} (hc : DecArmQHV cap lbl)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      HiCap511 st OS s → HiCap511 st OS s' ⦄ := by
  have old : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
    rcases hc with ⟨p, sz, rg, d, m, e, asid, va, rfl, hl | hl | hl⟩ | ⟨p, m, asid, va, rfl, hl | hl⟩
    · cases e
      · exact syscall.decode_invocation.pgUnmap_armQIAt hA I D P B Y Hy hcap a hl len blk call don fp buf
      · exact syscall.decode_invocation.pgUnmapE_armQIAt hA hPl I D P B Y Hy.vs hcap a hl len blk call don fp buf
    · exact syscall.decode_invocation.tca_armQIAt hA I D P B Y Hy a hl len blk call don fp buf
    · exact syscall.decode_invocation.pgMapS_armQIAt hA hPl I D P B Y Hy hcap a hl len blk call don fp buf
    · exact syscall.decode_invocation.ptMapS_armQIAt hA hPl I D P B Y Hy hcap a hl len blk call don fp buf
    · exact syscall.decode_invocation.ptUnmapS_armQIAt hA hPl I D P B Y Hy Hy.vs hcap a hl len blk call don fp buf
  have keep : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      HrW st (HvRt st OS s) s s' ⦄ := by
    rcases hc with ⟨p, sz, rg, d, m, e, asid, va, rfl, rfl | rfl | rfl⟩ | ⟨p, m, asid, va, rfl, rfl | rfl⟩
    · enterVs
      exact WP.spec_mono (vspace.decode_frame.unmapHr hA I D W P.src a len buf call p sz rg d m e asid va)
        fun _ keep R hR => keep R (W.roots hR)
    · have h1 : fl4_abi.label.ARMPageTestAndClearAccessed ≠ fl4_abi.label.ARMPageMap := lbl_ne_of_val
        (by simp [fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageMap])
      have h2 : fl4_abi.label.ARMPageTestAndClearAccessed ≠ fl4_abi.label.ARMPageUnmap := lbl_ne_of_val
        (by simp [fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageUnmap])
      have h3 : fl4_abi.label.ARMPageTestAndClearAccessed ≠ fl4_abi.label.ARMPageGetAddress := lbl_ne_of_val
        (by simp [fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageGetAddress])
      enterFrame
      simp only [h1, h2, h3, vspace.is_cache_label.tca, bind_ok, Bool.false_eq_true, ↓reduceIte, ite_true]
      exact WP.spec_mono (vspace.decode_test_and_clear_accessed.keepHr hA W I D a ⟨p, sz, rg, d, m, e, asid, va⟩ call)
        fun _ keep R hR => keep R (W.roots hR)
    · enterFrame
      simp only [ite_true]
      exact WP.spec_mono (vspace.decode_page_map.keepHr hA W I D P.src a len buf ⟨p, sz, rg, d, m, e, asid, va⟩)
        fun _ keep R hR => keep R (W.roots hR)
    · enterVs
      exact WP.spec_mono (vspace.decode_page_table.mapHr W I D P.src a len buf p asid va m)
        fun _ keep R hR => keep R (W.roots hR)
    · enterVs
      exact vspace.decode_page_table.unmapHv hA I D W B P.src (okinj ((capA_eq s slot).symm.trans hcap))
        Cp (Hy.ptCap p m asid va rfl).1 a len buf
  exact WP.spec_mono (WP.spec_and old keep) fun _ d Hi =>
    HiCap511.ofRt (d.1.1.hiCapP Hi) fun R hR => by rw [d.2 R hR]

end Fl4ProofsA64.P1.W7.R.ST
