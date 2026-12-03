/-
P1 (aarch64, A64-S1A gen 41): the kernel-table column through ASIDPool Assign and MakePool (Gate-2 table, D3 C).

* Assign: the one table write is a pool entry (`tag < 3`, never a descriptor), so every descriptor of a footprint word
  is kept (`S1aAssignWrite.edgeKept`); the HighVSpace roots are unchanged (`S1aAssignWrite.highSet`).
* MakePool: every footprint word is kept, in the zeroed pool or the new ASID-table word (`PoolPost.vs`, `zr`); the
  surviving capabilities are old or Untyped (`makePoolEndR2`'s slot clause).

Named premises: none. New theorems only.
-/
import Fl4ProofsA64.P1.S1aKtVsArms

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S}
  {A : Type _} {ar : machine.Arch A} {Cs Vc Ub U Ac Rp Nt : Set U64} {ia ie : Nat}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot pool base : U64}

/-- **ASIDPool Assign keeps the column.** -/
theorem syscall.decode_invocation.assign_kt
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pool base) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (src : obj.Slot.cap st slot s = ok (.AsidPool pool base))
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign len slot
      (.AsidPool pool base) blk call don fp buf extra ⦃ _ q _ => S1aHiKeep st OS OS Kt s q ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_mono (vspace.decode.assignExactWrite h vr D P src a len buf call) ?_
  rintro ⟨_, q, _⟩ (reject | ⟨x, root, tag, asid, index, off, ev⟩)
  · change q = s at reject
    subst q
    exact ⟨EdgeKeepOn.refl _ _, fun y hy R m a c => ⟨y, hy, m, a, c⟩⟩
  · refine ⟨EdgeKeepOn.ofKept fun b hb e => ev.edgeKept h P.heap (h.ktHdrW hb) e, fun y hy R m a c => ?_⟩
    rw [ev.highSet]
    exact ⟨y, hy, m, a, c⟩

/-- **MakePool keeps the column.** -/
theorem syscall.decode_invocation.makePool_kt
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (covered : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (hks : HeapKsOff H (L.ksb s))
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) {lbl : U64} (label : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ _ q _ =>
      (q = s) ∨ ∃ (p sb : U64), S1aHiKeep st OS (OffR p.val (p.val + 2 ^ sb.val) OS) Kt s q ⦄ := by
  refine WP.spec_mono (syscall.decode_invocation.makePoolEndR2 D P B Y vr covered hks h sep a label len blk call don fp
    buf) ?_
  rintro ⟨_, q, _⟩ (⟨same, _⟩ | ⟨x, v, p, sb, fi, i, base, Pt', Pp', Tb', Te', hx, source, size, childless, post,
    others, _⟩)
  · exact Or.inl same
  refine Or.inr ⟨p, sb, EdgeKeepOn.ofKept fun b hb e => ?_, fun y hy R m a c => ?_⟩
  · have loc := h.ktHdrW hb
    rcases post.vs Vc Ub Pt vr b (Or.inl loc) with kept | ⟨lo, hi⟩ | table
    · exact kept
    · rw [post.zr b (vr.al b (Or.inl loc)) lo hi] at e
      exact absurd e (by decide)
    · exact (ptKs b loc (by rw [table]; exact asW_at (L.ksb s) i)).elim
  · have ne : y ≠ v := by
      rintro rfl
      rw [post.capV] at c
      cases c
    rcases others y hy ne with old | ⟨_, _, _, _, ut⟩
    · rw [old] at c
      exact ⟨y, hy.1, m, a, c⟩
    · rw [ut] at c
      cases c

end Fl4ProofsA64.P1.W7.R.ST
