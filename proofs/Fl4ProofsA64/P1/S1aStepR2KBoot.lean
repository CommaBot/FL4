/-
P1 (aarch64, A64-S1A gen 41): the entry of `s1aStepR2K` at boot.

At the pre-user boot state and at the user boot state with a kernel table, R2, the separation and the kernel-table
column `S1aHiK` hold together, for any platform levels `KLv`: there is no HighVSpace cap, and the boot kernel table
holds no table descriptor (its level-1 typing and its closure in `{KTb}` contradict any descriptor).

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aStepR2K
import Fl4ProofsA64.P1.S1aStepR2Boot

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace BootWit

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **At the pre-user boot state** the entry of `s1aStepR2K` holds. -/
theorem w0_s1aStepEntryK {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
    (Lv Re bits KLv : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64,
      S1aR2 bst (bootH kb ib nc) (bootOS kb ib nc) ∅ Pp ∅ ∅ ∅ ∅ Lv Re bits n (bootS kb ib nc r now mt) ∧
      S1aKtUt bst (bootOS kb ib nc) ∅ (bootS kb ib nc r now mt) ∧
      S1aHiK bst (bootOS kb ib nc) ∅ KLv (bootS kb ib nc r now mt) := by
  obtain ⟨Pp, _, R, sep⟩ := w0_s1aStepEntry P Lv Re bits n (r := r) (now := now) (mt := mt)
  refine ⟨Pp, R, sep, fun t ht => ht.elim, fun y hy root m a c => ?_⟩
  have held : root ∈ HvRt bst (bootOS kb ib nc) (bootS kb ib nc r now mt) := ⟨y, hy, m, a, c⟩
  rw [← R.highRoots] at held
  exact held.elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **At the user boot state with a kernel table** the entry of `s1aStepR2K` holds. -/
theorem w1K_s1aStepEntryK_pp {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
    (Re bits KLv : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64, Pp = PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw) ∧
      S1aR2 bst (KtH (w1H kb ib nc) {bwv KTb}) (w1OS kb ib nc) (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits n (w1S kb ib nc r now mt sl uw) ∧
      S1aKtUt bst (w1OS kb ib nc) {bwv KTb} (w1S kb ib nc r now mt sl uw) ∧
      S1aHiK bst (w1OS kb ib nc) {bwv KTb} KLv (w1S kb ib nc r now mt sl uw) := by
  obtain ⟨Pp, hPp, W, R, sep⟩ := w1K_s1aStepEntry_pp P Re bits n (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  refine ⟨Pp, hPp, R, sep, fun t ht _ o ho al e => ?_, fun y hy root m a c => ?_⟩
  · have same : t = bwv KTb := ht
    subst same
    have level : Function.update w1Lv (bwv KTb) 1 (bwv KTb) = 1 := by simp
    have desc := W.ty.1.desc _ (Set.mem_insert _ _) (by omega) o ho al e
    have closed : _ = bwv KTb := R.kernelClosed _ ht (by omega) o ho al e
    rw [closed] at desc
    exact absurd desc.2 (by omega)
  · have held : root ∈ HvRt bst (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) := ⟨y, hy, m, a, c⟩
    rw [← R.highRoots] at held
    exact held.elim

/-- `w1K_s1aStepEntryK_pp` without the value of the pool pages. -/
theorem w1K_s1aStepEntryK {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
    (Re bits KLv : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64,
      S1aR2 bst (KtH (w1H kb ib nc) {bwv KTb}) (w1OS kb ib nc) (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits n (w1S kb ib nc r now mt sl uw) ∧
      S1aKtUt bst (w1OS kb ib nc) {bwv KTb} (w1S kb ib nc r now mt sl uw) ∧
      S1aHiK bst (w1OS kb ib nc) {bwv KTb} KLv (w1S kb ib nc r now mt sl uw) := by
  obtain ⟨Pp, -, h⟩ := w1K_s1aStepEntryK_pp (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P Re bits KLv n
  exact ⟨Pp, h⟩

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
