/-
P1 (aarch64): the S1a step's two entry witnesses hold together at boot (A64-S1A gen 41).

`s1aStepR2` takes R2 and the deletion typing `HiDelTy` at the same witnesses, whose pool set must lie in the
footprint. The boot R2 theorems name every address as a possible pool, so R2 is first restated at the active pool
set (`S1aR2.activePools`); both witnesses then exist at `w0` and at the kernel-table variant of `w1`.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aStepR2
import Fl4ProofsA64.P1.S1aVsUnmB

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S}

theorem PoolSet.idem : PoolSet st (PoolSet st Pp s) s = PoolSet st Pp s :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩

theorem ActiveAsidRoot.activePools : ActiveAsidRoot st (PoolSet st Pp s) s = ActiveAsidRoot st Pp s := by
  funext asid raw
  unfold ActiveAsidRoot
  rw [PoolSet.idem]

theorem S1aPath.activePools {tag asid t : U64} {shift vaBase : Nat} :
    S1aPath st (PoolSet st Pp s) n s tag asid shift vaBase t ↔ S1aPath st Pp n s tag asid shift vaBase t := by
  constructor <;> intro h <;> induction h with
  | native root tag => exact .native (by simpa only [ActiveAsidRoot.activePools] using root) tag
  | high root tag edge => exact .high (by simpa only [ActiveAsidRoot.activePools] using root) tag edge
  | stage2 root tag => exact .stage2 (by simpa only [ActiveAsidRoot.activePools] using root) tag
  | child _ deeper width aligned window edge ih => exact .child ih deeper width aligned window edge

/-- **R2 reads its pool set only through the active pools.** -/
theorem S1aR2.activePools (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    S1aR2 st H OS Pt (PoolSet st Pp s) Tb Hr Te Kt Lv Re bits n s := by
  have same : PoolSet st (PoolSet st Pp s) s = PoolSet st Pp s := PoolSet.idem
  have path {tag asid t : U64} {shift vaBase : Nat}
      (p : S1aPath st (PoolSet st Pp s) n s tag asid shift vaBase t) : S1aPath st Pp n s tag asid shift vaBase t :=
    S1aPath.activePools.mp p
  refine { h with core := ?_, place := ?_, poolCaps := ?_, paths := ?_ }
  · refine { h.core with lookup := ?_, walk := ?_, root := ?_, stage1 := ?_, stage2 := ?_ }
    · exact { h.core.lookup with
        bk1 := by rw [same]; exact h.core.lookup.bk1
        bk2 := by rw [same]; exact h.core.lookup.bk2
        vh := by rw [same]; exact h.core.lookup.vh }
    · unfold PtFndAll
      rw [same]
      exact h.core.walk
    · exact ⟨by rw [ActiveAsidRoot.activePools]; exact h.core.root.backed, h.core.root.agree⟩
    · rw [same]
      exact h.core.stage1
    · rw [same]
      exact h.core.stage2
  · rw [same]
    exact h.place
  · refine { h.poolCaps with present := fun i hi p entry nonzero => ?_, noZero := ?_ }
    · obtain ⟨member, rest⟩ := h.poolCaps.present i hi p entry nonzero
      have bounds := AtOff.v i
      exact ⟨⟨member, AtOff i, bounds.1, bounds.2.1, bounds.2.2, entry, nonzero⟩, rest⟩
    · rw [ActiveAsidRoot.activePools]
      exact h.poolCaps.noZero
  · exact ⟨fun _ _ _ _ _ p => h.paths.tables _ _ _ _ _ (path p),
      fun _ _ _ _ _ p => h.paths.children _ _ _ _ _ (path p),
      fun _ _ _ _ _ p => h.paths.leaves _ _ _ _ _ (path p)⟩

namespace BootWit

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **At the pre-user boot state** both witnesses of `s1aStepR2` exist, with the separation. -/
theorem w0_s1aStepEntry {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
    (Lv Re bits : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64,
      HiDelTy bst ∅ (bootOS kb ib nc) Pp ∅ ∅ ∅ Lv Re bits n (bootS kb ib nc r now mt) ∧
      S1aR2 bst (bootH kb ib nc) (bootOS kb ib nc) ∅ Pp ∅ ∅ ∅ ∅ Lv Re bits n (bootS kb ib nc r now mt) ∧
      S1aKtUt bst (bootOS kb ib nc) ∅ (bootS kb ib nc r now mt) := by
  obtain ⟨R, sep⟩ := w0_s1aR2 P Lv Re bits n (r := r) (now := now) (mt := mt)
  have A := R.activePools
  have sub := R.place.pools
  have high : HvRt bst (bootOS kb ib nc) (bootS kb ib nc r now mt) = ∅ := A.highRoots.symm
  refine ⟨_, ⟨sub, Set.empty_subset _, ?_, ?_, ?_, high.subset, ?_, ?_⟩, A, sep⟩
  · rintro q ⟨p, hp, -⟩
    exact hp.elim
  · exact ⟨Set.empty_subset _, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ _ _ _ h => h.elim,
      fun _ h => h.elim⟩
  · exact ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h.elim⟩
  · exact ⟨R.core.stage1.tbl, R.core.stage1.pool, fun _ h => h.elim⟩
  · exact ⟨R.core.stage2.tag, R.core.stage2.hi, fun _ h => h.elim⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **At the user boot state with a kernel table** both witnesses of `s1aStepR2` exist, with the separation. -/
theorem w1K_s1aStepEntry_pp {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
    (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64, Pp = PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw) ∧
      HiDelTy bst (w1Pt ∪ {bwv KTb}) (w1OS kb ib nc) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        (Function.update w1Lv (bwv KTb) 1) Re bits n (w1S kb ib nc r now mt sl uw) ∧
      S1aR2 bst (KtH (w1H kb ib nc) {bwv KTb}) (w1OS kb ib nc) (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits n (w1S kb ib nc r now mt sl uw) ∧
      S1aKtUt bst (w1OS kb ib nc) {bwv KTb} (w1S kb ib nc r now mt sl uw) := by
  obtain ⟨R, sep⟩ := w1K_s1aR2 P Re bits n (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  have A := R.activePools
  have sub := R.place.pools
  have typed := w1K_vs P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  have high : HvRt bst (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) = ∅ := A.highRoots.symm
  refine ⟨_, rfl, ⟨sub, typed.2, ?_, ?_, ?_, high.subset, typed.1, ?_⟩, A, sep⟩
  · rintro q ⟨p, hp, -⟩
    exact hp.elim
  · exact ⟨Set.empty_subset _, fun _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim,
      fun _ h => h.elim⟩
  · exact ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h.elim⟩
  · exact ⟨R.core.stage2.tag, R.core.stage2.hi, fun _ h => h.elim⟩

/-- `w1K_s1aStepEntry_pp` without the value of the pool pages. -/
theorem w1K_s1aStepEntry {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
    (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64,
      HiDelTy bst (w1Pt ∪ {bwv KTb}) (w1OS kb ib nc) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        (Function.update w1Lv (bwv KTb) 1) Re bits n (w1S kb ib nc r now mt sl uw) ∧
      S1aR2 bst (KtH (w1H kb ib nc) {bwv KTb}) (w1OS kb ib nc) (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits n (w1S kb ib nc r now mt sl uw) ∧
      S1aKtUt bst (w1OS kb ib nc) {bwv KTb} (w1S kb ib nc r now mt sl uw) := by
  obtain ⟨Pp, -, h⟩ := w1K_s1aStepEntry_pp (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P Re bits n
  exact ⟨Pp, h⟩

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
