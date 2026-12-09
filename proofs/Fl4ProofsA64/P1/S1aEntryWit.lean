/-
P1 (aarch64, A64-P1 entry composition, E4): **the chain with `DelIn` at the boot witness `w1`, and a concrete run through it**.

* **`w1_s1aChainD`**: `S1aChainD` at `BootW1`'s `w1` (E1's `w1_s1aChain` with `w1_delIn`, `K := S2Q`, `Ty := VsTyR ∧ S2TyR`), the start state of the entry chain.
* **`w1_update_timestamp_chainD`**: the first stage of every entry, `update_timestamp`, runs from `w1` (the `⦃ ⦄` form says it returns) and ends in a chain
  state with `DelIn`: the stage composition is not vacuous at a concrete state.
Named premises: [P] `P0.ArchTotal`, `ArchPlat`, `BootLay1`, `BootCanon` (as `w1_delIn`). No [J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryTop

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option maxHeartbeats 8000000 in
/-- **The chain with `DelIn` at `w1`** (module docstring). -/
theorem w1_s1aChainD {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (Q : BootCanon kb ib nc)
    (Re bits KLv : U64 → Nat) (n : U64) :
    S1aChainD bst ar (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ w1Ub w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv Re bits KLv n
      ib.val (ib.val + nc * 8192) (w1H kb ib nc).scs S2Q
      (fun q => VsTyR bst kb (PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) ∅ w1Tb w1Lv q ∧
        S2TyR bst hPl.ipa (PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) ∅ ∅ Re bits q)
      (w1S kb ib nc r now mt sl uw) :=
  { ch := w1_s1aChain P hA Q Re bits KLv n
    I := w1_delIn P hA hPl Q Re bits }

set_option maxHeartbeats 8000000 in
/-- **`update_timestamp` runs from `w1` into a chain state with `DelIn`.** -/
theorem w1_update_timestamp_chainD {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Q : BootCanon kb ib nc) (Re bits KLv : U64 → Nat) (n : U64) (a : A) :
    sched.update_timestamp bst ar (w1S kb ib nc r now mt sl uw) a ⦃ s' _ => ∃ Ub', Ub' ⊆ w1Ub ∧
      S1aChainD bst ar (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ w1Ub Ub' w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv Re bits KLv n
        ib.val (ib.val + nc * 8192) (w1H kb ib nc).scs S2Q
        (fun q => VsTyR bst kb (PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) ∅ w1Tb w1Lv q ∧
          S2TyR bst hPl.ipa (PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) ∅ ∅ Re bits q) s' ⦄ :=
  sched.update_timestamp.chainD hA a (w1_s1aChainD P hA hPl Q Re bits KLv n)

end

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
