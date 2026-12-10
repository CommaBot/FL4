/-
P1 (aarch64, A64-P1 Wave-19 slot 4, root-current witness, part 2): **`S1aChainD` at the root-current state `S2`** (prefix `s2ch_`).

A64-P3's `witS` / `S2` (`P3/A64WitStA`) is `w1` with the current thread the root TCB (`curW2`), the scheduler action 0 (`actW2`), the current SC the root SC
(`cscW2`) and the root TCB's `x0`–`x6` a message (`WitMsg`; `WitMsg.copy` is a CNode Copy on the root CNode cap). This file shows the A64-P1 chain
invariant with `DelIn` holds there:
* **`s2_s1aChainD`**: `S1aChainD` at `witSc c0 …` over `w1`'s heap, slots, pools and tables (`w1_s1aChainD`'s parameters), from `w1_s1aChainD` and the nine
  words' `DFB` footprint (`S1aEntryW19S2Fp`: `ArmTPost.ofDFB`, `s2_dfb_lv`, `s2_sys`, `s2_blk`).
* **`s2_root_current`**: the root-current facts (`curW2`, `actW2`, `cscW2`), re-exported.

This is a **chain-state witness** (`S1aChainD` holds at a concrete state whose current thread is the root TCB), not yet a non-vacuous witness of an entry theorem:
`SnDecC` (`DecPre` at `S2`), `SnRun` and `BudgetSuff` remain (W20). `S2`'s registers are the message of `c0` for any `c0`.

Named premises: [P] `P0.ArchTotal`, `ArchPlat` (as `w1_s1aChainD`). No [J]/[S]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW19S2Fp
import Fl4ProofsA64.P1.S1aEntryWitSlotTyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

/-- **The chain with `DelIn` at the root-current state `S2`** (module docstring). -/
theorem s2_s1aChainD {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Re bits KLv : U64 → Nat) (n : U64) :
    ∃ Ub', Ub' ⊆ w1Ub ∧
      S1aChainD bst ar (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub' w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv Re bits KLv n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (w1H KB IB 1).scs S2Q
        (fun q => VsTyR bst KB (PoolSet bst Set.univ (w1S KB IB 1 r now mt sl uw)) ∅ w1Tb w1Lv q ∧
          S2TyR bst hPl.ipa (PoolSet bst Set.univ (w1S KB IB 1 r now mt sl uw)) ∅ ∅ Re bits q)
        (witSc c0 r now mt sl uw) :=
  S1aChainD.ofDFB (w1_s1aChainD (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hA hPl canon1.1 Re bits KLv n)
    (w1_sysPlace0 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 canon1.1 canon1.2.1 canon1.2.2)
    s2_dfb_lv.1 s2_sys s2_bxi.blk

/-- **`S2` is root-current**: the current thread is the root TCB, the scheduler action is 0, the current SC is the root SC. -/
theorem s2_root_current : bL.curW (witSc c0 r now mt sl uw) = bwv RTb ∧ bL.actionW (witSc c0 r now mt sl uw) = 0#u64 ∧
    bL.cscW (witSc c0 r now mt sl uw) = bwv SCb :=
  ⟨curW2, actW2, cscW2⟩

end

end Fl4ProofsA64.P3.Wit
