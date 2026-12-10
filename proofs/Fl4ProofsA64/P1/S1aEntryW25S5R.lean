/-
P1 (aarch64, A64-P1 Wave-25 slot 5, part 5): **the `Send` / `NBSend` entries `.entR2`** — `.entR` (S1aEntryR) with the per-run premise `SnPreR2` (S1aEntryW25S5Top) in place of `SnPreR`.
Only the families that gain: `sendC` (CNode `Copy` / `Mint`), `sendC3` (also `Move` / `Mutate` / `Rotate`, which take the `SnRun` disjunct), `sendG2` (`SetTLSBase`, `SetFlags` and the `Domain` cap arm; the other arms of the gate take `SnRun`).
Each `.entR2` is `.entN` after `SnPreR2.toG`; `SnPreR.toR2` shows its premise is strictly weaker than the `.entR` one. The `SysCall` shape keeps `.entR`.
All other premises are those of `.entR`. Named premises: [P] `P0.ArchTotal`. No new [S]/[J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW25S5Top
import Fl4ProofsA64.P1.S1aEntryR

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

section entR2
variable {number : Std.I64} {blk : Bool}

local notation "SnN" G:max X:max => fun s c => SnDecMinX' st G X H Ac s c

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendC.entR2 (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR2 st ar (SnN SnArmC XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC.entN hA a hnum D Pz
    (SnPreR2.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendC3.entR2 (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR2 st ar (SnN SnArmC3 XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC3.entN hA a hnum D Pz
    (SnPreR2.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendG2.entR2 (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR2 st ar (SnN SnArmG2 XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendG2.entN hA a hnum D Pz
    (SnPreR2.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

end entR2

end Fl4ProofsA64.P1.W7.R.ST
