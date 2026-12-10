import Fl4ProofsA64.P1.S1aEntryFastDecA
import Fl4ProofsA64.P1.S1aActExit

/-!
P1 (aarch64, Wave 32 slot 1): **the `fast = true` entry reaches `S1aExitState` wherever the `fast = false` entry does.**

`syscall.syscall … true` differs from `… false` only in the two fast-path hit routes (`fastpath.reply_recv` of `SysReplyRecv`, `fastpath.fault`
of `unknown_syscall_fault`; S1aEntryFastDecA), and `syscall.syscall.fast_of_general` carries **any** postcondition of the general run over to the fast run
under the per-run facts `FastPre`. **`syscall.syscall.fast.exit`** is that theorem at `S1aExitState`: so every `.exit` (`sys` families, `sysExhausted`,
`sysTrap`, …) gives its `fast = true` form.

Premises: [P] `P0.StoreTotal`, `P0.ArchTotal`, `StoreExt`; the per-run `FastPre` (S1aEntryFastDecA: `RRPreAt`, `UsfPre`, `HusPre`, each nested under the
run's own prefix). **[V?]** `FastPre` is witnessed at no concrete state. No new [S] / [J] / [W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq U Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`syscall … true` ends in an exit state wherever `syscall … false` does** (module docstring). -/
theorem syscall.syscall.fast.exit (hS : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hX : StoreExt st)
    {s : S} {a : A} {number : Std.I64} (hP : FastPre (L := L) ar s a number)
    (hgen : syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄) :
    syscall.syscall st ar s a number true ⦃ _ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ :=
  syscall.syscall.fast_of_general ar hS hA hX hP hgen

end Fl4ProofsA64.P1.W7.R.ST
