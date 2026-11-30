/-
P1 (aarch64, A64-S1A gen 5): **R1's `UserOffFr` wired into S1a's `UbA.nt` / `UbA.pool` inputs** (after a64 gen 139's
`SysL.userOffFr`, MdbFrUt).

S1aUbRt (gen 3) took `hF : UserOffFr st OS s` as a hypothesis in two places. a64 gen 139 proves it at every `SysL`
state (`SysL.userOffFr`, from `FrUtOrd`, itself from `UtInvA.drange` / `.anc`), so both drop it:
* **`untyped.decode.ntOffUbS`**: `UbA.nt` (`NtOffU H Ub`) across `untyped::decode` from `SysL`, `UbFr` and aligned
  `Ub` alone (S1aUbRt's `ntOffUb` at `B.userOffFr`; the decode-level sibling of MdbFrUt's
  `syscall.decode_invocation.untyped_ntOffF`).
* **`SysL.offNoCh`**: MakePool's new-entry input of `PoolPost.ubPool` (`Ub` off a childless RAM untyped's region)
  from `SysL` (`userOffFr`, `UtRev`), `OSOK`, `UbFr` and the `ensure_no_children = Ok` of the source.
`UbA.pool` across retype (`untyped.decode.ubPoolT`) never needed `UserOffFr`. The MakePool decode-level top still
needs `ensure_no_children = Ok` exposed from MdbPoolA (a64-owned).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aUbRt
import Fl4ProofsA64.P1.MdbFrUt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt OS : Set U64} {ia ie : Nat}

namespace W7
namespace R
namespace ST

/-- **`Ub` is off a childless RAM untyped's region** at a `SysL` state (`UserOffFr.offNoCh` at `B.userOffFr`). -/
theorem SysL.offNoCh {T Ω Sg Ub : Set U64} {s : S} (B : SysL st H Cs OS ia ie s) (hO : OSOK T Ω Sg OS)
    (hU : UbFr st OS Ub s) (hal : ∀ b ∈ Ub, Aligned b) {u p b i : U64} (hu : u ∈ OS)
    (hc : capA st s u = .Untyped p b i false) (he : cdt.ensure_no_children st s u = ok (core.result.Result.Ok ())) :
    ∀ w ∈ Ub, ¬ (p.val ≤ w.val ∧ w.val < p.val + 2 ^ b.val) :=
  UserOffFr.offNoCh hO B.userOffFr hU hal B.sys.stz.1.2.1 hu hc he

section top
variable {A : Type _} {ar : machine.Arch A}

/-- **`untyped::decode` carries `UbA.nt`** from `SysL`, `UbFr` and aligned `Ub` (no `UserOffFr` premise). -/
theorem untyped.decode.ntOffUbS (hA : P0.ArchTotal ar) {U Ac Ub : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (hU : UbFr st OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (NtOffU H Ub → NtOffU H' Ub) ⦄ :=
  untyped.decode.ntOffUb hA D P B hcap hfm a lbl len buf B.userOffFr hU hal

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
