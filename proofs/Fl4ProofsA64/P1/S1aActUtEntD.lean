import Fl4ProofsA64.P1.S1aActEntDGen
import Fl4ProofsA64.P1.S1aActUtSched
import Fl4ProofsA64.P1.S1aActUtEnd

/-!
P1 (aarch64, Wave 34 slot 2): scratch for `UtRetHook`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st ar) in
/-- **The per-run premise of the Untyped Retype entry** [V?]. -/
def UtRetHook (H : Heap) (Cs OS Vc Uq Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (Ac : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (U : Set U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk : Bool) (Arm : S → U64 → Prop)
    (H' : Heap) (OS1 : Set U64) (q : S) (aligned nt us win : U64) : Prop :=
  ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64},
    S1aChainD st ar H Cs OS Vc Uq Ub2 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s2 → Arm s2 cptr →
    ∃ (r1 : cspace.Resolved) (p sb fi : U64) (info : msginfo.MessageInfo) (buf length dest off : U64) (a' : A)
      (lo hi : Nat) (Ac0 Ac' : Set U64) (s1 : S),
      r1.slot = slot ∧
      cspace.lookup_slot st s2 (L.curW s2) cptr = ok (core.result.Result.Ok r1) ∧
      obj.Slot.cap st r1.slot s2 = ok (.Untyped p sb fi false) ∧
      msg.msg_info st s2 (L.curW s2) = ok info ∧
      msg.lookup_ipc_buffer st s2 false (L.curW s2) = ok buf ∧
      ipc.lookup_extra_caps st s2 (L.curW s2) buf info = ok (core.result.Result.Ok extra) ∧
      (if info.length > msg.N_MSG_REGISTERS then
        if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length else ok info.length) = ok length ∧
      A64FrameMasks st s2 ∧ PoolNamed st OS s2 ∧ SlotPlaced H OS ∧ (∀ b ∈ Ub2, Aligned b) ∧
      (cdt.ensure_no_children st s2 slot = ok (.Ok ()) → fi = 0#u64) ∧
      syscall.decode_invocation st ar s2 a2 info.label length slot (.Untyped p sb fi false) blk false false false buf
        extra = ok (core.result.Result.Ok (), q, a') ∧
      S1aRtEnd st H Cs OS Vc Ub2 U Ac0 s2 ia ie slot p sb fi false extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win ∧
      nt.val = 2

end Fl4ProofsA64.P1.W7.R.ST
