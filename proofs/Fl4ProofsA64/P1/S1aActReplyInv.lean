import Fl4ProofsA64.P1.S1aActReplyArm
import Fl4ProofsA64.P1.S1aActCall
import Fl4ProofsA64.P1.S1aActRecvD

/-!
P1 (aarch64, W30 slot 2): **the decode hook of `handle_invocation` on a Reply cap** (`ReplyRecv`'s first phase: `call = false`,
`blocking = false`, `can_donate = true`, `first_phase = true`).

* **`ReplyArm`**: the lookups give a Reply cap.
* **`InvDec.ofReply`**: S1aActInv's `InvDec` with the arm's `SchedAct` from `syscall.decode_invocation.reply.pcr`, the chain decode (`KDec`) from
  the entry's hook `hKD`, and `r ≠ Err Preempted` from the arm's answer `Ok`.

Named premises: [P] `P0.ArchTotal`; **[S] `TlcHook`** (S1aActReplyArm). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

variable (st) in
/-- **The Reply arm**: the lookups give a Reply cap. -/
def ReplyArm (s : S) (cptr : U64) : Prop :=
  ∃ r1 p g buf info e', cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.Reply p g) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e')

set_option maxHeartbeats 8000000 in
/-- **The decode hook on a Reply cap, the `ReplyRecv` first-phase shape** (module docstring). -/
theorem InvDec.ofReply (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hKD : KDc Ub s a cptr false false true true) (hLk : LkDec st H Cs OS U Ac s cptr) (hs : SchedAct st s)
    (hTL : TlcHook st ar H Cs Ac) (harm : ReplyArm st s cptr) : ID Ub s a cptr false false true true := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hLk r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', p, g, buf', info', e', hlk, hcap, hi, hb, he⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  refine WP.spec_mono (WP.spec_and (hKD r1 _ buf info e length er ec ei eb er2)
    (syscall.decode_invocation.reply.pcr hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks a info.label length false false true true
      buf hs hTL)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hk, hr, hsa, -⟩ := h
  exact ⟨hk, hsa, by rw [hr]; simp, fun h => absurd h (by simp)⟩

end Fl4ProofsA64.P1.W7.R.ST
