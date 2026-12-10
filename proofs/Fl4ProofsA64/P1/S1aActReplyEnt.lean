import Fl4ProofsA64.P1.S1aActReplyInv

/-!
P1 (aarch64, W30 slot 2): **the `ReplyRecv` body keeps `SchedAct`, on a Reply cap.**

* **`RrSA`**: the per-run facts `handle_recv.sndr` needs after the invocation: at the state after `after_invocation` (`b = true`) the user words
  (`UserOK`, they depend on the kernel base only) and the receive arms (`RecvA`).
* **`syscall.replyRecvBody.schedAct`**: `handle_invocation` (the Reply arm by `InvDec.ofReply`, `syscall.handle_invocation.schedAct`), then
  `after_invocation` (the answer is `Ok`, so it returns `true` and changes nothing), then `handle_recv` (`syscall.handle_recv.sndr`), as
  `syscall.replyRecvBody.chainD` composes the chain.

Named premises: [P] `P0.ArchTotal`; **[S] `TlcHook`**; the per-run facts `RrDec`, `RrRun` (S1aEntrySysReplyRecvA) and `RrSA`. New file only.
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

variable (st ar) in
/-- **The receive-phase facts after the invocation** (module docstring). -/
def RrSA (H : Heap) (U : Set U64) (s : S) (a : A) (cptr : U64) : Prop :=
  syscall.handle_invocation st ar s a false false true true cptr ⦃ r s1 a1 =>
    syscall.after_invocation st ar s1 a1 r ⦃ b s2 a2 =>
      b = true → UserOK st H.tcbs Cs H.omega H U s2 ∧ RecvA st s2 ⦄ ⦄

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv` body on a Reply cap keeps `SchedAct`** (module docstring). -/
theorem syscall.replyRecvBody.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (blk rep : Bool)
    (D : CD Ub s) (hs : SchedAct st s) (hTL : TlcHook st ar H Cs Ac)
    (hKD : KDc Ub s a cptr false false true true) (hDec : RrDec st H Cs OS U Ac s cptr)
    (hpre : RrRun st ar H Cs OS Ac extra slot blk rep s a cptr) (hsa : RrSA st ar (Cs := Cs) H U s a cptr) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a false false true true cptr
      let (b, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      if b then syscall.handle_recv st ar s2 a2 blk rep else ok (s2, a2)) ⦃ s' _ => SchedAct st s' ⦄ := by
  have hdec : ID Ub s a cptr false false true true := InvDec.ofReply hA D hKD hDec hs hTL
  refine WP.spec_bind (WP.spec_and (WP.spec_and (syscall.handle_invocation.reply.chainD hA a cptr D hDec)
    (syscall.handle_invocation.schedAct a cptr false false true true D (fun h => absurd h (by simp)) hs hdec))
    (WP.spec_and hpre hsa)) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨Ub1, hs1, D1⟩, hrOk, hsa1⟩, ⟨Pz1, hmc, hq⟩, hsq⟩
  obtain rfl := hrOk
  change (do
      let (b, s2, a2) ← syscall.after_invocation st ar s1 a1 (core.result.Result.Ok ())
      if b then syscall.handle_recv st ar s2 a2 blk rep else ok (s2, a2)) ⦃ s' _ => SchedAct st s' ⦄
  have e : syscall.after_invocation st ar s1 a1 (core.result.Result.Ok ()) = ok (true, s1, a1) := rfl
  simp only [WP.uncurry'_pair] at hq hsq
  rw [e] at hq hsq
  have hq' := (WP.spec_ok _).1 hq
  have hsq' := (WP.spec_ok _).1 hsq
  rw [e]
  simp only [bind_ok, ite_true, if_true, ↓reduceIte, Aeneas.Std.bind_ok]
  obtain ⟨Pz2, hc, hrun, h3, hRV, hvm, -⟩ := hq'.1 rfl
  obtain ⟨hU2, hRS⟩ := hsq' rfl
  exact WP.spec_mono (syscall.handle_recv.sndr hA a1 blk rep D1 Pz2 hU2 hsa1 hc hrun h3 hRV hvm hRS) fun r h => h.1

end Fl4ProofsA64.P1.W7.R.ST
