import Fl4ProofsA64.P1.S1aActXferV

/-!
P1 (aarch64, A64-P1 Wave-29 slot 3): **`XferCall`, the facts of one `do_ipc_transfer` call**, for the per-call (`XferOKA`-free)
`…schedAct` / `…P` lemmas of `send_ipc`, `receive_from_sender`, `do_reply_transfer`, `handle_fault`, `reply_error`.

* **`XferCall st H Cs Ac s s'`**: exactly what `XferOKA`'s conclusion gives its consumers (`send_ipc.rcvAP`, `receive_from_sender.ipcPX`),
  as a record over the one call `s → s'`: the scheduler words and the TCB fields from 3328 (but `FAULT_W1`, 3392) kept, the reply
  objects' `TCB` words and `ksb` kept, `BoundInv` / `XInv` / `SCsOK` / `SgOK` at `s'`, and the queue invariant of *any* `Q R` (and
  any excluded set `X`) at `s` carried to `s'`.
* **`ipc.do_ipc_transfer.xferCall`** (Phase 1, after the `XJX` fields `csc` / `q`): `do_ipc_transfer.xjV`'s premises give `XferCall`.

Named premises: none beyond `xjV`'s. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- **The facts of one `do_ipc_transfer` call** (module docstring). -/
structure XferCall (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Ac : Set U64) (s s' : S) : Prop where
  act : L.actionW s' = L.actionW s
  cur : L.curW s' = L.curW s
  idle : L.idleW s' = L.idleW s
  csc : L.cscW s' = L.cscW s
  ksb : L.ksb s' = L.ksb s
  /-- Every TCB field from 3328 but `FAULT_W1` (3392), for every thread (not only the sender). -/
  fr : ∀ y ∈ H.tcbs, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3392 →
    L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K)
  /-- The reply objects' `TCB` words. -/
  rp : ∀ r ∈ H.replies, L.mem s' (rTcbA r) = L.mem s (rTcbA r)
  bnd : BoundInv st H.tcbs Ac s'
  xin : XInv st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s'
  scs : SCsOK st H.tcbs H.omega H.frame H.scs H.scBits Ac s'
  sg : SgOK st H.omega H.frame s'
  /-- The queue invariant of the *same* `Q R` (any excluded set `X`) carries over the call. -/
  q : ∀ (X : Set U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
    SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R → SchedQueuesInvX st H.tcbs Cs H.omega H X s' Q R

end Fl4ProofsA64.P1.W7.R.ST
