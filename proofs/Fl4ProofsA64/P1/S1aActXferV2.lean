import Fl4ProofsA64.P1.S1aActXferV

/-!
P1 (aarch64, A64-P1 Wave-29 slot 3): **`do_ipc_transfer` per call: `XferPost`**, for the per-call (`XferOKA`-free) `…schedAct` / `…P`
lemmas of `send_ipc`, `receive_from_sender`, `do_reply_transfer`, `handle_fault`, `reply_error`.

* **`ipc.do_ipc_transfer.xferCall`**: `do_ipc_transfer.xjV`'s premises and the queue invariant of any `X Q R` at the start state give
  QueueIpc's `XferPost` at the end state: the queue invariant (same `X Q R`), `BoundInv` / `XInv` / `SCsOK` / `SgOK` (`XJX.blk`), the
  action / current / idle words (`XJX.act` / `.cur` / `.lv`), the TCB fields from 3328 but `FAULT_W1` (`XJX.fr`) and the reply objects'
  `TCB` words (`XJX.lv.r`, offset 0 is a `LvRO` word). The queue invariant is the W29 field `XJX.q` (MdbXferL).

Named premises: none beyond `xjV`'s. New file only. Needs `XferPost` (QueueIpc, W29 slot 4) and the fields `XJX.q` / `XJX.csc`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ac Pt : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`do_ipc_transfer` per call: `XferPost`** (QueueIpc), from `xjV`'s premises and the queue invariant of any `X Q R` at the
start state (`XJX.q`, `.act`, `.cur`, `.lv`, `.fr`, `.blk`): the queue invariant (same `X Q R`), `BoundInv`, `XInv`, `SCsOK`,
`SgOK`, the action / current / idle words, the TCB fields from 3328 but `FAULT_W1`, and the reply objects' `TCB` words. -/
theorem ipc.do_ipc_transfer.xferCall (hA : P0.ArchTotal ar) {Rp Nt Vc' Ub' Pt' Xq : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hbk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hirq : IrqN st (L.ksb s) s)
    {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (hq : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      XferPost st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac X Q R s s' ⦄ := by
  refine WP.spec_mono (ipc.do_ipc_transfer.xjV hA a P hSA hTS hks hvr B Y hbk hs hr I hirq) fun s' h => ?_
  have J := h.1
  obtain ⟨-, hB, hX, hS, hSg⟩ := J.blk
  have o0 : LvRO layout.reply.TCB.val := by unfold LvRO; simp [layout.reply.TCB]
  exact ⟨J.q X Q R hq, hB, hX, hS, hSg, J.act, J.cur, J.lv.idle, -- audit:anon-ok (`XferPost` is a conjunction)
    fun y hy K k1 k2 k3 k4 => J.fr y hy K k1 k2 k3 k4,
    fun r hr' => J.lv.r r hr' _ o0 (by simp [LvX.none])⟩

end Fl4ProofsA64.P1.W7.R.ST
