import Fl4ProofsA64.P1.MdbSendL
import Fl4ProofsA64.P1.S1aCRecv
import Fl4ProofsA64.P1.S1aActSendE
import Fl4ProofsA64.P1.S1aActSendRvW
import Fl4ProofsA64.P1.S1aActRecvS2

/-!
P1 (aarch64, A64-P1 Wave-29 slot 4): **the per-call transfer premise discharged from start-state facts.**

* **`ipc.do_ipc_transfer.xferCallX`**: `XferPost` from `do_ipc_transfer.xjX`'s premises (no `DelIn`, `IrqN`, `HeapKsOff`, `VrOK`) and the queue
  invariant of any `X Q R`.
* **`endpoint.send_ipc.schedActX`**, **`.rvX`**, **`endpoint.receive_from_sender.schedActX`**: `schedActC`, `rvC` and the receive
  `schedActC` with `hXfer` discharged: the facts at the dequeued state come from `ep_dequeue.sysL` / `.sysLS`, which ask for `SysPlace`, `SysL`,
  `SymL` and the endpoint's cap slot at the **start** state.

No `[S]`; no premise beyond the chain's. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Ac U : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`do_ipc_transfer` per call: `XferPost`**, from `xjX`'s premises and the queue invariant of any `X Q R` at the start state. -/
theorem ipc.do_ipc_transfer.xferCallX (hA : P0.ArchTotal ar) {Rp Nt Xq : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hbk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs)
    {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (hq : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      XferPost st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac X Q R s s' ⦄ := by
  refine WP.spec_mono (ipc.do_ipc_transfer.xjX hA a P hSA hTS B Y hbk hs hr) fun s' J => ?_
  obtain ⟨-, hB, hX, hS, hSg⟩ := J.blk
  have o0 : LvRO layout.reply.TCB.val := by unfold LvRO; simp [layout.reply.TCB]
  exact ⟨J.q X Q R hq, hB, hX, hS, hSg, J.act, J.cur, J.lv.idle, -- audit:anon-ok (`XferPost` is a conjunction)
    fun y hy K k1 k2 k3 k4 => J.fr y hy K k1 k2 k3 k4,
    fun r hr' => J.lv.r r hr' _ o0 (by simp [LvX.none])⟩

/-- **`send_ipc` keeps `SchedAct`**, from start-state facts (module docstring). -/
theorem endpoint.send_ipc.schedActX (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (h : BK s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hc : CanBlock st H.tcbs Ac s t)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hH : H e = some .ep) (hRV : RunVcpuInv st H.tcbs s)
    (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine Fl4ProofsA64.P1.endpoint.send_ipc.schedActC hA s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R
    (fun e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 _ => ?_) q hB hX hS hSg hU hc hdon hH hRV hs hcur
  obtain ⟨B1, Y1, -, P1, -⟩ := spec_of_eq (endpoint.ep_dequeue.sysL P h hSA B Y hH e0 hp) eq1
  exact ipc.do_ipc_transfer.xferCallX hA a P1 hSA hTS B1 Y1 ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩ hc.mem
    (ep_head q hH (Or.inr rfl) e0).1 h1

/-- **`send_ipc` keeps [J] `RunVcpuInv`**, from start-state facts (module docstring). -/
theorem endpoint.send_ipc.rvX (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (h : BK s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hc : CanBlock st H.tcbs Ac s t)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hH : H e = some .ep) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => RunVcpuInv st H.tcbs s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine Fl4ProofsA64.P1.endpoint.send_ipc.rvC hA s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R
    (fun e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 _ => ?_) q hB hX hS hSg hU hc hdon hH hRV hvm
  obtain ⟨B1, Y1, -, P1, -⟩ := spec_of_eq (endpoint.ep_dequeue.sysL P h hSA B Y hH e0 hp) eq1
  exact ipc.do_ipc_transfer.xferCallX hA a P1 hSA hTS B1 Y1 ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩ hc.mem
    (ep_head q hH (Or.inr rfl) e0).1 h1

/-- **`receive_from_sender` keeps `SchedAct`**, from start-state facts (module docstring). -/
theorem endpoint.receive_from_sender.schedActX (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (s : S) (a : A) (thread e reply : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (h : BK s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hc : CanBlock st H.tcbs Ac s thread) (hH : H e = some .ep)
    (hst : L.epState s e ≠ 0#u64 ∧ L.epState s e ≠ 2#u64)
    (hr : reply ≠ 0#u64 → reply ∈ H.replies ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = thread))
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA thread) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s) :
    endpoint.receive_from_sender st ar s a thread e reply ⦃ s' _ => (BK s') ∧ SchedAct st s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hst1 : L.epState s e = 1#u64 := by
    rcases ep_state3 q hH with e0 | e0 | e0
    · exact absurd e0 hst.1
    · exact e0
    · exact absurd e0 hst.2
  refine Fl4ProofsA64.P1.endpoint.receive_from_sender.schedActC hA s a thread e reply Q R
    (fun X s1 a1 badge grant eq1 h1 hB1 hX1 hS1 hSg1 _ => ?_) q hB hX hS hSg hU hc hH hst hr hRV hvm hs
  obtain ⟨B1, Y1, -, P1, -⟩ := spec_of_eq (endpoint.ep_dequeue.sysLS P h hSA B Y hH hst1 hp) eq1
  exact ipc.do_ipc_transfer.xferCallX hA a1 P1 hSA hTS B1 Y1 ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩
    (ep_head q hH (Or.inl rfl) hst1).1 hc.mem h1

end Fl4ProofsA64.P1.W7.R.ST
