import Fl4ProofsA64.P1.S1aActIpcS
import Fl4ProofsA64.P1.S1aEntryRpWVA

/-!
P1 (aarch64, A64-P1 Wave-28 slot 1): **`do_ipc_transfer` keeps `SchedAct` on the S1a chain**, without `XferOKA`.

* **`ipc.do_ipc_transfer.schedActV`**: `do_ipc_transfer.xjV`'s premises and `SchedAct s` give `SchedAct` after the transfer: `XJX` keeps
  the action, the current thread (`XJX.cur`), the idle thread and every TCB field from 3328 but `FAULT_W1`.

No premise beyond `xjV`'s ([P] `P0.ArchTotal`) and the state fact `SchedAct s`. New file only.
Needs the field `XJX.cur` (`MdbXferL`, W28 batch branch `par/w28-s1-xjx`).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ac Pt : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`do_ipc_transfer` keeps `SchedAct`** (module docstring). -/
theorem ipc.do_ipc_transfer.schedActV (hA : P0.ArchTotal ar) {Rp Nt Vc' Ub' Pt' Xq : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hbk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hirq : IrqN st (L.ksb s) s) (hsa : SchedAct st s) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' => SchedAct st s' ⦄ := by
  have hcT : L.curW s ∈ H.tcbs := hbk.1.choose_spec.choose_spec.curT
  refine WP.spec_mono (ipc.do_ipc_transfer.xjV hA a P hSA hTS hks hvr B Y hbk hs hr I hirq) fun s' h => ?_
  have J := h.1
  refine hsa.keep' (Or.inl J.act) J.cur J.lv.idle ?_ ?_
  · rw [stA_eq]; exact J.fr _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact J.fr _ hcT _ (by simp) (by simp) (by simp) (by simp)

end Fl4ProofsA64.P1.W7.R.ST
