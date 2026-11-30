/-
P1 (aarch64, gen 112): **TCB ReadRegisters without the case fact `hIA`** (Architect ruling of 2026-11-29 10:27Z,
item 3). MdbRegRL's `IpcBufC` (`hTS` and `hIA`: the caller's `IPC_BUFFER` word 1024-aligned) follows from `hTS` and
MdbLiveC's `SysL` field `ipc` (MdbIpcAl's `IpcAl`) at the current thread (a TCB of the heap, `SchedQueuesInvX.curT`).

* **`IpcBufC.of_ipc`**, **`syscall.decode_invocation.readRegs_sysL'`** (MdbRegRL's `readRegs_sysL` with `hTS` for
  `IpcBufC`; `readRegs_sysL`, `IpcBufC` and `armL` unchanged).

Named premises: none. Case facts: `hTS` (MdbDomQ's `TcbSlotsOS`, ruled), `hrv` (as `readRegs_sysL`'s).
-/
import Fl4ProofsA64.P1.MdbRegRL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A}

/-- **`IpcBufC` from `hTS` and `SysL.ipc`** (module docstring). -/
theorem IpcBufC.of_ipc {s : S} (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s)
    (hc : L.curW s ∈ H.tcbs) : IpcBufC st H OS s :=
  ⟨hTS, B.ipc _ hc⟩

/-- **TCB ReadRegisters keeps `SysL ∧ SymL`** with `hTS` in place of `IpcBufC` (module docstring). -/
theorem syscall.decode_invocation.readRegs_sysL' (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hTS : TcbSlotsOS H.tcbs OS) (hrv : L.mem s (runVcpuA t) = 0#u64)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadRegisters) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ :=
  syscall.decode_invocation.readRegs_sysL hA D P B Y hSA hcap
    (IpcBufC.of_ipc hTS B D.bxi.1.choose_spec.choose_spec.curT) hrv a hl len blk call don fp buf

end ST
end R
end W7

end

end Fl4ProofsA64.P1
