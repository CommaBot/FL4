/-
P3 (aarch64, A64-P3 Stage 3, T3): **the system-call dispatch top** over the arms lifted to the record
(`Stage3DispBaseA`): from `JSyscallA` and an invocation in scope, FL4's `decode_invocation` at the invoked slot's own
cap returns, the spec outcome holds, and the Stage-3 record holds again.

Scope (`DispScopeA`): the VSpace group (`VsScopeA`), the CNode group (`CnScopeA`), the Untyped group
(`UtScopeA`: Retype on a RAM Untyped; `UtPreScopeA`: its preempted reset), the IPC group (`IpcScopeA`), the SchedContext group (`ScScopeA`), the TCB group (`TcbScopeA`), the cache-maintenance
group (`FlScopeA`), the IRQ group (`IrqScopeA`: `IRQAckIRQ`, `IRQSetIRQHandler`, `IRQClearIRQHandler`), the one-word reply group (`ReplyScopeA`:
`ARMPageGetAddress`, `ARMPageTestAndClearAccessed`), the Domain group (`DomScopeA`: `DomainSetSet`, `DomainScheduleConfigure`, `DomainScheduleSetStart`), the VCPU group (`VcpuScopeA`: labels 61–64, 67, 68 of a VCPU cap with a successful decode), or the non-arch `Err` group (`ErrScopeA`: an `Err` other than `Preempted` of a non-arch,
non-IRQ-control cap, or any `Err` of the IRQ control cap).
**Not in scope** (an invocation whose decode succeeds outside `DispScopeA` makes the top's scope premise `hArm` false at that
state: [S] limits, listed in DESIGN §9): Untyped Retype whose reset runs the chunk loop to completion, or on a device Untyped (RetypeShared is an `Err`); TCB Configure, SetSpace, ReadRegisters, WriteRegisters, CopyRegisters, SetTimer, the breakpoint labels and
single stepping, SetSchedParams with another handler cap kind;
ARMASIDControlMakePool; ARMPageDeriveSubframe; the Stage-2 frame map, the PT map into a high
window or Stage-2, the T2 unmap shrink; Notification send to a bound thread running a VCPU. The `Err` returns (other than `Preempted`) are not
in this scope: they are `hErr`'s (`decErrSpecA`) and `ErrScopeA`'s.

Named premises: [J] `JSyscallA`; [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`; those of each arm.
-/
import Fl4ProofsA64.P3.Stage3DispVsA
import Fl4ProofsA64.P3.Stage3DispTcbA
import Fl4ProofsA64.P3.Stage3DispTcbPreA
import Fl4ProofsA64.P3.Stage3DispCnA
import Fl4ProofsA64.P3.Stage3DispUtA
import Fl4ProofsA64.P3.Stage3DispUtPreA
import Fl4ProofsA64.P3.Stage3DispFlushA
import Fl4ProofsA64.P3.Stage3DispIrqA
import Fl4ProofsA64.P3.Stage3DispReplyA
import Fl4ProofsA64.P3.Stage3DispDomA
import Fl4ProofsA64.P3.Stage3DispErrA
import Fl4ProofsA64.P3.Stage3DispIpcA
import Fl4ProofsA64.P3.Stage3DispScA
import Fl4ProofsA64.P3.Stage3DispVcpuA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}

variable (st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock) in
/-- **Plan B's four groups** (VSpace, CNode, Untyped, IPC) and the SchedContext and TCB groups (Lift 1c): the scope the
`InvSpecA` assembly of `P3/Stage3InvSpecTopA` covers. -/
def DispScope4A (nA lbl len slot : U64) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (Out : Fl4SpecA64.State Unit → Prop) : Prop :=
  VsScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m lbl len slot blk call don fp buf extra
      Out ∨
    CnScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m Clock lbl len slot blk call don fp buf extra
      Out ∨
    (UtScopeA st AR n Z OS ar s a σ lbl len slot blk call don fp buf extra Out ∨
      UtPreScopeA st AR n Z OS ar s a σ Clock lbl len slot blk call don fp buf extra Out) ∨
    IpcScopeA st Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra Out ∨
    ScScopeA st AR Z OS ar s a σ m lbl len slot blk call don fp buf extra Out ∨
    TcbScopeA st AR Z OS ar s a σ Bf lbl len slot blk call don fp buf extra Out ∨
    TcbPreScopeA st AR Z OS ar s a σ Clock lbl len slot blk call don fp buf extra Out

variable (st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock) in
/-- **The dispatch scope** (module docstring): Plan B's four groups, then one disjunct per Lift 1 group. -/
def DispScopeA (nA lbl len slot : U64) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (Out : Fl4SpecA64.State Unit → Prop) : Prop :=
  DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock nA lbl len slot blk call don fp buf extra
      Out ∨
    FlScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out ∨
    IrqScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ lbl len slot blk call don fp buf extra Out ∨
    ReplyScopeA st AR Z OS ar s σ lbl len slot blk call don fp buf extra Out ∨
    DomScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out ∨
    ErrScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out ∨
    VcpuScopeA st AR Z OS n ar s a σ lbl len slot blk call don fp buf extra Out

/-- **The dispatch top** (module docstring): the record by result (`A64RelRS3`; `A64RelPS3` after `Preempted`). -/
theorem JSyscallA.dispatchA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa lbl len slot blk call don
      fp buf extra Out) :
    DispPostRA st AR ar hPl.ipa n Z.Cs s a m Clock lbl len slot blk call don fp buf extra Out :=
  h.elim (fun h => h.elim (fun h => (VsScopeA.sound hA hM hPl J hfm h).toR) fun h =>
      h.elim (CnScopeA.sound hA hM hPl J hfm) fun h =>
      h.elim (fun h => h.elim (fun h => (UtScopeA.sound hA hPl J hfm h).toR) (UtPreScopeA.sound hA hPl J hfm)) fun h =>
      h.elim (fun h => (IpcScopeA.sound hA hM hPl J hfm h).toR) fun h =>
      h.elim (fun h => (ScScopeA.sound hA hM hPl J hfm h).toR) fun h => h.elim (fun h => (TcbScopeA.sound hA hM hPl J hfm h).toR) fun h => TcbPreScopeA.sound hA hM hPl J hfm h)
    fun h => h.elim (fun h => (FlScopeA.sound J h).toR) fun h =>
      h.elim (fun h => (IrqScopeA.sound (hCnt := hCnt) hA hM hPl J hfm h).toR) fun h =>
      h.elim (fun h => (ReplyScopeA.sound hA hM hPl J hfm h).toR) fun h =>
      h.elim (fun h => (DomScopeA.sound hA hM hPl J hfm h).toR) fun h =>
      h.elim (fun h => (ErrScopeA.sound J h).toR) fun h => (VcpuScopeA.sound hA hM hPl J hfm h).toR

end

end Fl4ProofsA64.P3
