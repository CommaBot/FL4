/-
P3x (aarch64, a64p8 W4-p3x V2 S2): **`NE` across the TCB, SchedContext and SchedControl invocations**.

`fl4InvokeTcb` (every arm: suspend, resume, the register transfers, `ThreadControl` caps and scheduling parameters,
notification binding, TLS base, flags), `invokeSchedContext` and `invokeSchedControlConfigureFlags` keep `NE` when the
caps they install are not extension caps.

Named premises: **[S]** `ept_TcbOk i` (the caps a `ThreadControl` installs, from the decode, are not extension caps).
No [J] / [P] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresCapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

/-! ## Leaves -/

instance (t : ObjRef) : PI NeR (fl4CancelRun (Z := Unit) t) := ⟨by unfold fl4CancelRun; pi⟩
instance (t : ObjRef) : PI NeR (fl4TcbRestart (Z := Unit) t) := ⟨by unfold fl4TcbRestart; pi⟩
instance (sc t : ObjRef) : PI NeR (fl4TcbBindSc (Z := Unit) sc t) := ⟨by unfold fl4TcbBindSc; pi⟩
instance (t : ObjRef) : PI NeR (restart (Z := Unit) t) := ⟨by unfold restart; pi⟩
instance (t n : ObjRef) : PI NeR (bindNotification (Z := Unit) t n) := ⟨by unfold bindNotification; pi⟩
instance (t : ObjRef) (p : Word8) : PI NeR (setMcpriority (Z := Unit) t p) := ⟨by unfold setMcpriority; pi⟩
instance (t : ObjRef) (p : Word8) : PI NeR (setPriority (Z := Unit) t p) := ⟨by unfold setPriority; pi⟩
instance (t : ObjRef) : PI NeR (archGetSanitiseRegisterInfo (Z := Unit) t) :=
  ⟨by unfold archGetSanitiseRegisterInfo; pi⟩
instance (a b : ObjRef) : PI NeR (archPostModifyRegisters (Z := Unit) a b) :=
  ⟨by unfold archPostModifyRegisters; pi⟩
instance (t : ObjRef) (f : TcbFlags) : PI NeR (archPostSetFlags (Z := Unit) t f) :=
  ⟨by unfold archPostSetFlags; pi⟩
instance (t : ObjRef) (f : TcbFlags) : PI NeR (Fl4SpecA64.setFlags (Z := Unit) t f) :=
  ⟨by unfold Fl4SpecA64.setFlags; pi⟩
instance (sc t : ObjRef) : PI NeR (schedContextBindTcb (Z := Unit) sc t) :=
  ⟨by unfold schedContextBindTcb; pi⟩
instance (sc n : ObjRef) : PI NeR (schedContextBindNtfn (Z := Unit) sc n) :=
  ⟨by unfold schedContextBindNtfn; pi⟩
instance (sc : ObjRef) : PI NeR (schedContextYieldTo (Z := Unit) sc) := ⟨by unfold schedContextYieldTo; pi⟩
instance (sc : ObjRef) : PI NeR (returnConsumed (Z := Unit) sc) := ⟨by unfold returnConsumed; pi⟩

end

end Fl4ProofsA64.P3.Sched
