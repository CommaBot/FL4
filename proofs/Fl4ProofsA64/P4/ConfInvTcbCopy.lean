/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `copyRegisters`** (`invokeTcb`, l4v `copy_registers_reads_respects`) without `suspend` / `restart` (`suspendSource = resumeTarget = false`)
and with `src ≠ dest`.

The destination's context is rewritten register by register from the source's (`mapMx`: each step reads the source's register through `asUser` and writes the
sanitised value into the destination's), the frame registers first and then `nextIP := faultIP`, then the general-purpose ones; the source's TCB is never written, so
the whole arm is one outcome (`copyRegisters_out`: `cpStep`). Both threads are the subject's (thread caps confer `control`, which stays in one label), so their TCBs are
equal in two related runs and the same TCB is written (`copyRegisters_rr`). **Scope [S]**: `NoSwitch` (C5), `src ≠ dest`, `suspend` / `restart` branches not covered.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvTcbRegs

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The destination context after writing the sanitised registers `rs` of the source context `us`. -/
def cpFold (b : Bool) (us : UserContext) (rs : List Register) (u : UserContext) : UserContext :=
  rs.foldl (fun v r => setRegUc v r (Fl4SpecA64.sanitiseRegister b r (us.userRegs r))) u

theorem copyLoop_eq {src dest : ObjRef} (hsd : src ≠ dest) (b : Bool) :
    ∀ (rs : List Register) (σ : State Unit) (xs xd : Tcb), σ.kheap src = some (.tcb xs) → σ.kheap dest = some (.tcb xd) →
      NonDet.mapMx (fun r => (do
          let v ← asUser (Z := Unit) src (getRegister r)
          asUser dest (setRegister r (Fl4SpecA64.sanitiseRegister b r v)) : SMonad Unit Unit)) rs σ =
        ({((), updK σ dest (.tcb { xd with tcbArch :=
          archTcbContextSet (cpFold b (archTcbContextGet xs.tcbArch) rs (archTcbContextGet xd.tcbArch)) xd.tcbArch }))}, False)
  | [], σ, xs, xd, hs, hd => by
    unfold NonDet.mapMx
    have : ({ xd with tcbArch := archTcbContextSet (archTcbContextGet xd.tcbArch) xd.tcbArch } : Tcb) = xd := rfl
    show (pure () : SMonad Unit Unit) σ = _
    rw [show cpFold b (archTcbContextGet xs.tcbArch) [] (archTcbContextGet xd.tcbArch) = archTcbContextGet xd.tcbArch from rfl, this, updK_selfA hd]
    rfl
  | r :: rs, σ, xs, xd, hs, hd => by
    unfold NonDet.mapMx
    have step : (do
          let v ← asUser (Z := Unit) src (getRegister r)
          asUser dest (setRegister r (Fl4SpecA64.sanitiseRegister b r v)) : SMonad Unit Unit) σ =
        ({((), updK σ dest (.tcb { xd with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet xd.tcbArch) r
          (Fl4SpecA64.sanitiseRegister b r ((archTcbContextGet xs.tcbArch).userRegs r))) xd.tcbArch }))}, False) := by
      rw [nd_bind_one (asUser_read_eq hs (f := getRegister r) (a := (archTcbContextGet xs.tcbArch).userRegs r) rfl)]
      exact asUser_writeA hd (f := setRegister r (Fl4SpecA64.sanitiseRegister b r ((archTcbContextGet xs.tcbArch).userRegs r)))
        (u := setRegUc (archTcbContextGet xd.tcbArch) r (Fl4SpecA64.sanitiseRegister b r ((archTcbContextGet xs.tcbArch).userRegs r))) rfl
    rw [nd_bind_one' step]
    have hs' : (updK σ dest (.tcb { xd with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet xd.tcbArch) r
          (Fl4SpecA64.sanitiseRegister b r ((archTcbContextGet xs.tcbArch).userRegs r))) xd.tcbArch })).kheap src = some (.tcb xs) := by
      rw [updK_kheap, Function.update_of_ne hsd]; exact hs
    have hd' : (updK σ dest (.tcb { xd with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet xd.tcbArch) r
          (Fl4SpecA64.sanitiseRegister b r ((archTcbContextGet xs.tcbArch).userRegs r))) xd.tcbArch })).kheap dest = some (.tcb
          { xd with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet xd.tcbArch) r
          (Fl4SpecA64.sanitiseRegister b r ((archTcbContextGet xs.tcbArch).userRegs r))) xd.tcbArch }) := by
      rw [updK_kheap, Function.update_self]
    rw [copyLoop_eq hsd b rs _ xs _ hs' hd', updK_updK]
    rfl

end

end Fl4ProofsA64.P4
