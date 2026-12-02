/-
P3 (AArch64): the abstract WriteRegisters register prefix and NextIP.
[J] The destination is a typed TCB in the named post-Restart state.
-/
import Fl4ProofsA64.P3.TcbInvokeRegOrderA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64

noncomputable section

/-- Apply each supplied word to the corresponding register, retaining the
FPU image and sanitising only the registers that need it. -/
def tcbWrittenContextA (guest : Bool) (rs : List Register) (values : List Word) (uc : UserContext) :
    UserContext :=
  (rs.zip values).foldl (fun c rv => Notif.setRegUc c rv.1 (fl4SanitiseRegister guest rv.1 rv.2)) uc

set_option trace.profiler true in
private theorem tcbZipWrite_eqA (guest : Bool) (rs : List Register) (values : List Word) (uc : UserContext) :
    Fl4Spec.NonDet.zipWithM (fun r v => setRegister r (fl4SanitiseRegister guest r v)) rs values uc =
      ({((rs.zip values).map (fun _ => ()), tcbWrittenContextA guest rs values uc)}, False) := by
  induction rs generalizing values uc with
  | nil => cases values <;> rfl
  | cons r rs ih =>
    cases values with
    | nil => rfl
    | cons v vs =>
      let after := Notif.setRegUc uc r (fl4SanitiseRegister guest r v)
      have hSet : setRegister r (fl4SanitiseRegister guest r v) uc = ({((), after)}, False) := rfl
      change (setRegister r (fl4SanitiseRegister guest r v) >>= fun u =>
        Fl4Spec.NonDet.zipWithM (fun r v => setRegister r (fl4SanitiseRegister guest r v)) rs vs >>= fun us =>
          Fl4Spec.NonDet.pure (u :: us)) uc = _
      rw [nd_bind_oneD hSet, nd_bind_oneD (ih vs after)]
      rfl

set_option trace.profiler true in
private theorem tcbWriteUser_eqA (guest : Bool) (values : List Word) (uc : UserContext) :
    let written := tcbWrittenContextA guest (frameRegisters ++ gpRegisters) values uc
    (do
      let _ ← Fl4Spec.NonDet.zipWithM (fun r v => setRegister r (fl4SanitiseRegister guest r v))
        (frameRegisters ++ gpRegisters) values
      let pc ← getRestartPC
      setNextPC pc : UserMonad Unit) uc =
    ({((), Notif.setRegUc written .nextIP (written.userRegs .faultIP))}, False) := by
  dsimp only
  rw [nd_bind_oneD (tcbZipWrite_eqA guest _ values uc)]
  let written := tcbWrittenContextA guest (frameRegisters ++ gpRegisters) values uc
  have hPc : getRestartPC written = ({(written.userRegs .faultIP, written)}, False) := rfl
  rw [nd_bind_oneD hPc]
  rfl

set_option trace.profiler true in
/-- The abstract register body writes the sanitised prefix, then assigns
NextIP from the resulting FaultIP and returns the exact updated heap. -/
theorem tcbWriteRegisters_userA {σ : State Unit} {dest : ObjRef} {x : Tcb}
    (hk : σ.kheap dest = some (.tcb x)) (guest : Bool) (values : List Word) :
    let written := tcbWrittenContextA guest (frameRegisters ++ gpRegisters) values
      (archTcbContextGet x.tcbArch)
    let final := Notif.setRegUc written .nextIP (written.userRegs .faultIP)
    asUser dest (do
      let _ ← Fl4Spec.NonDet.zipWithM (fun r v => setRegister r (fl4SanitiseRegister guest r v))
        (frameRegisters ++ gpRegisters) values
      let pc ← getRestartPC
      setNextPC pc) σ =
      ({((), Notif.updK σ dest (.tcb { x with tcbArch := archTcbContextSet final x.tcbArch }))}, False) := by
  dsimp only
  unfold asUser
  rw [nd_bind_oneD (Notif.getTcb_eq hk), Notif.nd_pure_bind']
  rw [tcbWriteUser_eqA, nd_bind_oneD (selectF_oneA _ _)]
  dsimp only
  rw [Notif.nd_pure_bind']
  let written := tcbWrittenContextA guest (frameRegisters ++ gpRegisters) values
    (archTcbContextGet x.tcbArch)
  let final := Notif.setRegUc written .nextIP (written.userRegs .faultIP)
  let xFinal : Tcb := { x with tcbArch := archTcbContextSet final x.tcbArch }
  change (setObject dest (.tcb xFinal) >>= fun _ => Fl4Spec.NonDet.pure ()) σ =
    ({((), Notif.updK σ dest (.tcb xFinal))}, False)
  rw [nd_bind_oneD (Notif.setObject_eq (o' := .tcb xFinal) hk rfl)]
  rfl

end
end Fl4ProofsA64.P3
