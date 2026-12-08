/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `DetExt` copies of the `Unit`-only P3 helpers** (`updK_selfA`, `asUser_writeA`) used by the TCB arms.
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvTcbNtfn

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

theorem updK_selfD {σ : State DetExt} {p : ObjRef} {o : KernelObject} (hk : σ.kheap p = some o) : updK σ p o = σ := by
  unfold updK
  rw [show Function.update σ.kheap p (some o) = σ.kheap from by rw [← hk, Function.update_eq_self]]

/-- `as_user` of a deterministic computation on the user context, at `DetExt`. -/
theorem asUser_writeD {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {f : UserMonad Unit} {u : UserContext} (hf : f (archTcbContextGet x.tcbArch) = ({((), u)}, False)) :
    asUser (Z := DetExt) t f σ = ({((), updK σ t (.tcb { x with tcbArch := archTcbContextSet u x.tcbArch }))}, False) := by
  unfold asUser
  show (Fl4Spec.NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (getTcb_eq hk)]
  show ((pure _ : Fl4Spec.NonDet (State DetExt) UserContext) >>= _) σ = _
  rw [nd_pure_bind']
  show (Fl4Spec.NonDet.selectF _ >>= _) σ = _
  rw [nd_bind_one (show Fl4Spec.NonDet.selectF (σ := State DetExt) (f (archTcbContextGet x.tcbArch)) σ =
      ({(((), u), σ)}, False) by
    rw [hf]; simp only [Fl4Spec.NonDet.selectF]
    ext ⟨a', c⟩ <;> simp)]
  show ((pure _ : Fl4Spec.NonDet (State DetExt) Tcb) >>= _) σ = _
  rw [nd_pure_bind']
  exact (nd_bind_one (setObject_eq (o' := KernelObject.tcb { x with tcbArch := archTcbContextSet u x.tcbArch })
    hk rfl) _).trans rfl

end

end Fl4ProofsA64.P4
