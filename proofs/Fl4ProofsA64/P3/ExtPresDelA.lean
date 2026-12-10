/-
P3x (aarch64, a64p8 W4-p3x V1, spike): `empty_slot`, `suspend` and `cancel_all_ipc` keep `NE`.
No premise; new module.
-/
import Fl4ProofsA64.P3.ExtPresInstA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

instance (slot : CslotPtr) : PI NeR (getCap (Z := Unit) slot) := ⟨by unfold getCap; pi⟩
instance (eop : DetExtMonad Unit) : PI NeR (doExtendedOp (Z := Unit) eop) := ⟨by unfold doExtendedOp; pi⟩
instance (sl : CslotPtr) (v : Bool) : PI NeR (setOriginal (Z := Unit) sl v) := ⟨by unfold setOriginal; pi⟩
instance (irq : Irq) : PI NeR (deletedIrqHandler (Z := Unit) irq) := ⟨by unfold deletedIrqHandler setIrqState; pi⟩

theorem getPut_ne (g : State Unit → State Unit) (hk : ∀ s, (g s).kheap = s.kheap)
    (hv : ∀ s, (g s).archState.armCurrentVcpu = s.archState.armCurrentVcpu) :
    PresR NeR ((NonDet.get : SMonad Unit (State Unit)) >>= fun s => NonDet.put (g s)) := by
  intro σ r hr
  obtain ⟨y, hy, hr⟩ := hr
  have e1 : y = (σ, σ) := hy
  subst e1
  have e2 : r = ((), g σ) := hr
  subst e2
  exact NeR.of_eq (hk σ) (hv σ)

instance {β γ : Type} {R : State Unit → State Unit → Prop} [PreO R] {f : γ → SMonad Unit β}
    [hf : ∀ a, PI R (f a)] (l : List γ) : PI R (NonDet.mapMx f l) := by
  induction l with
  | nil => exact ⟨PresR.pure _⟩
  | cons a tl ih =>
    exact ⟨PresR.bind (hf a).pres (fun _ => ih.pres)⟩

instance (t : Cdt) : PI NeR (setCdt (Z := Unit) t) :=
  ⟨by unfold setCdt; exact getPut_ne (fun s => { s with cdt := t }) (fun _ => rfl) (fun _ => rfl)⟩
instance (t : ObjRef) : PI NeR (updateRestartPc (Z := Unit) t) := ⟨by unfold updateRestartPc; pi⟩
instance (a : ArchCap) : PI NeR (archPostCapDeletion (Z := Unit) a) := ⟨by unfold archPostCapDeletion; pi⟩
instance (c : Cap) : PI NeR (postCapDeletion (Z := Unit) c) := ⟨by unfold postCapDeletion; pi⟩

instance (t : ObjRef) : PI NeR (restartThreadIfNoFault (Z := Unit) t) := ⟨by unfold restartThreadIfNoFault; pi⟩
instance (t e : ObjRef) : PI NeR (removeAndRestartEpQueuedThread (Z := Unit) t e) :=
  ⟨by unfold removeAndRestartEpQueuedThread; pi⟩

theorem emptySlot_ne (sl : CslotPtr) (info : Cap) : PresR NeR (emptySlot (Z := Unit) sl info) := by
  unfold emptySlot; pi

theorem suspend_ne (t : ObjRef) : PresR NeR (Fl4SpecA64.suspend (Z := Unit) t) := by
  unfold Fl4SpecA64.suspend; pi

theorem cancelAllIpc_ne (e : ObjRef) : PresR NeR (cancelAllIpc (Z := Unit) e) := by
  unfold cancelAllIpc; pi

end

end Fl4ProofsA64.P3.Sched
