/-
P4 (DESIGN.md §9), S3b-A3, AArch64: **`TcbHooks.sf`**, the FL4 TCB `setFlags` invocation keeps the current thread. `IsCT`
(`AcCurKeepS3b`) leaves for the FPU / thread-set steps `invokeFl4Tcb (.setFlags ..)` is built from. New module.
-/
import Fl4ProofsA64.P4.AcArmRestMech

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

instance ctSelect {α : Type} (A : Set α) : IsCT (NonDet.select A : SMonad Z α) :=
  ⟨fun s x hx => by have : x.2 = s := hx.2; rw [this]⟩

instance ctSelectF {α : Type} (S : Set α × Prop) : IsCT (NonDet.selectF S : SMonad Z α) :=
  ⟨fun s x hx => by have : x.2 = s := hx.2; rw [this]⟩

instance ctSetObject (p : ObjRef) (ko : KernelObject) : IsCT (setObject p ko : SMonad Z Unit) :=
  ⟨fun s x hx => by
    obtain ⟨old, hk, e⟩ := setObject_memC hx
    rw [e]⟩

instance ctModifyArch (g : State Z → ArchState) :
    IsCT (NonDet.modify (fun s : State Z => { s with archState := g s }) : SMonad Z Unit) :=
  ⟨fun s x hx => by have : x = ((), _) := hx; subst this; rfl⟩

instance ctThreadSet (f : Tcb → Tcb) (t : ObjRef) : IsCT (threadSet f t : SMonad Z Unit) := by
  unfold threadSet; infer_instance

instance ctArchThreadSet (f : ArchTcb → ArchTcb) (t : ObjRef) : IsCT (archThreadSet f t : SMonad Z Unit) := by
  unfold archThreadSet; infer_instance

instance ctAsUser {α : Type} (t : ObjRef) (f : UserMonad α) : IsCT (asUser t f : SMonad Z α) := by
  unfold asUser
  refine ctBind _ _ (h2 := fun tcb => ?_)
  refine ctBind _ _ (h2 := fun uc => ?_)
  refine ctBind _ _ (h2 := fun p => ?_)
  obtain ⟨a, uc'⟩ := p
  dsimp only
  infer_instance

instance ctSaveFpu (t : ObjRef) : IsCT (saveFpuState t : SMonad Z Unit) := by
  unfold saveFpuState; infer_instance

instance ctLoadFpu (t : ObjRef) : IsCT (loadFpuState t : SMonad Z Unit) := by
  unfold loadFpuState; infer_instance

instance ctSetFpuOwner (o : Option ObjRef) : IsCT (setArmCurrentFpuOwner o : SMonad Z Unit) := by
  unfold setArmCurrentFpuOwner; infer_instance

instance ctSwitchFpu (o : Option ObjRef) : IsCT (switchLocalFpuOwner o : SMonad Z Unit) := by
  unfold switchLocalFpuOwner
  refine ctBind _ _ (h2 := fun _ => ?_)
  refine ctBind _ _ (h2 := fun _ => ?_)
  refine ctBind _ _ (h2 := fun _ => ?_)
  simp only [letFun]
  cases o <;> infer_instance

instance ctSetFlags (t : ObjRef) (f : TcbFlags) : IsCT (Fl4SpecA64.setFlags t f : SMonad Z Unit) := by
  unfold Fl4SpecA64.setFlags; infer_instance

instance ctFpuRelease (t : ObjRef) : IsCT (fpuRelease t : SMonad Z Unit) := by
  unfold fpuRelease; infer_instance
end

/-- **`TcbHooks.sf`**: `setFlags` keeps the current thread. -/
theorem invokeFl4Tcb_setFlags_cur (t : ObjRef) (c s : Data) (σp : State Unit)
    (y : Except Unit (List Data) × State Unit)
    (hy : y ∈ ((invokeFl4Tcb (.setFlags t c s) : PMonad Unit (List Data)) σp).1) :
    y.2.curThread = σp.curThread := by
  unfold invokeFl4Tcb at hy
  obtain ⟨a, s', ha, e⟩ := liftE_mem hy
  rw [(Prod.mk.inj e).2]
  refine IsCT.ct (self := ?_) σp (a, s') ha
  refine ctBind _ _ (h2 := fun flags => ?_)
  refine ctBind _ _ (h2 := fun old => ?_)
  simp only [letFun]
  infer_instance

end

end Fl4ProofsA64.P4
