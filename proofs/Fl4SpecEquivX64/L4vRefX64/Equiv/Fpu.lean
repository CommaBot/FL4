import L4vRefX64.Equiv.Hardware
import L4vRefX64.Equiv.KHeap
import L4vRefX64.Spec.FPU_A

namespace L4vRefX64.Equiv.Fpu

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.Hardware L4vRefX64.Equiv.KHeap
open Fl4Spec Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

private theorem currentFpuOwner_equiv :
    MRel SR Eq
      (holGets (holComp Arch_Structs_A.arch_state_ext.x64_current_fpu_owner
        Structures_A.abstract_state_ext.arch_state))
      (NonDet.gets fun s : State ZL => s.archState.x64CurrentFpuOwner) :=
  mrel_gets fun sH sL hs => by rw [hs.archState_eq]; rfl

theorem saveFpuState_equiv (hop : OpaqueRel RestRel) (thread : ObjRef) :
    MRel SR Eq (FPU_A.save_fpu_state thread) (Fl4Spec.saveFpuState thread) := by
  unfold FPU_A.save_fpu_state Fl4Spec.saveFpuState
  refine mrel_bind (mrel_doMachineOp (readFpuState_equiv hop)) fun fH fL hf => ?_
  subst hf
  refine asUser_equiv (mrel_modify ?_) thread
  intro sH sL hs
  subst sL
  cases sH
  rfl

theorem loadFpuState_equiv (hop : OpaqueRel RestRel) (thread : ObjRef) :
    MRel SR Eq (FPU_A.load_fpu_state thread) (Fl4Spec.loadFpuState thread) := by
  unfold FPU_A.load_fpu_state Fl4Spec.loadFpuState
  have hget : MRel (FunRel embUserContext) Eq MachineOps.getFPUState Fl4Spec.getFPUState :=
    mrel_gets fun sH sL hs => by subst sL; cases sH; rfl
  refine mrel_bind (asUser_equiv hget thread) fun fH fL hf => ?_
  subst hf
  exact mrel_doMachineOp (writeFpuState_equiv hop fH)

private theorem setCurFpu_equiv (owner : Bool) (thread : ObjRef) :
    MRel SR Eq
      (KHeap_A.arch_thread_set (Arch_Structs_A.arch_tcb.tcb_cur_fpu_update fun _ => owner) thread)
      (Fl4Spec.archThreadSet (fun t => { t with tcbCurFpu := owner }) thread) :=
  archThreadSet_equiv (fun _ => rfl) thread

theorem setX64CurrentFpuOwner_equiv (owner : Option ObjRef) :
    MRel SR Eq (FPU_A.set_x64_current_fpu_owner owner) (Fl4Spec.setX64CurrentFpuOwner owner) := by
  unfold FPU_A.set_x64_current_fpu_owner Fl4Spec.setX64CurrentFpuOwner
  refine mrel_bind (currentFpuOwner_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)) fun oldH oldL h => ?_
  subst h
  refine mrel_kbind (mrel_maybeM (Ra := Eq) (fun tH tL ht => by subst ht; exact setCurFpu_equiv false tH)
    (by cases oldH <;> simp [OptRel])) ?_
  refine mrel_kbind (mrel_modify ?_) ?_
  · intro sH sL hs
    have harch := congrArg (fun ar : ArchState => { ar with x64CurrentFpuOwner := owner }) hs.archState_eq
    exact { hs with archState_eq := harch }
  · exact mrel_maybeM (Ra := Eq) (fun tH tL ht => by subst ht; exact setCurFpu_equiv true tH)
      (by cases owner <;> simp [OptRel])

theorem switchLocalFpuOwner_equiv (hop : OpaqueRel RestRel) (owner : Option ObjRef) :
    MRel SR Eq (FPU_A.switch_local_fpu_owner owner) (Fl4Spec.switchLocalFpuOwner owner) := by
  unfold FPU_A.switch_local_fpu_owner Fl4Spec.switchLocalFpuOwner
  refine mrel_bind (currentFpuOwner_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)) fun oldH oldL h => ?_
  subst h
  refine mrel_kbind (mrel_doMachineOp (enableFpu_equiv hop)) ?_
  refine mrel_kbind (mrel_maybeM (Ra := Eq) (fun tH tL ht => by subst ht; exact saveFpuState_equiv hop tH)
    (by cases oldH <;> simp [OptRel])) ?_
  have hset := setX64CurrentFpuOwner_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) owner
  cases owner with
  | none => exact mrel_kbind (mrel_doMachineOp (disableFpu_equiv hop)) hset
  | some thread => exact mrel_kbind (loadFpuState_equiv hop thread) hset

theorem fpuRelease_equiv (hop : OpaqueRel RestRel) (thread : ObjRef) :
    MRel SR Eq (FPU_A.fpu_release thread) (Fl4Spec.fpuRelease thread) := by
  unfold FPU_A.fpu_release Fl4Spec.fpuRelease
  refine mrel_bind (currentFpuOwner_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)) fun oldH oldL h => ?_
  subst h
  exact mrel_when (holEq_eq_true ..) fun _ => switchLocalFpuOwner_equiv hop none

theorem lazyFpuRestore_equiv (hop : OpaqueRel RestRel) (thread : ObjRef) :
    MRel SR Eq (FPU_A.lazy_fpu_restore thread) (Fl4Spec.lazyFpuRestore thread) := by
  unfold FPU_A.lazy_fpu_restore Fl4Spec.lazyFpuRestore
  refine mrel_bind (threadGet_equiv (Ra := FunRel embTcbFlags) (fun _ => rfl) thread) fun flagsH flagsL hf => ?_
  subst hf
  refine mrel_if ?_ (fun _ => mrel_doMachineOp (disableFpu_equiv hop)) fun _ => ?_
  · change holMember .FpuDisabled flagsH = true ↔ embTcbFlag .FpuDisabled ∈ embTcbFlags flagsH
    simp
  · refine mrel_bind (currentFpuOwner_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)) fun oldH oldL h => ?_
    subst h
    exact mrel_if (holEq_eq_true ..) (fun _ => mrel_doMachineOp (enableFpu_equiv hop))
      fun _ => switchLocalFpuOwner_equiv hop (some thread)

end

end L4vRefX64.Equiv.Fpu
