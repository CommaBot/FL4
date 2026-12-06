import L4vRefX64.Equiv.Fpu
import L4vRefX64.Equiv.VSpaceRoot
import L4vRefX64.Spec.Arch_A

namespace L4vRefX64.Equiv.ArchSwitch

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.Fpu L4vRefX64.Equiv.VSpaceRoot
open Fl4Spec Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem archSwitchToThread_equiv (hop : OpaqueRel RestRel) (thread : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : ReferenceBaseCarriers sH) :
    MRelStep SR Eq (Arch_A.arch_switch_to_thread thread sH) (Fl4Spec.archSwitchToThread thread sL) := by
  unfold Arch_A.arch_switch_to_thread Fl4Spec.archSwitchToThread
  refine mrelStep_bind_mem (setVmRoot_equiv thread hs (hs.baseCarriers_iff.mpr hb))
    fun _ _ _ s1H s1L hs1 _ => ?_
  exact lazyFpuRestore_equiv hop thread s1H s1L hs1

theorem archSwitchToIdleThread_equiv
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : ReferenceBaseCarriers sH) :
    MRelStep SR Eq (Arch_A.arch_switch_to_idle_thread sH) (Fl4Spec.archSwitchToIdleThread sL) := by
  unfold Arch_A.arch_switch_to_idle_thread Fl4Spec.archSwitchToIdleThread
  refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.idleThread_eq.symm) sH sL hs)
    fun tH tL ht s1H s1L hs1 hm => ?_
  subst ht
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm
  obtain ⟨_, heq⟩ := hm
  subst s1H
  exact setVmRoot_equiv tH hs1 (hs1.baseCarriers_iff.mpr hb)

theorem archPrepareNextDomain_equiv (hop : OpaqueRel RestRel) :
    MRel SR Eq Arch_A.arch_prepare_next_domain Fl4Spec.archPrepareNextDomain :=
  switchLocalFpuOwner_equiv hop none

theorem archActivateIdleThread_equiv (thread : ObjRef) :
    MRel SR Eq (Arch_A.arch_activate_idle_thread thread) (Fl4Spec.archActivateIdleThread thread) :=
  mrel_return rfl

end

end L4vRefX64.Equiv.ArchSwitch
