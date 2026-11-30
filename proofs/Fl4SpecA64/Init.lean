/-
A dummy initial kernel state (MCS, AArch64 hypervisor mode).

Ports `spec/abstract/AARCH64/Init_A` (imports Retype_A). l4v: "This is not a
specification of true kernel initialisation. This theory describes a dummy
initial state only, to show that the invariants and refinement relation are
consistent." Written from AARCH64/Init_A, which on `rt` is MCS (the idle TCB
has the timeout handler and `tcb_sched_context = Some idle_sc_ptr`; the idle
scheduling context sits at `idle_sc_ptr`). The shape of `initKheap` and
`initASt` follows the x86 port's `Fl4Spec/Init.lean`.

`spec/abstract/KernelInit_A` is not ported (l4v: "FIXME: unused, out of
date"; not in `spec/ROOT`), as in the x86 port.
-/
import Fl4SpecA64.Retype

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

/-- l4v: Init_A.AARCH64_A.arm_global_pt_ptr (some address aligned for two
pages). -/
def armGlobalPtPtr : ObjRef := pptr_base + 0x4000

/-- l4v: Init_A.AARCH64_A.init_irq_node_ptr (aligned for the irq type and
`cte_level_bits`). -/
def initIrqNodePtr : ObjRef := pptr_base + 0xc000

/-- l4v: Init_A.AARCH64_A.canonical_user: the highest canonical user-virtual
address (user-virtual addresses are IPAs in hyp mode, so the top of the IPA
space). -/
def canonicalUser : VSpaceRef := mask ipaSize

/-- l4v: Init_A.AARCH64_A.init_vspace_uses (the kernel-level table in hyp
mode; not the real layout). Isabelle's `{a ..< b}` membership is written out. -/
def initVspaceUses (p : VSpaceRef) : ArmVSpaceRegionUse :=
  if pptr_base ≤ p ∧ p < pptr_base + ((1 : Word) <<< 30) then .armVSpaceKernelWindow
  else .armVSpaceInvalidRegion

/-- l4v: Init_A.AARCH64_A.init_arch_state. -/
def initArchState : ArchState :=
  { armAsidTable := fun _ => none,
    armKernelVspace := initVspaceUses,
    armAsidMap := fun _ => none,
    armVmidTable := fun _ => none,
    armNextVmid := vmidMin,
    armUsGlobalVspace := armGlobalPtPtr,
    armCurrentVcpu := none,
    armGicvcpuNumlistregs := 20,
    armCurrentFpuOwner := none }

/-- l4v: Init_A.AARCH64_A.global_pt_obj: the (entirely empty) user-level global
table in hyp mode. -/
def globalPtObj : ArchKernelObj := .pageTable (.vsRootPT fun _ => .invalidPTE)

/-- l4v: Init_A.AARCH64_A.init_kheap. -/
def initKheap : KHeap :=
  Function.update (Function.update (Function.update
    (fun x => if ∃ irq : Irq, initIrqNodePtr + (ucast 64 irq <<< cteLevelBits) = x
              then some (.cnode 0 (emptyCnode 0))
              else none)
    idleThreadPtr (some (.tcb
      { tcbCtable := .nullCap,
        tcbVtable := .nullCap,
        tcbIpcframe := .nullCap,
        tcbFaultHandler := .nullCap,
        tcbTimeoutHandler := .nullCap,
        tcbState := .idleThreadState,
        tcbIpcBuffer := 0,
        tcbFault := none,
        tcbBoundNotification := none,
        tcbMcpriority := 0,
        tcbSchedContext := some idleScPtr,
        tcbYieldTo := none,
        tcbPriority := 0,
        tcbDomain := defaultDomain,
        tcbFlags := ∅,
        tcbArch := initArchTcb,
        tcbExt := ExtTcb.default .nullCap -- FL4 hook (PORTING.md, "The `ext` hook")
        })))
    idleScPtr (some (.schedContext
      { defaultSchedContext with
        scTcb := some idleThreadPtr,
        scRefills := [{ rTime := 0, rAmount := MAX_PERIOD }, { rTime := MAX_PERIOD, rAmount := 0 }],
        scBudget := MAX_PERIOD,
        scRefillMax := MIN_REFILLS } 0)))
    armGlobalPtPtr (some (.archObj globalPtObj))

/-- l4v: Init_A.AARCH64_A.init_cdt. -/
def initCdt : Cdt := fun _ => none

/-- l4v: Init_A.AARCH64_A.init_ioc: the non-null caps of the initial heap are
original. -/
def initIoc : CslotPtr → Bool := fun (a, b) =>
  decide (∃ obj, initKheap a = some obj ∧ (∃ cap, capOf obj b = some cap ∧ ¬cap = .nullCap))

/-- l4v: Init_A.AARCH64_A.init_A_st. -/
def initASt {Z : Type} [StateExt Z] : State Z :=
  { kheap := initKheap,
    cdt := initCdt,
    isOriginalCap := initIoc,
    curThread := idleThreadPtr,
    idleThread := idleThreadPtr,
    consumedTime := 0,
    curTime := 0,
    curSc := idleScPtr,
    reprogramTimer := false,
    schedulerAction := .resumeCurThread,
    domainList := [(0, -1), (0, 0)],
    domainIndex := 0,
    domainStartIndex := 0,
    curDomain := 0,
    domainTime := 15,
    readyQueues := fun _ _ => [],
    releaseQueue := [],
    machineState := initMachineState,
    interruptIrqNode := fun irq => initIrqNodePtr + (ucast 64 irq <<< cteLevelBits),
    interruptStates := fun _ => .irqInactive,
    archState := initArchState,
    exst := StateExt.extInit }

end

end Fl4SpecA64
