import Fl4ProofsA64.P3.VsTieA
import Fl4SpecA64.Ext.ARMVCPURun

/-!
AArch64 scheduler architecture boundary. [J] `VsRootOKA` relates the
address-space lookup to the typed heap, and `IdleVtA` identifies the idle
TCB. [P] `ArchSwFA` relates root writes at execution and the per-core
hardware observations at return. The incoming FPU/VCPU image and ownership
conditions are recorded by `FpuOwnOKA` and the return view.

Record edit F4: `execIdle` / `execThread` also take the four record facts `JAtZAX` lacks, so the statement is
satisfiable: [J] `K` the `KERNEL_ROOT` word is the spec's global user VSpace (`NdOKA.kroot`, `JStage3A.kroot`), `c0` the
single core is core 0 (`numNodes = 1`), `Y0` no high window is at address 0, `R` `RunLinkA` (`VcRunA.run` / `.vtcb`).
The scheduler layer derives them from the record (`ArchTieA`, `JStage3A.archRestA`, `ArchRestA.keepMemA`).
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

def highCapA (σ : State Unit) (t : ObjRef) : Option Cap :=
  match σ.kheap t with
  | some (.tcb x) => tcbCnodeMap x (tcbCnodeIndex 6)
  | _ => none

def highRootA (σ : State Unit) (t : ObjRef) : Option ObjRef :=
  match highCapA σ t with
  | some (.archObjectCap (.ext (.highVSpaceCap root (some asid)))) =>
      if vspaceForAsid asid σ = some root ∧ rootKindAt σ root = .high then some root else none
  | _ => none

def runningVmA (σ : State Unit) (t : ObjRef) : Prop :=
  ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbState = .ext .runningVM

/-- The two pointers read by the native RunningVM path. The reciprocal
caller and bound-guest links are invariants of the joint relation. -/
def runGuestA (σ : State Unit) (t : ObjRef) : Option (ObjRef × ObjRef) := do
  let .tcb x ← σ.kheap t | none
  let v ← x.tcbExt.tcbRunVcpu
  let vc ← vcpusOf σ v
  let guest ← vc.vcpuTcb
  pure (v, guest)

def globalRootA (σ : State Unit) : HwRootA :=
  ⟨σ.archState.armUsGlobalVspace, none⟩

/-- [J] A successful mapped Stage-1 lookup is typed. The two run pointers
denote the matching VCPU and its bound TCB when they are present. -/
structure VsRootOKA (σ : State Unit) : Prop where
  s1 : ∀ t root asid va,
    vtCapA σ t = some (.archObjectCap (.pageTableCap root .vsRootPtT (some (asid, va)))) →
    vspaceForAsid asid σ = some root → rootKindAt σ root = .stage1
  userAsid : ∀ t asid, (vmRootA σ t).asid = some asid → asid ≠ 0
  bound : ∀ t v, vcpuOfA σ t = some v →
    ∃ x, vcpusOf σ v = some x ∧ x.vcpuTcb = some t
  run : ∀ t v g, runningVmA σ t → runGuestA σ t = some (v, g) →
    ∃ x, vcpusOf σ v = some x ∧ x.vcpuExt.runCaller = some t ∧ vcpuOfA σ g = some v

/-- [J] The idle TCB has an empty user vtable and no guest links. -/
structure IdleVtA (σ : State Unit) : Prop where
  tcb : ∃ x, σ.kheap σ.idleThread = some (.tcb x) ∧ x.tcbState = .idleThreadState
  slot : vtCapA σ σ.idleThread = some .nullCap
  bound : vcpuOfA σ σ.idleThread = none
  run : runGuestA σ σ.idleThread = none

inductive RootWriteA where
  | stage1 (target : HwRootA)
  | high (target : Option ObjRef) (asid : Option Asid)
  | stage2 (target : Option HwRootA)

structure RootViewA where
  stage1 : HwRootA
  high : Option (ObjRef × Asid)
  stage2 : Option HwRootA

def RootViewA.write (old : RootViewA) : RootWriteA → RootViewA
  | .stage1 v =>
    { old with
      stage1 := v
      high := if old.stage1.root = v.root ∧ old.stage1.asid = v.asid then old.high else none }
  | .high v a => { old with high := v.bind fun p => a.map fun asid => (p, asid) }
  | .stage2 v => { old with stage2 := v }

def kernelRootWritesA (σ : State Unit) : List RootWriteA :=
  [.high none none, .stage1 (globalRootA σ)]

/-- The high window is tagged with the incoming Stage-1 ASID. A missing
RunningVM pointer leaves VTTBR as it was. A bad guest root writes zero. -/
def threadRootWritesA (σ : State Unit) (t : ObjRef) : List RootWriteA := by
  classical
  exact if (vcpuOfA σ t).isSome then
    kernelRootWritesA σ ++ [.stage2 (vmS2RootA σ t)]
  else
    let root := vmRootA σ t
    let high := if root.asid.isNone ∨ runningVmA σ t then none else highRootA σ t
    let writes := match high with
      | none => [.high none root.asid, .stage1 root]
      | some p => [.stage1 root, .high (some p) root.asid]
    writes ++ if runningVmA σ t then
      match runGuestA σ t with
      | some (_, guest) => [.stage2 (vmS2RootA σ guest)]
      | none => []
    else []

theorem nativeRoot_typedA {σ : State Unit} (h : VsRootOKA σ) (t pt : ObjRef)
    (asid : Asid) (va : VSpaceRef)
    (hc : vtCapA σ t = some (.archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, va)))))
    (hv : vspaceForAsid asid σ = some pt) :
    vmRootA σ t = ⟨pt, some asid⟩ ∧ rootKindAt σ pt = .stage1 := by
  refine ⟨?_, h.s1 _ _ _ _ hc hv⟩
  simp [vmRootA, hc, hv]

theorem kernelRoot_viewA (σ : State Unit) (before : RootViewA) :
    (kernelRootWritesA σ).foldl RootViewA.write before = ⟨globalRootA σ, none, before.stage2⟩ := by
  simp [kernelRootWritesA, RootViewA.write]

theorem boundRoot_viewA {σ : State Unit} {t v : ObjRef} (h : vcpuOfA σ t = some v) (before : RootViewA) :
    (threadRootWritesA σ t).foldl RootViewA.write before = ⟨globalRootA σ, none, vmS2RootA σ t⟩ := by
  simp [threadRootWritesA, h, kernelRootWritesA, RootViewA.write]

/-- The native RunningVM path clears the high window and installs the
guest's checked Stage-2 root. -/
theorem runningVmRoot_viewA {σ : State Unit} {t v g : ObjRef}
    (native : vcpuOfA σ t = none) (run : runningVmA σ t)
    (link : runGuestA σ t = some (v, g)) (before : RootViewA) :
    (threadRootWritesA σ t).foldl RootViewA.write before =
      ⟨vmRootA σ t, none, vmS2RootA σ g⟩ := by
  simp [threadRootWritesA, native, run, link, RootViewA.write]

/-- A missing run pointer suppresses the high window without rewriting
VTTBR before the guest-check recovery. -/
theorem missingRunRoot_viewA {σ : State Unit} {t : ObjRef}
    (native : vcpuOfA σ t = none) (run : runningVmA σ t)
    (link : runGuestA σ t = none) (before : RootViewA) :
    (threadRootWritesA σ t).foldl RootViewA.write before =
      ⟨vmRootA σ t, none, before.stage2⟩ := by
  simp [threadRootWritesA, native, run, link, RootViewA.write]

inductive A64ReturnModeA where
  | el1 | vhe | nvhe
  deriving DecidableEq

inductive FpuTrapA where
  | enabled | el0 | el0el1

structure FpuCoreA where
  owner : Option ObjRef
  saved : ObjRef → FpuState
  live : FpuState
  uses : ObjRef → BitVec 8
  trap : FpuTrapA
  guestTrap : Bool

/-- [P] A live FPU owner is a TCB and cannot own two physical cores. -/
def FpuOwnOKA (σ : State Unit) (fpu : Nat → FpuCoreA) : Prop :=
  (∀ core t, (fpu core).owner = some t → ∃ x, σ.kheap t = some (.tcb x)) ∧
  (∀ i j t, (fpu i).owner = some t → (fpu j).owner = some t → i = j)

def fpuModeA (before : FpuCoreA) (mode : A64ReturnModeA) (guest enabled : Bool) : FpuCoreA :=
  { before with
    trap := if enabled then .enabled else if guest && mode == .vhe then .el0el1 else .el0
    guestTrap := if guest && mode == .nvhe then !enabled else before.guestTrap }

def switchFpuA (before : FpuCoreA) (mode : A64ReturnModeA) (guest disabled : Bool)
    (t : ObjRef) : FpuCoreA :=
  if disabled then fpuModeA before mode guest false
  else if before.owner = some t then fpuModeA before mode guest true
  else if (before.uses t).toNat < 3 then fpuModeA before mode guest false
  else
    let saved := match before.owner with
      | some old => Function.update before.saved old before.live
      | none => before.saved
    let after : FpuCoreA := {
      before with
      owner := some t
      saved := saved
      live := before.saved t
      uses := Function.update before.uses t (before.uses t + 1)
    }
    fpuModeA after mode guest true

theorem switchFpu_lazyA (before : FpuCoreA) (mode : A64ReturnModeA) (guest : Bool)
    (t : ObjRef) (ne : before.owner ≠ some t) (h : (before.uses t).toNat < 3) :
    (switchFpuA before mode guest false t).owner = before.owner ∧
    (switchFpuA before mode guest false t).live = before.live ∧
    (switchFpuA before mode guest false t).saved = before.saved := by
  simp [switchFpuA, ne, h, fpuModeA]

theorem switchFpu_eagerA (before : FpuCoreA) (mode : A64ReturnModeA) (guest : Bool)
    (t old : ObjRef) (own : before.owner = some old) (ne : old ≠ t) (h : 3 ≤ (before.uses t).toNat) :
    (switchFpuA before mode guest false t).owner = some t ∧
    (switchFpuA before mode guest false t).live = before.saved t ∧
    (switchFpuA before mode guest false t).saved old = before.live := by
  simp [switchFpuA, own, ne, Nat.not_lt.mpr h, fpuModeA]

inductive VcpuReturnA where
  | keep | suspend (owner : ObjRef) | resume (owner : ObjRef) | refreshPpi (owner : ObjRef)
  | load (owner : ObjRef) (save : Option (ObjRef × Bool))
  | enterNvhe (owner : ObjRef)

def vcpuReturnA (mode : A64ReturnModeA) (owner : Option ObjRef) (active : Bool)
    (target : Option ObjRef) : VcpuReturnA :=
  match mode with
  | .el1 => .keep
  | .nvhe => match target with | none => .keep | some v => .enterNvhe v
  | .vhe =>
    match target with
    | none =>
      match owner with
      | some old => if active then .suspend old else .keep
      | none => .keep
    | some v =>
      if owner = some v then
        if active then .refreshPpi v else .resume v
      else .load v (owner.map fun old => (old, active))

/-- The TCB whose user context is restored, and its VCPU when returning
to a guest. An idle return has neither. -/
def returnTargetA (σ : State Unit) : Option (ObjRef × Bool) × Option ObjRef := by
  classical
  let t := σ.curThread
  exact if t = σ.idleThread then (none, none) else
    let guest := if runningVmA σ t then runGuestA σ t else none
    let (v, selected) := match guest with
      | some (v, g) => (some v, g)
      | none => (vcpuOfA σ t, t)
    let flags := match σ.kheap selected with
      | some (.tcb x) => decide (TcbFlag.fpuDisabled ∈ x.tcbFlags)
      | _ => false
    (some (selected, flags), v)

theorem returnTarget_idleA {σ : State Unit} (idle : σ.curThread = σ.idleThread) :
    returnTargetA σ = (none, none) := by simp [returnTargetA, idle]

/-- The saved and live portions of the VCPU hardware view. The HCR and
PPI fields describe return after the EL2 transition. -/
structure VcpuCoreViewA where
  owner : Option ObjRef
  active : Bool
  saved : ObjRef → VcpuState
  live : VcpuState
  guestHcr : Option Word
  maskVgic : Bool
  maskVtimer : Bool

/-- [P] The assembly path saves only the overwritten owner image and
loads from the selected object's saved view. A suspend preserves the
VHE owner and saves its timer and VGIC state before deactivation. -/
def VcpuReturnFrameA (before after : VcpuCoreViewA) (action : VcpuReturnA) : Prop :=
  match action with
  | .keep => after.owner = before.owner ∧ after.active = before.active ∧
      after.saved = before.saved ∧ after.live = before.live
  | .suspend owner => after.owner = some owner ∧ after.active = false ∧
      (after.saved owner).vcpuRegs .vcpuRegCNTV_CTL = before.live.vcpuRegs .vcpuRegCNTV_CTL ∧
      (after.saved owner).vcpuRegs .vcpuRegCNTVOFF = before.live.vcpuRegs .vcpuRegCNTVOFF ∧
      (after.saved owner).vcpuVgic.vgicHcr = before.live.vcpuVgic.vgicHcr ∧
      ∀ v, v ≠ owner → after.saved v = before.saved v
  | .resume owner => after.owner = some owner ∧ after.active = true ∧ after.saved = before.saved ∧
      after.live.vcpuRegs .vcpuRegCNTV_CTL = (before.saved owner).vcpuRegs .vcpuRegCNTV_CTL ∧
      after.live.vcpuRegs .vcpuRegCNTVOFF = (before.saved owner).vcpuRegs .vcpuRegCNTVOFF ∧
      after.live.vcpuVgic.vgicHcr = (before.saved owner).vcpuVgic.vgicHcr
  | .refreshPpi owner => after.owner = some owner ∧ after.active = true ∧
      after.saved = before.saved ∧ after.live = before.live ∧ after.maskVgic = false
  | .load owner save => after.owner = some owner ∧ after.active = true ∧
      (∀ v, save.map Prod.fst ≠ some v → after.saved v = before.saved v) ∧
      after.live.vcpuRegs .vcpuRegCNTV_CTL = (before.saved owner).vcpuRegs .vcpuRegCNTV_CTL ∧
      after.live.vcpuRegs .vcpuRegCNTVOFF = (before.saved owner).vcpuRegs .vcpuRegCNTVOFF
  | .enterNvhe owner =>
      after.owner = before.owner ∧ after.active = before.active ∧
      after.live.vcpuRegs .vcpuRegSCTLR = (before.saved owner).vcpuRegs .vcpuRegSCTLR

section tie
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- [J] (record edit F4) **The run links of a thread**: a nonzero `RUN_VCPU` word is a record VCPU and that VCPU's nonzero
TCB word is a record thread (`VcRunA.run` / `.vtcb` of `JStage3A.vcRun`). `JAtZAX` gives those words' meaning only for
members of `Z.V` / `Z.T`, while FL4's `set_vm_root` of a running thread reads the guest's VTABLE slot from raw memory. -/
def RunLinkA (Z : XSetsA) (s : S) (t : U64) : Prop :=
  L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Z.V ∧
    (L.mem s (L.mem s (runVcpuA t)) ≠ 0#u64 → L.mem s (L.mem s (runVcpuA t)) ∈ Z.T)

/-- **The four facts about the store `set_vm_root` / `set_kernel_vm_root` read that `JAtZAX` does not give**
(record edit F4; each a record fact of `JStage3A`): the `KERNEL_ROOT` word is the spec's global user VSpace (`K`,
`JStage3A.kroot`), the single core is core 0 (`c0`), no high window is at address 0 (`Y0`: FL4 reads `0` as "no
window") and the run links (`R`). -/
structure ArchRestA (Z : XSetsA) (s : S) : Prop where
  c0 : (L.cpu s).val = 0
  Y0 : ∀ y ∈ Z.Y, y ≠ 0#u64
  R : ∀ t ∈ Z.T, RunLinkA (L := L) Z s t

/-- `ArchRestA` with the `KERNEL_ROOT` tie `K` (`NdOKA.kroot`, from the record's `domOK`). -/
structure ArchTieA (Z : XSetsA) (s : S) (σ : Fl4SpecA64.State Unit) : Prop extends ArchRestA (L := L) Z s where
  K : specPtr (L.mem s (krA (L := L) s)) = σ.archState.armUsGlobalVspace

end tie

/-- [P] The concrete backend realizes ordered root writes and their
per-core register view. Firmware/assembly return uses the computed FPU
frame and VCPU action on the selected core. -/
structure ArchSwFA {S A : Type} (st : machine.Store S) (ar : machine.Arch A) [L : LawfulStore st] where
  roots : A → Nat → RootViewA
  rootWrites : A → A → Nat → List RootWriteA → Prop
  rootFrame : ∀ a a' c writes, rootWrites a a' c writes →
    roots a' c = writes.foldl RootViewA.write (roots a c) ∧ ∀ d, d ≠ c → roots a' d = roots a d
  execIdle : ∀ s a c σ Z m AR, JAtZAX (L := L) AR Z s a σ m →
    (L.cpu s).val = c → IdleVtA σ →
    specPtr (L.mem s (krA (L := L) s)) = σ.archState.armUsGlobalVspace → (L.cpu s).val = 0 →
    vspace.set_kernel_vm_root st ar s a ⦃ r => r.1 = s ∧
      rootWrites a r.2 c (kernelRootWritesA σ) ⦄
  execThread : ∀ s a c σ t Z m AR, JAtZAX (L := L) AR Z s a σ m →
    (L.cpu s).val = c → t ∈ Z.T → VsRootOKA σ →
    (∀ y ∈ Z.Y, y ≠ 0#u64) → specPtr (L.mem s (krA (L := L) s)) = σ.archState.armUsGlobalVspace →
    RunLinkA (L := L) Z s t → (L.cpu s).val = 0 →
    vspace.set_vm_root st ar s a t ⦃ r => r.1 = s ∧
      rootWrites a r.2 c (threadRootWritesA σ (specPtr t)) ⦄
  fpu : A → Nat → FpuCoreA
  vcpu : A → Nat → VcpuCoreViewA
  returnStep : A → A → Nat → A64ReturnModeA → State Unit → Prop
  returnFrame : ∀ a a' c mode σ, FpuOwnOKA σ (fpu a) → returnStep a a' c mode σ →
    let (thread, guest) := returnTargetA σ
    let old := vcpu a c
    fpu a' c = (match thread with
      | none => fpu a c
      | some (t, disabled) => switchFpuA (fpu a c) mode guest.isSome disabled t) ∧
    VcpuReturnFrameA old (vcpu a' c) (vcpuReturnA mode old.owner old.active guest) ∧
    (guest.isNone → (vcpu a' c).guestHcr = none) ∧
    (guest.isSome → (roots a' c).high = none) ∧
    ∀ d, d ≠ c → fpu a' d = fpu a d ∧ vcpu a' d = vcpu a d ∧ roots a' d = roots a d

end

end Fl4ProofsA64.P3.Sched
