/-
P3 (aarch64, A64-P3 S3 gen 1): **the A64 joint relation `JAtZA`** between FL4's AArch64 kernel state (a
`LawfulStore` state `s`, an arch state `a`) and the abstract state (`σ : Fl4SpecA64.State Unit`, the view of one
core, with the multi-core part `m : McState` beside it, `Ext/MultiCore`), and the three extension records beside it.

**Flat and multi-core-ready** (Architect's ruling 08:10Z): every record below is one level of `Prop` fields over
the ghost sets `XSetsA` (one record of sets, as x86's `XSets`); `JAtZA` `extends` `XTopAtA`, so its fields are
read directly (`J.st`, `J.sch`, …). Nothing assumes one core: the spec state is the view of core `L.cpu s`
(`SchedRelA.core`), each core's idle thread and idle SC are `m`'s (`idleOf`, `idleScOf`), every TCB's affinity is
`m`'s (`aff`, `affT`), and each core's current thread and SC are typed (`JAtZA.curT`, `cscC`).

* `XSetsA` (x86 `XSets`): the typed heap `th`, the CDT ghost `G`, the TCBs `T`, SCs `C`, cores `Cs`, VCPUs `V`,
  Stage-2 roots `X`, `ArmHighVSpace`s `Y`.
* **`SchedRelA T C Cs s σ m`** (x86 `Sched.SchedRel`'s current-thread / SC / TCB-state part, `JKern.cur`, and
  `McState` for the per-core facts x86 has no field for): current thread, idle thread, current SC, scheduler
  action and clock are the current core's node words; each TCB of `T` is a spec TCB with FL4's `STATE` code and `SC`
  word; each SC of `C` is a spec SC whose `scTcb` is FL4's `TCB` word.
  **The idle-SC renaming `scRenA m`**: l4v's idle SC is the constant `idle_sc_ptr` (`Machine_A`, `pptr_base +
  0x3000`), FL4's are per core; in the view of core `m.curCore` that core's idle SC is named `idle_sc_ptr` and every
  other SC by its address (`Ext/MultiCore`: "the view of another core renames it, which is the refinement's
  business"). `scOff`: no FL4 SC lies at `idle_sc_ptr` (FL4's kernel objects lie above FL4's `PPTR_BASE =
  0xffff800000000000`, l4v's `pptr_base` is `0x8000000000`), so the renaming is injective.
* **`MachPlatCA arI MR`** [P] (x86 `MachPlatC`, minimal): `now` is l4v's `getCurrentTime` (`gctValA`, `gctStateA`),
  and `MR` reads only the masks, the oracle positions and the last machine time. Only `now` and `frame`: the S3
  lemmas read nothing else; x86's `irqPending` / `mask1` come with the interrupt relation (S4).
* `AR : A → Fl4SpecA64.ArchState → Prop` (x86 `AR : A → Cr3 → Prop`): the arch relation, a parameter;
  `XTopAtA.ar` asks it of `σ.archState` (AArch64 has no single `Cr3`: the address-space registers of
  `set_vm_root` / `set_stage2_root` are not modelled by the spec, PORTING.md "Remaining").
* **`XTopAtA`** (x86 `XTopAt`, its CSpace / scheduler / placement core): `st` (`StateRelA`), `cdt` (`CdtRelA`),
  `sch` (`SchedRelA`), `ar`, `place` (`PlaceA`).
* **`JAtZA`** (x86 `JAtZB`'s core): `XTopAtA` and the joint facts: `thT` (the typed heap's TCBs are `T`, x86
  `thT` both ways), `csN` (cores `0 .. n-1`, `n ≤ 128`, x86 `JKern.csN` / `csLt` / `cs0`), each core's idle
  thread, idle SC, current thread and current SC in the sets, `ksFit` (x86 `JKern.ksbFit`).
* **The extension records, flat siblings of `JAtZA`** (as x86's `VcpuCore` / `EptCore` beside `JAtZB`), each
  relating `Fl4SpecA64`'s `ext` / VCPU parts to FL4's objects:
  - `VcpuCoreA V` (x86 `VcpuCore`'s `vo` / `vr` / `vb` core): every VCPU of `V` is a spec `vcpu` whose `vcpuTcb`
    is FL4's `TCB` word (+0) and whose `vcpuExt.runCaller` is FL4's `RUN_CALLER` (+0x18); the spec has no other
    VCPU; each TCB's `tcbVcpu` is its `VCPU` word (+3664) and `tcbExt.tcbRunVcpu` its `RUN_VCPU` (+3672);
    every `Vcpu` cap of a slot names a VCPU of `V`.
  - `Stage2CoreA X` (x86 `EptCore`'s `rel` object part / `exte`): every root of `X` is a spec
    `ext (stage2Root _)` and conversely; every `Ept` cap names a root of `X`.
  - `HighVSpaceCoreA Y` (no x86 counterpart): the same for `ext (highVSpace _)` and `HighVSpace` caps.
  The entries of the roots and windows (their PTE relation) are S4.
* `JAtZAX := JAtZA ∧ VcpuCoreA ∧ Stage2CoreA ∧ HighVSpaceCoreA` (x86 `VmEptState`'s shape, flat).

FL4-only invariants (A64 P1's `BXI`, `EntryInvA`, `PlaceA` of S1b, `UbA`) are not repeated here: they are
conjoined beside `JAtZA` (A64-P3 gen 1's R3, `JAtZA := SysInvA ∧ XRelA`); `JAtZA` is the relation half.

Named premises: `MachPlatCA` [P] (a structure, not taken by any theorem here). No definition is an existing one
changed.
-/
import Fl4ProofsA64.P3.StateRelA
import Fl4ProofsA64.P1.QueueSchedStep
import Fl4ProofsA64.P1.QueueSchedInv
import Fl4ProofsA64.P1.QueueCancel
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The ghost sets -/

/-- The typed heap, CDT ghost and object sets of the A64 relation (module docstring; x86 `XSets`). -/
structure XSetsA where
  th : TypedHeapA
  G : MdbGhostA
  T : Set U64
  C : Set U64
  Cs : Set U64
  V : Set U64
  X : Set U64
  Y : Set U64

/-! ## The scheduler relation -/

/-- FL4's thread-state code (`sched.rs` `TS_*`) of a spec thread state (x86 `tsCode`; `ext runningVM` is
`TS_RUNNING_VM = 8`). -/
def tsCodeA : Fl4SpecA64.ThreadState → Nat
  | .inactive => 0
  | .running => 1
  | .restart => 2
  | .blockedOnReceive .. => 3
  | .blockedOnSend .. => 4
  | .blockedOnReply _ => 5
  | .blockedOnNotification _ => 6
  | .idleThreadState => 7
  | .ext .runningVM => 8

/-- An FL4 pointer word as an optional spec reference (`0` is `none`; x86 `Notif.optRef`). -/
def optRefA (w : U64) : Option Fl4SpecA64.ObjRef := if w = 0#u64 then none else some w.bv

/-- **The spec name of an FL4 SC in the view of core `m.curCore`** (module docstring): that core's idle SC is l4v's
`idle_sc_ptr`, every other SC its address. -/
def scRenA (m : Fl4SpecA64.McState) (p : U64) : Fl4SpecA64.ObjRef :=
  if p.bv = m.idleScOf m.curCore then Fl4SpecA64.idleScPtr else p.bv

/-- An FL4 SC word as an optional spec SC reference, renamed. -/
def optScA (m : Fl4SpecA64.McState) (w : U64) : Option Fl4SpecA64.ObjRef :=
  if w = 0#u64 then none else some (scRenA m w)

/-- FL4's `SCHED_ACTION` word (`ACTION_RESUME_CURRENT = 0`, `ACTION_CHOOSE_NEW = 1`, else the thread to switch to)
as the spec's `scheduler_action`. -/
def actOfA (w : U64) : Fl4SpecA64.SchedulerAction :=
  if w = 0#u64 then .resumeCurThread else if w = 1#u64 then .chooseNewThread else .switchThread w.bv

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The scheduler relation, multi-core form** (module docstring). -/
structure SchedRelA (T C Cs : Set U64) (s : S) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  /-- The view is the current core's. -/
  core : m.curCore = (L.cpu s).val
  cpuCs : L.cpu s ∈ Cs
  cur : σ.curThread = (L.curW s).bv
  idle : σ.idleThread = (L.idleW s).bv
  /-- Every core's idle thread is `m`'s (FL4 node `IDLE_THREAD`). -/
  idleOf : ∀ c ∈ Cs, m.idleThreadOf c.val = (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)).bv
  /-- Every core's idle SC is `m`'s (FL4 node `IDLE_SC`). -/
  idleScOf : ∀ c ∈ Cs, m.idleScOf c.val = (L.mem s (L.nodeAt s c layout.node.IDLE_SC)).bv
  csc : σ.curSc = scRenA m (L.cscW s)
  act : σ.schedulerAction = actOfA (L.actionW s)
  time : σ.curTime = (L.curTime s).bv
  /-- Every TCB's affinity is its `AFFINITY` word, and only TCBs have one. -/
  aff : ∀ t ∈ T, m.tcbAffinity t.bv = some (L.mem s (affA t)).val
  affT : ∀ p c, m.tcbAffinity p = some c → ∃ t ∈ T, t.bv = p
  /-- Every TCB of `T` is a spec TCB with FL4's state code and SC (renamed). -/
  tcb : ∀ t ∈ T, ∃ x, σ.kheap t.bv = some (.tcb x) ∧ (L.mem s (stA t)).val = tsCodeA x.tcbState ∧
    x.tcbSchedContext = optScA m (L.mem s (scA t))
  /-- Every SC of `C` is a spec SC (renamed) whose `scTcb` is FL4's `TCB` word. -/
  sc : ∀ c ∈ C, ∃ y n, σ.kheap (scRenA m c) = some (.schedContext y n) ∧ y.scTcb = optRefA (L.mem s (wa c 24#u64))
  /-- No FL4 SC at `idle_sc_ptr` (the renaming is injective). -/
  scOff : ∀ c ∈ C, c.bv ≠ Fl4SpecA64.idleScPtr

end

/-! ## The machine and arch relations -/

/-- The value `getCurrentTime` computes at a machine state (x86 `gctNat`). -/
def gctNatA (ms : Fl4SpecA64.MachineState) : Nat :=
  min (Fl4SpecA64.unat (-(Fl4SpecA64.getCurrentTimeBuffer + 1)))
    (Fl4SpecA64.unat ms.lastMachineTime + Fl4SpecA64.timeOracle (ms.timeState + 1))

/-- The value `getCurrentTime` returns (x86 `gctVal`). -/
def gctValA (ms : Fl4SpecA64.MachineState) : BitVec 64 := BitVec.ofNat 64 (gctNatA ms)

/-- The machine state after `getCurrentTime` (x86 `gctState`). -/
def gctStateA (ms : Fl4SpecA64.MachineState) : Fl4SpecA64.MachineState :=
  { ms with timeState := ms.timeState + 1, lastMachineTime := gctValA ms }

section
variable {A : Type} (arI : machine.Arch A)

/-- **The platform reads the S3 relation uses** [P] (module docstring; x86 `MachPlatC` without `irqPending` /
`mask1`). `MR a ms`: the arch state `a` and the spec machine state `ms` agree on what the platform reads. -/
structure MachPlatCA (MR : A → Fl4SpecA64.MachineState → Prop) : Prop where
  now : ∀ a ms, MR a ms → arI.now a ⦃ r => r.1.bv = gctValA ms ∧ MR r.2 (gctStateA ms) ⦄
  frame : ∀ a ms ms', MR a ms → ms'.irqMasks = ms.irqMasks → ms'.irqState = ms.irqState →
    ms'.timeState = ms.timeState → ms'.lastMachineTime = ms.lastMachineTime → MR a ms'

end

/-! ## `XTopAtA` and `JAtZA` -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The composite relation at the sets `Z`** (module docstring; x86 `XTopAt`'s core). -/
structure XTopAtA (AR : A → Fl4SpecA64.ArchState → Prop) (Z : XSetsA) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  st : StateRelA Z.th (L.mem s) σ
  cdt : CdtRelA Z.th (L.mem s) σ Z.G
  sch : SchedRelA (L := L) Z.T Z.C Z.Cs s σ m
  ar : AR a σ.archState
  place : PlaceA Z.th (L.ksb s)

/-- **The A64 joint relation at the ghosts** (module docstring; x86 `JAtZB`'s core, flat). -/
structure JAtZA (AR : A → Fl4SpecA64.ArchState → Prop) (Z : XSetsA) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop extends XTopAtA (L := L) AR Z s a σ m where
  /-- The typed heap's TCBs are the scheduler's (x86 `thT`, both ways). -/
  thT : ∀ t, Z.th t = some .tcb ↔ t ∈ Z.T
  /-- The cores are `0 .. n - 1`, at most 128 (`MAX_NUM_NODES`; x86 `JKern.csN`, `csLt`, `cs0`). -/
  csN : ∃ n, 0 < n ∧ n ≤ 128 ∧ ∀ c : U64, c ∈ Z.Cs ↔ c.val < n
  /-- Each core's idle thread, idle SC, current thread and current SC are in the sets. -/
  idleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T
  idleC : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_SC) ∈ Z.C
  curT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∈ Z.T
  cscC : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.CUR_SC) ∈ Z.C
  /-- The kernel-state block does not wrap (x86 `JKern.ksbFit`). -/
  ksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64

/-! ## The extension records -/

/-- **The VCPU record** (module docstring; x86 `VcpuCore`'s core). -/
structure VcpuCoreA (Z : XSetsA) (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  obj : ∀ v ∈ Z.V, ∃ x, σ.kheap v.bv = some (.archObj (.vcpu x)) ∧ x.vcpuTcb = optRefA (L.mem s v) ∧
    x.vcpuExt.runCaller = optRefA (L.mem s (wa v 24#u64))
  back : ∀ p x, σ.kheap p = some (.archObj (.vcpu x)) → ∃ v ∈ Z.V, v.bv = p
  tcb : ∀ t ∈ Z.T, ∃ x, σ.kheap t.bv = some (.tcb x) ∧ x.tcbArch.tcbVcpu = optRefA (L.mem s (wa t 3664#u64)) ∧
    x.tcbExt.tcbRunVcpu = optRefA (L.mem s (runVcpuA t))
  cap : ∀ y, IsSlotA Z.th y → ∀ p, capAtA (L.mem s) y = .Vcpu p → p ∈ Z.V

/-- **The Stage-2 record** (module docstring; x86 `EptCore`'s object part). -/
structure Stage2CoreA (Z : XSetsA) (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  obj : ∀ r ∈ Z.X, ∃ es, σ.kheap r.bv = some (.archObj (.ext (.stage2Root es)))
  back : ∀ p es, σ.kheap p = some (.archObj (.ext (.stage2Root es))) → ∃ r ∈ Z.X, r.bv = p
  cap : ∀ y, IsSlotA Z.th y → ∀ p l mp asid va, capAtA (L.mem s) y = .Ept p l mp asid va → p ∈ Z.X

/-- **The `ArmHighVSpace` record** (module docstring; no x86 counterpart). -/
structure HighVSpaceCoreA (Z : XSetsA) (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  obj : ∀ r ∈ Z.Y, ∃ l1, σ.kheap r.bv = some (.archObj (.ext (.highVSpace l1)))
  back : ∀ p l1, σ.kheap p = some (.archObj (.ext (.highVSpace l1))) → ∃ r ∈ Z.Y, r.bv = p
  cap : ∀ y, IsSlotA Z.th y → ∀ p mp asid, capAtA (L.mem s) y = .HighVSpace p mp asid → p ∈ Z.Y

/-- **`JAtZA` with the three extension records** (module docstring; x86 `VmEptState`'s shape). -/
abbrev JAtZAX (AR : A → Fl4SpecA64.ArchState → Prop) (Z : XSetsA) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop :=
  JAtZA (L := L) AR Z s a σ m ∧ VcpuCoreA (L := L) Z s σ ∧ Stage2CoreA (L := L) Z s σ ∧
    HighVSpaceCoreA (L := L) Z s σ

end

end

end Fl4ProofsA64.P3
