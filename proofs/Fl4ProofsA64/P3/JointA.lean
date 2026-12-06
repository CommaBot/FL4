/-
P3 (aarch64, A64-P3 S3 gens 1–2): **the A64 joint relation `JAtZA`** between FL4's AArch64 kernel state (a
`LawfulStore` state `s`, an arch state `a`) and the abstract state (`σ : Fl4SpecA64.State Unit`, the view of one
core, with the multi-core part `m : McState` beside it, `Ext/MultiCore`), and the three extension records beside it.

**Flat and multi-core-ready** (Architect's ruling 08:10Z): every record below is one level of `Prop` fields over
the ghost sets `XSetsA` (one record of sets, as x86's `XSets`); `JAtZA` `extends` `XTopAtA`, so its fields are
read directly (`J.st`, `J.sch`, …). Nothing assumes one core: the spec state is the view of core `L.cpu s`
(`SchedRelA.core`), each core's idle thread and idle SC are `m`'s (`idleOf`, `idleScOf`), every TCB's affinity is
`m`'s (`aff`, `affT`), and each core's current thread and SC are the ghosts `curOf` / `curScOf` (`SchedRelA`) and
typed (`JAtZA.curT`, `cscC`). **One spec view per active serial core** (ruling 08:46Z item 1): `σ` is core
`m.curCore`'s view; `Fl4SpecA64` is not edited.

* `XSetsA` (x86 `XSets`): the typed heap `th`, the CDT ghost `G`, the TCBs `T`, SCs `C`, cores `Cs`, VCPUs `V`,
  Stage-2 roots `X`, `ArmHighVSpace`s `Y`; the per-core ghosts `curOf` / `curScOf` and the hardware root `hw`;
  (gen 3) the per-core ready-queue lists `Q c p` and release-queue lists `R c` (A64 P1's `SchedQueuesInv` ghosts).
* **`SchedRestA Z s σ m`** (gen 3, ruling 09:59Z item 3; x86 `Sched.SchedSpec`'s remaining fields): the view's
  ready queues (domain 0) and release queue are the current core's ghost lists, other domains empty; consumed time,
  reprogram flag, current domain and domain time are FL4's words; each TCB's domain 0 and priority FL4's `PRIO`; a
  nonzero TCB SC word names an SC of `C`; each SC's `sc_refill_max` is its `REFILL_MAX`. A sibling record of
  `SchedRelA` (its signature unchanged), `XTopAtA.rest`.
* **`SchedRelA T C Cs curOf curScOf s σ m`** (x86 `Sched.SchedRel`'s current-thread / SC / TCB-state part,
  `JKern.cur`, and `McState` for the per-core facts x86 has no field for): **each core's** current thread and SC are
  the ghosts `curOf c` / `curScOf c`, its node's `CUR_THREAD` / `CUR_SC` (renamed), with `curOf m.curCore =
  σ.curThread` and `curScOf m.curCore = σ.curSc` (`SchedRelA.curThread` / `curScW` derive x86's `cur` / `csc`); idle
  thread, scheduler action and clock are the current core's node words; each TCB of `T` is a spec TCB with FL4's
  `STATE` code and `SC` word; each SC of `C` is a spec SC whose `scTcb` is FL4's `TCB` word.
  **The idle-SC renaming `scRenA m`**: l4v's idle SC is the constant `idle_sc_ptr` (`Machine_A`, `pptr_base +
  0x3000`), FL4's are per core; in the view of core `m.curCore` that core's idle SC is named `idle_sc_ptr` and every
  other SC by its address (`Ext/MultiCore`: "the view of another core renames it, which is the refinement's
  business"; ruling 08:46Z item 2 approves it). **Injectivity is explicit**: `SchedRelA.scOff` (SCs) and
  `JAtZA.scOffD` (`th`, `V`, `X`, `Y`) ask that nothing but the view's idle SC `m.idleScOf m.curCore` lie at
  `idle_sc_ptr` (`idle_sc_ptr ∉ dom \ {m.idleScOf m.curCore}`), so no two objects alias in `σ.kheap` (`scRenA_inj`).
  (Gen 12: under `specPtr` naming, `idle_sc_ptr` names FL4's `0xffff_8000_0000_3000`, physical page 3, which no
  object but the view's idle SC may occupy.)
* **`MachPlatCA arI MR`** [P] (x86 `MachPlatC`, minimal): `now` is l4v's `getCurrentTime` (`gctValA`, `gctStateA`),
  and `MR` reads only the masks, the oracle positions and the last machine time. Only `now` and `frame`: the S3
  lemmas read nothing else; x86's `irqPending` / `mask1` come with the interrupt relation (S4).
* **`AR : A → HwRootA → Prop`** (x86 `AR : A → Cr3 → Prop`; ruling 08:46Z item 3): the arch relation on a narrow
  hardware-root view, the active Stage-1 root and ASID (`HwRootA`). The spec does not record it (`setVSpaceRoot`
  is a machine op, PORTING.md "Remaining"; x86's spec has `x64_current_cr3`), so it is the ghost `Z.hw`;
  `XTopAtA.ar : AR a Z.hw`. The ASID tables stay with the VSpace relation (S4), the VCPU / Stage-2 / high-window
  roots with the sibling records; the whole `ArchState` is not related.
* **`IrqRelA mem ksb σ`** (gen 3, ruling 09:59Z item 2; x86 `IrqRel`): for FL4's 5376 IRQs, the spec's
  `interrupt_states` is FL4's state word (`ksb + 224 + 8 i`, `irqStOfA` as x86's `irqSt`) and `interrupt_irq_node`
  is FL4's IRQ-node slot (`ksb + 43232 + 32 i`, a one-slot CNode of `th` by `PlaceA.irq`).
* **`XTopAtA`** (x86 `XTopAt`, its CSpace / scheduler / placement core): `st` (`StateRelA`), `cdt` (`CdtRelA`,
  A64 P1's `TreeA` inside, ruling item 4), `sch` (`SchedRelA`), `ar`, `place` (`PlaceA`), `irq` (`IrqRelA`, gen 3), `rest` (`SchedRestA`, gen 3).
* **`JAtZA`** (x86 `JAtZB`'s core): `XTopAtA` and the joint facts: `thT` (the typed heap's TCBs are `T`, x86
  `thT` both ways), `csN` (cores `0 .. n-1`, `n ≤ 128`, x86 `JKern.csN` / `csLt` / `cs0`), each core's idle
  thread, idle SC, current thread and current SC in the sets, `ksFit` (x86 `JKern.ksbFit`), `scOffD` (above),
  (gen 9) `cv` (every slot's CNode / thread cap names a CNode / TCB of `th`, `CapValidA`; x86 `SlotsValid`).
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

**Gen 12 (ruling 15:01Z items 2–3, 15:08Z).** Every object is named in the spec by **`specPtr p`** (`P3/PtrA`;
was `p.bv`): `optRefA`, `scRenA`, `actOfA`, the scheduler relation's thread / SC / affinity names, the queues
(`map specPtr`), the IRQ node, `scOffD`, and the extension records. `idle_sc_ptr` is then the name of the FL4
pointer `0xffff_8000_0000_3000` (`specPtr_eq_idleSc`), which `scOff` / `scOffD` keep free. `XSetsA` gains the VSpace
ghosts `Pp` (pools), `S1` (Stage-1 tables, VS gen 2 Q2's subset of A64 P1's `Tb`) and `Lv`, and **`JAtZA.vs :
VsRelA`** (`P3/VsRelA`) is a field (x86: `VsRel` / `PtRel` inside `JAtZ`), so `JAtZAX` carries the VSpace relation
and every leaf keeps it through `FootNA.vs` / `SpecGlobA.asid` (`P3/FrameA`). `HwTieA` stays a flat predicate
beside `JAtZA` (`P3/VsTieA`, `s2` a parameter).

**Gen 18 (ruling 18:13Z item 4): the `ext` component.** `XSetsA` gains the Stage-2 ghosts `T2` / `Sh2`, and
**`JAtZA.ext : ExtVsRelA`** (`P3/ExtVsDefA`, the merged ExtVsA relation with `wlo`) is a field beside `vs`; every
leaf keeps it through `FootNA.ext` / `SlotApA.ext` (its words are no slot or TCB words) and `ExtVsRelA.of_spec`
(no slot-only or TCB-state spec step touches a root or a page table). `VaOkE` for mapped plain frame caps (ExtVsA
gen 3's `hVa`) is `CapValidA`'s frame arm, so `cv` carries it (`JAtZA.vaOkE`, `P3/FrameA`).

FL4-only invariants (A64 P1's `BXI`, `EntryInvA`, `SysL`) are not repeated here (ruling item 5): they stay beside
`JAtZA` and are combined at entry level as `SysInvA ∧ JAtZAX` (`P3/EntryA`).

Named premises: `MachPlatCA` [P] (a structure, not taken by any theorem here). No definition is an existing one
changed.
-/
import Fl4ProofsA64.P3.StateRelA
import Fl4ProofsA64.P3.VsRelA
import Fl4ProofsA64.P3.ExtVsDefA
import Fl4ProofsA64.P3.VsUniqA
import Fl4ProofsA64.P1.QueueSchedStep
import Fl4ProofsA64.P1.QueueSchedInv
import Fl4ProofsA64.P1.QueueCancel
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The ghost sets -/

/-- **The hardware-root view** (module docstring; x86 `Cr3`): the active Stage-1 root and its ASID (`none` for the
global user VSpace with the reserved VMID, `set_global_user_vspace`), as `set_vm_root` / `arm_context_switch` install
them (`setVSpaceRoot`). -/
structure HwRootA where
  root : Fl4SpecA64.ObjRef
  asid : Option Fl4SpecA64.Asid

/-- The typed heap, CDT ghost, object sets and per-core ghosts of the A64 relation (module docstring; x86 `XSets`). -/
structure XSetsA where
  th : TypedHeapA
  G : MdbGhostA
  T : Set U64
  C : Set U64
  Cs : Set U64
  V : Set U64
  X : Set U64
  Y : Set U64
  /-- Each core's current thread (node `CUR_THREAD`; ruling 08:46Z item 1). -/
  curOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef
  /-- Each core's current SC, named in the view (`scRenA`) (node `CUR_SC`). -/
  curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef
  /-- The hardware root installed last (the spec does not model it: `setVSpaceRoot` is a machine op). -/
  hw : HwRootA
  /-- (gen 3) The ready queues of each core and priority, as ghost lists (A64 P1's `SchedQueuesInv` `Q`). -/
  Q : U64 → U64 → List U64
  /-- (gen 3) The release queue of each core (A64 P1's `SchedQueuesInv` `R`). -/
  R : U64 → List U64
  /-- (gen 12) The ASID pools `VsRelA` relates (A64 P1's `VsTy` `Pp`). -/
  Pp : Set U64
  /-- (gen 12) The Stage-1 page tables `VsRelA` relates (VS gen 2 Q2: a subset of A64 P1's `VsTy` `Tb`, which also
  holds the high windows' level-0 tables and kernel tables). -/
  S1 : Set U64
  /-- (gen 12) Their depths (0 = a root, 3 = the last level; A64 P1's `Lv`). -/
  Lv : U64 → Nat
  /-- (gen 18, ruling 18:13Z item 4) The Stage-2 page tables `ExtVsRelA` relates (the `Cap::PageTable`s mapped below
  a Stage-2 root; ExtVsA gen 1's ghost `T2`). -/
  T2 : Set U64
  /-- (gen 18) The shift of the addresses an entry of a Stage-2 table maps (ExtVsA gen 1's ghost `Sh2`). -/
  Sh2 : U64 → Nat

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
def optRefA (w : U64) : Option Fl4SpecA64.ObjRef := if w = 0#u64 then none else some (specPtr w)

/-- **The spec name of an FL4 SC in the view of core `m.curCore`** (module docstring): that core's idle SC is l4v's
`idle_sc_ptr`, every other SC its address. -/
def scRenA (m : Fl4SpecA64.McState) (p : U64) : Fl4SpecA64.ObjRef :=
  if specPtr p = m.idleScOf m.curCore then Fl4SpecA64.idleScPtr else specPtr p

/-- **The renaming is injective** off `idle_sc_ptr` (ruling 08:46Z item 2): two FL4 pointers, each the view's idle SC
or off `idle_sc_ptr`, with the same spec name are equal. -/
theorem scRenA_inj (m : Fl4SpecA64.McState) {p q : U64}
    (hp : specPtr p ≠ m.idleScOf m.curCore → specPtr p ≠ Fl4SpecA64.idleScPtr)
    (hq : specPtr q ≠ m.idleScOf m.curCore → specPtr q ≠ Fl4SpecA64.idleScPtr) (h : scRenA m p = scRenA m q) : p = q := by
  unfold scRenA at h
  by_cases ep : specPtr p = m.idleScOf m.curCore
  · by_cases eq : specPtr q = m.idleScOf m.curCore
    · exact specPtr_inj (ep.trans eq.symm)
    · rw [if_pos ep, if_neg eq] at h; exact absurd h.symm (hq eq)
  · by_cases eq : specPtr q = m.idleScOf m.curCore
    · rw [if_neg ep, if_pos eq] at h; exact absurd h (hp ep)
    · rw [if_neg ep, if_neg eq] at h; exact specPtr_inj h

/-- An FL4 SC word as an optional spec SC reference, renamed. -/
def optScA (m : Fl4SpecA64.McState) (w : U64) : Option Fl4SpecA64.ObjRef :=
  if w = 0#u64 then none else some (scRenA m w)

/-- FL4's `SCHED_ACTION` word (`ACTION_RESUME_CURRENT = 0`, `ACTION_CHOOSE_NEW = 1`, else the thread to switch to)
as the spec's `scheduler_action`. -/
def actOfA (w : U64) : Fl4SpecA64.SchedulerAction :=
  if w = 0#u64 then .resumeCurThread else if w = 1#u64 then .chooseNewThread else .switchThread (specPtr w)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The scheduler relation, multi-core form** (module docstring). -/
structure SchedRelA (T C Cs : Set U64) (curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef) (s : S)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  /-- The view is the current core's. -/
  core : m.curCore = (L.cpu s).val
  cpuCs : L.cpu s ∈ Cs
  /-- Every core's current thread is its node's `CUR_THREAD` (ruling 08:46Z item 1). -/
  curOfW : ∀ c ∈ Cs, curOf c.val = specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD))
  /-- Every core's current SC is its node's `CUR_SC`, renamed. -/
  curScOfW : ∀ c ∈ Cs, curScOf c.val = scRenA m (L.mem s (L.nodeAt s c layout.node.CUR_SC))
  /-- The view's current thread and SC are its core's. -/
  cur : curOf m.curCore = σ.curThread
  csc : curScOf m.curCore = σ.curSc
  idle : σ.idleThread = specPtr (L.idleW s)
  /-- Every core's idle thread is `m`'s (FL4 node `IDLE_THREAD`). -/
  idleOf : ∀ c ∈ Cs, m.idleThreadOf c.val = specPtr (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD))
  /-- Every core's idle SC is `m`'s (FL4 node `IDLE_SC`). -/
  idleScOf : ∀ c ∈ Cs, m.idleScOf c.val = specPtr (L.mem s (L.nodeAt s c layout.node.IDLE_SC))
  act : σ.schedulerAction = actOfA (L.actionW s)
  time : σ.curTime = (L.curTime s).bv
  /-- Every TCB's affinity is its `AFFINITY` word, and only TCBs have one. -/
  aff : ∀ t ∈ T, m.tcbAffinity (specPtr t) = some (L.mem s (affA t)).val
  affT : ∀ p c, m.tcbAffinity p = some c → ∃ t ∈ T, specPtr t = p
  /-- Every TCB of `T` is a spec TCB with FL4's state code and SC (renamed). -/
  tcb : ∀ t ∈ T, ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ (L.mem s (stA t)).val = tsCodeA x.tcbState ∧
    x.tcbSchedContext = optScA m (L.mem s (scA t))
  /-- Every SC of `C` is a spec SC (renamed) whose `scTcb` is FL4's `TCB` word. -/
  sc : ∀ c ∈ C, ∃ y n, σ.kheap (scRenA m c) = some (.schedContext y n) ∧ y.scTcb = optRefA (L.mem s (wa c 24#u64))
  /-- No SC but the view's idle SC is at `idle_sc_ptr` (the renaming is injective on `C`; ruling 08:46Z item 2). -/
  scOff : ∀ c ∈ C, specPtr c ≠ m.idleScOf m.curCore → specPtr c ≠ Fl4SpecA64.idleScPtr

/-- The view's current thread is the current core's `CUR_THREAD` (x86 `SchedRel.cur`). -/
theorem SchedRelA.curThread {T C Cs : Set U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (h : SchedRelA (L := L) T C Cs curOf curScOf s σ m) :
    σ.curThread = specPtr (L.curW s) := by
  rw [← h.cur, h.core]; exact h.curOfW _ h.cpuCs

/-- The view's current SC is the current core's `CUR_SC`, renamed. -/
theorem SchedRelA.curScW {T C Cs : Set U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (h : SchedRelA (L := L) T C Cs curOf curScOf s σ m) :
    σ.curSc = scRenA m (L.cscW s) := by
  rw [← h.csc, h.core]; exact h.curScOfW _ h.cpuCs

/-- **The rest of the scheduler relation** (gen 3, ruling 09:59Z item 3; x86 `Sched.SchedSpec`'s `rq`, `rqDom`,
`rel`, `consumed`, `repr`, `curDom`, `domTime`, `tcb`'s domain / priority, `scMem`, and `ScRelW`'s `sc_refill_max`):
a sibling of `SchedRelA` over the same ghosts, so `SchedRelA`'s signature stays. The spec's ready queues of domain 0
and its release queue are the **current core's** ghost lists (`Z.Q (L.cpu s)`, `Z.R (L.cpu s)`; the other cores'
lists are other views' queues), other domains' queues are empty (FL4 has one domain, as on x86_64); the consumed
time and reprogram flag are the current core's node words `CONSUMED` (+40) / `REPROGRAM` (+56); the current domain
and domain time are the kernel-global `CUR_DOMAIN` (+8) / `DOMAIN_TIME` (+16) words; each TCB's domain is 0 and its
priority FL4's `PRIO` word; a TCB's nonzero SC word names an SC of `C`; each SC's `sc_refill_max` is its
`REFILL_MAX` word (+72). The ghost lists are tied to FL4's queue words by A64 P1's `SchedQueuesInv` at entry level
(`JEntA.sq`). -/
structure SchedRestA (Z : XSetsA) (s : S) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  rq : ∀ p : U64, p.val < 256 → σ.readyQueues 0 (BitVec.ofNat 8 p.val) = (Z.Q (L.cpu s) p).map specPtr
  rqDom : ∀ d p, d ≠ 0 → σ.readyQueues d p = []
  rel : σ.releaseQueue = (Z.R (L.cpu s)).map specPtr
  consumed : σ.consumedTime = (L.mem s (L.nodeAt s (L.cpu s) layout.node.CONSUMED)).bv
  repr : σ.reprogramTimer = decide (L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64)
  curDom : σ.curDomain = 0 ∧ L.mem s (wa (L.ksb s) 8#u64) = 0#u64
  domTime : σ.domainTime = (L.mem s (wa (L.ksb s) 16#u64)).bv
  prio : ∀ t ∈ Z.T, ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ x.tcbDomain = 0 ∧ L.mem s (domA t) = 0#u64 ∧
    (L.mem s (prioA t)).val = x.tcbPriority.toNat
  scMem : ∀ t ∈ Z.T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scA t) ∈ Z.C
  refillMax : ∀ c ∈ Z.C, ∃ y n, σ.kheap (scRenA m c) = some (.schedContext y n) ∧
    y.scRefillMax = (L.mem s (wa c 72#u64)).val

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

/-! ## The IRQ relation -/

/-- Offset of IRQ `i`'s state word in the kernel-state block (`interrupt::state_off`: `ks::IRQ_STATE + 8 i`,
`IRQ_STATE` = 224 on AArch64; x86 `irqOff`). -/
def irqOffA (i : U64) : U64 := wa 224#u64 (core.num.U64.wrapping_mul i 8#u64)

/-- Address of IRQ `i`'s state word (x86 `irqStA`). -/
def irqWordA (ksb i : U64) : U64 := wa ksb (irqOffA i)

/-- FL4's IRQ state word as the spec's state (`interrupt.rs`: 0 inactive, 1 signal, 2 timer; FL4's IPI state 3 and
`IRQ_RESERVED` = 4 are reserved; x86 `irqSt`). -/
def irqStOfA (w : U64) : Fl4SpecA64.IrqState :=
  if w = 0#u64 then .irqInactive else if w = 1#u64 then .irqSignal else if w = 2#u64 then .irqTimer
  else .irqReserved

/-- **The IRQ relation** (gen 3, ruling 09:59Z item 2; x86 `IrqRel`, there for 128 IRQs): for each of FL4's 5376
IRQs, the spec's `interrupt_states` is FL4's state word and the spec's IRQ node slot is FL4's IRQ-node slot
`ksb + 43232 + 32 i` (a one-slot CNode of `th`, `PlaceA.irq`, so the CSpace relation covers its cap). The spec IRQ
is the 13-bit `irq` of `i`. -/
structure IrqRelA (mem : U64 → U64) (ksb : U64) (σ : Fl4SpecA64.State Unit) : Prop where
  st : ∀ i : U64, i.val < 5376 → σ.interruptStates (BitVec.ofNat 13 i.val) = irqStOfA (mem (irqWordA ksb i))
  node : ∀ i : U64, i.val < 5376 →
    σ.interruptIrqNode (BitVec.ofNat 13 i.val) = specPtr (Fl4ProofsA64.P1.irqSlotA ksb i)
  /-- (record edit #5) The spec's IRQ node above FL4's 5376 IRQs is the boot one (never written). -/
  nodeHi : ∀ i : Fl4SpecA64.Irq, 5376 ≤ i.toNat →
    σ.interruptIrqNode i = specPtr (Fl4ProofsA64.P1.irqSlotA ksb ⟨BitVec.ofNat 64 i.toNat⟩)

theorem irqStOfA_inactive (w : U64) : irqStOfA w = .irqInactive ↔ w = 0#u64 := by
  unfold irqStOfA; split_ifs <;> simp_all

/-- An IRQ state word by value (x86 `irqStA_val`). -/
theorem irqWordA_val {kb i : U64} (hf : kb.val + ksSizeA ≤ 2 ^ 64) (hi : i.val < 5376) :
    (irqWordA kb i).val = kb.val + 224 + 8 * i.val := by
  unfold irqWordA irqOffA
  unfold ksSizeA at hf
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

/-! ## `XTopAtA` and `JAtZA` -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A pointer of the related objects other than the SCs: `th`'s objects (so `T`'s, `thT`), the VCPUs, the Stage-2
roots and the high windows. -/
def InDomA (Z : XSetsA) (p : U64) : Prop := Z.th p ≠ none ∨ p ∈ Z.V ∨ p ∈ Z.X ∨ p ∈ Z.Y

/-- **The composite relation at the sets `Z`** (module docstring; x86 `XTopAt`'s core). -/
structure XTopAtA (AR : A → HwRootA → Prop) (Z : XSetsA) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  st : StateRelA Z.th (L.mem s) σ
  cdt : CdtRelA (L := L) _ Z.th s σ Z.G
  sch : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ m
  ar : AR a Z.hw
  place : PlaceA Z.th (L.ksb s)
  /-- (gen 3) The IRQ states and IRQ node (x86 `VsP.irq`). -/
  irq : IrqRelA (L.mem s) (L.ksb s) σ
  /-- (gen 3) The rest of the scheduler relation. -/
  rest : SchedRestA (L := L) Z s σ m

/-- **The A64 joint relation at the ghosts** (module docstring; x86 `JAtZB`'s core, flat). -/
structure JAtZA (AR : A → HwRootA → Prop) (Z : XSetsA) (s : S) (a : A)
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
  /-- No object of `th`, `V`, `X` or `Y` but the view's idle SC is at `idle_sc_ptr` (ruling 08:46Z item 2: with
  `SchedRelA.scOff`, `idle_sc_ptr ∉ dom \ {m.idleScOf m.curCore}`, so no two objects alias in `σ.kheap`). -/
  scOffD : ∀ p, InDomA Z p → specPtr p ≠ m.idleScOf m.curCore → specPtr p ≠ Fl4SpecA64.idleScPtr
  /-- (gen 9) **Every slot's CNode / thread cap names a CNode / TCB of `th`** (`CapValidA`; x86 `SlotsValid`): what
  the CSpace walk (`P3/LookupA`) needs to read the CNodes it reaches through the CSpace relation. -/
  cv : ∀ y, IsSlotA Z.th y → CapValidA Z.th (capAtA (L.mem s) y)
  /-- A root cap names a depth-0 Stage-1 table, including before ASID assignment. -/
  pml : ∀ y, IsSlotA Z.th y → ∀ p mp asid, capAtA (L.mem s) y = .Pml4 p mp asid → p ∈ Z.S1 ∧ Z.Lv p = 0
  /-- (gen 12, ruling 15:01Z item 3 / 15:08Z) **The VSpace relation** (`P3/VsRelA`, VS gens 1–4; x86 `VsRel` +
  `PtRel` inside x86's `JAtZ`): FL4's ASID table, pools `Z.Pp`, Stage-1 tables `Z.S1` (depths `Z.Lv`) and the high
  windows `Z.Y` against the spec's ASID table, `ASIDPool` / `PageTable` objects and `ext (highVSpace _)` windows. -/
  vs : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s) (L.ksb s) σ
  /-- (gen 18, ruling 18:13Z item 4) **The Stage-2 / high-window relation** (`P3/ExtVsDefA`, ExtVsA gens 1–3; x86
  `EptRel` inside `VmEptState`): FL4's Stage-2 roots `Z.X`, Stage-2 tables `Z.T2` (shifts `Z.Sh2`) and the high
  windows' level-0 entries (511 the table descriptor of the level-1 table, `wl0`; 0..255 zero, `wlo`) against the
  spec's `stage2Root` objects and normal `PageTable`s. The address half of the integration (`VaOkE` for every mapped
  plain frame cap) is `cv` (`CapValidA`'s frame arm). -/
  ext : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s) σ
  /-- (Stage 5, `vsinv`) **The VSpace contract record** (`P3/VsUniqA`): a mapped page-table cap's reachable table
  references are on its walk (Stage-2 and Stage-1 / window tables), an unmapped one names an untracked table. -/
  vsu : VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s) (L.ksb s) σ

/-! ## The extension records -/

/-- **The VCPU record** (module docstring; x86 `VcpuCore`'s core). -/
structure VcpuCoreA (Z : XSetsA) (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  obj : ∀ v ∈ Z.V, ∃ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) ∧ x.vcpuTcb = optRefA (L.mem s v) ∧
    x.vcpuExt.runCaller = optRefA (L.mem s (wa v 24#u64))
  back : ∀ p x, σ.kheap p = some (.archObj (.vcpu x)) → ∃ v ∈ Z.V, specPtr v = p
  tcb : ∀ t ∈ Z.T, ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ x.tcbArch.tcbVcpu = optRefA (L.mem s (wa t 3664#u64)) ∧
    x.tcbExt.tcbRunVcpu = optRefA (L.mem s (runVcpuA t))
  cap : ∀ y, IsSlotA Z.th y → ∀ p, capAtA (L.mem s) y = .Vcpu p → p ∈ Z.V

/-- **The Stage-2 record** (module docstring; x86 `EptCore`'s object part). -/
structure Stage2CoreA (Z : XSetsA) (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  obj : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es)))
  back : ∀ p es, σ.kheap p = some (.archObj (.ext (.stage2Root es))) → ∃ r ∈ Z.X, specPtr r = p
  cap : ∀ y, IsSlotA Z.th y → ∀ p l mp asid va, capAtA (L.mem s) y = .Ept p l mp asid va → p ∈ Z.X

/-- **The `ArmHighVSpace` record** (module docstring; no x86 counterpart). -/
structure HighVSpaceCoreA (Z : XSetsA) (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  obj : ∀ r ∈ Z.Y, ∃ l1, σ.kheap (specPtr r) = some (.archObj (.ext (.highVSpace l1)))
  back : ∀ p l1, σ.kheap p = some (.archObj (.ext (.highVSpace l1))) → ∃ r ∈ Z.Y, specPtr r = p
  cap : ∀ y, IsSlotA Z.th y → ∀ p mp asid, capAtA (L.mem s) y = .HighVSpace p mp asid → p ∈ Z.Y

/-- **`JAtZA` with the three extension records** (module docstring; x86 `VmEptState`'s shape). -/
abbrev JAtZAX (AR : A → HwRootA → Prop) (Z : XSetsA) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop :=
  JAtZA (L := L) AR Z s a σ m ∧ VcpuCoreA (L := L) Z s σ ∧ Stage2CoreA (L := L) Z s σ ∧
    HighVSpaceCoreA (L := L) Z s σ

end

end

end Fl4ProofsA64.P3
