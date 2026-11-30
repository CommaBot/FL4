/-
# P2 (AArch64 top, stage 2): **FL4 (AArch64) end to end under rules 7 and 8, with the hardware step** (`serializable_fl4_localVA`)

The stage-2 top: `fl4LocVA`, FL4's AArch64 local paths over a map instance `M : VMapA` (P2-A64V's `OwnMapV` at
integration, `P2/E2EVA.lean`), each `own`-level path cut and lifted to `M.ow` (`cutLiftVA`), the `vq` slot for
paths stated for `M.ow` (P2-A64V's `vxa_localPathV` at integration), executions with hardware steps (`ExecVA`).

| slot | path | lift (`CutOK`) |
|---|---|---|
| `vmF` | `vm_localPath` (`VmFPremVA`) | `av` = **`vm_avoidW7`**, `dec` = **`vm_avDecA`** (proved), `prog` = `IsProg.on vm_isProg` (proved) |
| `vmR` | `rr_localPathG2` (`RrPremVX`) | **`rr_cutOK`** (`P2/CutRrA.lean`: `rr_avoidW7`, `rr_avDecA`, `prog`; proved, no [W]) |
| `io` | none (x86_64 only) | — |
| `st` | `set_timer_localPathG2` (`StPremVA`) | `av` = **`set_timer_avoidW7`** (proved), `dec` = `StPremVA.dec` (hypothesis, ruling), `prog` = `IsProg.on st_isProg` (proved) |
| `irq` | `irq_localPathG4` (`IrqPremVA`, the fire case folded in) | `av` = **`irq_avoidW7G4`** (proved, no [W]), `dec` = `IrqPremVA.dec` (hypothesis, ruling), `prog` = `IsProg.on irq_isProg` (proved) |
| `sl` | `sl_localPathG2` (`SlPremVX`, entry states `SlEntA`) | **`sl_cutOK`** (`P2/CutSlA.lean`: `sl_avoidW7`, `sl_avDecA`, `prog`; proved, no [W]) |
| `nbw` | `nbw_localPathG` (`NbwPremVX`, entry states `NbwPre`) | **`nbw_cutOK`** (`P2/CutNbwA.lean`: `nbw_avoidW7`, `nbw_avDecA`, `prog`; proved, no [W]) |
| `vq` | any `SlotNA M ν` (`vxa_localPathV` at integration, `P2/E2EFl4VX.lean`) | none (stated for `M.ow`) |

**`VcPremA`** (P2-A64X gen 4), the VCPU premises every slot shares, one record at the slot's entry states `Pre` and
P1's TCB set `T` (each slot's premise record has it as `vc`, no predicate repeated per slot): `vu` [J] (`VcU`: no
user word is a VCPU word), `tt` [J] (the layout's TCBs are P1's, `vm_avoidW`'s `hTT`), `rve` [J] (P1's `RunVcpuInv`
at every entry state), `nuk` [J] (`SlNUK` at every entry state), `vqU` [J] (`VcUF`: an aligned user write keeps
`VcEnt` / `VcOut` at the entry states; they read the TCBs' `VCPU` words, the current-thread node word and the ASID
table / pools, which P1's typed heap places outside user memory). `VcNone` [J] is the map instance's `M.vn`.

Premise records (beside the stage-1 ones, `E2EFl4A`'s `VmFPremA` / `StPremA`, kept as `base`):
* `VmFPremVA`: `base`, `vc`;
* `StPremVA`: `base`, `vc`, **`dec`**: `AvDecA` of the path — a hypothesis of the lift for now (the Architect's
  ruling of 22:13Z: it becomes a theorem once #133, the x86_64 decline walks over narrowed read sets, merges and the
  generator regenerates their A64 copies; P2-A64E gen 4's stop-first finding);
* `IrqPremVA` (P2-A64X gen 3: no stage-1 `IrqPremA` base, whose fire-case premises `F` / `Fm` [W]
  `irq_localPathG4` discharges, and no `FW7` [W], now the theorem `irq_fw7`, `P2/AvoidW7Fire.lean`):
  `irq_localPathG4`'s entry premises `eu` [J], `lk` [P], `pl` [P] (`PlanLk`), `ol` [J] (`ObjLay`), `ub` [J]
  (IPC buffers), `sl` [J] (`SlotLay`), `vc` (its `rve` is `irq_localPathG4`'s `RunVcpuInv`), **`dec`** (as
  `StPremVA.dec`);
* `RrPremVX` (P2-A64X gen 4): `rr_localPathG2`'s `hmA` [J], `huf` [J]; `vc`;
* `SlPremVX` (P2-A64X gen 4): `sl_localPathG2`'s `hSt` [P], `hX` [J] (`RegionOKX`), `hSe` [J] (`SlSets`), `hUu` [J],
  `huf` [J]; `vc` (its `nuk` is `hNk`, its `vu` is `VcU`); the entry bundles `SlPreB` / `SlEntJ` / `SlHereJ` /
  `SlAccK` are the slot's entry states `SlEntA`;
* `NbwPremVX` (P2-A64X gen 4): `nbw_localPathG`'s `hLA` [J] (`IoLayA`), `hmA` [J], `huf` [J]; `vc`; the entry states
  are `NbwPre`.

**`serializable_fl4_localVA`** (section variables `st` [L], `ar`, `hA : P0.ArchTotal ar`, `hm : MasksWr st` [P], `M`):

```
theorem serializable_fl4_localVA {ν} (vq : SlotNA M ν) {s0 s} {K0 K : M.KV}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0)
    (h : ExecVA M (fun _ _ => True) ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm)) s0 K0 s K)
    (hq : NoLoc s) : RunAll s.log s0.mem s.mem
```
(P2-A64X gen 14: the trivial epoch predicate `fun _ _ => True`, `E2EVA`'s module docstring.)
Premises: `hA`, `hm` [P]; the map instance `M` (`ROK` [J], its `base` / `user` / `vn` [J] facts and `OwnVSpec`, all
theorems of P2-A64V's `OwnMapVcpu` once rule 8 is widened by `FpOffA`); `ExecVA`'s `Fl4StepVA` per core step (`arm`
[P], `start` [P]: a start of a slot is at a state with the path's `Pre`, `VcEnt` (`vof` [J], `ctub` [P]) and `VcOut`
[J], `vmFSlotVA_startAt` / `rrSlotVA_startAt` / `stSlotVA_startAt` / `irqSlotVA_startAt` / `slSlotVA_startAt` /
`nbwSlotVA_startAt`; `ser` [J]; `keep`) and `HwStepVA` [P] per hardware step; per slot the records above (with
`VcPremA`) and the stage-1 ones of the VM-fault / `TCB_SetTimer` slots (`lay` / `mA` / `uf` / `eu` / `nu` [J], `lk`
[P]); `vq`'s own. No [W].
-/
import Fl4ProofsA64.P2.E2EFamVA
import Fl4ProofsA64.P2.E2EFl4A
import Fl4ProofsA64.P2.AvoidW7AVm
import Fl4ProofsA64.P2.AvoidW7Fire
import Fl4ProofsA64.P2.CutSlA
import Fl4ProofsA64.P2.CutNbwA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.OwnMap (KLayout RegionOK fld oAFFINITY)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Init ArmInv NoLoc RunAll)

noncomputable section
open Classical

/-! ## Indices of the ReplyRecv / syscall_local / NBWait slots (P2-A64X gen 4) -/

/-- VM ReplyRecv: the found reply and endpoint, P1's sets and the locks. -/
structure RrArgA (S : Type) : Type where
  rptr : U64
  ep : U64
  T : Set U64
  Cs : Set U64
  Ω : Set U64
  Sg : Set U64
  Rp : Set U64
  Scs : Set U64
  Nt : Set U64
  Ac : Set U64
  H : Heap
  Z : U64 → Nat
  Locks : S → U64 → Prop

/-- syscall_local: the syscall number, the found pair, P1's sets, the locks and the arch value of the chain. -/
structure SlArgA (S A : Type) : Type where
  n : I64
  found : U64 × U64
  T : Set U64
  Cs : Set U64
  Ω : Set U64
  U : Set U64
  Sg : Set U64
  Rp : Set U64
  Scs : Set U64
  Nt : Set U64
  Ac : Set U64
  H : Heap
  Z : U64 → Nat
  Locks : S → U64 → Prop
  a0 : A

/-- NBWait: the syscall number, the notification, P1's sets and the locks. -/
structure NbwArgA (S : Type) : Type where
  number : I64
  n : U64
  T : Set U64
  Cs : Set U64
  Ω : Set U64
  Sg : Set U64
  Rp : Set U64
  Scs : Set U64
  Nt : Set U64
  Ac : Set U64
  H : Heap
  Z : U64 → Nat
  Locks : S → U64 → Prop

section fam
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- The syscall_local entry states: `sl_localPathG2`'s `SlPreB` / `SlEntJ` / `SlHereJ` / `SlAccK`. -/
def SlEntA (i : SlArgA S A) (K : KLayout) (m : U64 → U64) (s : S) : Prop :=
  SlPreB (st := st) ar K i.Locks m i.n i.found i.T i.Cs i.Ω i.U i.Sg i.Rp i.Scs i.Nt i.Ac i.H i.Z s ∧
    SlEntJ (st := st) K i.Locks i.found s ∧ SlHereJ (st := st) K i.Z i.Scs i.found s ∧
    SlAccK (st := st) ar K i.Locks i.found s

variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st) (M : VMapA)

/-! ## Premise records -/

/-- **The VCPU premises every slot shares at `K`** (P2-A64X gen 4: one record for all slots, at the slot's entry
states `Pre` and P1's TCB set `T`). -/
structure VcPremA (T : Set U64) (K : M.KV) (Pre : S → Prop) : Prop where
  /-- [J] no user word is a VCPU word (`VcU`, the Architect's ruling of 00:25Z). -/
  vu : VcU (M.toK K) (M.Vc K)
  /-- [J] the layout's TCBs are P1's (`vm_avoidW`'s `hTT`). -/
  tt : ∀ t, (M.toK K).heap t = some .tcb → t ∈ T
  /-- [J] P1's `RunVcpuInv` at every entry state. -/
  rve : ∀ s, Pre s → RunVcpuInv st T s
  /-- [J] the kernel globals, ASID table and pools the paths read are not user words (`SlNUK`), at every entry
  state. -/
  nuk : ∀ s, Pre s → SlNUK (L := L) (M.toK K) s
  /-- [J] `VcEnt` / `VcOut` kept by aligned user writes (`VcUF`). -/
  vqU : VcUF st (M.toK K) (M.Vc K) (M.vcpuOf K) Pre

/-- **VM fault's stage-2 premises at `(K, m)`**. -/
structure VmFPremVA (i : VmFArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  base : VmFPremA st ar i (M.toK K) m
  /-- The shared VCPU premises (`VcPremA`). -/
  vc : VcPremA st M i.T K (VmPre st ar (M.toK K) i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks)

/-- **`TCB_SetTimer`'s stage-2 premises at `(K, m)`**. -/
structure StPremVA (i : StArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  base : StPremA st i (M.toK K) m
  /-- The shared VCPU premises (`VcPremA`). -/
  vc : VcPremA st M i.T K (StEntK (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.target m)
  /-- The declines at the cut (`AvDecA`): a hypothesis of the lift until #133's narrowed decline walks are
  regenerated for AArch64 (module docstring). -/
  dec : ∀ hK : M.ROK K, AvDecA (M.toK K) (M.Vc K) (M.vcpuOf K)
    (set_timer_localPathG2 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (target := i.target) (m := m) (lk := i.lk)
      ar i.n hA (M.base K hK) (M.user K hK) hm base.eu base.lk base.nu)

/-- **The timer interrupt's stage-2 premises at `(K, m)`** (`irq_localPathG4`'s entry premises; P2-A64X gen 3). -/
structure IrqPremVA (i : IrqArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] `IrqEnt` kept by aligned user writes. -/
  eu : ∀ s b v, IrqEnt (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq s → b ∈ (M.toK K).user →
    Aligned b → IrqEnt (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq (L.wr s b v)
  /-- [P] the locks are kept by user writes. -/
  lk : ∀ s b v, b ∈ (M.toK K).user → i.lk (L.wr s b v) = i.lk s
  /-- [P] the plan's notification / endpoint / reply locks are held (`PlanLk`). -/
  pl : PlanLk i.lk i.pl
  /-- [J] endpoints and replies lie in their object regions (`ObjLay`). -/
  ol : ObjLay (M.toK K) i.H i.Rp
  /-- [J] at every entry state, a user-word set with P1 `UserOK` holding every TCB's IPC buffer. -/
  ub : ∀ s, IrqEntM (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m s →
    ∃ U : Set U64, UserOK st i.T i.Cs i.Ω i.H U s ∧
      ∀ y ∈ i.T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄
  /-- [J] the slot words of this core's threads lie in TCB slot regions (`SlotLay`). -/
  sl : ∀ s, IrqEntM (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m s → SlotLay (M.toK K) st i.T s
  /-- The shared VCPU premises (`VcPremA`; `RunVcpuInv` is its `rve`). -/
  vc : VcPremA st M i.T K (IrqEntM (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m)
  /-- The declines at the cut (`AvDecA`): a hypothesis of the lift until #133 (as `StPremVA.dec`). -/
  dec : ∀ hK : M.ROK K, AvDecA (M.toK K) (M.Vc K) (M.vcpuOf K)
    (irq_localPathG4 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (irq := i.irq) (m := m) (pl := i.pl) (lk := i.lk)
      ar hA (M.base K hK) (M.user K hK) hm eu lk pl ol ub sl vc.rve)

/-! ## The slots -/

/-- **VM fault slot, lifted** (`vm_avoidW7`, `vm_avDecA`: no [W]). -/
def vmFSlotVA : SlotCA M (VmFArgA S) where
  Prem i K m := VmFPremVA st ar M i K m
  path i K m hK h :=
    vm_localPath (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (U := i.U) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (Locks := i.Locks) (m0 := m)
      ar hA (M.base K hK) (M.user K hK) h.base.lay (addr := i.addr) (code := i.code) hm h.base.mA h.base.uf
  C i K m hK h :=
    { av := vm_avoidW7 ar hA (M.base K hK) (M.user K hK) h.base.lay hm h.base.mA h.base.uf (M.vn K hK) h.vc.tt
      dec := vm_avDecA ar hA (M.base K hK) (M.user K hK) h.base.lay hm h.base.mA h.base.uf (M.vn K hK)
      prog := IsProg.on (vm_isProg S i.addr i.code) _ _ _
      vqU := fun s b v hp hq hb ha => h.vc.vqU s b v hp hq.1 hq.2 hb ha }

/-- **`TCB_SetTimer` slot, lifted** (`set_timer_avoidW7`: no [W]; `AvDecA` from the premise record). -/
def stSlotVA : SlotCA M (StArgA S) where
  Prem i K m := StPremVA st ar hA hm M i K m
  path i K m hK h :=
    set_timer_localPathG2 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (target := i.target) (m := m) (lk := i.lk)
      ar i.n hA (M.base K hK) (M.user K hK) hm h.base.eu h.base.lk h.base.nu
  C i K m hK h :=
    { av := set_timer_avoidW7 ar i.n hA (M.base K hK) (M.user K hK) hm h.base.eu h.base.lk h.base.nu (M.vn K hK)
      dec := h.dec hK
      prog := IsProg.on (st_isProg S i.n i.target) _ _ _
      vqU := fun s b v hp hq hb ha => h.vc.vqU s b v hp hq.1 hq.2 hb ha }

/-- **Timer interrupt slot, lifted** (`irq_localPathG4`, `irq_avoidW7G4`: no [W]; `AvDecA` from the premise
record). -/
def irqSlotVA : SlotCA M (IrqArgA S) where
  Prem i K m := IrqPremVA st ar hA hm M i K m
  path i K m hK h :=
    irq_localPathG4 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (irq := i.irq) (m := m) (pl := i.pl) (lk := i.lk)
      ar hA (M.base K hK) (M.user K hK) hm h.eu h.lk h.pl h.ol h.ub h.sl h.vc.rve
  C i K m hK h :=
    { av := irq_avoidW7G4 ar hA (M.base K hK) (M.user K hK) hm h.eu h.lk h.pl h.ol h.ub h.sl h.vc.rve (M.vn K hK)
      dec := h.dec hK
      prog := IsProg.on (irq_isProg S i.irq i.pl) _ _ _
      vqU := fun s b v hp hq hb ha => h.vc.vqU s b v hp hq.1 hq.2 hb ha }

/-- **VM ReplyRecv's stage-2 premises at `(K, m)`** (`rr_localPathG2`'s own and the shared `VcPremA`). -/
structure RrPremVX (i : RrArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] the `ko` snapshot agrees with the entry state on every TCB's `AFFINITY`. -/
  hmA : ∀ s, VmRRPre st ar (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr i.ep s →
    ∀ d, (M.toK K).heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [J] `PathSide.user_free`. -/
  huf : ∀ s b v, VmRRPre st ar (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr i.ep s →
    b ∈ (M.toK K).user → Aligned b →
    VmRRPre st ar (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr i.ep (L.wr s b v) ∧
      i.Locks (L.wr s b v) = i.Locks s ∧
      VmRS (st := st) (M.toK K) i.Locks (L.wr s b v) = VmRS (st := st) (M.toK K) i.Locks s ∧
      VmWS (st := st) (M.toK K) i.Locks (L.wr s b v) = VmWS (st := st) (M.toK K) i.Locks s ∧
      RrDS (st := st) (L.wr s b v) = RrDS (st := st) s
  /-- The shared VCPU premises (`VcPremA`). -/
  vc : VcPremA st M i.T K (VmRRPre st ar (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr
    i.ep)

/-- **syscall_local's stage-2 premises at `(K, m)`** (`sl_localPathG2`'s own and the shared `VcPremA`, whose
`vu` / `nuk` are `VcU` / `hNk`). -/
structure SlPremVX (i : SlArgA S A) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [P] the store interface is total. -/
  hSt : P0.StoreTotal st
  /-- [J] the extended layout facts (`RegionOKX`). -/
  hX : RegionOKX (M.toK K)
  /-- [J] P1's sets are the layout's (`SlSets`). -/
  hSe : SlSets (M.toK K) i.T i.Rp i.Scs i.Nt i.H i.Z
  /-- [J] P1's user words are the layout's. -/
  hUu : ∀ b ∈ i.U, b ∈ (M.toK K).user
  /-- [J] `PathSide.user_free`. -/
  huf : ∀ s b v, SlEntA st ar i (M.toK K) m s → b ∈ (M.toK K).user → Aligned b →
    SlEntA st ar i (M.toK K) m (L.wr s b v) ∧ i.Locks (L.wr s b v) = i.Locks s ∧
      SlRS (st := st) (M.toK K) i.Locks (L.wr s b v) = SlRS (st := st) (M.toK K) i.Locks s ∧
      SlWS (st := st) (M.toK K) i.Locks (L.wr s b v) = SlWS (st := st) (M.toK K) i.Locks s ∧
      SlDS (L := L) (L.wr s b v) = SlDS (L := L) s
  /-- The shared VCPU premises (`VcPremA`). -/
  vc : VcPremA st M i.T K (SlEntA st ar i (M.toK K) m)

/-- **NBWait's stage-2 premises at `(K, m)`** (`nbw_localPathG`'s own and the shared `VcPremA`). -/
structure NbwPremVX (i : NbwArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] the I/O-path layout facts (`IoLayA`). -/
  hLA : IoLayA (M.toK K)
  /-- [J] the `ko` snapshot agrees with the entry state on every TCB's `AFFINITY`. -/
  hmA : ∀ s, NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n s →
    ∀ d, (M.toK K).heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [J] `PathSide.user_free`. -/
  huf : ∀ s b v, NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n s →
    b ∈ (M.toK K).user → Aligned b →
    NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n (L.wr s b v) ∧
      i.Locks (L.wr s b v) = i.Locks s ∧
      IoRS (st := st) (M.toK K) i.Locks (L.wr s b v) = IoRS (st := st) (M.toK K) i.Locks s ∧
      IoWS (st := st) (M.toK K) i.Locks (L.wr s b v) = IoWS (st := st) (M.toK K) i.Locks s ∧
      IoDS (st := st) (L.wr s b v) = IoDS (st := st) s
  /-- The shared VCPU premises (`VcPremA`). -/
  vc : VcPremA st M i.T K (NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n)

/-- **VM ReplyRecv slot, lifted** (`rr_cutOK`: no [W]). -/
def rrSlotVA : SlotCA M (RrArgA S) where
  Prem i K m := RrPremVX st ar M i K m
  path i K m hK h :=
    rr_localPathG2 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (Sg := i.Sg) (Rp := i.Rp) (Scs := i.Scs) (Nt := i.Nt)
      (Ac := i.Ac) (H := i.H) (Z := i.Z) (Locks := i.Locks) (m0 := m) (rptr := i.rptr) (ep := i.ep)
      ar hA (M.base K hK) (M.user K hK) hm h.hmA h.huf
  C i K m hK h := rr_cutOK ar hA (M.base K hK) (M.user K hK) hm h.hmA h.huf ⟨M.vn K hK, h.vc.tt, h.vc.vqU⟩

/-- **syscall_local slot, lifted** (`sl_cutOK`: no [W]). -/
def slSlotVA : SlotCA M (SlArgA S A) where
  Prem i K m := SlPremVX st ar M i K m
  path i K m hK h :=
    sl_localPathG2 (n := i.n) (found := i.found) (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (U := i.U) (Sg := i.Sg)
      (Rp := i.Rp) (Scs := i.Scs) (Nt := i.Nt) (Ac := i.Ac) (H := i.H) (Z := i.Z) (Locks := i.Locks) (m0 := m)
      (P := SlEntA st ar i (M.toK K) m)
      ar h.hSt hA (M.base K hK) h.hX (M.user K hK) hm h.hSe h.hUu i.a0 (fun _ e => e.1) (fun _ e => e.2.1)
      (fun _ e => e.2.2.1) (fun _ e => e.2.2.2) h.huf h.vc.nuk
  C i K m hK h :=
    sl_cutOK ar h.hSt hA (M.base K hK) h.hX (M.user K hK) hm h.hSe h.hUu i.a0 (fun _ e => e.1) (fun _ e => e.2.1)
      (fun _ e => e.2.2.1) (fun _ e => e.2.2.2) h.huf h.vc.nuk ⟨M.vn K hK, h.vc.vu, h.vc.vqU⟩

/-- **NBWait slot, lifted** (`nbw_cutOK`: no [W]). -/
def nbwSlotVA : SlotCA M (NbwArgA S) where
  Prem i K m := NbwPremVX st M i K m
  path i K m hK h :=
    nbw_localPathG (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (Sg := i.Sg) (Rp := i.Rp) (Scs := i.Scs) (Nt := i.Nt)
      (Ac := i.Ac) (H := i.H) (Z := i.Z) (Locks := i.Locks) (m0 := m)
      (P := NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n)
      ar hA (M.base K hK) (M.user K hK) h.hLA i.number i.n hm (fun _ e => e) h.hmA h.huf
  C i K m hK h :=
    nbw_cutOK ar hA (M.base K hK) (M.user K hK) h.hLA i.number i.n hm (fun _ e => e) h.hmA h.huf
      ⟨M.vn K hK, h.vc.vqU⟩

/-- **FL4's AArch64 local-path family under rules 7 and 8** (module docstring's table), with `vq` given. -/
def fl4LocVA {ν : Type} (vq : SlotNA M ν) :
    Fl4LocVA M (VmFArgA S) (RrArgA S) Empty (StArgA S) (IrqArgA S) (SlArgA S A) (NbwArgA S) ν where
  vmF := vmFSlotVA st ar hA hm M
  vmR := rrSlotVA st ar hA hm M
  io := SlotCA.none
  st := stSlotVA st ar hA hm M
  irq := irqSlotVA st ar hA hm M
  sl := slSlotVA st ar hA hm M
  nbw := nbwSlotVA st ar hA hm M
  vq := vq

/-! ## Starting the slots (the glue's `Fl4StepVA.start` [P], per path) -/

/-- **Starting the VM-fault slot**: at a `VmPre` state with `VcEnt` / `VcOut`, under `VmFPremVA`. -/
theorem vmFSlotVA_startAt {ν : Type} (vq : SlotNA M ν) {i : VmFArgA S} {K : M.KV} {m : U64 → U64} {hK : M.ROK K}
    (h : VmFPremVA st ar M i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : VmPre st ar (M.toK K) i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks σ)
    (hE : VcEnt (M.toK K) (M.vcpuOf K) (L.mem σ) (L.curW σ)) (hO : VcOut (M.Vc K) (L.ksb σ) (L.mem σ))
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm) (.vmF i) K m hK) c hs μ q :=
  SlotCA.startAt (fl4DfltA st ar hm) (vmFSlotVA st ar hA hm M) (hK := hK) h σ a hP ⟨hE, hO⟩ hc hl hμ

/-- **Starting the `TCB_SetTimer` slot**: at a `StEntK` state with `VcEnt` / `VcOut`, under `StPremVA`. -/
theorem stSlotVA_startAt {ν : Type} (vq : SlotNA M ν) {i : StArgA S} {K : M.KV} {m : U64 → U64} {hK : M.ROK K}
    (h : StPremVA st ar hA hm M i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : StEntK (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.target m σ)
    (hE : VcEnt (M.toK K) (M.vcpuOf K) (L.mem σ) (L.curW σ)) (hO : VcOut (M.Vc K) (L.ksb σ) (L.mem σ))
    (hc : L.cpu σ = c) (hl : i.lk σ = hs) (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm) (.st i) K m hK) c hs μ q :=
  SlotCA.startAt (fl4DfltA st ar hm) (stSlotVA st ar hA hm M) (hK := hK) h σ a hP ⟨hE, hO⟩ hc hl hμ

/-- **Starting the timer-interrupt slot**: at an `IrqEntM` state with `VcEnt` / `VcOut`, under `IrqPremVA`. -/
theorem irqSlotVA_startAt {ν : Type} (vq : SlotNA M ν) {i : IrqArgA S} {K : M.KV} {m : U64 → U64} {hK : M.ROK K}
    (h : IrqPremVA st ar hA hm M i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : IrqEntM (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m σ)
    (hE : VcEnt (M.toK K) (M.vcpuOf K) (L.mem σ) (L.curW σ)) (hO : VcOut (M.Vc K) (L.ksb σ) (L.mem σ))
    (hc : L.cpu σ = c) (hl : i.lk σ = hs) (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm) (.irq i) K m hK) c hs μ q :=
  SlotCA.startAt (fl4DfltA st ar hm) (irqSlotVA st ar hA hm M) (hK := hK) h σ a hP ⟨hE, hO⟩ hc hl hμ

/-- **Starting the VM ReplyRecv slot**: at a `VmRRPre` state with `VcEnt` / `VcOut`, under `RrPremVX`. -/
theorem rrSlotVA_startAt {ν : Type} (vq : SlotNA M ν) {i : RrArgA S} {K : M.KV} {m : U64 → U64} {hK : M.ROK K}
    (h : RrPremVX st ar M i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : VmRRPre st ar (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr i.ep σ)
    (hE : VcEnt (M.toK K) (M.vcpuOf K) (L.mem σ) (L.curW σ)) (hO : VcOut (M.Vc K) (L.ksb σ) (L.mem σ))
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm) (.vmR i) K m hK) c hs μ q :=
  SlotCA.startAt (fl4DfltA st ar hm) (rrSlotVA st ar hA hm M) (hK := hK) h σ a hP ⟨hE, hO⟩ hc hl hμ

/-- **Starting the syscall_local slot**: at an `SlEntA` state with `VcEnt` / `VcOut`, under `SlPremVX`. -/
theorem slSlotVA_startAt {ν : Type} (vq : SlotNA M ν) {i : SlArgA S A} {K : M.KV} {m : U64 → U64}
    {hK : M.ROK K} (h : SlPremVX st ar M i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : SlEntA st ar i (M.toK K) m σ)
    (hE : VcEnt (M.toK K) (M.vcpuOf K) (L.mem σ) (L.curW σ)) (hO : VcOut (M.Vc K) (L.ksb σ) (L.mem σ))
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm) (.sl i) K m hK) c hs μ q :=
  SlotCA.startAt (fl4DfltA st ar hm) (slSlotVA st ar hA hm M) (hK := hK) h σ a hP ⟨hE, hO⟩ hc hl hμ

/-- **Starting the NBWait slot**: at an `NbwPre` state with `VcEnt` / `VcOut`, under `NbwPremVX`. -/
theorem nbwSlotVA_startAt {ν : Type} (vq : SlotNA M ν) {i : NbwArgA S} {K : M.KV} {m : U64 → U64}
    {hK : M.ROK K} (h : NbwPremVX st M i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n σ)
    (hE : VcEnt (M.toK K) (M.vcpuOf K) (L.mem σ) (L.curW σ)) (hO : VcOut (M.Vc K) (L.ksb σ) (L.mem σ))
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm) (.nbw i) K m hK) c hs μ q :=
  SlotCA.startAt (fl4DfltA st ar hm) (nbwSlotVA st ar hA hm M) (hK := hK) h σ a hP ⟨hE, hO⟩ hc hl hμ

/-! ## The top -/

/-- **FL4 (AArch64) end to end under rules 7 and 8, with the hardware step** (module docstring; premise table
there): every execution of FL4 with hardware writes to running VCPUs and their bound guests, whose local runs are
starts of `fl4LocVA`'s paths (VM fault, `TCB_SetTimer`, timer interrupt, each cut and lifted to `M.ow`, and the
`vq` paths), at a state with no local path in progress, ran exactly as some serial order of its completed entries,
hardware writes included. -/
theorem serializable_fl4_localVA {ν : Type} (vq : SlotNA M ν) {s0 s : Cfg U64 U64 U64 U64} {K0 K : M.KV}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0)
    (h : ExecVA M (fun _ _ => True) ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm)) s0 K0 s K)
    (hq : NoLoc s) : RunAll s.log s0.mem s.mem :=
  serializable_fl4_localGVA _ _ h0 hA0 hK0 hM0 trivial h hq

end fam

end
end Fl4ProofsA64.P2.E2EVA
