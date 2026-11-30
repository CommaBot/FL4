/-
# P2 (AArch64 top, stage 2): **FL4 (AArch64) end to end under rules 7 and 8, with the hardware step** (`serializable_fl4_localVA`)

The stage-2 top: `fl4LocVA`, FL4's AArch64 local paths over a map instance `M : VMapA` (P2-A64V's `OwnMapV` at
integration, `P2/E2EVA.lean`), each `own`-level path cut and lifted to `M.ow` (`cutLiftVA`), the `vq` slot for
paths stated for `M.ow` (P2-A64V's `vxa_localPathV` at integration), executions with hardware steps (`ExecVA`).

| slot | path | lift (`CutOK`) |
|---|---|---|
| `vmF` | `vm_localPath` (`VmFPremA`) | `av` = **`vm_avoidW7`**, `dec` = **`vm_avDecA`** (proved), `prog` = `IsProg.on vm_isProg` (proved) |
| `st` | `set_timer_localPathG2` (`StPremA`) | `av` = **`set_timer_avoidW7`** (proved), `dec` = `StPremVA.dec` (hypothesis, ruling), `prog` = `IsProg.on st_isProg` (proved) |
| `irq` | `irq_localPathG4` (`IrqPremVA`, the fire case folded in) | `av` = **`irq_avoidW7G4`** (proved, no [W]), `dec` = `IrqPremVA.dec` (hypothesis, ruling), `prog` = `IsProg.on irq_isProg` (proved) |
| `vmR`, `io`, `sl` | none (A64 has no such `LocalPath` on this base; `io` is x86_64 only) | — |
| `vq` | any `SlotNA M ν` (`vxa_localPathV` at integration) | none (stated for `M.ow`) |

`vqU` (`VcUF` [J], every slot): an aligned user write keeps `VcEnt` / `VcOut` at the path's entry states (they read
the TCBs' `VCPU` words, the current-thread node word and the ASID table / pools, which P1's typed heap places outside
user memory).

Premise records (beside the stage-1 ones, `E2EFl4A`'s `VmFPremA` / `StPremA` / `IrqPremA`, kept as `base`):
* `VmFPremVA`: `tt` [J] (`vm_avoidW`'s `hTT`: the layout's TCBs are P1's `T`), `vqU` [J];
* `StPremVA`: `vqU` [J], **`dec`**: `AvDecA` of the path — a hypothesis of the lift for now (the Architect's ruling of
  22:13Z: it becomes a theorem once #133, the x86_64 decline walks over narrowed read sets, merges and the
  generator regenerates their A64 copies; P2-A64E gen 4's stop-first finding);
* `IrqPremVA` (P2-A64X gen 3: no stage-1 `IrqPremA` base, whose fire-case premises `F` / `Fm` [W]
  `irq_localPathG4` discharges, and no `FW7` [W], now the theorem `irq_fw7`, `P2/AvoidW7Fire.lean`):
  `irq_localPathG4`'s entry premises `eu` [J], `lk` [P], `pl` [P] (`PlanLk`), `ol` [J] (`ObjLay`), `ub` [J]
  (IPC buffers), `sl` [J] (`SlotLay`), `rve` [J] (`RunVcpuInv`); `vqU` [J], **`dec`** (as `StPremVA.dec`).

**`serializable_fl4_localVA`** (section variables `st` [L], `ar`, `hA : P0.ArchTotal ar`, `hm : MasksWr st` [P], `M`):

```
theorem serializable_fl4_localVA {ν} (vq : SlotNA M ν) {s0 s} {K0 K : M.KV}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0)
    (h : ExecVA M ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm)) s0 K0 s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem
```
Premises: `hA`, `hm` [P]; the map instance `M` (`ROK` [J], its `base` / `user` / `vn` [J] facts and `OwnVSpec`, all
theorems of P2-A64V's `OwnMapVcpu` once rule 8 is widened by `FpOffA`); `ExecVA`'s `Fl4StepVA` per core step (`arm`
[P], `start` [P]: a start of a slot is at a state with the path's `Pre`, `VcEnt` (`vof` [J], `ctub` [P]) and `VcOut`
[J], `vmFSlotVA_startAt` etc.; `ser` [J]; `keep`) and `HwStepVA` [P] per hardware step; per slot the records above
and the stage-1 ones of the VM-fault / `TCB_SetTimer` slots (`lay` / `mA` / `uf` / `eu` / `nu` [J], `lk` [P]);
`vq`'s own. No [W] (P2-A64X gen 3).
-/
import Fl4ProofsA64.P2.E2EFamVA
import Fl4ProofsA64.P2.E2EFl4A
import Fl4ProofsA64.P2.AvoidW7AVm
import Fl4ProofsA64.P2.AvoidW7Fire
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.OwnMap (KLayout RegionOK fld oAFFINITY)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Init ArmInv NoLoc RunAll)

noncomputable section
open Classical

section fam
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- **`VcUF`** [J]: at the entry states `Pre`, an aligned user write keeps `VcEnt` and `VcOut`. -/
def VcUF (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Pre : S → Prop) : Prop :=
  ∀ s b v, Pre s → VcEnt K vcpuOf (L.mem s) (L.curW s) → VcOut Vc (L.ksb s) (L.mem s) → b ∈ K.user → Aligned b →
    VcEnt K vcpuOf (L.mem (L.wr s b v)) (L.curW (L.wr s b v)) ∧ VcOut Vc (L.ksb (L.wr s b v)) (L.mem (L.wr s b v))

variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st) (M : VMapA)

/-! ## Premise records -/

/-- **VM fault's stage-2 premises at `(K, m)`**. -/
structure VmFPremVA (i : VmFArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  base : VmFPremA st ar i (M.toK K) m
  /-- [J] the layout's TCBs are P1's (`vm_avoidW`'s `hTT`). -/
  tt : ∀ t, (M.toK K).heap t = some .tcb → t ∈ i.T
  /-- [J] `VcEnt` / `VcOut` kept by aligned user writes. -/
  vqU : VcUF st (M.toK K) (M.Vc K) (M.vcpuOf K) (VmPre st ar (M.toK K) i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt
    i.Z i.Ac i.Locks)

/-- **`TCB_SetTimer`'s stage-2 premises at `(K, m)`**. -/
structure StPremVA (i : StArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  base : StPremA st i (M.toK K) m
  /-- [J] `VcEnt` / `VcOut` kept by aligned user writes. -/
  vqU : VcUF st (M.toK K) (M.Vc K) (M.vcpuOf K) (StEntK (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac
    i.target m)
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
  /-- [J] P1's `RunVcpuInv` at every entry state. -/
  rve : ∀ s, IrqEntM (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m s → RunVcpuInv st i.T s
  /-- [J] `VcEnt` / `VcOut` kept by aligned user writes. -/
  vqU : VcUF st (M.toK K) (M.Vc K) (M.vcpuOf K) (IrqEntM (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac
    i.irq m)
  /-- The declines at the cut (`AvDecA`): a hypothesis of the lift until #133 (as `StPremVA.dec`). -/
  dec : ∀ hK : M.ROK K, AvDecA (M.toK K) (M.Vc K) (M.vcpuOf K)
    (irq_localPathG4 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (irq := i.irq) (m := m) (pl := i.pl) (lk := i.lk)
      ar hA (M.base K hK) (M.user K hK) hm eu lk pl ol ub sl rve)

/-! ## The slots -/

/-- **VM fault slot, lifted** (`vm_avoidW7`, `vm_avDecA`: no [W]). -/
def vmFSlotVA : SlotCA M (VmFArgA S) where
  Prem i K m := VmFPremVA st ar M i K m
  path i K m hK h :=
    vm_localPath (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (U := i.U) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (Locks := i.Locks) (m0 := m)
      ar hA (M.base K hK) (M.user K hK) h.base.lay (addr := i.addr) (code := i.code) hm h.base.mA h.base.uf
  C i K m hK h :=
    { av := vm_avoidW7 ar hA (M.base K hK) (M.user K hK) h.base.lay hm h.base.mA h.base.uf (M.vn K hK) h.tt
      dec := vm_avDecA ar hA (M.base K hK) (M.user K hK) h.base.lay hm h.base.mA h.base.uf (M.vn K hK)
      prog := IsProg.on (vm_isProg S i.addr i.code) _ _ _
      vqU := fun s b v hp hq hb ha => h.vqU s b v hp hq.1 hq.2 hb ha }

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
      vqU := fun s b v hp hq hb ha => h.vqU s b v hp hq.1 hq.2 hb ha }

/-- **Timer interrupt slot, lifted** (`irq_localPathG4`, `irq_avoidW7G4`: no [W]; `AvDecA` from the premise
record). -/
def irqSlotVA : SlotCA M (IrqArgA S) where
  Prem i K m := IrqPremVA st ar hA hm M i K m
  path i K m hK h :=
    irq_localPathG4 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (irq := i.irq) (m := m) (pl := i.pl) (lk := i.lk)
      ar hA (M.base K hK) (M.user K hK) hm h.eu h.lk h.pl h.ol h.ub h.sl h.rve
  C i K m hK h :=
    { av := irq_avoidW7G4 ar hA (M.base K hK) (M.user K hK) hm h.eu h.lk h.pl h.ol h.ub h.sl h.rve (M.vn K hK)
      dec := h.dec hK
      prog := IsProg.on (irq_isProg S i.irq i.pl) _ _ _
      vqU := fun s b v hp hq hb ha => h.vqU s b v hp hq.1 hq.2 hb ha }

/-- **FL4's AArch64 local-path family under rules 7 and 8** (module docstring's table), with `vq` given. -/
def fl4LocVA {ν : Type} (vq : SlotNA M ν) :
    Fl4LocVA M (VmFArgA S) Empty Empty (StArgA S) (IrqArgA S) Empty ν where
  vmF := vmFSlotVA st ar hA hm M
  vmR := SlotCA.none
  io := SlotCA.none
  st := stSlotVA st ar hA hm M
  irq := irqSlotVA st ar hA hm M
  sl := SlotCA.none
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

/-! ## The top -/

/-- **FL4 (AArch64) end to end under rules 7 and 8, with the hardware step** (module docstring; premise table
there): every execution of FL4 with hardware writes to running VCPUs and their bound guests, whose local runs are
starts of `fl4LocVA`'s paths (VM fault, `TCB_SetTimer`, timer interrupt, each cut and lifted to `M.ow`, and the
`vq` paths), at a state with no local path in progress, ran exactly as some serial order of its completed entries,
hardware writes included. -/
theorem serializable_fl4_localVA {ν : Type} (vq : SlotNA M ν) {s0 s : Cfg U64 U64 U64 U64} {K0 K : M.KV}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0)
    (h : ExecVA M ((fl4LocVA st ar hA hm M vq).paths (fl4DfltA st ar hm)) s0 K0 s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem :=
  serializable_fl4_localGVA _ _ h0 hA0 hK0 hM0 h hq

end fam

end
end Fl4ProofsA64.P2.E2EVA
