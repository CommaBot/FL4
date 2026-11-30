/-
# P2 (AArch64 top, stage 1): **FL4's concrete local-path family under `own`, and the end-to-end theorem over it**

AArch64's own text, the `own`-level counterpart of x86_64's `P2/E2EVFl4.lean`. `fl4LocA : Fl4LocA …` (shape:
`P2/E2EFamA.lean`) fills the slots with the A64 local paths proved so far:

| slot | path | index (the glue's choice) |
|---|---|---|
| `vmF` VM fault | `vm_localPath` (`P2/AccessVmObl.lean`; `IsProg` / `NoZero` / `ReadOnce` discharged) | `VmFArgA`: `addr code`, P1 sets, `Locks` |
| `vmR` VM ReplyRecv | none yet (`SlotA.none`) | `Empty` |
| `io` I/O port | none (x86_64 only) | `Empty` |
| `st` `TCB_SetTimer` | `set_timer_localPathG2` (`P2/StOnce.lean`) | `StArgA`: `n target`, P1 sets, `lk` |
| `irq` timer interrupt | `irq_localPathG2` (`P2/TmOnce.lean`) | `IrqArgA`: `irq pl`, P1 sets, `lk` |
| `sl` syscall_local | none yet (`SlotA.none`) | `Empty` |

`vxa_localPath` (ARMVCPURun exit, stated for `ownV`) is not here: stage 2 (`own → ownV`).

**`serializable_fl4_localA`**: every `E2E.Exec` of FL4 whose local runs are starts of `fl4LocA`'s three paths, and
which reaches a state with no local path in progress, is serializable (`RunAll`).

## Premise table

Global (once, for the kernel's one store `st` and Arch instance `ar`):
* `hA : P0.ArchTotal ar` — totality of FL4's Arch model; a parameter here (as on x86_64).
* `hm` [P] `MasksWr st`: a memory write keeps the frame masks (fl4-sync's store).

Of the execution (`E2E.serializable_e2e`'s):
* `Init s0`, `ArmInv s0`, `Maps K0 s0` — the initial configuration.
* `RegionOK K0`, `UserOK K0` [J] — the boot layout's words lie as P1's typed heap says.
* `Exec`'s `Fl4Step` per core step: `arm` [P] (armed programs are pure glue), **`start` [P]** (a body the glue
  starts is a start of some slot's path, `StartAt`; for a slot this asks its premise record at the current layout
  and memory, and the path's `Pre` at the start state: `VmPre`, `StEntK`, `IrqEntM`; `vmFSlotA_startAt` /
  `stSlotA_startAt` / `irqSlotA_startAt`), `ser` [J] (a serial entry leaves a layout satisfying `RegionOK` /
  `UserOK` with the ghost maps `own`'s; A64 has no P3, so it stays [J]), `keep`.
* `NoLoc s` at the end state.

Per slot, the premise record (asked at the `(K, m)` of each start):
* `vmF` (`VmFPremA`): `lay` [J] `VmLayA K` (alignment facts of the layout), `mA` [J] (`ko`'s memory agrees on TCB
  affinity words at `VmPre` states), `uf` [J] (`VmPre`, locks and `VmRS` / `VmWS` / `VmDS` kept by aligned user
  writes). `VmPre`'s own fields (`P2/VmPre.lean`, incl. `BXI`, `VmGlue`) are the path's `Pre`.
* `st` (`StPremA`): `eu` [J] (`StEnt` kept by aligned user writes), `lk` [P] (locks kept by user writes), `nu` [J]
  (this core's node words are not user words).
* `irq` (`IrqPremA`): `eu` [J] (`IrqEnt` kept by aligned user writes), `lk` [P], `F` [W] / `Fm` [W] (the fire case,
  `irq_localPathG2`'s `hF` / `hFm`: an accepted firing run is the run on the guard of `MaxR` / `MaxW`, resp. on the
  `StepOK`-checked store).

Swapping a newer path in: replace that slot's `SlotA` value in `fl4LocA` (a premise record and a path under it);
`serializable_fl4_localGA` is unchanged.
-/
import Fl4ProofsA64.P2.E2EFamA
import Fl4ProofsA64.P2.AccessVmObl
import Fl4ProofsA64.P2.StOnce
import Fl4ProofsA64.P2.TmOnce
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.OwnMap (KLayout RegionOK fld oAFFINITY)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Init ArmInv NoLoc RunAll)

noncomputable section
open Classical

/-! ## Indices: the arguments the glue picks per start -/

/-- VM fault: the fault's `addr` / `code`, P1's sets and the locks. -/
structure VmFArgA (S : Type) : Type where
  addr : U64
  code : U64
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

/-- `TCB_SetTimer`: the syscall number and target, P1's sets and the locks. -/
structure StArgA (S : Type) : Type where
  n : I64
  target : U64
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
  lk : S → U64 → Prop

/-- The timer interrupt: the IRQ, fl4-sync's plan, P1's sets and the locks. -/
structure IrqArgA (S : Type) : Type where
  irq : U64
  pl : localtimer.TimerIrqPlan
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
  lk : S → U64 → Prop

section fam
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-! ## Premise records (module docstring's table) -/

/-- **VM fault's premises at `(K, m)`** (`vm_localPath`'s). -/
structure VmFPremA (i : VmFArgA S) (K : KLayout) (m : U64 → U64) : Prop where
  /-- [J] the layout's alignment facts. -/
  lay : VmLayA K
  /-- [J] `ko`'s memory agrees on TCB affinity words. -/
  mA : ∀ s, VmPre st ar K i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks s →
    ∀ d, K.heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [J] `VmPre`, locks and sets kept by aligned user writes. -/
  uf : ∀ s b v, VmPre st ar K i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks s →
    b ∈ K.user → Aligned b →
    VmPre st ar K i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks (L.wr s b v) ∧
      i.Locks (L.wr s b v) = i.Locks s ∧
      VmRS (st := st) K i.Locks (L.wr s b v) = VmRS (st := st) K i.Locks s ∧
      VmWS (st := st) K i.Locks (L.wr s b v) = VmWS (st := st) K i.Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s

/-- **`TCB_SetTimer`'s premises at `(K, m)`** (`set_timer_localPathG2`'s). -/
structure StPremA (i : StArgA S) (K : KLayout) (_m : U64 → U64) : Prop where
  /-- [J] `StEnt` kept by aligned user writes. -/
  eu : ∀ s b v, StEnt K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.target s → b ∈ K.user → Aligned b →
    StEnt K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.target (L.wr s b v)
  /-- [P] the locks are kept by user writes. -/
  lk : ∀ s b v, b ∈ K.user → i.lk (L.wr s b v) = i.lk s
  /-- [J] this core's node words are not user words. -/
  nu : ∀ s, StEnt K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.target s → ∀ o : U64, o.val < 4288 →
    L.nodeAt s (L.cpu s) o ∉ K.user

/-- **The timer interrupt's premises at `(K, m)`** (`irq_localPathG2`'s). -/
structure IrqPremA (i : IrqArgA S) (K : KLayout) (m : U64 → U64) : Prop where
  /-- [J] `IrqEnt` kept by aligned user writes. -/
  eu : ∀ s b v, IrqEnt K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq s → b ∈ K.user → Aligned b →
    IrqEnt K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq (L.wr s b v)
  /-- [P] the locks are kept by user writes. -/
  lk : ∀ s b v, b ∈ K.user → i.lk (L.wr s b v) = i.lk s
  /-- [W] the fire case: an accepted firing run is the run on the guard of `MaxR` / `MaxW`. -/
  F : ∀ s a s1 a1, IrqEntM K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m s → IrqFire st ar s a →
    localtimer.handle_timer_irq_local st ar s a i.irq i.pl = ok (true, s1, a1) →
    localtimer.handle_timer_irq_local (guard st (MaxR K st i.lk s) (MaxW K st i.lk s)) ar s a i.irq i.pl =
      ok (true, s1, a1)
  /-- [W] the fire case: an accepted firing run passes `StepOK` at every write. -/
  Fm : ∀ s a s1 a1, IrqEntM K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m s → IrqFire st ar s a →
    localtimer.handle_timer_irq_local st ar s a i.irq i.pl = ok (true, s1, a1) →
    localtimer.handle_timer_irq_local (PathObl.mguard st
      (fun x y => PathObl.StepOK (OwnMap.own K) (OwnMap.cls K) (OwnMap.ko K m) (· ∈ K.user) (L.cpu s) (i.lk s)
        (L.mem x) (L.mem y))) ar s a i.irq i.pl = ok (true, s1, a1)

/-! ## The slots -/

variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **VM fault slot.** -/
def vmFSlotA : SlotA (VmFArgA S) where
  Prem i K m := VmFPremA st ar i K m
  path i K m hK hU h :=
    vm_localPath (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (U := i.U) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (Locks := i.Locks) (m0 := m)
      ar hA hK hU h.lay (addr := i.addr) (code := i.code) hm h.mA h.uf

/-- **`TCB_SetTimer` slot.** -/
def stSlotA : SlotA (StArgA S) where
  Prem i K m := StPremA st i K m
  path i K m hK hU h :=
    set_timer_localPathG2 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (target := i.target) (m := m) (lk := i.lk)
      ar i.n hA hK hU hm h.eu h.lk h.nu

/-- **Timer interrupt slot.** -/
def irqSlotA : SlotA (IrqArgA S) where
  Prem i K m := IrqPremA st ar i K m
  path i K m hK hU h :=
    irq_localPathG2 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (irq := i.irq) (m := m) (pl := i.pl) (lk := i.lk)
      ar hA hK hU hm h.eu h.lk h.F h.Fm

/-- The empty path's store and Arch instance: FL4's own. -/
def fl4DfltA : DfltA := { S := S, A := A, st := st, L := L, ar := ar, masks := hm }

/-- **FL4's local-path family under `own`** (module docstring's table). -/
def fl4LocA : Fl4LocA (VmFArgA S) Empty Empty (StArgA S) (IrqArgA S) Empty where
  vmF := vmFSlotA st ar hA hm
  vmR := SlotA.none
  io := SlotA.none
  st := stSlotA st ar hA hm
  irq := irqSlotA st ar hA hm
  sl := SlotA.none

/-! ## Starting the slots (the glue's `Fl4Step.start` [P], per path) -/

/-- **Starting the VM-fault slot**: at a `VmPre` state of core `c` with locks `hs` that agrees with `μ` off user
words, under `VmFPremA`. -/
theorem vmFSlotA_startAt {i : VmFArgA S} {K : KLayout} {m : U64 → U64} {hK : RegionOK K} {hU : E2E.UserOK K}
    (h : VmFPremA st ar i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : VmPre st ar K i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocA st ar hA hm).paths (fl4DfltA st ar hm) (.vmF i) K m hK hU) c hs μ q :=
  SlotA.startAt (fl4DfltA st ar hm) (vmFSlotA st ar hA hm) (hK := hK) (hU := hU) h σ a hP hc hl hμ

/-- **Starting the `TCB_SetTimer` slot**: at a `StEntK` state, under `StPremA`. -/
theorem stSlotA_startAt {i : StArgA S} {K : KLayout} {m : U64 → U64} {hK : RegionOK K} {hU : E2E.UserOK K}
    (h : StPremA st i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : StEntK K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.target m σ)
    (hc : L.cpu σ = c) (hl : i.lk σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocA st ar hA hm).paths (fl4DfltA st ar hm) (.st i) K m hK hU) c hs μ q :=
  SlotA.startAt (fl4DfltA st ar hm) (stSlotA st ar hA hm) (hK := hK) (hU := hU) h σ a hP hc hl hμ

/-- **Starting the timer-interrupt slot**: at an `IrqEntM` state, under `IrqPremA`. -/
theorem irqSlotA_startAt {i : IrqArgA S} {K : KLayout} {m : U64 → U64} {hK : RegionOK K} {hU : E2E.UserOK K}
    (h : IrqPremA st ar i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : IrqEntM K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m σ)
    (hc : L.cpu σ = c) (hl : i.lk σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocA st ar hA hm).paths (fl4DfltA st ar hm) (.irq i) K m hK hU) c hs μ q :=
  SlotA.startAt (fl4DfltA st ar hm) (irqSlotA st ar hA hm) (hK := hK) (hU := hU) h σ a hP hc hl hμ

/-! ## The top -/

/-- **FL4 (AArch64) end to end under `own` over its three local paths** (module docstring; premise table there):
every execution of FL4 whose local runs are starts of `fl4LocA`'s paths (VM fault, `TCB_SetTimer`, timer
interrupt), at a state with no local path in progress, ran exactly as some serial order of its completed
entries. -/
theorem serializable_fl4_localA {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayout}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : RegionOK K0) (hU0 : E2E.UserOK K0) (hM0 : E2E.Maps K0 s0)
    (h : E2E.Exec ((fl4LocA st ar hA hm).paths (fl4DfltA st ar hm)) s0 K0 s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem :=
  serializable_fl4_localGA _ _ h0 hA0 hK0 hU0 hM0 h hq

end fam

end
end Fl4ProofsA64.P2.E2EA
