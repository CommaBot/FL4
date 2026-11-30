/-
# P2 (AArch64 integration): **FL4 (AArch64) end to end with the `ARMVCPURun` exit in the `vq` slot** (`serializable_fl4_localVX`)

P2-A64E's top `serializable_fl4_localVA` (`P2/E2EFl4VA.lean`) is generic in the map instance `M` and in the `vq`
slot (`SlotNA M ν`: paths stated directly for `M.ow`). This module fixes both:

* `M := OwnMapV.vmapV` (`P2/OwnVInstA.lean`: P2-A64V's `ownV`, rule 8 widened by the FP/SIMD image, `ROK K :=
  RegionOKV K ∧ UserOKV K`);
* **`vxSlotVA`**: the `vq` slot whose paths are P2-A64V's **`vxa_localPathV`** (`P2/VexitAUserWr.lean`, the
  `ARMVCPURun` exit `localvm.handle_arm_vcpu_run_exit_local` over `VxPreV`, no `huf`, no [W]), indexed by
  **`VxArgA S`** (P1's sets, the locks, the run VCPU `vc`, the exit's arguments `stop w1 w2 w3 hvc`), where
  **`VxPremVA`** holds;
* **`vxSlotVA_startAt`**: a `VxPreV` state is a start of the slot (the glue's `Fl4StepVA.start` [P] for this slot);
* **`serializable_fl4_localVX`**: `serializable_fl4_localVA` at `vmapV` and `vxSlotVA` (the old top is kept); since
  P2-A64X gen 4 its family has six route-C paths (VM fault, VM ReplyRecv, `TCB_SetTimer`, timer interrupt,
  syscall_local, NBWait) and the exit in `vq`.

Premises of `VxPremVA` (all `vxa_localPathV`'s; nothing new): `hw` (`WcetConst ar`) [P], `lay` (`VxLay`) [J], `link`
(`VcLink`) [J] (layout convention), `vok` (P1's `VcOK`, state-free placement), `g0` (the HVC exit's guest is
non-zero) [P], `hmA` [J] (the `ko` snapshot agrees with the entry state on every TCB's `AFFINITY`), `hlk` [P] (a
user write keeps the glue's locks). The top's own: `serializable_fl4_localVA`'s (`hA`, `hm` [P]; `ROK` [J]; per
core step `Fl4StepVA`, per hardware step `HwStepVA` [P]; per slot the records of `E2EFl4VA`).

**The premise set of `serializable_fl4_localVX`** (P2-A64X gen 4; no [W]):
* section / top: `hA` (`P0.ArchTotal`), `hm` [P] (`MasksWr`); `ROK` = `RegionOKV ∧ UserOKV` [J]; `ExecVA`'s
  `Fl4StepVA` per core step (`arm` [P], `start` [P] with `VcEnt` (`vof` [J], `ctub` [P]) and `VcOut` [J] at a
  start, `ser` [J], `keep`) and `HwStepVA` [P] per hardware step;
* shared by every route-C slot, `VcPremA` (`vc`): `vu` [J] (`VcU`), `tt` [J], `rve` [J] (`RunVcpuInv`), `nuk` [J]
  (`SlNUK`), `vqU` [J] (`VcUF`, i.e. `VcEnt` / `VcOut` kept by user writes);
* VM fault (`VmFPremVA`): stage-1 `lay` / `mA` / `uf` [J];
* VM ReplyRecv (`RrPremVX`): `hmA` [J], `huf` [J];
* `TCB_SetTimer` (`StPremVA`): stage-1 `eu` / `nu` [J], `lk` [P] (P2-A64X gen 15: `dec` proved, `set_timer_avDecA`);
* timer interrupt (`IrqPremVA`): `eu` [J], `lk` [P], `pl` [P], `ol` [J], `ub` [J], `sl` [J] (gen 15: `irq_avDecA`);
* syscall_local (`SlPremVX`): `hSt` [P], `hX` [J], `hSe` [J], `hUu` [J], `huf` [J];
* NBWait (`NbwPremVX`): `hLA` [J], `hmA` [J], `huf` [J];
* `vq` (`VxPremVA`): `hw` [P], `lay` [J], `link` [J], `vok` (P1's `VcOK`), `g0` [P], `hmA` [J], `hlk` [P].
-/
import Fl4ProofsA64.P2.E2EFl4VA
import Fl4ProofsA64.P2.OwnVInstA
import Fl4ProofsA64.P2.VexitAUserWr
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P1.W7.R.ST (VcOK)
open Fl4ProofsA64.P2.OwnMap (KLayout fld oAFFINITY)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV vmapV)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Init ArmInv NoLoc RunAll)

noncomputable section
open Classical

/-- The `ARMVCPURun` exit: P1's sets, the locks, the run VCPU and the exit's arguments. -/
structure VxArgA (S : Type) : Type where
  T : Set U64
  Cs : Set U64
  Ω : Set U64
  Sg : Set U64
  Rp : Set U64
  Scs : Set U64
  Nt : Set U64
  Ac : Set U64
  OS : Set U64
  Vc : Set U64
  Ub : Set U64
  H : Heap
  Z : U64 → Nat
  Locks : S → U64 → Prop
  vc : U64
  stop : U64
  w1 : U64
  w2 : U64
  w3 : U64
  hvc : Option (obj.Tcb × U64)

section fam
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- **The `ARMVCPURun` exit's premises at `(K, m)`** (`vxa_localPathV`'s; module docstring). -/
structure VxPremVA (i : VxArgA S) (K : KLayoutV) (m : U64 → U64) : Prop where
  /-- [P] the WCET constant of the arch interface. -/
  hw : WcetConst ar
  /-- [J] the exit path's layout facts. -/
  lay : VxLay K
  /-- [J] the layout convention (the layout is read off P1's ghost sets). -/
  link : VcLink K i.Cs i.Nt i.OS i.Vc i.Ub
  /-- P1's VCPU placement (state-free). -/
  vok : VcOK i.T i.Scs i.Z i.OS i.Vc i.Ub
  /-- [P] the HVC exit's guest is a thread. -/
  g0 : ∀ g elr, i.hvc = some (g, elr) → g ≠ 0#u64
  /-- [J] the `ko` snapshot agrees with the entry state on every TCB's `AFFINITY`. -/
  hmA : ∀ s, VxPreR st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.vc s →
    ∀ d, K.heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [P] an aligned user write keeps the glue's locks. -/
  hlk : ∀ (s : S) b v, b ∈ K.user → Aligned b → i.Locks (L.wr s b v) = i.Locks s

variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The `vq` slot of the `ARMVCPURun` exit** (`vxa_localPathV`, for `ownV`). -/
def vxSlotVA : SlotNA vmapV (VxArgA S) where
  Prem i K m := VxPremVA st ar i K m
  path i K m hK h :=
    vxa_localPathV (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (Sg := i.Sg) (Rp := i.Rp) (Scs := i.Scs) (Nt := i.Nt)
      (Ac := i.Ac) (OS := i.OS) (Vc := i.Vc) (Ub := i.Ub) (H := i.H) (Z := i.Z) (Locks := i.Locks) (vc := i.vc)
      (hvc := i.hvc) hm hA h.hw (show RegionOKV K ∧ UserOKV K from hK).1 (show RegionOKV K ∧ UserOKV K from hK).2 h.lay m i.stop i.w1 i.w2 i.w3 h.link h.vok h.g0 h.hmA h.hlk

/-- **Starting the `ARMVCPURun` exit slot**: at a `VxPreV` state, under `VxPremVA`. -/
theorem vxSlotVA_startAt {i : VxArgA S} {K : KLayoutV} {m : U64 → U64} {hK : vmapV.ROK K}
    (h : VxPremVA st ar i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (σ : S) (a : A)
    (hP : VxPreV st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.vc i.Vc i.Ub σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((vxSlotVA st ar hA hm).fam (fl4DfltA st ar hm) i K m hK) c hs μ q :=
  SlotNA.startAt (fl4DfltA st ar hm) (vxSlotVA st ar hA hm) (hK := hK) h σ a hP hc hl hμ

/-- **FL4 (AArch64) end to end under rules 7 and 8, with the `ARMVCPURun` exit** (module docstring):
`serializable_fl4_localVA` at the `ownV` instance with the exit in the `vq` slot. -/
theorem serializable_fl4_localVX {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutV}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : RegionOKV K0 ∧ UserOKV K0) (hM0 : MapsVA vmapV K0 s0)
    (h : ExecVA vmapV (fun _ _ => True) ((fl4LocVA st ar hA hm vmapV (vxSlotVA st ar hA hm)).paths
      (fl4DfltA st ar hm)) s0 K0 s K)
    (hq : NoLoc s) : RunAll s.log s0.mem s.mem :=
  serializable_fl4_localVA st ar hA hm vmapV (vxSlotVA st ar hA hm) h0 hA0 hK0 hM0 h hq

end fam

end
end Fl4ProofsA64.P2.E2EVA
