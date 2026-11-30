/-
# P2 (AArch64 integration): **the `vxa` top with the syscall slot's layout premises from the bridge layout**

P2-A64X gen 5 (the Architect's ruling of 01:13Z, item 1). With one `layoutA` (A64-S1b gen 4: `RegionOKX` at the 224
bound), two premises of `serializable_fl4_localVX` (`P2/E2EFl4VX.lean`) are layout facts of a bridge layout:

* `SlPremVX.hX` [J] (`RegionOKX`): `LayW.lay` (`P2/S1bE2E.lean`, from `EntryInvA ∧ PlaceA`);
* `VcPremA.vu` [J] (`VcU`: no user word is a VCPU word), asked by every route-C slot: user words are aligned and
  no `Ω` word (`EntryInvA.uw`), and a VCPU is a 4 KiB `other` heap object, all of whose aligned words are `Ω` words
  (`omega_of`), once the layout's VCPUs are heap objects (**`VcHeapA`** [J]: P2-A64V's `VcpuHeapA` convention,
  the same fact `S1b.regionOKV_of_P1` takes as `hVH`; it is not an A64 P1 fact on this base).

**`LayWV st M K`** = `LayW st (M.toK K) ∧ VcHeapA M K`; **`vcU_of_LayWV`**, **`regionOKX_of_LayWV`**.

**`SlotCA.under X G F hF`**: the slot `X` whose premise record is asked for only under the facts `F K` (here
`VcU ∧ RegionOKX`), given `G K` (here `LayWV`) at the slot's layout; same paths and cuts. **`fl4LocVS`**: every
route-C slot of `fl4LocVA` so (`vq` unchanged). **`serializable_fl4_localVXS`**: `serializable_fl4_localVX`'s
statement over `fl4LocVS` at `vmapV` with the `vxa` slot, i.e. with `SlPremVX.hX` and every slot's `VcPremA.vu`
replaced by `LayWV` at the slot's layout (the old top is kept). `SlotCA.under_startAt`: a start of `X` is a start
of the slot under `LayWV` (the glue's `Fl4StepVA.start` [P] for these slots).

Premises of `serializable_fl4_localVXS`: those of `serializable_fl4_localVX` (`E2EFl4VX`'s docstring) less `hX`
and `vu`, plus per route-C slot `LayWV` (`LayW` [J]: `EntryInvA ∧ PlaceA` at a state whose bridge layout is the
slot's; `VcHeapA` [J]). No [W].

## gen 6: at the bridge of P1's user-frame words `Ub` (A64-S1b gen 6, `P2/S1bUb.lean`)

The Architect's ruling of 01:55Z: the same top over S1b's `Ub` bridge (`LayWb`, `LayIxb`, `UbA`), the gen-5 statements
kept. **`SlotCA.via X P f`** / **`SlotNA.via`**: the slot `X` with its premise record replaced by `P`, given
`f : P → X.Prem` (same paths and cuts; `via_startAt`). Records at the bridge (`*PremVB`; each has `lw : LayWb st (M.Vc
K) (M.toK K)` [J] S1a):
* **`VcPremB`** (shared): `tt` [J], `rve` [J], **`ent`** [J] (S1a: every entry state is a typing state of the layout,
  **`LayWbAt`** = `LayWb` at that state). `VcPremB.toA`: `VcPremA` with `vu` from `LayWb.vcU` (`VcOK.ubv`; no
  `VcHeapA` needed any more), `nuk` from `slNUK_Ub` (`slNUK_of_at`), `vqU` from `vcUF_Ub` (`vcUF_of_at`).
* `VmFPremVB`: `base` (stage-1 `lay` / `mA` / `uf`), `vc : VcPremB`.
* `StPremVB`: `ix : LayIxb` [J] (the slot's P1 sets are the layout's), `lk` [P], `vc`, `dec` (until #133); `eu` from
  `stEuUb_of`, `nu` from `LayWb.nodeNU`.
* `IrqPremVB`: `ix`, `lk` [P], `pl` [P], `ol` [J], `ub` [J], `sl` [J], `vc`, `dec`; `eu` from `irqEuUb_of`.
* `RrPremVB`: `hmA` [J], `huf` [J], `vc`. `SlPremVB`: `hSt` [P], `hSe` [J], `hUu` [J], `huf` [J], `vc`; `hX` from
  `LayWb.lay`. `NbwPremVB`: `hLA` [J], `hmA` [J], `huf` [J], `vc`.
* **`VxPremVB`** (`vq`): `hw` [P], **`lv : LayVb`** [J] (S1a: the exit's layout is `layoutVA … i.OS i.Ub i.Vc m` of
  a typing state at `i.Cs`, `i.Nt = H.ntfns`), `vok`, `g0` [P], `hmA` [J], `hlk` [P]; `lay` / `link` from
  `vxLay_Ub` / `vcLink_Ub` (`LayVb.lay`).
* Boot: **`BootVb`** [J] (S1a: `K0 = layoutVA … Ub Vc m` of a typing state, `hVH`), **`BootVb.rok`**: `RegionOKV ∧
  UserOKV` (`regionOKV_Ub`, **`userOKV_Ub`**).

**`serializable_fl4_localVXb`**: `serializable_fl4_localVX`'s conclusion over **`fl4LocVB`** with **`vxSlotVB`**,
the boot `ROK` replaced by `BootVb`. Undischarged: the top's `hA`, `hm` [P], `Fl4StepVA` / `HwStepVA` [P]/[J] as
before; per slot the records above. No [W].

## gen 7: the VM-fault slot from S1b's `VmFPremAb` (A64-S1b gen 7, `P2/S1bUf.lean`)

The Architect's ruling of 02:11Z (x86's `StartB` pattern), the gen-6 statements kept:
* **`VmFPremVB'`**: `lw` [J] S1a, **`ab : VmFPremAb`** (`ix` [J] = `LayIxb`, `mA` [J], **`kd`** [P] = `KernDetA`),
  `vc : VcPremB'` (`rve` [J], `ent` [J] S1a). **`VmFPremVB'.toA`**: `base` by `VmFPremAb.toA` (`lay` from
  `LayWb.lay`, `uf` from `vmF_uf_Ub`), `vc.tt` by **`layIxb_tt`** (at a `LayIxb` index `T = H.tcbs`). So the slot's
  start facts (`SlotCA.via_startAt`) go through `VmFPremAb.toA`: the slot asks `kd` + `mA` instead of `lay` / `uf`.
  `layIxb_tt` with `VcPremB'.toB` also derives `VcPremB.tt` of the `TCB_SetTimer` / timer-interrupt records (their
  `ix`), which keep their gen-6 form.
* `vq`: **`LayVb'`** [J] S1a (`LayVb` with `i.T` / `i.Scs` / `i.Z` the typing heap's), **`VxPremVB'`** (`VxPremVB`
  less `vok`, `vok` = `UbA.vc` by **`LayVb'.toB`**), **`vxSlotVB'`**.
* **`fl4LocVB'`** (`fl4LocVB` with `vmF` over `VmFPremVB'`), **`serializable_fl4_localVXb'`**: the gen-6 top over
  `fl4LocVB'` and `vxSlotVB'`. No [W].

## gen 8: the VM-fault slot's lock premise is the shared `LkKernelReadsA` (A64-S1b gen 9, `P2/KernDetA.lean`)

The Architect's ruling of 02:19Z / 02:23Z, gen 7's own declarations updated in place: **`VmFPremVB'.ac :
VmFPremAc`** (`ix` [J], `mA` [J], **`rd`** [P] = `LkKernelReadsA K i.Locks`, the lock map reads only aligned
kernel words) in place of `ab : VmFPremAb` (`kd` [P]); **`VmFPremVB'.toA`** through `VmFPremAc.toA` (`kd` by
`kd_of_kernelReads_Ub`). `fl4LocVB'` / `serializable_fl4_localVXb'` are textually unchanged; the slot now asks
`rd` [P] instead of `kd` [P].

## gen 9: `vq`'s lock premise is the shared `LkKernelReadsA` too

The Architect's ruling of 02:45Z, gen 7's `VxPremVB'` updated in place: **`VxPremVB'.rd`** [P] `: LkKernelReadsA
K.toKLayout i.Locks` in place of `hlk` [P]; **`LayVb'.ix`** (`LayVb'` gives a `LayIxb` at its typing heap);
**`VxPremVB'.toB`** derives `hlk` as `KernDetA.wr` of `kd_of_kernelReads_Ub`. `vxSlotVB'`, `fl4LocVB'`,
`serializable_fl4_localVXb'` are textually unchanged.

## gen 10: the VM-timer and VM-entry-ready paths in `vq` (P2-A64VT gen 5, `P2/CutVtA.lean`)

The Architect's CutVtA plan: **`SlotNA.sum`** (two `vq` slots side by side, index `ν ⊕ μ`); **`vtSlotVB`**
(`vt_localPathX` over `VtPremVB`: `lv : LayVt` [J] S1a, `hmA` [J], `hEU` [J], `rd` [P] = `LkKernelReadsA`; entry
states `VtEntB`), **`vreSlotVB`** (`vre_localPathX` over `VrePremVB`: `lv` [J], `hEU` [J], `rd` [P]; entry states
`VrePre`); **`vqSlotVB`** = `vxSlotVB'` ⊕ (`vtSlotVB` ⊕ `vreSlotVB`). `serializable_fl4_localVXb'` is updated in
place: its `vq` slot is `vqSlotVB` (statement otherwise unchanged; proof unchanged). No [W].

## gen 11: the VM-timer entry facts from `LayVt` (`P2/CutVtA.lean`)

The Architect's ruling of 03:20Z (option (a)), CutVtA's records updated in place: `VtEntB` is `VBase` + `hub` [P]
(PR #134) + `aff` [J] (S1a) + `tbP` [J] (S1a); `ntw`, `sl`, `ly` (but its pools' half `tbP`) come from `LayVt`
(`LayVt.ntw` / `.sl` / `.ly`, in `VtEntB.toA`); `hEU` is discharged in both records (`LayVt.wrT` / `.wrB`); the
`arm_vm_entry_ready` slot's entry states are `VBase`. `LayVt` [J] (S1a) gains `i.Sg = i.H.frame`. So `vtSlotVB` asks
`lv` [J], `hmA` [J], `rd` [P] and `vreSlotVB` `lv` [J], `rd` [P]. This module's statements are textually unchanged.
-/
import Fl4ProofsA64.P2.E2EFl4VX
import Fl4ProofsA64.P2.S1bE2E
import Fl4ProofsA64.P2.S1bUb
import Fl4ProofsA64.P2.S1bUf
import Fl4ProofsA64.P2.CutVtA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.S1b (LayW omega_of LayWb LayIxb UbA EntryInvA PlaceA layoutA layoutVA slNUK_Ub vcUF_Ub
  stEuUb_of irqEuUb_of vxLay_Ub vcLink_Ub regionOKV_Ub userOK_Ub)
open Fl4ProofsA64.P1.W7.R.ST (VcOK)
open Fl4ProofsA64.P2.S1b (VmFPremAc LkKernelReadsA kd_of_kernelReads_Ub)
open Fl4ProofsA64.P2.OwnMap (KLayout InW fld oAFFINITY)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV RegionOKV UserOKV vmapV)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Init ArmInv NoLoc RunAll)

noncomputable section
open Classical

/-! ## The bridge layout with VCPUs -/

section lay
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] (M : VMapA)

/-- **[J] The layout's VCPUs are 4 KiB `other` heap objects** (P2-A64V's `VcpuHeapA`, for any map instance). -/
def VcHeapA (K : M.KV) : Prop := ∀ v ∈ M.Vc K, (M.toK K).heap v = some (.other 12)

/-- **`K` is the bridge layout of a state with `EntryInvA ∧ PlaceA`, its VCPUs heap objects** (module docstring). -/
def LayWV (K : M.KV) : Prop := LayW st (M.toK K) ∧ VcHeapA M K

variable {st M}

/-- **`VcU` [J] of a bridge layout**: a user word is no `Ω` word, every aligned VCPU word is one. -/
theorem vcU_of_LayWV {K : M.KV} (h : LayWV st M K) : VcU (M.toK K) (M.Vc K) := by
  obtain ⟨⟨s, H, Cs, OS, U, Ac, Pp, Tb, Lv, n, e, E, -, -, -⟩, hV⟩ := h
  unfold VcU InVcA
  rintro b hb ⟨v, hv, hin⟩
  have hvH : H v = some (.other 12) := by have := hV v hv; rw [e] at this; exact this
  rw [e] at hb
  obtain ⟨hO, hΩ⟩ := E.uw (b := b) hb
  exact hΩ (omega_of hO.1 hvH (Or.inr (Or.inr ⟨12, rfl⟩)) (by simpa [HKind.bits] using hin))

/-- **`RegionOKX` [J] of a bridge layout** (`LayW.lay`). -/
theorem regionOKX_of_LayWV {K : M.KV} (h : LayWV st M K) : RegionOKX (M.toK K) := h.1.lay.2.2.2.1

end lay

/-! ## Slots asked for under layout facts -/

section under
variable {M : VMapA}

/-- **`X` with its premise record asked for under `F K`, given `G K`** (module docstring). -/
def SlotCA.under {ι : Type} (X : SlotCA M ι) (G F : M.KV → Prop) (hF : ∀ K, G K → F K) : SlotCA M ι where
  Prem i K m := G K ∧ (F K → X.Prem i K m)
  path i K m hK h := X.path i K m hK (h.2 (hF K h.1))
  C i K m hK h := X.C i K m hK (h.2 (hF K h.1))

/-- **Starting a slot under layout facts**: a start of `X` (`SlotCA.startAt`'s hypotheses) is one of the slot. -/
theorem SlotCA.under_startAt {ι : Type} (D : DfltA) (X : SlotCA M ι) {G F : M.KV → Prop}
    {hF : ∀ K, G K → F K} {i : ι} {K : M.KV} {m : U64 → U64} {hK : M.ROK K} (hG : G K)
    (h : F K → X.Prem i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    (σ : (X.path i K m hK (h (hF K hG))).S) (a : (X.path i K m hK (h (hF K hG))).A)
    (hP : (X.path i K m hK (h (hF K hG))).Pre σ)
    (hQ : VQ (M.toK K) (M.Vc K) (M.vcpuOf K) (X.path i K m hK (h (hF K hG))) σ)
    (hc : (X.path i K m hK (h (hF K hG))).L.cpu σ = c) (hl : (X.path i K m hK (h (hF K hG))).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → (X.path i K m hK (h (hF K hG))).L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((X.under G F hF).lift D i K m hK) c hs μ q :=
  SlotCA.startAt D (X.under G F hF) (i := i) (K := K) (m := m) (hK := hK) ⟨hG, h⟩ σ a hP hQ hc hl hμ

end under

/-! ## The family and the top -/

section fam
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st) (M : VMapA)

/-- The layout facts the slots are given: `VcU` (every slot's `vc.vu`) and `RegionOKX` (syscall_local's `hX`). -/
def LayFA (K : M.KV) : Prop := VcU (M.toK K) (M.Vc K) ∧ RegionOKX (M.toK K)

theorem layFA_of (K : M.KV) (h : LayWV st M K) : LayFA M K := ⟨vcU_of_LayWV h, regionOKX_of_LayWV h⟩

/-- **`fl4LocVA`'s route-C slots under `LayWV`** (module docstring; `vq` unchanged). -/
def fl4LocVS {ν : Type} (vq : SlotNA M ν) :
    Fl4LocVA M (VmFArgA S) (RrArgA S) Empty (StArgA S) (IrqArgA S) (SlArgA S A) (NbwArgA S) ν where
  vmF := (vmFSlotVA st ar hA hm M).under (LayWV st M) (LayFA M) (layFA_of st M)
  vmR := (rrSlotVA st ar hA hm M).under (LayWV st M) (LayFA M) (layFA_of st M)
  io := SlotCA.none
  st := (stSlotVA st ar hA hm M).under (LayWV st M) (LayFA M) (layFA_of st M)
  irq := (irqSlotVA st ar hA hm M).under (LayWV st M) (LayFA M) (layFA_of st M)
  sl := (slSlotVA st ar hA hm M).under (LayWV st M) (LayFA M) (layFA_of st M)
  nbw := (nbwSlotVA st ar hA hm M).under (LayWV st M) (LayFA M) (layFA_of st M)
  vq := vq

/-- **The syscall_local record at a bridge layout**: `SlPremVX` from its fields less `hX` and `vc.vu` (both from
`LayWV`), the form `fl4LocVS`'s `sl` slot asks for. -/
theorem slPrem_of_LayWV {i : SlArgA S A} {K : M.KV} {m : U64 → U64} (hP : P0.StoreTotal st)
    (hSe : SlSets (M.toK K) i.T i.Rp i.Scs i.Nt i.H i.Z) (hUu : ∀ b ∈ i.U, b ∈ (M.toK K).user)
    (huf : ∀ s b v, SlEntA st ar i (M.toK K) m s → b ∈ (M.toK K).user → Aligned b →
      SlEntA st ar i (M.toK K) m (L.wr s b v) ∧ i.Locks (L.wr s b v) = i.Locks s ∧
        SlRS (st := st) (M.toK K) i.Locks (L.wr s b v) = SlRS (st := st) (M.toK K) i.Locks s ∧
        SlWS (st := st) (M.toK K) i.Locks (L.wr s b v) = SlWS (st := st) (M.toK K) i.Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hT : ∀ t, (M.toK K).heap t = some .tcb → t ∈ i.T) (rve : ∀ s, SlEntA st ar i (M.toK K) m s → RunVcpuInv st i.T s)
    (nuk : ∀ s, SlEntA st ar i (M.toK K) m s → SlNUK (L := L) (M.toK K) s)
    (vqU : VcUF st (M.toK K) (M.Vc K) (M.vcpuOf K) (SlEntA st ar i (M.toK K) m)) :
    LayFA M K → SlPremVX st ar M i K m := fun ⟨vu, hX⟩ =>
  ⟨hP, hX, hSe, hUu, huf, ⟨vu, hT, rve, nuk, vqU⟩⟩

/-- **FL4 (AArch64) end to end under rules 7 and 8, with the `ARMVCPURun` exit, at bridge layouts** (module
docstring): `serializable_fl4_localVX` with `SlPremVX.hX` and every slot's `VcPremA.vu` replaced by `LayWV`. -/
theorem serializable_fl4_localVXS {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutV}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : RegionOKV K0 ∧ UserOKV K0) (hM0 : MapsVA vmapV K0 s0)
    (h : ExecVA vmapV ((fl4LocVS st ar hA hm vmapV (vxSlotVA st ar hA hm)).paths (fl4DfltA st ar hm)) s0 K0 s K)
    (hq : NoLoc s) : RunAll s.log s0.mem s.mem :=
  serializable_fl4_localGVA _ _ h0 hA0 hK0 hM0 h hq

end fam

/-! ## gen 6: the bridge at P1's user-frame words `Ub` (A64-S1b gen 6, `P2/S1bUb.lean`) -/

section via
variable {M : VMapA}

/-- **`X` with its premise record replaced by `P`**, given `P → X.Prem`; same paths and cuts. -/
def SlotCA.via {ι : Type} (X : SlotCA M ι) (P : ι → M.KV → (U64 → U64) → Prop)
    (f : ∀ i K m, P i K m → X.Prem i K m) : SlotCA M ι where
  Prem := P
  path i K m hK h := X.path i K m hK (f i K m h)
  C i K m hK h := X.C i K m hK (f i K m h)

/-- **The `vq` slot `X` with its premise record replaced by `P`**, given `P → X.Prem`; same paths. -/
def SlotNA.via {ν : Type} (X : SlotNA M ν) (P : ν → M.KV → (U64 → U64) → Prop)
    (f : ∀ j K m, P j K m → X.Prem j K m) : SlotNA M ν where
  Prem := P
  path j K m hK h := X.path j K m hK (f j K m h)

/-- **Starting a slot with a replaced record**: a start of `X` at `f`'s record is one of `X.via P f`. -/
theorem SlotCA.via_startAt {ι : Type} (D : DfltA) (X : SlotCA M ι) {P : ι → M.KV → (U64 → U64) → Prop}
    {f : ∀ i K m, P i K m → X.Prem i K m} {i : ι} {K : M.KV} {m : U64 → U64} {hK : M.ROK K} (h : P i K m)
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    (σ : (X.path i K m hK (f i K m h)).S) (a : (X.path i K m hK (f i K m h)).A)
    (hP : (X.path i K m hK (f i K m h)).Pre σ)
    (hQ : VQ (M.toK K) (M.Vc K) (M.vcpuOf K) (X.path i K m hK (f i K m h)) σ)
    (hc : (X.path i K m hK (f i K m h)).L.cpu σ = c) (hl : (X.path i K m hK (f i K m h)).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → (X.path i K m hK (f i K m h)).L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((X.via P f).lift D i K m hK) c hs μ q :=
  SlotCA.startAt D (X.via P f) (i := i) (K := K) (m := m) (hK := hK) h σ a hP hQ hc hl hμ

/-- **Starting the `vq` slot with a replaced record** (as `SlotCA.via_startAt`). -/
theorem SlotNA.via_startAt {ν : Type} (D : DfltA) (X : SlotNA M ν) {P : ν → M.KV → (U64 → U64) → Prop}
    {f : ∀ j K m, P j K m → X.Prem j K m} {j : ν} {K : M.KV} {m : U64 → U64} {hK : M.ROK K} (h : P j K m)
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    (σ : (X.path j K m hK (f j K m h)).S) (a : (X.path j K m hK (f j K m h)).A)
    (hP : (X.path j K m hK (f j K m h)).Pre σ)
    (hc : (X.path j K m hK (f j K m h)).L.cpu σ = c) (hl : (X.path j K m hK (f j K m h)).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → (X.path j K m hK (f j K m h)).L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((X.via P f).fam D j K m hK) c hs μ q :=
  SlotNA.startAt D (X.via P f) (j := j) (K := K) (m := m) (hK := hK) h σ a hP hc hl hμ

/-- **Two `vq` slots side by side** (gen 10): the index `ν ⊕ μ`, each side's record and paths. A start of a side is
one of the sum by `SlotNA.startAt` (the record at `.inl` / `.inr` is the side's). -/
def SlotNA.sum {ν μ : Type} (X : SlotNA M ν) (Y : SlotNA M μ) : SlotNA M (ν ⊕ μ) where
  Prem j K m := Sum.elim (fun a => X.Prem a K m) (fun b => Y.Prem b K m) j
  path
    | .inl a, K, m, hK, h => X.path a K m hK h
    | .inr b, K, m, hK, h => Y.path b K m hK h

end via

section ubw
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **[J] (S1a) `K` is the bridge layout at `Ub` of the state `x`** (`LayWb` at a given state: `EntryInvA ∧
PlaceA ∧ UbA` at `x`, the layout `layoutA … (L.ksb x) … Ub`). -/
def LayWbAt (Vc : Set U64) (K : KLayout) (x : S) : Prop :=
  ∃ (H : Heap) (Cs OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (n : Nat) (Ub : Set U64),
    K = layoutA H (L.ksb x) n OS Ub ∧ EntryInvA st H Cs OS U Ac Pp Tb Lv x ∧ PlaceA st H OS U Pp x ∧
      UbA st H Cs OS Vc Pp Ub x ∧ (∀ c : U64, c ∈ Cs ↔ c.val < n) ∧ n ≤ 128

variable {Vc : Set U64} {K : KLayout}

/-- **`SlNUK` at a state of which `K` is the bridge layout at `Ub`** (`slNUK_Ub`). -/
theorem slNUK_of_at {x : S} (h : LayWbAt st Vc K x) : SlNUK (L := L) K x := by
  obtain ⟨H, Cs, OS, U, Ac, Pp, Tb, Lv, n, Ub, rfl, E, P, W, -, -⟩ := h
  exact slNUK_Ub E P W

/-- **`VcUF` at entry states of which `K` is the bridge layout at `Ub`** (`vcUF_Ub`, the entry state as the
typing state). -/
theorem vcUF_of_at {Vc' : Set U64} {vcpuOf : U64 → U64} {Pre : S → Prop}
    (h : ∀ x, Pre x → LayWbAt st Vc K x) : VcUF st K Vc' vcpuOf Pre := by
  intro x b v hx hE hO hb hba
  obtain ⟨H, Cs, OS, U, Ac, Pp, Tb, Lv, n, Ub, e, E, P, W, -, -⟩ := h x hx
  subst e
  exact vcUF_Ub (n := n) E P W (Vc' := Vc') (vcpuOf := vcpuOf) (Pre := (· = x))
    (fun y hy => by subst hy; exact ⟨rfl, _, _, _, _, E.bxi⟩) x b v rfl hE hO hb hba

variable {s : S} {H : Heap} {Cs OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {n : Nat}

/-- **`UserOKV` at `layoutVA … Ub …`** (`userOK_Ub`). -/
theorem userOKV_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (m : U64 → U64) :
    UserOKV (layoutVA H (L.ksb s) n OS Ub Vc m) :=
  ⟨userOK_Ub E P W hcs hn⟩

variable (st) in
/-- **The boot layout is a bridge layout at `Ub` with heap VCPUs**: `K0 = layoutVA … Ub Vc m` of a state with
`EntryInvA ∧ PlaceA ∧ UbA` [J] (S1a), its VCPUs 4 KiB `other` heap objects (`hVH`, `VcHeapA` [J]). -/
def BootVb (K : KLayoutV) : Prop :=
  ∃ (s : S) (H : Heap) (Cs OS U Ac Pp Tb Vc Ub : Set U64) (Lv : U64 → Nat) (n : Nat) (m : U64 → U64),
    K = layoutVA H (L.ksb s) n OS Ub Vc m ∧ EntryInvA st H Cs OS U Ac Pp Tb Lv s ∧ PlaceA st H OS U Pp s ∧
      UbA st H Cs OS Vc Pp Ub s ∧ (∀ c : U64, c ∈ Cs ↔ c.val < n) ∧ n ≤ 128 ∧ ∀ v ∈ Vc, H v = some (.other 12)

/-- **The boot `ROK` of `vmapV`** (`RegionOKV ∧ UserOKV`) from `BootVb` (`regionOKV_Ub`, `userOKV_Ub`). -/
theorem BootVb.rok {K0 : KLayoutV} (h : BootVb st K0) : RegionOKV K0 ∧ UserOKV K0 := by
  obtain ⟨s, H, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, m, rfl, E, P, W, hcs, hn, hVH⟩ := h
  exact ⟨regionOKV_Ub E P W hcs hn m hVH, userOKV_Ub E P W hcs hn m⟩

/-- **A user write keeps the locks at a bridge layout** (gen 12): `KernDetA` from `LkKernelReadsA` [P] at the
layout's `LayIxb` (`kd_of_kernelReads_Ub`); the vmR / syscall / NBWait records' lock half of `huf`. -/
theorem LayWb.kd {K : KLayout} (G : LayWb st Vc K) {Locks : S → U64 → Prop}
    (h : LkKernelReadsA (L := L) K Locks) : ∀ s, S1b.KernDetA (L := L) K.user Locks s := by
  obtain ⟨σ, H, Cs, OS, U, Ac, Pp, Tb, Lv, n, Ub, rfl, E, P, W, hcs, hn⟩ := G
  exact kd_of_kernelReads_Ub (S1b.LayIxb.of E P W hcs hn) h

variable (st) in
/-- **[J] (S1a) the `ARMVCPURun` exit's layout is the bridge layout at its `Ub`**: `K = layoutVA … i.OS i.Ub i.Vc
m` of a state with `EntryInvA ∧ PlaceA ∧ UbA` at P1's cores `i.Cs`, `i.Nt` the heap's notifications. -/
def LayVb (i : VxArgA S) (K : KLayoutV) : Prop :=
  ∃ (s : S) (H : Heap) (U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (n : Nat) (m : U64 → U64),
    K = layoutVA H (L.ksb s) n i.OS i.Ub i.Vc m ∧ EntryInvA st H i.Cs i.OS U Ac Pp Tb Lv s ∧
      PlaceA st H i.OS U Pp s ∧ UbA st H i.Cs i.OS i.Vc Pp i.Ub s ∧ (∀ c : U64, c ∈ i.Cs ↔ c.val < n) ∧
      n ≤ 128 ∧ i.Nt = H.ntfns

/-- **`VxPremVA.lay` / `link` from `LayVb`** (`vxLay_Ub`, `vcLink_Ub`). -/
theorem LayVb.lay {i : VxArgA S} {K : KLayoutV} (h : LayVb st i K) :
    VxLay K ∧ VcLink K i.Cs i.Nt i.OS i.Vc i.Ub := by
  obtain ⟨s, H, U, Ac, Pp, Tb, Lv, n, m, rfl, E, P, W, hcs, hn, e⟩ := h
  rw [e]
  exact ⟨vxLay_Ub E P W hcs hn m, vcLink_Ub hcs m⟩

end ubw

section famB
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st) (M : VMapA)

/-- **The VCPU premises every slot shares, at the `Ub` bridge** (`VcPremA` less `vu`, `nuk`, `vqU`). -/
structure VcPremB (T : Set U64) (K : M.KV) (Pre : S → Prop) : Prop where
  /-- [J] the layout's TCBs are P1's (`vm_avoidW`'s `hTT`). -/
  tt : ∀ t, (M.toK K).heap t = some .tcb → t ∈ T
  /-- [J] P1's `RunVcpuInv` at every entry state. -/
  rve : ∀ s, Pre s → RunVcpuInv st T s
  /-- [J] (S1a) every entry state is a typing state of the layout at `Ub` (`LayWbAt`). -/
  ent : ∀ s, Pre s → LayWbAt st (M.Vc K) (M.toK K) s

variable {st M}

/-- **`VcPremA` from the `Ub` bridge**: `vu` by `LayWb.vcU`, `nuk` by `slNUK_Ub`, `vqU` by `vcUF_Ub`. -/
theorem VcPremB.toA {T : Set U64} {K : M.KV} {Pre : S → Prop} (G : LayWb st (M.Vc K) (M.toK K))
    (h : VcPremB st M T K Pre) : VcPremA st M T K Pre :=
  ⟨G.vcU, h.tt, h.rve, fun s hs => slNUK_of_at (h.ent s hs), vcUF_of_at h.ent⟩

variable (st M)

/-- **VM fault at the `Ub` bridge**: `VmFPremVA` with `vc` from `VcPremB`. -/
structure VmFPremVB (i : VmFArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the slot's layout is the bridge layout at `Ub`. -/
  lw : LayWb st (M.Vc K) (M.toK K)
  base : VmFPremA st ar i (M.toK K) m
  vc : VcPremB st M i.T K (VmPre st ar (M.toK K) i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks)

/-- **`TCB_SetTimer` at the `Ub` bridge**: `eu` (`stEuUb_of`), `nu` (`LayWb.nodeNU`) and `vc` derived. -/
structure StPremVB (i : StArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the slot's layout is the bridge layout at `Ub`. -/
  lw : LayWb st (M.Vc K) (M.toK K)
  /-- [J] (S1a) the slot's P1 sets are the bridge layout's (`LayIxb`). -/
  ix : LayIxb st (M.toK K) i.T i.Cs i.H i.Sg i.Scs i.Z
  /-- [P] user writes keep the locks. -/
  lk : ∀ s b v, b ∈ (M.toK K).user → i.lk (L.wr s b v) = i.lk s
  vc : VcPremB st M i.T K (StEntK (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.target m)
  /-- `AvDecA` of the path (hypothesis until #133, as `StPremVA.dec`). -/
  dec : ∀ hK : M.ROK K, AvDecA (M.toK K) (M.Vc K) (M.vcpuOf K)
    (set_timer_localPathG2 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (target := i.target) (m := m) (lk := i.lk)
      ar i.n hA (M.base K hK) (M.user K hK) hm (stEuUb_of ix) lk (fun _ hE => lw.nodeNU hE.lay))

/-- **The timer interrupt at the `Ub` bridge**: `eu` (`irqEuUb_of`) and `vc` derived. -/
structure IrqPremVB (i : IrqArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the slot's layout is the bridge layout at `Ub`. -/
  lw : LayWb st (M.Vc K) (M.toK K)
  /-- [J] (S1a) the slot's P1 sets are the bridge layout's (`LayIxb`). -/
  ix : LayIxb st (M.toK K) i.T i.Cs i.H i.Sg i.Scs i.Z
  /-- [P] user writes keep the locks. -/
  lk : ∀ s b v, b ∈ (M.toK K).user → i.lk (L.wr s b v) = i.lk s
  /-- [P] `PlanLk`: the plan's locks are held. -/
  pl : PlanLk i.lk i.pl
  /-- [J] `ObjLay`: endpoints and replies in their regions. -/
  ol : ObjLay (M.toK K) i.H i.Rp
  /-- [J] the IPC buffers lie in a user-word set with P1 `UserOK`, at every entry state. -/
  ub : ∀ s, IrqEntM (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m s →
    ∃ U : Set U64, UserOK st i.T i.Cs i.Ω i.H U s ∧
      ∀ y ∈ i.T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄
  /-- [J] `SlotLay` at every entry state. -/
  sl : ∀ s, IrqEntM (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m s → SlotLay (M.toK K) st i.T s
  vc : VcPremB st M i.T K (IrqEntM (M.toK K) st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq m)
  /-- `AvDecA` of the path (hypothesis until #133, as `IrqPremVA.dec`). -/
  dec : ∀ hK : M.ROK K, AvDecA (M.toK K) (M.Vc K) (M.vcpuOf K)
    (irq_localPathG4 (T := i.T) (Cs := i.Cs) (Ω := i.Ω) (H := i.H) (Sg := i.Sg) (Rp := i.Rp)
      (Scs := i.Scs) (Nt := i.Nt) (Z := i.Z) (Ac := i.Ac) (irq := i.irq) (m := m) (pl := i.pl) (lk := i.lk)
      ar hA (M.base K hK) (M.user K hK) hm (irqEuUb_of ix) lk pl ol ub sl vc.rve)

/-- **VM ReplyRecv at the `Ub` bridge**: `vc` derived. -/
structure RrPremVB (i : RrArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the slot's layout is the bridge layout at `Ub`. -/
  lw : LayWb st (M.Vc K) (M.toK K)
  /-- [J] the snapshot's `AFFINITY` words (`RrPremVX.hmA`). -/
  hmA : ∀ s, VmRRPre st ar (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr i.ep s →
    ∀ d, (M.toK K).heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [J] user writes keep the entry states and sets (`RrPremVX.huf` less its locks, gen 12: those from `rd`). -/
  huf : ∀ s b v, VmRRPre st ar (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr i.ep s →
    b ∈ (M.toK K).user → Aligned b →
    VmRRPre st ar (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr i.ep (L.wr s b v) ∧
      VmRS (st := st) (M.toK K) i.Locks (L.wr s b v) = VmRS (st := st) (M.toK K) i.Locks s ∧
      VmWS (st := st) (M.toK K) i.Locks (L.wr s b v) = VmWS (st := st) (M.toK K) i.Locks s ∧
      RrDS (st := st) (L.wr s b v) = RrDS (st := st) s
  /-- [P] the lock map reads only aligned kernel words (the shared `LkKernelReadsA`, gen 12). -/
  rd : LkKernelReadsA (L := L) (M.toK K) i.Locks
  vc : VcPremB st M i.T K (VmRRPre st ar (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.rptr
    i.ep)

/-- **syscall_local at the `Ub` bridge**: `hX` (`LayWb.lay`), `vc` (`hNk`, `VcU`) derived. -/
structure SlPremVB (i : SlArgA S A) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the slot's layout is the bridge layout at `Ub`. -/
  lw : LayWb st (M.Vc K) (M.toK K)
  /-- [P] `P0.StoreTotal`. -/
  hSt : P0.StoreTotal st
  /-- [J] `SlSets`. -/
  hSe : SlSets (M.toK K) i.T i.Rp i.Scs i.Nt i.H i.Z
  /-- [J] `i.U ⊆ K.user`. -/
  hUu : ∀ b ∈ i.U, b ∈ (M.toK K).user
  /-- [J] `user_free` (`SlPremVX.huf` less its locks, gen 12: those from `rd`). -/
  huf : ∀ s b v, SlEntA st ar i (M.toK K) m s → b ∈ (M.toK K).user → Aligned b →
    SlEntA st ar i (M.toK K) m (L.wr s b v) ∧
      SlRS (st := st) (M.toK K) i.Locks (L.wr s b v) = SlRS (st := st) (M.toK K) i.Locks s ∧
      SlWS (st := st) (M.toK K) i.Locks (L.wr s b v) = SlWS (st := st) (M.toK K) i.Locks s ∧
      SlDS (L := L) (L.wr s b v) = SlDS (L := L) s
  /-- [P] `LkKernelReadsA` (gen 12). -/
  rd : LkKernelReadsA (L := L) (M.toK K) i.Locks
  vc : VcPremB st M i.T K (SlEntA st ar i (M.toK K) m)

/-- **NBWait at the `Ub` bridge**: `vc` derived. -/
structure NbwPremVB (i : NbwArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the slot's layout is the bridge layout at `Ub`. -/
  lw : LayWb st (M.Vc K) (M.toK K)
  /-- [J] `IoLayA`. -/
  hLA : IoLayA (M.toK K)
  /-- [J] the snapshot's `AFFINITY` words (`NbwPremVX.hmA`). -/
  hmA : ∀ s, NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n s →
    ∀ d, (M.toK K).heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [J] user writes keep the entry states and sets (`NbwPremVX.huf` less its locks, gen 12: those from `rd`). -/
  huf : ∀ s b v, NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n s →
    b ∈ (M.toK K).user → Aligned b →
    NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n (L.wr s b v) ∧
      IoRS (st := st) (M.toK K) i.Locks (L.wr s b v) = IoRS (st := st) (M.toK K) i.Locks s ∧
      IoWS (st := st) (M.toK K) i.Locks (L.wr s b v) = IoWS (st := st) (M.toK K) i.Locks s ∧
      IoDS (st := st) (L.wr s b v) = IoDS (st := st) s
  /-- [P] `LkKernelReadsA` (gen 12). -/
  rd : LkKernelReadsA (L := L) (M.toK K) i.Locks
  vc : VcPremB st M i.T K (NbwPre st (M.toK K) i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.n)

/-- **The `ARMVCPURun` exit at the `Ub` bridge**: `VxPremVA` with `lay` / `link` from `LayVb`. -/
structure VxPremVB (i : VxArgA S) (K : KLayoutV) (m : U64 → U64) : Prop where
  /-- [P] `WcetConst`. -/
  hw : WcetConst ar
  /-- [J] (S1a) the exit's layout is the bridge layout at `i.Ub` (`LayVb`). -/
  lv : LayVb st i K
  /-- P1's `VcOK` (state-free). -/
  vok : VcOK i.T i.Scs i.Z i.OS i.Vc i.Ub
  /-- [P] the HVC exit's guest is non-zero. -/
  g0 : ∀ g elr, i.hvc = some (g, elr) → g ≠ 0#u64
  /-- [J] the snapshot's `AFFINITY` words (`VxPremVA.hmA`). -/
  hmA : ∀ s, VxPreR st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.vc s →
    ∀ d, K.heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [P] user writes keep the glue's locks. -/
  hlk : ∀ (s : S) b v, b ∈ K.user → Aligned b → i.Locks (L.wr s b v) = i.Locks s

variable {st ar hA hm M}

theorem VmFPremVB.toA {i : VmFArgA S} {K : M.KV} {m : U64 → U64} (h : VmFPremVB st ar M i K m) :
    VmFPremVA st ar M i K m :=
  ⟨h.base, h.vc.toA h.lw⟩

theorem StPremVB.toA {i : StArgA S} {K : M.KV} {m : U64 → U64} (h : StPremVB st ar hA hm M i K m) :
    StPremVA st ar hA hm M i K m :=
  { base := ⟨stEuUb_of h.ix, h.lk, fun _ hE => h.lw.nodeNU hE.lay⟩, vc := h.vc.toA h.lw, dec := h.dec }

theorem IrqPremVB.toA {i : IrqArgA S} {K : M.KV} {m : U64 → U64} (h : IrqPremVB st ar hA hm M i K m) :
    IrqPremVA st ar hA hm M i K m :=
  { eu := irqEuUb_of h.ix, lk := h.lk, pl := h.pl, ol := h.ol, ub := h.ub, sl := h.sl, vc := h.vc.toA h.lw,
    dec := h.dec }

theorem RrPremVB.toA {i : RrArgA S} {K : M.KV} {m : U64 → U64} (h : RrPremVB st ar M i K m) :
    RrPremVX st ar M i K m :=
  ⟨h.hmA, fun s b v hE hb hba => let ⟨a, r, w, d⟩ := h.huf s b v hE hb hba
    ⟨a, (LayWb.kd h.lw h.rd s).wr hb hba v, r, w, d⟩, h.vc.toA h.lw⟩

theorem SlPremVB.toA {i : SlArgA S A} {K : M.KV} {m : U64 → U64} (h : SlPremVB st ar M i K m) :
    SlPremVX st ar M i K m :=
  ⟨h.hSt, h.lw.lay.2.2.2.1, h.hSe, h.hUu, fun s b v hE hb hba => let ⟨a, r, w, d⟩ := h.huf s b v hE hb hba
    ⟨a, (LayWb.kd h.lw h.rd s).wr hb hba v, r, w, d⟩, h.vc.toA h.lw⟩

theorem NbwPremVB.toA {i : NbwArgA S} {K : M.KV} {m : U64 → U64} (h : NbwPremVB st M i K m) :
    NbwPremVX st M i K m :=
  ⟨h.hLA, h.hmA, fun s b v hE hb hba => let ⟨a, r, w, d⟩ := h.huf s b v hE hb hba
    ⟨a, (LayWb.kd h.lw h.rd s).wr hb hba v, r, w, d⟩, h.vc.toA h.lw⟩

theorem VxPremVB.toA {i : VxArgA S} {K : KLayoutV} {m : U64 → U64} (h : VxPremVB st ar i K m) :
    VxPremVA st ar i K m :=
  ⟨h.hw, h.lv.lay.1, h.lv.lay.2, h.vok, h.g0, h.hmA, h.hlk⟩

variable (st ar hA hm M)

/-- **The `ARMVCPURun` exit slot at the `Ub` bridge** (`vxSlotVA` over `VxPremVB`). -/
def vxSlotVB : SlotNA vmapV (VxArgA S) := (vxSlotVA st ar hA hm).via (VxPremVB st ar) (fun _ _ _ h => h.toA)

/-- **`fl4LocVA`'s route-C slots at the `Ub` bridge** (records `*PremVB`; `vq` given). -/
def fl4LocVB {ν : Type} (vq : SlotNA M ν) :
    Fl4LocVA M (VmFArgA S) (RrArgA S) Empty (StArgA S) (IrqArgA S) (SlArgA S A) (NbwArgA S) ν where
  vmF := (vmFSlotVA st ar hA hm M).via (VmFPremVB st ar M) (fun _ _ _ h => h.toA)
  vmR := (rrSlotVA st ar hA hm M).via (RrPremVB st ar M) (fun _ _ _ h => h.toA)
  io := SlotCA.none
  st := (stSlotVA st ar hA hm M).via (StPremVB st ar hA hm M) (fun _ _ _ h => h.toA)
  irq := (irqSlotVA st ar hA hm M).via (IrqPremVB st ar hA hm M) (fun _ _ _ h => h.toA)
  sl := (slSlotVA st ar hA hm M).via (SlPremVB st ar M) (fun _ _ _ h => h.toA)
  nbw := (nbwSlotVA st ar hA hm M).via (NbwPremVB st M) (fun _ _ _ h => h.toA)
  vq := vq

/-- **FL4 (AArch64) end to end under rules 7 and 8, with the `ARMVCPURun` exit, at the `Ub` bridge** (module
docstring, gen 6): `serializable_fl4_localVX` with the boot `ROK` from `BootVb` and every slot's record at the
bridge (`*PremVB`, `VxPremVB`). -/
theorem serializable_fl4_localVXb {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutV}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : BootVb st K0) (hM0 : MapsVA vmapV K0 s0)
    (h : ExecVA vmapV ((fl4LocVB st ar hA hm vmapV (vxSlotVB st ar hA hm)).paths (fl4DfltA st ar hm)) s0 K0 s K)
    (hq : NoLoc s) : RunAll s.log s0.mem s.mem :=
  serializable_fl4_localGVA _ _ h0 hA0 hB0.rok hM0 h hq

end famB


/-! ## gen 7: the VM-fault slot from S1b's `VmFPremAb` (A64-S1b gen 7, `P2/S1bUf.lean`) -/

section ix
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {T Cs Sg Scs : Set U64} {H : Heap} {Z : U64 → Nat}

/-- **`VcPremB.tt` at a `LayIxb` index**: the layout's heap is `H` and `T = H.tcbs`. -/
theorem layIxb_tt (h : LayIxb st K T Cs H Sg Scs Z) : ∀ t, K.heap t = some .tcb → t ∈ T := by
  obtain ⟨σ, Cs', OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, rfl, -, -, -, -, -, rfl, -⟩ := h
  exact fun _ ht => ht

end ix

section famC
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (M : VMapA)

/-- **`VcPremB` less `tt`** (for slots whose index is a `LayIxb` one, where `tt` is `layIxb_tt`). -/
structure VcPremB' (T : Set U64) (K : M.KV) (Pre : S → Prop) : Prop where
  /-- [J] P1's `RunVcpuInv` at every entry state. -/
  rve : ∀ s, Pre s → RunVcpuInv st T s
  /-- [J] (S1a) every entry state is a typing state of the layout at `Ub` (`LayWbAt`). -/
  ent : ∀ s, Pre s → LayWbAt st (M.Vc K) (M.toK K) s

/-- **VM fault from S1b's `VmFPremAc`** (gen 7, record switched gen 8): `VmFPremVB` with `base` (`lay` / `mA` /
`uf`) replaced by `VmFPremAc` (`ix` [J], `mA` [J], `rd` [P] = the shared `LkKernelReadsA`) and `vc.tt` from
`layIxb_tt`. -/
structure VmFPremVB' (i : VmFArgA S) (K : M.KV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the slot's layout is the bridge layout at `Ub`. -/
  lw : LayWb st (M.Vc K) (M.toK K)
  /-- S1b's record: `ix` [J] (`LayIxb`), `mA` [J], `rd` [P] (`LkKernelReadsA`, the lock map's read-locality). -/
  ac : VmFPremAc st ar i (M.toK K) m
  vc : VcPremB' st M i.T K (VmPre st ar (M.toK K) i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks)

/-- **[J] (S1a) `LayVb` with the exit's P1 sets the typing state's** (`i.T`, `i.Scs`, `i.Z`), so `vok` is
`UbA.vc`. -/
def LayVb' (i : VxArgA S) (K : KLayoutV) : Prop :=
  ∃ (s : S) (H : Heap) (U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (n : Nat) (m : U64 → U64),
    K = layoutVA H (L.ksb s) n i.OS i.Ub i.Vc m ∧ EntryInvA st H i.Cs i.OS U Ac Pp Tb Lv s ∧
      PlaceA st H i.OS U Pp s ∧ UbA st H i.Cs i.OS i.Vc Pp i.Ub s ∧ (∀ c : U64, c ∈ i.Cs ↔ c.val < n) ∧
      n ≤ 128 ∧ i.Nt = H.ntfns ∧ i.T = H.tcbs ∧ i.Scs = H.scs ∧ i.Z = H.scBits

/-- **The `ARMVCPURun` exit at the `Ub` bridge, `vok` from `UbA.vc`** (gen 7, lock premise switched gen 9):
`VxPremVB` with `lv` at `LayVb'` and `hlk` replaced by `rd` (`LkKernelReadsA`). -/
structure VxPremVB' (i : VxArgA S) (K : KLayoutV) (m : U64 → U64) : Prop where
  /-- [P] `WcetConst`. -/
  hw : WcetConst ar
  /-- [J] (S1a) the exit's layout is the bridge layout at `i.Ub`, its P1 sets the heap's (`LayVb'`). -/
  lv : LayVb' st i K
  /-- [P] the HVC exit's guest is non-zero. -/
  g0 : ∀ g elr, i.hvc = some (g, elr) → g ≠ 0#u64
  /-- [J] the snapshot's `AFFINITY` words (`VxPremVA.hmA`). -/
  hmA : ∀ s, VxPreR st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.vc s →
    ∀ d, K.heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [P] the lock map reads only aligned kernel words (the shared `LkKernelReadsA`; `hlk` from it). -/
  rd : LkKernelReadsA (L := L) K.toKLayout i.Locks

variable {st ar M}

/-- `VcPremB` from `VcPremB'` and `tt`. -/
theorem VcPremB'.toB {T : Set U64} {K : M.KV} {Pre : S → Prop}
    (tt : ∀ t, (M.toK K).heap t = some .tcb → t ∈ T) (h : VcPremB' st M T K Pre) : VcPremB st M T K Pre :=
  ⟨tt, h.rve, h.ent⟩

/-- **`VmFPremVB'` gives `VmFPremVA`**: `base` by `VmFPremAc.toA` (`kd` from `rd` by `kd_of_kernelReads_Ub`, then
`lay` from `LayWb.lay`, `uf` from `vmF_uf_Ub`), `vc` by `VcPremB.toA` with `tt` from `layIxb_tt`. -/
theorem VmFPremVB'.toA (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st) {i : VmFArgA S} {K : M.KV} {m : U64 → U64}
    (h : VmFPremVB' st ar M i K m) : VmFPremVA st ar M i K m :=
  ⟨h.ac.toA hA hm, (h.vc.toB (layIxb_tt h.ac.ix)).toA h.lw⟩

/-- **`LayVb'` gives `LayVb` and `vok`** (`UbA.vc`). -/
theorem LayVb'.toB {i : VxArgA S} {K : KLayoutV} (h : LayVb' st i K) :
    LayVb st i K ∧ VcOK i.T i.Scs i.Z i.OS i.Vc i.Ub := by
  obtain ⟨s, H, U, Ac, Pp, Tb, Lv, n, m, e, E, P, W, hcs, hn, hN, hT, hS, hZ⟩ := h
  refine ⟨⟨s, H, U, Ac, Pp, Tb, Lv, n, m, e, E, P, W, hcs, hn, hN⟩, ?_⟩
  rw [hT, hS, hZ]
  exact W.vc

/-- **`LayVb'` gives a `LayIxb`** (of the layout's `KLayout`, at the typing heap, `Sg` its frames). -/
theorem LayVb'.ix {i : VxArgA S} {K : KLayoutV} (h : LayVb' st i K) :
    ∃ H : Heap, LayIxb st K.toKLayout i.T i.Cs H H.frame i.Scs i.Z := by
  obtain ⟨s, H, U, Ac, Pp, Tb, Lv, n, m, rfl, E, P, W, hcs, hn, -, hT, hS, hZ⟩ := h
  rw [hT, hS, hZ]
  exact ⟨H, Fl4ProofsA64.P2.S1b.LayIxb.of E P W hcs hn⟩

/-- `VxPremVB` from `VxPremVB'`: `vok` by `LayVb'.toB`, `hlk` by `kd_of_kernelReads_Ub` at `LayVb'.ix`. -/
theorem VxPremVB'.toB {i : VxArgA S} {K : KLayoutV} {m : U64 → U64} (h : VxPremVB' st ar i K m) :
    VxPremVB st ar i K m :=
  ⟨h.hw, h.lv.toB.1, h.lv.toB.2, h.g0, h.hmA, fun s _ v hb hba =>
    (kd_of_kernelReads_Ub h.lv.ix.choose_spec h.rd s).wr hb hba v⟩

variable (st ar M)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The `ARMVCPURun` exit slot with `vok` discharged** (`vxSlotVA` over `VxPremVB'`). -/
def vxSlotVB' : SlotNA vmapV (VxArgA S) :=
  (vxSlotVA st ar hA hm).via (VxPremVB' st ar) (fun _ _ _ h => h.toB.toA)

/-- **The VM-timer slot** (gen 10): `vt_localPathX` (`P2/CutVtA.lean`) over `VtPremVB`. -/
def vtSlotVB : SlotNA vmapV (VtArgA S) where
  Prem j K m := VtPremVB st j K m
  path _ K _ hK h :=
    vt_localPathX ar hm hA (show RegionOKV K ∧ UserOKV K from hK).1 (show RegionOKV K ∧ UserOKV K from hK).2 h

/-- **The `arm_vm_entry_ready` slot** (gen 10): `vre_localPathX` over `VrePremVB`. -/
def vreSlotVB : SlotNA vmapV (VreArgA S) where
  Prem j K m := VrePremVB st j K m
  path _ K _ hK h :=
    vre_localPathX ar hm (show RegionOKV K ∧ UserOKV K from hK).1 (show RegionOKV K ∧ UserOKV K from hK).2 h

/-- **The `vq` slot of the top** (gen 10): the `ARMVCPURun` exit (`vxSlotVB'`), the VM-timer interrupt (`vtSlotVB`)
and `arm_vm_entry_ready` (`vreSlotVB`). -/
def vqSlotVB : SlotNA vmapV (VxArgA S ⊕ (VtArgA S ⊕ VreArgA S)) :=
  (vxSlotVB' st ar hA hm).sum ((vtSlotVB st ar hA hm).sum (vreSlotVB st ar hm))

/-- **`fl4LocVB` with the VM-fault slot over `VmFPremVB'`** (its start facts through `VmFPremAc.toA`). -/
def fl4LocVB' {ν : Type} (vq : SlotNA M ν) :
    Fl4LocVA M (VmFArgA S) (RrArgA S) Empty (StArgA S) (IrqArgA S) (SlArgA S A) (NbwArgA S) ν :=
  { fl4LocVB st ar hA hm M vq with
    vmF := (vmFSlotVA st ar hA hm M).via (VmFPremVB' st ar M) (fun _ _ _ h => h.toA hA hm) }

/-- **FL4 (AArch64) end to end under rules 7 and 8, with the `ARMVCPURun` exit, at the `Ub` bridge, the VM-fault
slot from S1b's `VmFPremAc`** (module docstring, gens 7–8): `serializable_fl4_localVXb` over `fl4LocVB'` (VM fault:
`rd` [P] = `LkKernelReadsA` and `mA` [J] for `lay` / `uf`; `vc.tt` discharged) with, since gen 10, `vqSlotVB` in `vq`:
the `ARMVCPURun` exit (`vxSlotVB'`, `vok` discharged), the VM-timer interrupt (`vtSlotVB`) and `arm_vm_entry_ready`
(`vreSlotVB`). -/
theorem serializable_fl4_localVXb' {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutV}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : BootVb st K0) (hM0 : MapsVA vmapV K0 s0)
    (h : ExecVA vmapV ((fl4LocVB' st ar vmapV hA hm (vqSlotVB st ar hA hm)).paths (fl4DfltA st ar hm)) s0 K0 s K)
    (hq : NoLoc s) : RunAll s.log s0.mem s.mem :=
  serializable_fl4_localGVA _ _ h0 hA0 hB0.rok hM0 h hq

end famC

end
end Fl4ProofsA64.P2.E2EVA
