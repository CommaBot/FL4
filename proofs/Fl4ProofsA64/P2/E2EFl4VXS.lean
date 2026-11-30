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
-/
import Fl4ProofsA64.P2.E2EFl4VX
import Fl4ProofsA64.P2.S1bE2E
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.S1b (LayW omega_of)
open Fl4ProofsA64.P2.OwnMap (KLayout InW)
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

end
end Fl4ProofsA64.P2.E2EVA
