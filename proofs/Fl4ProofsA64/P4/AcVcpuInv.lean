/-
P4 (DESIGN.md §9), S4d, AArch64: **FL4's VCPU invocations that do not run a guest** (`fl4PerformVcpuInv`):
`ARMVCPUReadState` / `WriteState`, `ReadReg`, `WriteReg`, `InjectIRQ`, `AckVPPI`. Each keeps `Integrity`, `PasRefined` and the
finaliser loop invariant `FinK` (`VK`), from the VCPU being the subject's (a held VCPU cap) and, for `ReadState`, the window
of the held frame cap being writable by the subject (`WindowOk`; `windowOk_of_slot`). No other premises.
-/
import Fl4ProofsA64.P4.AcVcpuWrite
import Fl4ProofsA64.P4.AcVcpuGrow
import Fl4ProofsA64.P4.AcFinInvVcpu

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-! ## `Integrity ∧ PasRefined ∧ FinK` -/

/-- `m` keeps `Integrity`, `PasRefined` and the loop invariant `FinK`. -/
def VK (aag : PASA L) {α : Type} (m : SMonad Unit α) : Prop :=
  ∀ σ, PasRefined aag σ → FinK σ → ∀ x ∈ (m σ).1, Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ FinK x.2

theorem VK.of {α : Type} {m : SMonad Unit α} (h : OK aag m) (k : KP m) : VK aag m := fun σ hp hk x hx =>
  ⟨(h σ hp x hx).1, (h σ hp x hx).2, k σ hk x hx⟩

theorem VK.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : VK aag m) (h2 : ∀ a, VK aag (f a)) :
    VK aag (m >>= f) := by
  intro σ hp hk x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨I1, P1, K1⟩ := h1 σ hp hk y hy
  obtain ⟨I2, P2, K2⟩ := h2 y.1 y.2 P1 K1 x hx'
  exact ⟨Integrity.trans I1 I2, P2, K2⟩

theorem VK.pure {α : Type} (a : α) : VK aag (Pure.pure a : SMonad Unit α) := by
  intro σ hp hk x hx
  have e : x = (a, σ) := hx
  subst e
  exact ⟨Integrity.refl _ _, hp, hk⟩

theorem VK.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : VK aag m) : VK aag (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact VK.pure _

theorem VK.mapMx {α β : Type} {f : α → SMonad Unit β} :
    ∀ l : List α, (∀ a ∈ l, VK aag (f a)) → VK aag (NonDet.mapMx f l)
  | [], _ => VK.pure ()
  | a :: l, h => VK.bind (h a (List.mem_cons_self ..)) fun _ =>
      VK.mapMx l fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem VK.flush {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) : VK aag (fl4VcpuFlush vc : SMonad Unit Unit) :=
  VK.of (fun σ hp x hx => ⟨(fl4VcpuFlush_fin hp hv hx).1, (fl4VcpuFlush_fin hp hv hx).2.1⟩)
    (KP.ofFKV (FKV.fl4VcpuFlush vc))

/-! ## `FKV` of the VCPU writes -/

theorem FKV.vcpuUpdate (vr : ObjRef) (f : Vcpu → Vcpu) : FKV (Fl4SpecA64.vcpuUpdate vr f : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuUpdate
  kvsteps

theorem FKV.fl4VcpuSet (vc : ObjRef) (i : Nat) (w : Word) :
    FKV (Fl4SpecA64.fl4VcpuSet vc i w : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4VcpuSet
  kvsteps

theorem FKV.fl4VcpuGet (vc : ObjRef) (i : Nat) : FKV (Fl4SpecA64.fl4VcpuGet vc i : SMonad Unit Word) := by
  unfold Fl4SpecA64.fl4VcpuGet
  kvsteps

theorem FKV.fl4WriteStateFromFrame (vc frame : ObjRef) (m : Word) (vgic : Word × List Word) :
    FKV (Fl4SpecA64.fl4WriteStateFromFrame vc frame m vgic : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4WriteStateFromFrame Fl4SpecA64.copyRegsFromFrame Fl4SpecA64.fl4VcpuSet Fl4SpecA64.loadWordOffs
  kvsteps

/-! ## The invocations -/

theorem VK.vcpuUpdate {vr : ObjRef} {f : Vcpu → Vcpu} (hv : aag.objAbs vr = aag.subject)
    (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb ∧ (f v).vcpuExt.runCaller = v.vcpuExt.runCaller) :
    VK aag (Fl4SpecA64.vcpuUpdate vr f : SMonad Unit Unit) :=
  VK.of (OK.vcpuUpdate hv hf) (KP.ofFKV (FKV.vcpuUpdate _ _))

theorem VK.fl4VcpuSet {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) (i : Nat) (w : Word) :
    VK aag (Fl4SpecA64.fl4VcpuSet vc i w : SMonad Unit Unit) :=
  VK.of (OK.vcpuSetReg hv i w) (KP.ofFKV (FKV.fl4VcpuSet _ _ _))

/-- **`ARMVCPUReadReg`**. -/
theorem perform_vcpu_readReg {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) (field : Nat) :
    VK aag (fl4PerformVcpuInv (.readReg vc field) : SMonad Unit (List Data)) := by
  unfold fl4PerformVcpuInv
  refine VK.bind (VK.flush hv) fun _ => ?_
  dsimp only
  split
  · exact VK.bind (VK.pure _) fun _ => VK.pure _
  · split
    · exact VK.bind (VK.pure _) fun _ => VK.pure _
    · exact VK.bind (VK.of (OK.fl4VcpuGet _ _) (KP.ofFKV (FKV.fl4VcpuGet _ _))) fun _ => VK.pure _

/-- **`ARMVCPUWriteReg`**. -/
theorem perform_vcpu_writeReg {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) (field : Nat) (val : Word) :
    VK aag (fl4PerformVcpuInv (.writeReg vc field val) : SMonad Unit (List Data)) := by
  unfold fl4PerformVcpuInv
  refine VK.bind (VK.flush hv) fun _ => VK.bind (VK.when (VK.bind (VK.fl4VcpuSet hv _ _) fun _ =>
    VK.when (VK.vcpuUpdate hv fun v => syncVgicStatus_keep v _ _))) fun _ => VK.pure _

/-- **`ARMVCPUInjectIRQ`**. -/
theorem perform_vcpu_injectIrq {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) (index : Nat) (lr : Word) :
    VK aag (fl4PerformVcpuInv (.injectIrq vc index lr) : SMonad Unit (List Data)) := by
  unfold fl4PerformVcpuInv
  exact VK.bind (VK.fl4VcpuSet hv _ _) fun _ => VK.bind (VK.vcpuUpdate hv fun v => syncVgicStatus_keep v _ _) fun _ =>
    VK.pure _

/-- **`ARMVCPUAckVPPI`**. -/
theorem perform_vcpu_ackVppi {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) :
    VK aag (fl4PerformVcpuInv (.ackVppi vc) : SMonad Unit (List Data)) := by
  unfold fl4PerformVcpuInv
  exact VK.bind (VK.flush hv) fun _ => VK.bind (VK.vcpuUpdate hv fun v => ⟨rfl, rfl⟩) fun _ => VK.pure _

/-- **`ARMVCPUReadState` / `WriteState`**: `ReadState` writes the window of the held frame cap (`hw`). -/
theorem perform_vcpu_stateTransfer {vc frame : ObjRef} (hv : aag.objAbs vc = aag.subject) (m : Word) (toFrame : Bool)
    (vg : Word × List Word) (hw : toFrame = true → WindowOk aag frame) :
    VK aag (fl4PerformVcpuInv (.stateTransfer vc frame m toFrame vg) : SMonad Unit (List Data)) := by
  unfold fl4PerformVcpuInv
  refine VK.bind (VK.flush hv) fun _ => ?_
  dsimp only
  by_cases ht : toFrame = true
  · rw [if_pos ht]
    exact VK.bind (VK.of (fl4ReadStateToFrame_ok hv (hw ht) m) (KP.ofFKV (FKV.fl4ReadStateToFrame _ _ _))) fun _ =>
      VK.pure _
  · rw [if_neg ht]
    exact VK.bind (VK.of (fl4WriteStateFromFrame_ok hv m vg) (KP.ofFKV (FKV.fl4WriteStateFromFrame _ _ _ _))) fun _ =>
      VK.pure _

/-- A frame cap held in a slot of the subject's objects, with the write right and no wrapping range, gives a window the
subject may write (`windowOk_of_cap` for an arbitrary slot). -/
theorem windowOk_of_slot {σ : State Unit} (hp : PasRefined aag σ) {sl : CslotPtr} {p : ObjRef} {R : VMRights}
    {sz : VMPageSize} {dev : Bool} {md : Option (Asid × VSpaceRef)} {offset : Word}
    (hs : aag.objAbs sl.1 = aag.subject) (hc : capsOfState σ sl = some (.archObjectCap (.frameCap p R sz dev md)))
    (hR : Rights.allowWrite ∈ R) (hno : p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    (h1 : ¬ offset ≥ (1 : Word) <<< pageBitsForSize sz)
    (h2 : ¬ (1 : Word) <<< pageBitsForSize sz - offset < smSize) : WindowOk aag (p + offset) := by
  intro k i hk hi
  have hb : pageBitsForSize sz < 64 := by cases sz <;> decide
  have h2n : 2 ^ pageBitsForSize sz < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hb
  have hsize : ((1 : Word) <<< pageBitsForSize sz).toNat = 2 ^ pageBitsForSize sz := by
    rw [BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq]
    try exact h2n
  have ho : offset.toNat < 2 ^ pageBitsForSize sz := by
    rw [ge_iff_le, BitVec.le_def, hsize] at h1; omega
  have hs' : offset.toNat + 1024 ≤ 2 ^ pageBitsForSize sz := by
    have hsm : smSize.toNat = 1024 := rfl
    rw [BitVec.lt_def, BitVec.toNat_sub, hsize, hsm] at h2
    have := offset.isLt
    omega
  have hmem : p + offset + BitVec.ofNat 64 (k * wordSize) + BitVec.ofNat 64 i ∈ ptrRange p (pageBitsForSize sz) := by
    have hws : wordSize = 8 := by decide
    have e : (p + offset + BitVec.ofNat 64 (k * wordSize) + BitVec.ofNat 64 i).toNat =
        p.toNat + offset.toNat + k * 8 + i := by
      rw [hws]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine ⟨?_, ?_⟩ <;> rw [e] <;> omega
  have := hp.objs _ _ _ (.caps sl _ _ .write hc
    (show _ ∈ objRefsAc (.archObjectCap (.frameCap p R sz dev md)) from hmem)
    (show Auth.write ∈ capAuthConferred (.archObjectCap (.frameCap p R sz dev md)) from Or.inr ⟨rfl, hR⟩))
  rw [hs] at this
  exact this

end

end Fl4ProofsA64.P4
