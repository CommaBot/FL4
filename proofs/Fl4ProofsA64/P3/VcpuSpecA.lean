/-
P3 (aarch64, A64-P3 S4 W0): **VCPU spec deltas conservativity, `setVmRoot` side lemma, and
deterministic `SMonad` single-step equations** for `Fl4SpecA64/Ext/ARMVCPURun.lean`.

Contents:
- D1 conservativity: `fl4VcpuRegGet_vmcr_u32`, `fl4VcpuRegGet_vmcr_init`, `fl4VcpuRegGet_set_sameA`,
  `fl4VcpuRegGet_set_otherA`, `syncVgicStatus_pres_nonStatusA`, `fl4AssociateVcpuTcb_ne_cur`.
- D3 side lemma: `VmRootStateEq`, `setVmRoot_preserves_state`, `fl4CompleteRun_preserves_curThread`,
  `fl4CompleteRun_ne_cur`.
- Deterministic single-step equations for `getVcpu`, `setVcpu`, `vcpuUpdate`, `fl4VcpuGet`,
  `fl4VcpuSet`, `fl4VcpuExtUpdate`, `fl4VcpuFlush`, `threadSet`, `getRunVcpu`, `setRunVcpu`,
  `archThreadGet`, `archThreadSet`, `dissociateVcpuTcb`, `fl4DissociateVcpuTcb`, `fl4CancelRun`,
  `fl4VcpuEndRun`, `fl4VcpuCheck`, and `fl4PerformVcpuInv`.

No named premise.
-/
import Fl4ProofsA64.P3.ScSpecA
import Fl4ProofsA64.P3.ScCheckA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.NtfnSpecA
import Fl4SpecA64.Ext.Invocation

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched

noncomputable section

/-! ## D1 conservativity: 64-bit `VGIC_VMCR` and 64-register view -/

theorem ucast_64_32_of_hi_zero {w : Word} (hhi : w >>> 32 = 0) :
    ucast 64 (ucast 32 w) = w := by
  ext i hi
  unfold ucast
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · simp [h32, BitVec.getLsbD_eq_getElem hi]
  · simp only [h32, decide_false, Bool.false_and]
    have h0 : BitVec.getLsbD w (32 + (i - 32)) = false := by
      have := congrArg (fun x : BitVec 64 => x[i - 32]'(by omega)) hhi
      simpa [BitVec.getElem_ushiftRight] using this
    rw [show 32 + (i - 32) = i by omega] at h0
    exact h0.symm

/-- **D1 conservativity (`VGIC_VMCR`)**: when the upper 32 bits of register 36 are 0 and
`vcpuVgic.vgicVmcr` mirrors its low 32 bits, `fl4VcpuRegGet v vrVgicVmcr` equals
`ucast 64 v.vcpuVgic.vgicVmcr`. -/
theorem fl4VcpuRegGet_vmcr_u32 (v : Vcpu)
    (hhi : v.vcpuExt.regs ⟨vrVgicVmcr, by decide⟩ >>> 32 = 0)
    (hlo : ucast 32 (v.vcpuExt.regs ⟨vrVgicVmcr, by decide⟩) = v.vcpuVgic.vgicVmcr) :
    fl4VcpuRegGet v vrVgicVmcr = ucast 64 v.vcpuVgic.vgicVmcr := by
  have hget : fl4VcpuRegGet v vrVgicVmcr = v.vcpuExt.regs ⟨vrVgicVmcr, by decide⟩ := by
    unfold fl4VcpuRegGet vrVgicHcr vrVgicLr0 vrVgicVmcr
    simp
  rw [hget, ← hlo, ucast_64_32_of_hi_zero hhi]

/-- At `fl4VcpuInit defaultVcpu`, `VGIC_VMCR` is 0 in both `vcpuExt.regs` and `vcpuVgic.vgicVmcr`. -/
theorem fl4VcpuRegGet_vmcr_init :
    fl4VcpuRegGet (fl4VcpuInit defaultVcpu) vrVgicVmcr =
      ucast 64 (fl4VcpuInit defaultVcpu).vcpuVgic.vgicVmcr := by
  have h1 : (fl4VcpuInit defaultVcpu).vcpuExt.regs ⟨vrVgicVmcr, by decide⟩ = 0 := by
    unfold fl4VcpuInit syncVgicStatus fl4VcpuRegSet defaultVcpu ExtVcpu.blank
    simp [vrSctlr, vrVmpidr, vrVpidr, vrHcr, vrVgicHcr, vrVgicVtr, vrVgicVmcr,
      vrVgicMisr, vrVgicEisr, vrVgicElrsr, vrVgicLr0]
  have h2 : (fl4VcpuInit defaultVcpu).vcpuVgic.vgicVmcr = 0 := by
    unfold fl4VcpuInit syncVgicStatus fl4VcpuRegSet defaultVcpu defaultGicVcpuInterface
    simp [vrSctlr, vrVmpidr, vrVpidr, vrHcr, vrVgicHcr, vrVgicVtr, vrVgicVmcr,
      vrVgicMisr, vrVgicEisr, vrVgicElrsr, vrVgicLr0]
  apply fl4VcpuRegGet_vmcr_u32
  · rw [h1]; rfl
  · rw [h1, h2]; rfl

theorem vcpuReg_toEnum_inj {i j : Nat} (hi : i < 25) (hj : j < 25)
    (h : VCPUReg.toEnum i = VCPUReg.toEnum j) : i = j := by
  have hlen : VCPUReg.enum.length = 25 := by decide
  have hnodup : VCPUReg.enum.Nodup := by decide
  have hi' : i < VCPUReg.enum.length := by omega
  have hj' : j < VCPUReg.enum.length := by omega
  have hlt : ∀ (n : Nat) (hn : n < VCPUReg.enum.length), VCPUReg.toEnum n = VCPUReg.enum[n]'hn := by
    intro n hn
    unfold VCPUReg.toEnum
    rw [List.getElem?_eq_getElem hn]; rfl
  have heq : VCPUReg.enum[i]'hi' = VCPUReg.enum[j]'hj' :=
    (hlt i hi').symm.trans (h.trans (hlt j hj'))
  exact (List.Nodup.getElem_inj_iff hnodup).1 heq

theorem fl4VcpuRegGet_set_sameA (v : Vcpu) {i : Nat} (hi : i < 64) (w : Word) :
    fl4VcpuRegGet (fl4VcpuRegSet i w v) i =
      if i = vrVgicHcr then ucast 64 (ucast 32 w) else w := by
  unfold fl4VcpuRegGet fl4VcpuRegSet vrVgicHcr vrVgicVmcr vrVgicLr0
  by_cases h25 : i < 25
  · have hne : i ≠ 35 := by omega
    simp [h25, hne]
  · by_cases hhcr : i = 35
    · subst hhcr; simp
    · by_cases hvmcr : i = 36
      · subst hvmcr; simp
      · by_cases hlr : 48 ≤ i
        · simp [h25, hhcr, hvmcr, hlr, hi]
        · simp [h25, hhcr, hvmcr, hlr, hi]

theorem fl4VcpuRegGet_set_otherA (v : Vcpu) {i j : Nat} (hi : i < 64) (hj : j < 64) (hne : j ≠ i)
    (w : Word) :
    fl4VcpuRegGet (fl4VcpuRegSet i w v) j = fl4VcpuRegGet v j := by
  unfold fl4VcpuRegGet fl4VcpuRegSet vrVgicHcr vrVgicVmcr vrVgicLr0
  by_cases hi25 : i < 25
  · simp only [hi25, ↓reduceIte]
    by_cases hj25 : j < 25
    · simp only [hj25, ↓reduceIte]
      have hne' : VCPUReg.toEnum j ≠ VCPUReg.toEnum i := fun h => hne (vcpuReg_toEnum_inj hj25 hi25 h)
      simp [hne']
    · simp [hj25]
  · simp only [hi25, ↓reduceIte]
    by_cases hihcr : i = 35
    · simp only [hihcr, ↓reduceIte]
      have hjhcr : j ≠ 35 := by omega
      by_cases hj25 : j < 25
      · simp [hj25]
      · simp [hj25, hjhcr]
    · simp only [hihcr, ↓reduceIte]
      by_cases hivmcr : i = 36
      · simp only [hivmcr, ↓reduceIte]
        have hjvmcr : j ≠ 36 := by omega
        by_cases hj25 : j < 25
        · simp [hj25]
        · by_cases hjhcr : j = 35
          · simp [hj25, hjhcr]
          · by_cases hjlr : 48 ≤ j
            · simp [hj25, hjhcr, hjlr, hj]
            · simp only [hj25, hjhcr, hjlr, hj, false_and, ↓reduceIte, ↓reduceDIte]
              have hfin : (⟨j, hj⟩ : Fin 64) ≠ ⟨36, by decide⟩ := by
                intro h; exact hjvmcr (congrArg Fin.val h)
              exact Function.update_of_ne hfin _ _
      · simp only [hivmcr, ↓reduceIte]
        by_cases hilr : 48 ≤ i
        · simp only [hilr, hi, and_self, ↓reduceIte]
          by_cases hj25 : j < 25
          · simp [hj25]
          · by_cases hjhcr : j = 35
            · simp [hj25, hjhcr]
            · by_cases hjlr : 48 ≤ j
              · simp only [hj25, hjhcr, hjlr, hj, and_self, ↓reduceIte]
                have hne' : j - 48 ≠ i - 48 := by omega
                simp [hne']
              · simp [hj25, hjhcr, hjlr, hj]
        · simp only [hilr, hi, false_and, ↓reduceIte, ↓reduceDIte]
          by_cases hj25 : j < 25
          · simp [hj25]
          · by_cases hjhcr : j = 35
            · simp [hj25, hjhcr]
            · by_cases hjlr : 48 ≤ j
              · simp [hj25, hjhcr, hjlr, hj]
              · simp only [hj25, hjhcr, hjlr, hj, false_and, ↓reduceIte, ↓reduceDIte]
                have hfin : (⟨j, hj⟩ : Fin 64) ≠ ⟨i, hi⟩ := by
                  intro h; exact hne (congrArg Fin.val h)
                simp [hfin]

theorem fl4VcpuRegSet_pres_metaA (i : Nat) (w : Word) (v : Vcpu) :
    (fl4VcpuRegSet i w v).vcpuTcb = v.vcpuTcb ∧
    (fl4VcpuRegSet i w v).vcpuVppiMasked = v.vcpuVppiMasked ∧
    (fl4VcpuRegSet i w v).vcpuExt.runCaller = v.vcpuExt.runCaller ∧
    (fl4VcpuRegSet i w v).vcpuExt.runOffset = v.vcpuExt.runOffset ∧
    (fl4VcpuRegSet i w v).vcpuExt.runOutMask = v.vcpuExt.runOutMask ∧
    (fl4VcpuRegSet i w v).vcpuExt.ownerCpu = v.vcpuExt.ownerCpu := by
  unfold fl4VcpuRegSet
  split_ifs <;> simp

theorem syncVgicStatus_pres_metaA (v : Vcpu) (lrs : Nat) (gicV3 : Bool) :
    (syncVgicStatus v lrs gicV3).vcpuTcb = v.vcpuTcb ∧
    (syncVgicStatus v lrs gicV3).vcpuVppiMasked = v.vcpuVppiMasked ∧
    (syncVgicStatus v lrs gicV3).vcpuExt.runCaller = v.vcpuExt.runCaller ∧
    (syncVgicStatus v lrs gicV3).vcpuExt.runOffset = v.vcpuExt.runOffset ∧
    (syncVgicStatus v lrs gicV3).vcpuExt.runOutMask = v.vcpuExt.runOutMask ∧
    (syncVgicStatus v lrs gicV3).vcpuExt.ownerCpu = v.vcpuExt.ownerCpu := by
  unfold syncVgicStatus
  dsimp only
  set acc := (List.range lrs).foldl (fun (acc : Word × Word × Nat × Bool) (i : Nat) =>
    let (elrsr, eisr, valid, pend) := acc
    let (state, hw, eoi) := lrFields (fl4VcpuRegGet v (vrVgicLr0 + i)) gicV3
    if state = 0 ∧ (hw ≠ 0 ∨ eoi = 0) then (elrsr ||| (1 <<< i), eisr, valid, pend)
    else if state = 0 ∧ hw = 0 ∧ eoi ≠ 0 then (elrsr, eisr ||| (1 <<< i), valid, pend)
    else (elrsr, eisr, valid + 1, pend || decide (state = 1))) (0, 0, 0, false)
  set v1 := fl4VcpuRegSet vrVgicElrsr acc.1 v
  set v2 := fl4VcpuRegSet vrVgicEisr acc.2.1 v1
  have h1 := fl4VcpuRegSet_pres_metaA vrVgicElrsr acc.1 v
  have h2 := fl4VcpuRegSet_pres_metaA vrVgicEisr acc.2.1 v1
  have h3 := fl4VcpuRegSet_pres_metaA vrVgicMisr
    (let hcr := fl4VcpuRegGet v vrVgicHcr
     let vmcr := fl4VcpuRegGet v vrVgicVmcr
     let bit (b : Nat) (c : Bool) : Word := if c then (1 : Word) <<< b else 0
     bit 0 (acc.2.1 ≠ 0) ||| bit 1 (hcr &&& 2 ≠ 0 ∧ acc.2.2.1 ≤ 1) |||
       bit 2 (hcr &&& 4 ≠ 0 ∧ (hcr >>> 27) &&& 0x1f ≠ 0) ||| bit 3 (hcr &&& 8 ≠ 0 ∧ ¬acc.2.2.2) |||
       bit 4 (hcr &&& 16 ≠ 0 ∧ vmcr &&& 1 ≠ 0) ||| bit 5 (hcr &&& 32 ≠ 0 ∧ vmcr &&& 1 = 0) |||
       bit 6 (hcr &&& 64 ≠ 0 ∧ vmcr &&& 2 ≠ 0) ||| bit 7 (hcr &&& 128 ≠ 0 ∧ vmcr &&& 2 = 0)) v2
  refine ⟨h3.1.trans (h2.1.trans h1.1),
    h3.2.1.trans (h2.2.1.trans h1.2.1),
    h3.2.2.1.trans (h2.2.2.1.trans h1.2.2.1),
    h3.2.2.2.1.trans (h2.2.2.2.1.trans h1.2.2.2.1),
    h3.2.2.2.2.1.trans (h2.2.2.2.2.1.trans h1.2.2.2.2.1),
    h3.2.2.2.2.2.trans (h2.2.2.2.2.2.trans h1.2.2.2.2.2)⟩

theorem syncVgicStatus_pres_otherRegA (v : Vcpu) (lrs : Nat) (gicV3 : Bool) {j : Nat} (hj : j < 64)
    (h37 : j ≠ vrVgicMisr) (h38 : j ≠ vrVgicEisr) (h39 : j ≠ vrVgicElrsr) :
    fl4VcpuRegGet (syncVgicStatus v lrs gicV3) j = fl4VcpuRegGet v j := by
  unfold syncVgicStatus
  dsimp only
  rw [fl4VcpuRegGet_set_otherA _ (by unfold vrVgicMisr; omega) hj h37]
  rw [fl4VcpuRegGet_set_otherA _ (by unfold vrVgicEisr; omega) hj h38]
  rw [fl4VcpuRegGet_set_otherA _ (by unfold vrVgicElrsr; omega) hj h39]

/-! ## D3 side lemma: `setVmRoot` preserves every non-`machineState`/VMID-cache field -/

/-- Equality of every `State Unit` field except `machineState.machineStateRest` and the three
hardware VMID-cache fields of `archState` (`armAsidMap`, `armVmidTable`, `armNextVmid`). -/
def VmRootStateEq (σ τ : State Unit) : Prop :=
  ∃ msr am vt nv,
    τ = { σ with
      machineState := { σ.machineState with machineStateRest := msr }
      archState := { σ.archState with
        armAsidMap := am, armVmidTable := vt, armNextVmid := nv } }

theorem VmRootStateEq.refl (σ : State Unit) : VmRootStateEq σ σ :=
  ⟨σ.machineState.machineStateRest, σ.archState.armAsidMap, σ.archState.armVmidTable,
    σ.archState.armNextVmid, rfl⟩

theorem VmRootStateEq.trans {σ₁ σ₂ σ₃ : State Unit} (h₁ : VmRootStateEq σ₁ σ₂)
    (h₂ : VmRootStateEq σ₂ σ₃) : VmRootStateEq σ₁ σ₃ := by
  rcases h₁ with ⟨msr₁, am₁, vt₁, nv₁, rfl⟩
  rcases h₂ with ⟨msr₂, am₂, vt₂, nv₂, rfl⟩
  exact ⟨msr₂, am₂, vt₂, nv₂, rfl⟩

theorem updKSc_other (σ : State Unit) {p q : ObjRef} {o : KernelObject} (hne : q ≠ p) :
    (updKSc σ p o).kheap q = σ.kheap q := by
  simp [updKSc, Function.update, hne]

private theorem doMachineOp_lift_vmRootStateEq (f : MachineRestMonad Unit)
    {σ τ : State Unit} {a : Unit}
    (h : (a, τ) ∈ (doMachineOp (Z := Unit) (machineOpLift f) σ).1) :
    VmRootStateEq σ τ := by
  unfold doMachineOp at h
  rcases h with ⟨⟨ms, s1⟩, h1, h2⟩
  simp only [NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at h1
  rcases h1 with ⟨rfl, h1s⟩; subst s1
  rcases h2 with ⟨⟨⟨u, ms'⟩, s2⟩, h3, h4⟩
  simp only [NonDet.selectF, Set.mem_setOf_eq] at h3
  rcases h3 with ⟨hlift, hs2⟩; subst s2
  unfold machineOpLift at hlift
  rcases hlift with ⟨⟨r0, ms1⟩, hg0, hrest0⟩
  simp only [NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at hg0
  rcases hg0 with ⟨rfl, hms1⟩; subst ms1
  rcases hrest0 with ⟨⟨⟨u'', r'⟩, ms2⟩, hsf, hrest1⟩
  simp only [NonDet.selectF, Set.mem_setOf_eq] at hsf
  rcases hsf with ⟨_, hms2⟩; subst ms2
  rcases hrest1 with ⟨⟨_, ms3⟩, hmodm, hretm⟩
  simp only [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmodm
  rcases hmodm with ⟨_, hms3⟩; subst ms3
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hretm
  rcases hretm with ⟨_, hms'⟩; subst ms'
  rcases h4 with ⟨⟨_, s3⟩, hmod, hret⟩
  simp only [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmod
  rcases hmod with ⟨_, hmod_s⟩; subst s3
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hret
  rcases hret with ⟨_, hτ⟩; subst τ
  exact ⟨r', σ.archState.armAsidMap, σ.archState.armVmidTable, σ.archState.armNextVmid, rfl⟩

private theorem bind_vmRootStateEq {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β}
    (hm : ∀ σ a τ, (a, τ) ∈ (m σ).1 → VmRootStateEq σ τ)
    (hf : ∀ a σ b τ, (b, τ) ∈ (f a σ).1 → VmRootStateEq σ τ)
    {σ τ : State Unit} {b : β} (h : (b, τ) ∈ ((m >>= f) σ).1) : VmRootStateEq σ τ := by
  rcases h with ⟨⟨a, σ₁⟩, h1, h2⟩
  exact (hm σ a σ₁ h1).trans (hf a σ₁ b τ h2)

private theorem pure_vmRootStateEq {α : Type} (a : α) {σ τ : State Unit} {b : α}
    (h : (b, τ) ∈ ((pure a : SMonad Unit α) σ).1) : VmRootStateEq σ τ := by
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rw [h.2]; exact VmRootStateEq.refl _

private theorem updateAsidMap_vmRootStateEq (asid : Asid) (v : Option Vmid)
    {σ τ : State Unit} {u : Unit}
    (h : (u, τ) ∈ (updateAsidMap (Z := Unit) asid v σ).1) : VmRootStateEq σ τ := by
  unfold updateAsidMap at h
  rw [nd_gets_bindSc] at h
  rcases h with ⟨⟨_, s1⟩, hp, hmod⟩
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, h1⟩; subst s1
  simp only [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmod
  rw [hmod.2]
  exact ⟨σ.machineState.machineStateRest, Function.update (asidMap σ) asid v,
    σ.archState.armVmidTable, σ.archState.armNextVmid, rfl⟩

private theorem invalidateVmidEntry_vmRootStateEq (vmid : Vmid)
    {σ τ : State Unit} {u : Unit}
    (h : (u, τ) ∈ (invalidateVmidEntry (Z := Unit) vmid σ).1) : VmRootStateEq σ τ := by
  unfold invalidateVmidEntry at h
  rw [nd_gets_bindSc] at h
  rcases h with ⟨⟨_, s1⟩, hp, hmod⟩
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, h1⟩; subst s1
  simp only [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmod
  rw [hmod.2]
  exact ⟨σ.machineState.machineStateRest, σ.archState.armAsidMap,
    Function.update σ.archState.armVmidTable vmid none, σ.archState.armNextVmid, rfl⟩

private theorem storeVmid_vmRootStateEq (asid : Asid) (hw : Vmid)
    {σ τ : State Unit} {u : Unit}
    (h : (u, τ) ∈ (storeVmid (Z := Unit) asid hw σ).1) : VmRootStateEq σ τ := by
  unfold storeVmid at h
  refine bind_vmRootStateEq (fun _ _ _ h1 => updateAsidMap_vmRootStateEq asid (some hw) h1) ?_ h
  intro _ σ₁ _ τ₁ h2
  rw [nd_gets_bindSc] at h2
  rcases h2 with ⟨⟨_, s1⟩, hp, hmod⟩
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, h1⟩; subst s1
  simp only [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmod
  rw [hmod.2]
  exact ⟨σ₁.machineState.machineStateRest, σ₁.archState.armAsidMap,
    Function.update σ₁.archState.armVmidTable hw (some asid), σ₁.archState.armNextVmid, rfl⟩

private theorem findFreeVmid_vmRootStateEq {σ τ : State Unit} {v : Vmid}
    (h : (v, τ) ∈ (findFreeVmid (Z := Unit) σ).1) : VmRootStateEq σ τ := by
  unfold findFreeVmid at h
  rw [nd_gets_bindSc, nd_gets_bindSc] at h
  rcases h with ⟨⟨opt, σ₁⟩, hopt, hrest⟩
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hopt
  rcases hopt with ⟨rfl, h1⟩; subst σ₁
  cases hfind : List.find? (fun a => decide (σ.archState.armVmidTable a = none))
      (uptoEnum σ.archState.armNextVmid (BitVec.allOnes vmidLen) ++
        (uptoEnum vmidMin σ.archState.armNextVmid).dropLast) with
  | some vmid =>
    rw [hfind] at hrest
    exact pure_vmRootStateEq vmid hrest
  | none =>
    rw [hfind] at hrest
    refine bind_vmRootStateEq (fun _ _ _ h1 => updateAsidMap_vmRootStateEq _ none h1) ?_ hrest
    intro _ σ₂ _ τ₂ h2
    refine bind_vmRootStateEq (fun _ _ _ h3 => doMachineOp_lift_vmRootStateEq _ h3) ?_ h2
    intro _ σ₃ _ τ₃ h3
    refine bind_vmRootStateEq (fun _ _ _ h4 => invalidateVmidEntry_vmRootStateEq _ h4) ?_ h3
    intro _ σ₄ _ τ₄ h4
    rcases h4 with ⟨⟨nv, σ₅⟩, hnv, h5⟩
    simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hnv
    rcases hnv with ⟨rfl, h5e⟩; subst σ₅
    rcases h5 with ⟨⟨_, σ₆⟩, hmod, hret⟩
    simp only [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmod
    rcases hmod with ⟨_, h6e⟩; subst σ₆
    have h6 := pure_vmRootStateEq _ hret
    exact VmRootStateEq.trans
      ⟨σ₄.machineState.machineStateRest, σ₄.archState.armAsidMap, σ₄.archState.armVmidTable,
        _, rfl⟩ h6

private theorem getVmid_vmRootStateEq (asid : Asid) {σ τ : State Unit} {v : Vmid}
    (h : (v, τ) ∈ (getVmid (Z := Unit) asid σ).1) : VmRootStateEq σ τ := by
  unfold getVmid loadVmid at h
  rw [nd_bind_applySc] at h
  rcases h with ⟨⟨m, s1⟩, hm1, hm2⟩
  rw [nd_gets_bindSc] at hm1
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm1
  rcases hm1 with ⟨rfl, h1⟩; subst s1
  cases hm : asidMap σ asid with
  | some vmid =>
    rw [hm] at hm2
    exact pure_vmRootStateEq vmid hm2
  | none =>
    rw [hm] at hm2
    refine bind_vmRootStateEq (fun _ _ _ h1 => findFreeVmid_vmRootStateEq h1) ?_ hm2
    intro nv σ₁ _ τ₁ h2
    refine bind_vmRootStateEq (fun _ _ _ h3 => storeVmid_vmRootStateEq asid nv h3) ?_ h2
    intro _ σ₂ _ τ₂ h3
    exact pure_vmRootStateEq nv h3

private theorem armContextSwitch_vmRootStateEq (vs : ObjRef) (asid : Asid)
    {σ τ : State Unit} {u : Unit}
    (h : (u, τ) ∈ (armContextSwitch (Z := Unit) vs asid σ).1) : VmRootStateEq σ τ := by
  unfold armContextSwitch at h
  exact bind_vmRootStateEq (fun _ _ _ h1 => getVmid_vmRootStateEq asid h1)
    (fun _ _ _ _ h2 => doMachineOp_lift_vmRootStateEq _ h2) h

private theorem setGlobalUserVspace_vmRootStateEq {σ τ : State Unit} {u : Unit}
    (h : (u, τ) ∈ (setGlobalUserVspace (Z := Unit) σ).1) : VmRootStateEq σ τ := by
  unfold setGlobalUserVspace at h
  simp only [nd_gets_bindSc] at h
  exact doMachineOp_lift_vmRootStateEq _ h

/-- **D3 side lemma (`PORTING.md`)**: every outcome of `setVmRoot` leaves every
non-`machineState` field of `State Unit` unchanged (except the VMID cache
`armAsidMap`/`armVmidTable`/`armNextVmid` inside `archState`) and preserves
`machineState.underlyingMemory`. -/
private theorem assert_pres_state {p : Prop} {σ τ : State Unit} {u : Unit}
    (h : (u, τ) ∈ (NonDet.assert p σ).1) : τ = σ := by
  unfold NonDet.assert at h
  by_cases hp : p
  · simp [hp] at h; exact h
  · simp [hp] at h

private theorem getCap_pres_state {slot : CslotPtr} {σ τ : State Unit} {c : Cap}
    (h : (c, τ) ∈ (getCap (Z := Unit) slot σ).1) : τ = σ := by
  unfold getCap getObject at h
  rcases h with ⟨⟨kobj, σa⟩, hga, hgb⟩
  have hσa : σa = σ := by
    unfold NonDet.getsThe at hga
    cases hro : readObject slot.1 σ with
    | none => simp [hro, NonDet.assertOpt, NonDet.fail] at hga
    | some ko =>
      simp only [hro, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hga
      exact hga.2
  subst σa
  cases kobj with
  | cnode sz cs =>
    dsimp only at hgb
    rcases hgb with ⟨⟨_, s1⟩, hass, h1⟩
    have hs1 : s1 = σ := assert_pres_state hass
    subst s1
    rcases h1 with ⟨⟨_, s2⟩, hp, h2⟩
    simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
    rcases hp with ⟨hcs_eq, hs2⟩; subst s2; rw [hcs_eq] at h2
    cases hcs : cs slot.2 <;> simp [hcs, NonDet.assertOpt, NonDet.fail, NonDet.pure] at h2
    exact h2.2
  | tcb t =>
    dsimp only at hgb
    rcases hgb with ⟨⟨_, s1⟩, hp, h1⟩
    simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, hs1⟩; subst s1
    cases hcs : tcbCnodeMap t slot.2 <;> simp [hcs, NonDet.assertOpt, NonDet.fail, NonDet.pure] at h1
    exact h1.2
  | _ => simp [NonDet.fail] at hgb

theorem setVmRoot_preserves_state {ct : ObjRef} {σ τ : State Unit} {u : Unit}
    (h : (u, τ) ∈ (setVmRoot (Z := Unit) ct σ).1) : VmRootStateEq σ τ := by
  unfold setVmRoot at h
  rcases h with ⟨⟨slot, σ₁⟩, hslot, h1⟩
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hslot
  rcases hslot with ⟨rfl, h1e⟩; subst σ₁
  rcases h1 with ⟨⟨cap, σ₂⟩, hcap, h2⟩
  have hσ₂ : σ₂ = σ := getCap_pres_state hcap
  subst σ₂
  unfold NonDetE.catch at h2
  rcases h2 with ⟨⟨res, σ₃⟩, htry, hcont⟩
  have htryEq : VmRootStateEq σ σ₃ := by
    cases cap with
    | archObjectCap ac =>
      cases ac with
      | pageTableCap pt ptT md =>
        cases ptT with
        | vsRootPtT =>
          cases md with
          | some p =>
            rcases p with ⟨asid, _⟩
            dsimp only at htry
            rcases htry with ⟨⟨r1, σa⟩, hfind, hrest⟩
            have hσa : σa = σ := by
              unfold findVspaceForAsid NonDetE.liftE NonDetE.throwOpt at hfind
              rcases hfind with ⟨⟨x1, s1⟩, hfa, hfb⟩
              rcases hfa with ⟨⟨_, s0⟩, hg0, hr0⟩
              simp only [NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at hg0
              rcases hg0 with ⟨rfl, hs0⟩; subst s0
              simp only [Set.mem_singleton_iff] at hr0
              cases hr0
              rcases hfb with ⟨⟨x2, s2⟩, hfc, hfd⟩
              rcases hfc with ⟨⟨_, s1'⟩, hg1, hr1⟩
              simp only [NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at hg1
              rcases hg1 with ⟨rfl, hs1'⟩; subst s1'
              simp only [Set.mem_singleton_iff] at hr1
              have hs2 : s2 = σ := (Prod.mk.inj hr1).2
              subst s2
              cases x2 with
              | error e =>
                simp only [NonDetE.throwError, NonDet.pure, Set.mem_singleton_iff] at hfd
                exact (Prod.mk.inj hfd).2
              | ok v =>
                cases v with
                | none =>
                  simp only [NonDetE.throwError, NonDet.pure, Set.mem_singleton_iff] at hfd
                  exact (Prod.mk.inj hfd).2
                | some _ =>
                  simp only [NonDetE.returnOk, ExceptT.pure, pure, NonDet.pure, Set.mem_singleton_iff] at hfd
                  exact (Prod.mk.inj hfd).2
            subst σa
            cases r1 with
            | error e =>
              simp only [NonDetE.throwError, NonDet.pure, Set.mem_singleton_iff] at hrest
              cases hrest; exact VmRootStateEq.refl _
            | ok pt' =>
              dsimp only at hrest
              rcases hrest with ⟨⟨r2, σb⟩, hwhen, hlift⟩
              have hσb : σb = σ := by
                unfold NonDetE.whenE at hwhen
                by_cases hpteq : pt ≠ pt'
                · rw [if_pos hpteq] at hwhen
                  simp only [NonDetE.throwError, NonDet.pure, Set.mem_singleton_iff] at hwhen
                  cases hwhen; rfl
                · rw [if_neg hpteq] at hwhen
                  simp only [NonDetE.returnOk, ExceptT.pure, pure, NonDet.pure,
                    Set.mem_singleton_iff] at hwhen
                  cases hwhen; rfl
              subst σb
              cases r2 with
              | error e =>
                simp only [NonDetE.throwError, NonDet.pure, Set.mem_singleton_iff] at hlift
                cases hlift; exact VmRootStateEq.refl _
              | ok _ =>
                unfold NonDetE.liftE at hlift
                rcases hlift with ⟨⟨_, σc⟩, hsw, hret⟩
                simp only [NonDet.pure, Set.mem_singleton_iff] at hret
                cases hret
                exact armContextSwitch_vmRootStateEq pt asid hsw
          | none =>
            simp only [NonDetE.throwError, NonDet.pure, Set.mem_singleton_iff] at htry
            cases htry; exact VmRootStateEq.refl _
        | normalPtT =>
          simp only [NonDetE.throwError, NonDet.pure, Set.mem_singleton_iff] at htry
          cases htry; exact VmRootStateEq.refl _
      | _ =>
        simp only [NonDetE.throwError, NonDet.pure, Set.mem_singleton_iff] at htry
        cases htry; exact VmRootStateEq.refl _
    | _ =>
      simp only [NonDetE.throwError, NonDet.pure, Set.mem_singleton_iff] at htry
      cases htry; exact VmRootStateEq.refl _
  cases res with
  | error e => exact htryEq.trans (setGlobalUserVspace_vmRootStateEq hcont)
  | ok v => exact htryEq.trans (pure_vmRootStateEq v hcont)

/-! ## Basic deterministic `SMonad` accessors for VCPUs and TCBs -/

theorem getVcpu_eqA {σ : State Unit} {p : ObjRef} {v : Vcpu}
    (hk : σ.kheap p = some (.archObj (.vcpu v))) :
    getVcpu (Z := Unit) p σ = ({(v, σ)}, False) := by
  have h : vcpusOf σ p = some v := by
    simp [vcpusOf, optMap, aobjsOf, aobjOf, vcpuOf, hk]
  simp [getVcpu, NonDet.getsMap, NonDet.bind, NonDet.gets, h, NonDet.assertOpt]
  rfl

theorem setVcpu_eqA {σ : State Unit} {p : ObjRef} {v v' : Vcpu}
    (hk : σ.kheap p = some (.archObj (.vcpu v))) :
    setVcpu (Z := Unit) p v' σ = ({((), updKSc σ p (.archObj (.vcpu v')))}, False) :=
  setObject_eqSc hk rfl

theorem vcpuUpdate_eqA {σ : State Unit} {p : ObjRef} {v : Vcpu} (f : Vcpu → Vcpu)
    (hk : σ.kheap p = some (.archObj (.vcpu v))) :
    vcpuUpdate (Z := Unit) p f σ = ({((), updKSc σ p (.archObj (.vcpu (f v))))}, False) := by
  unfold vcpuUpdate
  rw [nd_bind_oneSc (getVcpu_eqA hk)]
  exact setVcpu_eqA hk

theorem fl4VcpuGet_eqA {σ : State Unit} {p : ObjRef} {v : Vcpu} (i : Nat)
    (hk : σ.kheap p = some (.archObj (.vcpu v))) :
    fl4VcpuGet (Z := Unit) p i σ = ({(fl4VcpuRegGet v i, σ)}, False) := by
  unfold fl4VcpuGet
  rw [nd_bind_oneSc (getVcpu_eqA hk)]
  rfl

theorem fl4VcpuSet_eqA {σ : State Unit} {p : ObjRef} {v : Vcpu} (i : Nat) (w : Word)
    (hk : σ.kheap p = some (.archObj (.vcpu v))) :
    fl4VcpuSet (Z := Unit) p i w σ =
      ({((), updKSc σ p (.archObj (.vcpu (fl4VcpuRegSet i w v))))}, False) := by
  unfold fl4VcpuSet
  rw [nd_bind_oneSc (getVcpu_eqA hk)]
  exact setVcpu_eqA hk

theorem fl4VcpuExtUpdate_eqA {σ : State Unit} {p : ObjRef} {v : Vcpu} (f : ExtVcpu → ExtVcpu)
    (hk : σ.kheap p = some (.archObj (.vcpu v))) :
    fl4VcpuExtUpdate (Z := Unit) p f σ =
      ({((), updKSc σ p (.archObj (.vcpu { v with vcpuExt := f v.vcpuExt })))}, False) := by
  unfold fl4VcpuExtUpdate
  rw [nd_bind_oneSc (getVcpu_eqA hk)]
  exact setVcpu_eqA hk

theorem fl4VcpuFlush_noneA {σ : State Unit} (hcur : σ.archState.armCurrentVcpu = none) (vc : ObjRef) :
    fl4VcpuFlush (Z := Unit) vc σ = ({((), σ)}, False) := by
  unfold fl4VcpuFlush
  rw [nd_gets_bindSc, hcur]
  simp [NonDet.when]
  rfl

theorem threadSet_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (f : Tcb → Tcb)
    (hk : σ.kheap t = some (.tcb x)) :
    threadSet (Z := Unit) f t σ = ({((), updKSc σ t (.tcb (f x)))}, False) := by
  unfold threadSet
  rw [nd_bind_oneSc (show NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl)]
  exact setObject_eqSc hk rfl

theorem getRunVcpu_eqA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) :
    getRunVcpu (Z := Unit) t σ = ({(x.tcbExt.tcbRunVcpu, σ)}, False) :=
  threadGet_eqSc _ hk

theorem setRunVcpu_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (v : Option ObjRef)
    (hk : σ.kheap t = some (.tcb x)) :
    setRunVcpu (Z := Unit) t v σ =
      ({((), updKSc σ t (.tcb { x with tcbExt := { x.tcbExt with tcbRunVcpu := v } }))}, False) :=
  threadSet_eqA _ hk

theorem archThreadGet_eqA {α : Type} {σ : State Unit} {t : ObjRef} {x : Tcb} (f : ArchTcb → α)
    (hk : σ.kheap t = some (.tcb x)) :
    archThreadGet (Z := Unit) f t σ = ({(f x.tcbArch, σ)}, False) := by
  unfold archThreadGet
  rw [nd_bind_oneSc (show NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl)]
  rfl

theorem archThreadSet_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (f : ArchTcb → ArchTcb)
    (hk : σ.kheap t = some (.tcb x)) :
    archThreadSet (Z := Unit) f t σ =
      ({((), updKSc σ t (.tcb { x with tcbArch := f x.tcbArch }))}, False) := by
  unfold archThreadSet
  rw [nd_bind_oneSc (show NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl)]
  exact setObject_eqSc hk rfl

/-! ## `fl4DissociateVcpuTcb` and D1 conservativity of `fl4AssociateVcpuTcb` -/

/-- TCB after dissociating its VCPU and downgrading `SPSR_EL1` to native EL0t. -/
def dissociateTcbA (x : Tcb) : Tcb :=
  let uc := x.tcbArch.tcbContext
  let uc' : UserContext := ⟨uc.userFpuState,
    Function.update uc.userRegs .spsrEl1 (sanitiseRegister false .spsrEl1 (uc.userRegs .spsrEl1))⟩
  { x with tcbArch := { x.tcbArch with tcbVcpu := none, tcbContext := uc' } }

theorem dissociateVcpuTcb_eqA {σ : State Unit} {vr t : ObjRef} {v : Vcpu} {x : Tcb}
    (hcur : σ.archState.armCurrentVcpu = none)
    (hkv : σ.kheap vr = some (.archObj (.vcpu v)))
    (hkt : σ.kheap t = some (.tcb x))
    (hvt : v.vcpuTcb = some t) (htv : x.tcbArch.tcbVcpu = some vr) :
    dissociateVcpuTcb (Z := Unit) vr t σ =
      ({((), updKSc (updKSc σ t (.tcb (dissociateTcbA x))) vr
        (.archObj (.vcpu { v with vcpuTcb := none })))}, False) := by
  have hne : vr ≠ t := by
    intro heq; subst heq; rw [hkv] at hkt; cases hkt
  unfold dissociateVcpuTcb
  rw [nd_bind_oneSc (archThreadGet_eqA _ hkt)]
  rw [nd_bind_oneSc (getVcpu_eqA hkv)]
  have hass : NonDet.assert (σ := State Unit) (x.tcbArch.tcbVcpu = some vr ∧ v.vcpuTcb = some t) σ =
      ({((), σ)}, False) := by
    simp [NonDet.assert, htv, hvt]
  rw [nd_bind_oneSc hass, nd_gets_bindSc, hcur]
  have hwhen : NonDet.when (σ := State Unit) (∃ a, (none : Option (ObjRef × Bool)) = some (vr, a))
      vcpuInvalidateActive σ = ({((), σ)}, False) := by
    simp [NonDet.when]; rfl
  rw [nd_bind_oneSc hwhen]
  rw [nd_bind_oneSc (archThreadSet_eqA _ hkt)]
  let x1 : Tcb := { x with tcbArch := { x.tcbArch with tcbVcpu := none } }
  have hkv1 : (updKSc σ t (.tcb x1)).kheap vr = some (.archObj (.vcpu v)) := by
    rw [updKSc_other _ hne]; exact hkv
  rw [nd_bind_oneSc (setVcpu_eqA hkv1)]
  set σ2 := updKSc (updKSc σ t (.tcb x1)) vr (.archObj (.vcpu { v with vcpuTcb := none }))
  have hkt2 : σ2.kheap t = some (.tcb x1) := by
    rw [updKSc_other _ hne.symm, updKSc_same]
  have hasU : asUser (Z := Unit) t (do
      let sr ← getRegister .spsrEl1
      setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr)) σ2 =
      ({((), updKSc σ2 t (.tcb (dissociateTcbA x)))}, False) := by
    unfold asUser
    rw [nd_bind_oneSc (show NonDet.getsThe (getTcb (Z := Unit) t) σ2 = ({(x1, σ2)}, False) by
      simp [NonDet.getsThe, getTcb, readObject, hkt2, NonDet.assertOpt]; rfl)]
    let uc := x.tcbArch.tcbContext
    let uc' : UserContext := ⟨uc.userFpuState,
      Function.update uc.userRegs .spsrEl1 (sanitiseRegister false .spsrEl1 (uc.userRegs .spsrEl1))⟩
    rw [nd_bind_oneSc (rfl : (pure (archTcbContextGet x1.tcbArch) : SMonad Unit UserContext) σ2 =
      ({(uc, σ2)}, False))]
    have hsel : NonDet.selectF (σ := State Unit)
        ((do let sr ← getRegister .spsrEl1
             setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr))
          (archTcbContextGet x1.tcbArch)) σ2 =
        ({(((), uc'), σ2)}, False) := by
      have hbody : (getRegister .spsrEl1 >>= fun sr =>
            setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr))
          (archTcbContextGet x1.tcbArch) = ({((), uc')}, False) := by
        simp [getRegister, setRegister, archTcbContextGet, x1, uc, uc', bind,
          NonDet.bind, NonDet.gets, NonDet.modify, NonDet.pure]
      rw [hbody]
      simp only [NonDet.selectF, Set.mem_singleton_iff]
      congr 1; ext ⟨a, b⟩; simp [Prod.mk.injEq]
    rw [nd_bind_oneSc hsel]
    dsimp only
    rw [nd_bind_oneSc (rfl : (pure { x1 with tcbArch := archTcbContextSet uc' x1.tcbArch } : SMonad Unit Tcb) σ2 =
      ({({ x1 with tcbArch := archTcbContextSet uc' x1.tcbArch }, σ2)}, False))]
    rw [nd_bind_oneSc (setObject_eqSc (o' := .tcb { x1 with tcbArch := archTcbContextSet uc' x1.tcbArch }) hkt2 rfl)]
    rfl
  rw [hasU]
  congr 1; congr 1; ext
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]
  have hk :
      Function.update
        (Function.update (Function.update σ.kheap t (some (.tcb x1))) vr
          (some (.archObj (.vcpu { v with vcpuTcb := none }))))
        t (some (.tcb (dissociateTcbA x))) =
      Function.update (Function.update σ.kheap t (some (.tcb (dissociateTcbA x)))) vr
        (some (.archObj (.vcpu { v with vcpuTcb := none }))) := by
    funext q
    by_cases hqt : q = t
    · subst hqt; simp [Function.update, hne.symm]
    · by_cases hqv : q = vr
      · subst hqv; simp [Function.update, hne]
      · simp [Function.update, hqt, hqv]
  have hcomm : updKSc σ2 t (.tcb (dissociateTcbA x)) =
      updKSc (updKSc σ t (.tcb (dissociateTcbA x))) vr (.archObj (.vcpu { v with vcpuTcb := none })) := by
    simp only [σ2, updKSc, hk]
  rw [hcomm]

theorem fl4DissociateVcpuTcb_eqA {σ : State Unit} {vr t : ObjRef} {v : Vcpu} {x : Tcb}
    (hcur : σ.archState.armCurrentVcpu = none)
    (hkv : σ.kheap vr = some (.archObj (.vcpu v)))
    (hkt : σ.kheap t = some (.tcb x))
    (hvt : v.vcpuTcb = some t) (htv : x.tcbArch.tcbVcpu = some vr) :
    fl4DissociateVcpuTcb (Z := Unit) vr t σ =
      ({((), updKSc (updKSc σ t (.tcb (dissociateTcbA x))) vr
        (.archObj (.vcpu { v with vcpuTcb := none, vcpuExt := { v.vcpuExt with ownerCpu := 0 } })))},
       False) := by
  unfold fl4DissociateVcpuTcb
  rw [nd_bind_oneSc (dissociateVcpuTcb_eqA hcur hkv hkt hvt htv)]
  have hkv' : (updKSc (updKSc σ t (.tcb (dissociateTcbA x))) vr
      (.archObj (.vcpu { v with vcpuTcb := none }))).kheap vr =
      some (.archObj (.vcpu { v with vcpuTcb := none })) := updKSc_same _ _ _
  rw [fl4VcpuExtUpdate_eqA _ hkv']
  rw [updKSc_updKSc]

/-- When `v.vcpuExt.ownerCpu = 0`, `fl4DissociateVcpuTcb` equals ported `dissociateVcpuTcb`. -/
theorem fl4DissociateVcpuTcb_eq_ported {σ : State Unit} {vr t : ObjRef} {v : Vcpu} {x : Tcb}
    (hcur : σ.archState.armCurrentVcpu = none)
    (hkv : σ.kheap vr = some (.archObj (.vcpu v)))
    (hkt : σ.kheap t = some (.tcb x))
    (hvt : v.vcpuTcb = some t) (htv : x.tcbArch.tcbVcpu = some vr)
    (hown : v.vcpuExt.ownerCpu = 0) :
    fl4DissociateVcpuTcb (Z := Unit) vr t σ = dissociateVcpuTcb (Z := Unit) vr t σ := by
  rw [fl4DissociateVcpuTcb_eqA hcur hkv hkt hvt htv, dissociateVcpuTcb_eqA hcur hkv hkt hvt htv]
  have he : { v.vcpuExt with ownerCpu := 0 } = v.vcpuExt := by
    cases ve : v.vcpuExt; simp only [ve] at hown; simp [hown]
  rw [he]

/-- **D1 conservativity (`fl4AssociateVcpuTcb`)**: off `curThread` (and when `ownerCpu = 0` on
involved VCPUs and `armCurrentVcpu = none`), `fl4AssociateVcpuTcb` agrees identically with ported
`associateVcpuTcb` across all four `(t.tcbVcpu, v.vcpuTcb)` cases. -/
theorem fl4AssociateVcpuTcb_ne_cur {σ : State Unit} {vc t : ObjRef} {v : Vcpu} {x : Tcb}
    (hne : t ≠ σ.curThread) (hcur : σ.archState.armCurrentVcpu = none)
    (hkv : σ.kheap vc = some (.archObj (.vcpu v)))
    (hkt : σ.kheap t = some (.tcb x))
    (hownV : v.vcpuExt.ownerCpu = 0)
    (htOld : ∀ p, x.tcbArch.tcbVcpu = some p →
      ∃ vp, σ.kheap p = some (.archObj (.vcpu vp)) ∧ vp.vcpuTcb = some t ∧ vp.vcpuExt.ownerCpu = 0)
    (hvOld : ∀ p, v.vcpuTcb = some p →
      ∃ xp, σ.kheap p = some (.tcb xp) ∧ xp.tcbArch.tcbVcpu = some vc) :
    fl4AssociateVcpuTcb (Z := Unit) vc t σ = associateVcpuTcb (Z := Unit) vc t σ := by
  unfold fl4AssociateVcpuTcb associateVcpuTcb
  rw [nd_bind_oneSc (archThreadGet_eqA _ hkt), nd_bind_oneSc (archThreadGet_eqA _ hkt)]
  have hstep1 :
      ∃ σ₁,
        (match x.tcbArch.tcbVcpu with
          | some p => fl4DissociateVcpuTcb (Z := Unit) p t
          | none => pure ()) σ = ({((), σ₁)}, False) ∧
        (match x.tcbArch.tcbVcpu with
          | some p => dissociateVcpuTcb (Z := Unit) p t
          | _ => pure ()) σ = ({((), σ₁)}, False) ∧
        σ₁.curThread = σ.curThread ∧
        σ₁.archState.armCurrentVcpu = none ∧
        (∃ v₁, σ₁.kheap vc = some (.archObj (.vcpu v₁)) ∧ v₁.vcpuExt.ownerCpu = 0 ∧
          (∀ p, v₁.vcpuTcb = some p → ∃ xp, σ₁.kheap p = some (.tcb xp) ∧ xp.tcbArch.tcbVcpu = some vc)) ∧
        (∃ x₁, σ₁.kheap t = some (.tcb x₁)) := by
    cases htv : x.tcbArch.tcbVcpu with
    | none =>
      exact ⟨σ, rfl, rfl, rfl, hcur, ⟨v, hkv, hownV, hvOld⟩, ⟨x, hkt⟩⟩
    | some p =>
      obtain ⟨vp, hkp, hvpt, hownp⟩ := htOld p htv
      have hne_pt : p ≠ t := by intro h; subst h; rw [hkp] at hkt; cases hkt
      have hd1 := fl4DissociateVcpuTcb_eq_ported hcur hkp hkt hvpt htv hownp
      have hd2 := dissociateVcpuTcb_eqA hcur hkp hkt hvpt htv
      refine ⟨updKSc (updKSc σ t (.tcb (dissociateTcbA x))) p (.archObj (.vcpu { vp with vcpuTcb := none })),
        by dsimp only; rw [hd1]; exact hd2, by dsimp only; exact hd2, rfl, hcur, ?_, ?_⟩
      · by_cases hpvc : p = vc
        · subst hpvc
          rw [hkp] at hkv; cases hkv
          refine ⟨{ v with vcpuTcb := none }, updKSc_same _ _ _, hownp, ?_⟩
          intro q hq; cases hq
        · refine ⟨v, ?_, hownV, ?_⟩
          · have hne_vct : vc ≠ t := by intro h; subst h; rw [hkv] at hkt; cases hkt
            rw [updKSc_other _ (Ne.symm hpvc), updKSc_other _ hne_vct]; exact hkv
          · intro q hq
            obtain ⟨xq, hkq, hxq⟩ := hvOld q hq
            have hne_qt : q ≠ t := by
              intro h; subst h
              rw [hkq] at hkt; cases hkt
              rw [hxq] at htv; cases htv
              exact hpvc rfl
            have hne_qp : q ≠ p := by intro h; subst h; rw [hkq] at hkp; cases hkp
            exact ⟨xq, by rw [updKSc_other _ hne_qp, updKSc_other _ hne_qt]; exact hkq, hxq⟩
      · exact ⟨_, by rw [updKSc_other _ hne_pt.symm, updKSc_same]⟩
  obtain ⟨σ₁, hf1, hp1, hct1, hcur1, ⟨v₁, hkv1, hown1, hvOld1⟩, ⟨x₁, hkt1⟩⟩ := hstep1
  have htail1 :
      (do
        let v ← getVcpu vc
        match v.vcpuTcb with
        | some p => fl4DissociateVcpuTcb (Z := Unit) vc p
        | none => pure ()
        archThreadSet (fun atcb => { atcb with tcbVcpu := some vc }) t
        vcpuUpdate vc fun v => { v with vcpuTcb := some t }) σ₁ =
      (do
        let v ← getVcpu vc
        match v.vcpuTcb with
        | some p => dissociateVcpuTcb (Z := Unit) vc p
        | _ => pure ()
        archThreadSet (fun x => { x with tcbVcpu := some vc }) t
        setVcpu vc { v with vcpuTcb := some t }
        let ct ← NonDet.gets fun s : State Unit => s.curThread
        NonDet.when (t = ct) (vcpuSwitch (some vc))) σ₁ := by
    rw [nd_bind_oneSc (getVcpu_eqA hkv1), nd_bind_oneSc (getVcpu_eqA hkv1)]
    have hstep2 :
        ∃ σ₂,
          (match v₁.vcpuTcb with
            | some p => fl4DissociateVcpuTcb (Z := Unit) vc p
            | none => pure ()) σ₁ = ({((), σ₂)}, False) ∧
          (match v₁.vcpuTcb with
            | some p => dissociateVcpuTcb (Z := Unit) vc p
            | _ => pure ()) σ₁ = ({((), σ₂)}, False) ∧
          σ₂.curThread = σ.curThread ∧
          σ₂.kheap vc = some (.archObj (.vcpu { v₁ with vcpuTcb := none })) ∧
          (∃ x₂, σ₂.kheap t = some (.tcb x₂)) := by
      cases hvt1 : v₁.vcpuTcb with
      | none =>
        have hv1eq : { v₁ with vcpuTcb := none } = v₁ := by cases v₁; simp at hvt1; simp [hvt1]
        exact ⟨σ₁, rfl, rfl, hct1, by rw [hv1eq]; exact hkv1, ⟨x₁, hkt1⟩⟩
      | some p =>
        obtain ⟨xp, hkp, hxp⟩ := hvOld1 p hvt1
        have hne_vcp : vc ≠ p := by intro h; subst h; rw [hkv1] at hkp; cases hkp
        have hd1 := fl4DissociateVcpuTcb_eq_ported hcur1 hkv1 hkp hvt1 hxp hown1
        have hd2 := dissociateVcpuTcb_eqA hcur1 hkv1 hkp hvt1 hxp
        refine ⟨updKSc (updKSc σ₁ p (.tcb (dissociateTcbA xp))) vc (.archObj (.vcpu { v₁ with vcpuTcb := none })),
          by dsimp only; rw [hd1]; exact hd2, by dsimp only; exact hd2, hct1, updKSc_same _ _ _, ?_⟩
        by_cases hpt : p = t
        · subst hpt
          exact ⟨_, by rw [updKSc_other _ hne_vcp.symm, updKSc_same]⟩
        · have hne_tvc : t ≠ vc := by intro h; subst h; rw [hkt1] at hkv1; cases hkv1
          exact ⟨x₁, by rw [updKSc_other _ hne_tvc, updKSc_other _ (Ne.symm hpt)]; exact hkt1⟩
    obtain ⟨σ₂, hf2, hp2, hct2, hkv2, ⟨x₂, hkt2⟩⟩ := hstep2
    have htail2 :
        (do
          archThreadSet (fun atcb => { atcb with tcbVcpu := some vc }) t
          vcpuUpdate (Z := Unit) vc fun v => { v with vcpuTcb := some t }) σ₂ =
        (do
          archThreadSet (fun x => { x with tcbVcpu := some vc }) t
          setVcpu vc { v₁ with vcpuTcb := some t }
          let ct ← NonDet.gets fun s : State Unit => s.curThread
          NonDet.when (t = ct) (vcpuSwitch (some vc))) σ₂ := by
      rw [nd_bind_oneSc (archThreadSet_eqA _ hkt2), nd_bind_oneSc (archThreadSet_eqA _ hkt2)]
      have hne_vct : vc ≠ t := by intro h; subst h; rw [hkv2] at hkt2; cases hkt2
      have hkv3 : (updKSc σ₂ t (.tcb { x₂ with tcbArch := { x₂.tcbArch with tcbVcpu := some vc } })).kheap vc =
          some (.archObj (.vcpu { v₁ with vcpuTcb := none })) := by
        rw [updKSc_other _ hne_vct]; exact hkv2
      rw [vcpuUpdate_eqA _ hkv3]
      rw [nd_bind_oneSc (setVcpu_eqA hkv3)]
      rw [nd_gets_bindSc]
      have hct3 : (updKSc (updKSc σ₂ t (.tcb { x₂ with tcbArch := { x₂.tcbArch with tcbVcpu := some vc } }))
          vc (.archObj (.vcpu { v₁ with vcpuTcb := some t }))).curThread = σ.curThread := hct2
      rw [hct3, NonDet.when, ite_eq_right hne]
      rfl
    cases hvt : v₁.vcpuTcb with
    | none =>
      rw [hvt] at hf2 hp2; dsimp only at hf2 hp2 ⊢
      have hσ₂ : σ₁ = σ₂ := by
        have hmem : ((), σ₁) ∈ ({((), σ₂)} : Set (Unit × State Unit)) := by
          have h1 : ({((), σ₁)} : Set (Unit × State Unit)) = {((), σ₂)} := congrArg Prod.fst hf2
          rw [← h1]; exact Set.mem_singleton _
        exact (Prod.mk.inj hmem).2
      subst hσ₂; exact htail2
    | some p =>
      rw [hvt] at hf2 hp2; dsimp only at hf2 hp2 ⊢
      rw [nd_bind_oneSc hf2, nd_bind_oneSc hp2]; exact htail2
  cases htv : x.tcbArch.tcbVcpu with
  | none =>
    rw [htv] at hf1 hp1; dsimp only at hf1 hp1 ⊢
    have hσ₁ : σ = σ₁ := by
      have hmem : ((), σ) ∈ ({((), σ₁)} : Set (Unit × State Unit)) := by
        have h1 : ({((), σ)} : Set (Unit × State Unit)) = {((), σ₁)} := congrArg Prod.fst hf1
        rw [← h1]; exact Set.mem_singleton _
      exact (Prod.mk.inj hmem).2
    subst hσ₁; exact htail1
  | some p =>
    rw [htv] at hf1 hp1; dsimp only at hf1 hp1 ⊢
    rw [nd_bind_oneSc hf1, nd_bind_oneSc hp1]; exact htail1

/-! ## `fl4CompleteRun` curThread preservation & D3 conservativity -/

private theorem mapMx_pres_curThread {α : Type} {f : α → SMonad Unit Unit}
    (hf : ∀ a σ τ, ((), τ) ∈ (f a σ).1 → τ.curThread = σ.curThread) :
    ∀ (xs : List α) (σ τ : State Unit),
      ((), τ) ∈ (NonDet.mapMx f xs σ).1 → τ.curThread = σ.curThread
  | [], σ, τ, h => by
    simp only [NonDet.mapMx, pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rw [h.2]
  | a :: xs, σ, τ, h => by
    simp only [NonDet.mapMx] at h
    rcases h with ⟨⟨_, σ₁⟩, h1, h2⟩
    exact (mapMx_pres_curThread hf xs σ₁ τ h2).trans (hf a σ σ₁ h1)

private theorem getsThe_pres_state {α : Type} {f : State Unit → Option α} {σ τ : State Unit} {a : α}
    (h : (a, τ) ∈ (NonDet.getsThe f σ).1) : τ = σ := by
  unfold NonDet.getsThe at h
  cases hf : f σ <;> simp [hf, NonDet.assertOpt, NonDet.fail, NonDet.pure] at h
  exact h.2

private theorem setObject_pres_curThread {p : ObjRef} {o : KernelObject} {σ τ : State Unit}
    (h : ((), τ) ∈ (setObject (Z := Unit) p o σ).1) : τ.curThread = σ.curThread := by
  unfold setObject getObject at h
  rcases h with ⟨⟨_, σ₁⟩, h1, h2⟩
  have hσ₁ : σ₁ = σ := getsThe_pres_state h1
  subst σ₁
  rcases h2 with ⟨⟨_, σ₂⟩, ha, h3⟩
  have hσ₂ : σ₂ = σ := assert_pres_state ha
  subst σ₂
  rcases h3 with ⟨⟨_, σ₃⟩, hg, hput⟩
  simp only [NonDet.get, Set.mem_singleton_iff, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl, hs3⟩; subst σ₃
  simp only [NonDet.put, Set.mem_singleton_iff, Prod.mk.injEq] at hput
  rw [hput.2]

private theorem storeWordOffs_pres_curThread {p : ObjRef} {offs : Nat} {v : Word} {σ τ : State Unit}
    (h : ((), τ) ∈ (storeWordOffs (Z := Unit) p offs v σ).1) : τ.curThread = σ.curThread := by
  unfold storeWordOffs at h
  rcases h with ⟨⟨s_, σ₁⟩, hg, h1⟩
  simp only [NonDet.get, Set.mem_singleton_iff, Prod.mk.injEq] at hg
  rcases hg with ⟨hs_, hs1⟩; subst s_; subst σ₁
  rcases h1 with ⟨⟨_, σ₂⟩, ha, h2⟩
  have hσ₂ : σ₂ = σ := assert_pres_state ha
  subst σ₂
  unfold doMachineOp at h2
  rcases h2 with ⟨⟨_, s0⟩, hg0, h2a⟩
  simp only [NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at hg0
  rcases hg0 with ⟨_, hs0⟩; subst s0
  rcases h2a with ⟨⟨_, s1⟩, hsf, h2b⟩
  simp only [NonDet.selectF, Set.mem_setOf_eq] at hsf
  rcases hsf with ⟨_, hs1'⟩; subst s1
  rcases h2b with ⟨⟨_, s2⟩, hmod, hret⟩
  simp only [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hmod
  rcases hmod with ⟨_, hs2⟩; subst s2
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hret
  rw [hret.2]

private theorem asUser_pres_curThread {α : Type} {t : ObjRef} {f : UserMonad α}
    {σ τ : State Unit} {a : α}
    (h : (a, τ) ∈ (asUser (Z := Unit) t f σ).1) : τ.curThread = σ.curThread := by
  unfold asUser at h
  rcases h with ⟨⟨_, σ₁⟩, h1, h2⟩
  have hσ₁ : σ₁ = σ := getsThe_pres_state h1
  subst σ₁
  rcases h2 with ⟨⟨_, σ₂⟩, hpure, h2'⟩
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hpure
  rcases hpure with ⟨_, hσ₂⟩; subst σ₂
  rcases h2' with ⟨⟨_, σ₃⟩, hsel, h3⟩
  simp only [NonDet.selectF, Set.mem_setOf_eq] at hsel
  rcases hsel with ⟨_, hσ₃⟩; subst σ₃
  rcases h3 with ⟨⟨_, σ₄⟩, hp2, h4⟩
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp2
  rcases hp2 with ⟨_, hσ₄⟩; subst σ₄
  rcases h4 with ⟨⟨_, σ₅⟩, hset, hret⟩
  simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hret
  rw [hret.2]
  exact setObject_pres_curThread hset

private theorem getVcpu_pres_curThread {p : ObjRef} {σ τ : State Unit} {v : Vcpu}
    (h : (v, τ) ∈ (getVcpu (Z := Unit) p σ).1) : τ.curThread = σ.curThread := by
  unfold getVcpu NonDet.getsMap at h
  simp only [NonDet.bind, NonDet.gets, Set.mem_setOf_eq, Set.mem_singleton_iff] at h
  rcases h with ⟨⟨_, s0⟩, hg, hopt⟩
  cases hg
  cases hv : vcpusOf σ p <;> simp [hv, NonDet.assertOpt, NonDet.fail, NonDet.pure] at hopt
  rw [hopt.2]

private theorem fl4ReadStateToFrame_pres_curThread {vc frame : ObjRef} {m : Word}
    {σ τ : State Unit} (h : ((), τ) ∈ (fl4ReadStateToFrame (Z := Unit) vc frame m σ).1) :
    τ.curThread = σ.curThread := by
  have hbind : ∀ {α β : Type} {m₁ : SMonad Unit α} {f : α → SMonad Unit β}
      (hm : ∀ s a t, (a, t) ∈ (m₁ s).1 → t.curThread = s.curThread)
      (hf : ∀ a s b t, (b, t) ∈ (f a s).1 → t.curThread = s.curThread)
      {s t : State Unit} {b : β}, (b, t) ∈ ((m₁ >>= f) s).1 → t.curThread = s.curThread := by
    intro _ _ _ _ hm hf s t b hb
    rcases hb with ⟨⟨a, s₁⟩, h1, h2⟩
    exact (hf a s₁ b t h2).trans (hm s a s₁ h1)
  have hwhen : ∀ {p : Prop} [Decidable p] {m₁ : SMonad Unit Unit},
      (∀ s t, ((), t) ∈ (m₁ s).1 → t.curThread = s.curThread) →
      ∀ {s t : State Unit}, ((), t) ∈ (NonDet.when p m₁ s).1 → t.curThread = s.curThread := by
    intro p _ m₁ hm s t ht
    unfold NonDet.when at ht
    split_ifs at ht
    · exact hm s t ht
    · simp only [NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at ht; rw [ht.2]
  have hget : ∀ (r : Nat) (s : State Unit) (w : Word) (t : State Unit),
      (w, t) ∈ (fl4VcpuGet (Z := Unit) vc r s).1 → t.curThread = s.curThread := by
    intro r s w t hw
    unfold fl4VcpuGet at hw
    exact hbind (fun _ _ _ h1 => getVcpu_pres_curThread h1) (fun _ _ _ _ h2 => by
      simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2; rw [h2.2]) hw
  have hcopy : ∀ (rs : List Nat) (s t : State Unit),
      ((), t) ∈ (copyRegsToFrame (Z := Unit) vc frame rs s).1 → t.curThread = s.curThread := by
    intro rs s t ht
    unfold copyRegsToFrame at ht
    exact mapMx_pres_curThread (fun r _ _ h1 =>
      hbind (hget r) (fun _ _ _ _ h2 => storeWordOffs_pres_curThread h2) h1) rs s t ht
  unfold fl4ReadStateToFrame at h
  refine hbind (fun _ _ _ h1 => hwhen (fun _ _ h2 =>
    hbind (fun _ _ _ h3 => hcopy _ _ _ h3) (fun _ _ _ _ h4 => hcopy _ _ _ h4) h2) h1) ?_ h
  intro _ s1 _ t1 h1
  refine hbind (fun _ _ _ h2 => hwhen (fun _ _ h3 =>
    hbind (fun _ _ _ h4 => hcopy _ _ _ h4)
      (fun _ _ _ _ h5 => hbind (fun _ _ _ h6 => hcopy _ _ _ h6) (fun _ _ _ _ h7 => hcopy _ _ _ h7) h5) h3) h2) ?_ h1
  intro _ s2 _ t2 h2
  refine hbind (fun _ _ _ h3 => hwhen (fun _ _ h4 =>
    hbind (fun _ _ _ h5 => hcopy _ _ _ h5)
      (fun _ _ _ _ h6 => hbind (fun _ _ _ h7 => getVcpu_pres_curThread h7)
        (fun _ _ _ _ h8 => storeWordOffs_pres_curThread h8) h6) h4) h3) ?_ h2
  intro _ s3 u3 t3 h3
  cases u3
  have hGpr : ∀ (_ : Unit) (s4 : State Unit) (u4 : Unit) (t4 : State Unit),
      (u4, t4) ∈ (NonDet.when (m &&& smGprs ≠ 0) (do
        let v ← getVcpu vc
        NonDet.mapMx (fun (i, r) => do
          let w ← match v.vcpuTcb with
            | some t => asUser t (getRegister r)
            | none => pure 0
          storeWordOffs frame (64 + i) w) (List.range fl4UserRegs.length |>.zip fl4UserRegs)) s4).1 →
      t4.curThread = s4.curThread := by
    intro _ s4 u4 t4 h4; cases u4
    exact hwhen (fun _ _ h5 =>
      hbind (fun _ _ _ h6 => getVcpu_pres_curThread h6) (fun v _ _ _ h7 =>
        mapMx_pres_curThread (fun ⟨i, r⟩ _ _ h8 => by
          cases htv : v.vcpuTcb with
          | some t =>
            simp only [htv] at h8
            exact hbind (fun _ _ _ h9 => asUser_pres_curThread h9)
              (fun _ _ _ _ h9 => storeWordOffs_pres_curThread h9) h8
          | none =>
            simp only [htv] at h8
            exact hbind (fun _ _ _ h9 => by
                simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h9; rw [h9.2])
              (fun _ _ _ _ h9 => storeWordOffs_pres_curThread h9) h8) _ _ _ h7) h5) h4
  by_cases hvg : m &&& smVgic ≠ 0
  · rw [if_pos hvg] at h3
    refine hbind (fun _ _ _ ha => storeWordOffs_pres_curThread ha) ?_ h3
    intro _ _ _ _ ha
    refine hbind (fun _ _ _ hb => hcopy _ _ _ hb) ?_ ha
    intro _ _ _ _ hb
    refine hbind (fun _ _ _ hc => mapMx_pres_curThread (fun r _ _ h8 => by
      by_cases hg : fl4GicV3 = true
      · rw [if_pos hg] at h8
        exact hbind (hget r) (fun _ _ _ _ h9 => storeWordOffs_pres_curThread h9) h8
      · rw [if_neg hg] at h8
        exact hbind (fun _ _ _ h9 => congrArg (fun s : State Unit => s.curThread) (Prod.mk.inj h9).2)
          (fun _ _ _ _ h9 => storeWordOffs_pres_curThread h9) h8) _ _ _ hc) ?_ hb
    intro _ _ _ _ hc
    refine hbind (fun _ _ _ hd => mapMx_pres_curThread (fun i _ _ h9 => by
      by_cases hi : i < fl4NumLrs
      · rw [if_pos hi] at h9
        exact hbind (hget (vrVgicLr0 + i)) (fun _ _ _ _ h10 => storeWordOffs_pres_curThread h10) h9
      · rw [if_neg hi] at h9
        exact hbind (fun _ _ _ h10 => congrArg (fun s : State Unit => s.curThread) (Prod.mk.inj h10).2)
          (fun _ _ _ _ h10 => storeWordOffs_pres_curThread h10) h9) _ _ _ hd) hGpr hc
  · rw [if_neg hvg] at h3
    rcases h3 with ⟨⟨u4, s4⟩, h4, h5⟩
    cases u4
    have h4eq : s4.curThread = s3.curThread :=
      hwhen (fun _ _ h5' =>
        hbind (fun _ _ _ h6 => hcopy _ _ _ h6) (fun _ _ _ _ h7 =>
          mapMx_pres_curThread (fun i _ _ h8 => by
            by_cases hi : i < fl4NumLrs
            · rw [if_pos hi] at h8
              exact hbind (hget (vrVgicLr0 + i)) (fun _ _ _ _ h9 => storeWordOffs_pres_curThread h9) h8
            · rw [if_neg hi] at h8
              exact hbind (fun _ _ _ h9 => congrArg (fun s : State Unit => s.curThread) (Prod.mk.inj h9).2)
                (fun _ _ _ _ h9 => storeWordOffs_pres_curThread h9) h8) _ _ _ h7) h5') h4
    exact (hGpr () s4 () t3 h5).trans h4eq

private theorem setThreadState_pres_curThread {t : ObjRef} {st : ThreadState} {σ τ : State Unit}
    (h : ((), τ) ∈ (setThreadState (Z := Unit) t st σ).1) : τ.curThread = σ.curThread := by
  unfold setThreadState setThreadStateAct threadSet at h
  rcases h with ⟨⟨_, σ₁⟩, h1, h2⟩
  have hσ₁ : σ₁.curThread = σ.curThread := by
    rcases h1 with ⟨⟨_, σa⟩, hget, hset⟩
    have hσa : σa = σ := getsThe_pres_state hget
    subst σa
    exact setObject_pres_curThread hset
  rw [← hσ₁]
  rcases h2 with ⟨⟨_, σ₂⟩, hget2, ⟨⟨_, σ₃⟩, hget3, ⟨⟨_, σ₄⟩, hget4, hwhen⟩⟩⟩
  simp only [NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at hget2 hget3 hget4
  rcases hget2 with ⟨rfl, h2e⟩; subst σ₂
  rcases hget3 with ⟨rfl, h3e⟩; subst σ₃
  rcases hget4 with ⟨rfl, h4e⟩; subst σ₄
  unfold NonDet.when setSchedulerAction at hwhen
  dsimp only at hwhen
  by_cases hc : t = σ₁.curThread ∧ σ₁.schedulerAction = .resumeCurThread ∧ ¬(schedulable t σ₁ = true)
  · rw [if_pos hc] at hwhen
    simp only [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hwhen
    rw [hwhen.2]
  · rw [if_neg hc] at hwhen
    simp only [NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hwhen
    rw [hwhen.2]

theorem fl4CompleteRun_preserves_curThread {ct : ObjRef} {stop : RunStop} {w1 w2 w3 : Word}
    {σ τ : State Unit} (hcur : σ.archState.armCurrentVcpu = none)
    (h : ((), τ) ∈ (fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 σ).1) :
    τ.curThread = σ.curThread := by
  have hbind : ∀ {α β : Type} {m₁ : SMonad Unit α} {f : α → SMonad Unit β}
      (hm : ∀ s a t, (a, t) ∈ (m₁ s).1 → t.curThread = s.curThread)
      (hf : ∀ a s b t, (b, t) ∈ (f a s).1 → t.curThread = s.curThread)
      {s t : State Unit} {b : β}, (b, t) ∈ ((m₁ >>= f) s).1 → t.curThread = s.curThread := by
    intro _ _ _ _ hm hf s t b hb
    rcases hb with ⟨⟨a, s₁⟩, h1, h2⟩
    exact (hf a s₁ b t h2).trans (hm s a s₁ h1)
  unfold fl4CompleteRun at h
  rcases h with ⟨⟨vcOpt, σ₁⟩, h1, h2⟩
  have hσ₁ : σ₁ = σ := by
    unfold getRunVcpu threadGet at h1
    rcases h1 with ⟨⟨_, s₁⟩, ha, hb⟩
    have hs₁ : s₁ = σ := getsThe_pres_state ha
    subst s₁
    simp only [NonDet.pure, Set.mem_singleton_iff] at hb
    exact (Prod.mk.inj hb).2
  subst σ₁
  cases vcOpt with
  | none =>
    simp only [pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2; rw [h2.2]
  | some vc =>
    dsimp only at h2
    rw [nd_bind_oneSc (fl4VcpuFlush_noneA hcur vc)] at h2
    refine hbind (fun _ _ _ ha => getVcpu_pres_curThread ha) ?_ h2
    intro v s1 _ t1 h3
    refine hbind (fun s _ t ha => ?_) ?_ h3
    · unfold NonDet.when at ha
      split_ifs at ha
      · rcases ha with ⟨⟨buf, sa⟩, hcap, hrest⟩
        have hsa : sa = s := getCap_pres_state hcap
        subst sa
        cases hfr : frameRightsDev buf with
        | none =>
          simp only [hfr, NonDet.pure, Set.mem_singleton_iff] at hrest
          rw [(Prod.mk.inj hrest).2]
        | some rd =>
          cases rd with
          | mk R dev =>
            cases dev with
            | true =>
              simp only [hfr, NonDet.pure, Set.mem_singleton_iff] at hrest
              rw [(Prod.mk.inj hrest).2]
            | false =>
              cases hsw : stateWindow buf v.vcpuExt.runOffset with
              | none =>
                simp only [hfr, hsw, NonDet.pure, Set.mem_singleton_iff] at hrest
                rw [(Prod.mk.inj hrest).2]
              | some w =>
                cases w with
                | none =>
                  simp only [hfr, hsw, NonDet.pure, Set.mem_singleton_iff] at hrest
                  rw [(Prod.mk.inj hrest).2]
                | some frame =>
                  simp only [hfr, hsw] at hrest
                  by_cases hrw : R = vmReadWrite
                  · simp only [hrw, ite_true] at hrest
                    exact fl4ReadStateToFrame_pres_curThread hrest
                  · simp only [hrw, ite_false, NonDet.pure, Set.mem_singleton_iff] at hrest
                    rw [(Prod.mk.inj hrest).2]
      · simp only [NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha; rw [ha.2]
    · intro _ s2 _ t2 h4
      refine hbind (fun s _ t ha => ?_) ?_ h4
      · unfold fl4VcpuExtUpdate setVcpu at ha
        exact hbind (fun _ _ _ hb => getVcpu_pres_curThread hb)
          (fun _ _ _ _ hb => setObject_pres_curThread hb) ha
      · intro _ s3 _ t3 h5
        refine hbind (fun s _ t ha => ?_) ?_ h5
        · unfold setRunVcpu threadSet at ha
          rcases ha with ⟨⟨_, sa⟩, hga, hset⟩
          have hsa : sa = s := getsThe_pres_state hga
          subst sa
          exact setObject_pres_curThread hset
        · intro _ s4 _ t4 h6
          refine hbind (fun _ _ _ ha => asUser_pres_curThread ha) ?_ h6
          intro _ s5 _ t5 h7
          refine hbind (fun _ _ _ ha => asUser_pres_curThread ha) ?_ h7
          intro _ s6 _ t6 h8
          refine hbind (fun _ _ _ ha => asUser_pres_curThread ha) ?_ h8
          intro _ s7 _ t7 h9
          refine hbind (fun _ _ _ ha => asUser_pres_curThread ha) ?_ h9
          intro _ s8 _ t8 h10
          exact setThreadState_pres_curThread h10

/-- **D3 conservativity (`fl4CompleteRun_ne_cur`)**: when `ct ≠ σ.curThread` (and
`armCurrentVcpu = none`), omitting the trailing `setVmRoot ct` is exact. -/
theorem fl4CompleteRun_ne_cur {ct : ObjRef} {stop : RunStop} {w1 w2 w3 : Word}
    {σ : State Unit} (hne : ct ≠ σ.curThread) (hcur : σ.archState.armCurrentVcpu = none) :
    ((fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 >>= fun _ => do
        let cur ← NonDet.gets fun s : State Unit => s.curThread
        NonDet.when (ct = cur) <| setVmRoot ct) σ) =
      fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 σ := by
  have htail : ∀ τ, ((), τ) ∈ (fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 σ).1 →
      (do let cur ← NonDet.gets fun s : State Unit => s.curThread
          NonDet.when (ct = cur) <| setVmRoot ct) τ = ({((), τ)}, False) := by
    intro τ hτ
    have hct := fl4CompleteRun_preserves_curThread hcur hτ
    rw [nd_gets_bindSc, hct, NonDet.when, if_neg hne]
    rfl
  rw [nd_bind_applySc]
  ext p
  · simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨⟨⟩, τ⟩, hτ, hp⟩
      rw [htail τ hτ] at hp
      simp only [Set.mem_singleton_iff] at hp
      rw [hp]; exact hτ
    · intro hp
      rcases p with ⟨⟨⟩, τ⟩
      refine ⟨((), τ), hp, ?_⟩
      rw [htail τ hp]
      exact Set.mem_singleton _
  · simp only [or_iff_left_iff_imp]
    rintro ⟨⟨⟨⟩, τ⟩, hτ, hf⟩
    rw [htail τ hτ] at hf
    exact False.elim hf

/-! ## Deterministic single-step equations for lifecycle & invocations -/

theorem fl4CancelRun_noneA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hnone : x.tcbExt.tcbRunVcpu = none) :
    fl4CancelRun (Z := Unit) t σ = ({((), σ)}, False) := by
  unfold fl4CancelRun
  rw [nd_bind_oneSc (getRunVcpu_eqA hk), hnone]
  rfl

theorem fl4CancelRun_someA {σ : State Unit} {t vc : ObjRef} {x : Tcb} {v : Vcpu}
    (hkt : σ.kheap t = some (.tcb x)) (hkv : σ.kheap vc = some (.archObj (.vcpu v)))
    (hsome : x.tcbExt.tcbRunVcpu = some vc) :
    fl4CancelRun (Z := Unit) t σ =
      ({((), updKSc (updKSc σ vc (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } })))
        t (.tcb { x with tcbExt := { x.tcbExt with tcbRunVcpu := none } }))}, False) := by
  have hne : t ≠ vc := by intro h; subst h; rw [hkt] at hkv; cases hkv
  unfold fl4CancelRun
  rw [nd_bind_oneSc (getRunVcpu_eqA hkt), hsome]
  dsimp only
  rw [nd_bind_oneSc (fl4VcpuExtUpdate_eqA _ hkv)]
  have hkt1 : (updKSc σ vc (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } }))).kheap t =
      some (.tcb x) := by
    rw [updKSc_other _ hne]; exact hkt
  exact setRunVcpu_eqA none hkt1

theorem fl4VcpuEndRun_noneA {σ : State Unit} {vc : ObjRef} {v : Vcpu}
    (hkv : σ.kheap vc = some (.archObj (.vcpu v))) (hnone : v.vcpuExt.runCaller = none) :
    fl4VcpuEndRun (Z := Unit) vc σ = ({((), σ)}, False) := by
  unfold fl4VcpuEndRun
  rw [nd_bind_oneSc (getVcpu_eqA hkv), hnone]
  rfl

theorem fl4VcpuEndRun_runningVmA {σ : State Unit} {vc c : ObjRef} {v : Vcpu} {x : Tcb}
    (hkv : σ.kheap vc = some (.archObj (.vcpu v))) (hkc : σ.kheap c = some (.tcb x))
    (hsome : v.vcpuExt.runCaller = some c) (hvm : x.tcbState = .ext .runningVM) :
    fl4VcpuEndRun (Z := Unit) vc σ = fl4CompleteRun (Z := Unit) c .interrupt 0 0 0 σ := by
  unfold fl4VcpuEndRun getThreadState
  rw [nd_bind_oneSc (getVcpu_eqA hkv), hsome]
  dsimp only
  rw [nd_bind_oneSc (threadGet_eqSc _ hkc), hvm, if_pos rfl]

theorem fl4VcpuEndRun_staleA {σ : State Unit} {vc c : ObjRef} {v : Vcpu} {x : Tcb}
    (hkv : σ.kheap vc = some (.archObj (.vcpu v))) (hkc : σ.kheap c = some (.tcb x))
    (hsome : v.vcpuExt.runCaller = some c) (hnot : x.tcbState ≠ .ext .runningVM) :
    fl4VcpuEndRun (Z := Unit) vc σ =
      ({((), updKSc (updKSc σ vc (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } })))
        c (.tcb { x with tcbExt := { x.tcbExt with tcbRunVcpu := none } }))}, False) := by
  have hne : c ≠ vc := by intro h; subst h; rw [hkc] at hkv; cases hkv
  unfold fl4VcpuEndRun getThreadState
  rw [nd_bind_oneSc (getVcpu_eqA hkv), hsome]
  dsimp only
  rw [nd_bind_oneSc (threadGet_eqSc _ hkc), if_neg hnot]
  rw [nd_bind_oneSc (fl4VcpuExtUpdate_eqA _ hkv)]
  have hkc1 : (updKSc σ vc (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } }))).kheap c =
      some (.tcb x) := by
    rw [updKSc_other _ hne]; exact hkc
  exact setRunVcpu_eqA none hkc1

theorem fl4VcpuCheck_notVmA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hnot : x.tcbState ≠ .ext .runningVM) :
    fl4VcpuCheck (Z := Unit) t σ = ({((), σ)}, False) := by
  unfold fl4VcpuCheck getThreadState
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), NonDet.when, if_neg hnot]
  rfl

theorem fl4VcpuCheck_noNtfnA {σ : State Unit} {t vc : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hvm : x.tcbState = .ext .runningVM)
    (hrv : x.tcbExt.tcbRunVcpu = some vc) (hbn : x.tcbBoundNotification = none) :
    fl4VcpuCheck (Z := Unit) t σ = ({((), σ)}, False) := by
  unfold fl4VcpuCheck getThreadState getRunVcpu getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), hvm, NonDet.when, if_pos rfl]
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), hrv]
  dsimp only
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), hbn]
  rfl

theorem fl4VcpuCheck_notActiveA {σ : State Unit} {t vc n : ObjRef} {x : Tcb} {ntfn : Notification}
    (hk : σ.kheap t = some (.tcb x)) (hvm : x.tcbState = .ext .runningVM)
    (hrv : x.tcbExt.tcbRunVcpu = some vc) (hbn : x.tcbBoundNotification = some n)
    (hkn : σ.kheap n = some (.notification ntfn))
    (hna : ∀ b, ntfn.ntfnObj ≠ .activeNtfn b) :
    fl4VcpuCheck (Z := Unit) t σ = ({((), σ)}, False) := by
  unfold fl4VcpuCheck getThreadState getRunVcpu getTcbObjRef getNotification
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), hvm, NonDet.when, if_pos rfl]
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), hrv]
  dsimp only
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), hbn]
  dsimp only
  have hgn : getNotification (Z := Unit) n σ = ({(ntfn, σ)}, False) := by
    unfold getNotification getSimpleKo getObject
    rw [nd_bind_oneSc (show NonDet.getsThe (readObject (Z := Unit) n) σ = ({(.notification ntfn, σ)}, False) by
      simp [NonDet.getsThe, readObject, hkn, NonDet.assertOpt]; rfl)]
    rw [nd_bind_oneSc (show NonDet.assert (σ := State Unit)
        (isSimpleType (.notification ntfn)) σ = ({((), σ)}, False) by
      simp [NonDet.assert, isSimpleType, aType])]
    have hthe : (The fun y : Notification => y = ntfn) = ntfn := by
      unfold The
      have hex : ∃! x : Notification, x = ntfn := ⟨ntfn, rfl, fun _ hy => hy⟩
      rw [dif_pos hex]
      exact (Classical.choose_spec hex).1
    simp [partialInv, hthe]
  rw [nd_bind_oneSc hgn]
  cases hobj : ntfn.ntfnObj with
  | activeNtfn b => exact False.elim (hna b hobj)
  | idleNtfn => rfl
  | waitingNtfn _ => rfl

theorem fl4PerformVcpuInv_readReg_eqA {σ : State Unit} {vc : ObjRef} {v : Vcpu} (field : Nat)
    (hcur : σ.archState.armCurrentVcpu = none) (hkv : σ.kheap vc = some (.archObj (.vcpu v))) :
    fl4PerformVcpuInv (Z := Unit) (.readReg vc field) σ =
      ({([if field = vrVgicVtr then abiVgicVtr
          else if ¬fl4GicV3 ∧ fl4IsVgicAp1r field then 0
          else fl4VcpuRegGet v field], σ)}, False) := by
  unfold fl4PerformVcpuInv; dsimp only
  rw [nd_bind_oneSc (fl4VcpuFlush_noneA hcur vc)]
  split_ifs
  · rw [nd_bind_oneSc (rfl : (pure abiVgicVtr : SMonad Unit Word) σ = ({(abiVgicVtr, σ)}, False))]; rfl
  · rw [nd_bind_oneSc (rfl : (pure 0 : SMonad Unit Word) σ = ({(0, σ)}, False))]; rfl
  · rw [nd_bind_oneSc (fl4VcpuGet_eqA field hkv)]; rfl

theorem fl4PerformVcpuInv_writeReg_eqA {σ : State Unit} {vc : ObjRef} {v : Vcpu}
    (field : Nat) (val : Word)
    (hcur : σ.archState.armCurrentVcpu = none) (hkv : σ.kheap vc = some (.archObj (.vcpu v))) :
    fl4PerformVcpuInv (Z := Unit) (.writeReg vc field val) σ =
      if ¬fl4GicV3 ∧ fl4IsVgicAp1r field then ({([], σ)}, False)
      else
        let v1 := fl4VcpuRegSet field val v
        let v2 := if field ≥ vrVgicLr0 ∨ field = vrVgicHcr ∨ field = vrVgicVmcr
          then syncVgicStatus v1 fl4NumLrs fl4GicV3 else v1
        ({([], updKSc σ vc (.archObj (.vcpu v2)))}, False) := by
  unfold fl4PerformVcpuInv; dsimp only
  rw [nd_bind_oneSc (fl4VcpuFlush_noneA hcur vc)]
  by_cases hap : ¬fl4GicV3 = true ∧ fl4IsVgicAp1r field = true
  · simp only [hap, ite_true]
    rw [nd_bind_oneSc (show NonDet.when (σ := State Unit) (¬(¬fl4GicV3 = true ∧ fl4IsVgicAp1r field = true)) _ σ =
      ({((), σ)}, False) by rw [NonDet.when, if_neg (not_not.mpr hap)]; rfl)]
    rfl
  · simp only [hap, ite_false]
    rw [NonDet.when, if_pos hap]
    have hinner : (do
        fl4VcpuSet (Z := Unit) vc field val
        NonDet.when (field ≥ vrVgicLr0 ∨ field = vrVgicHcr ∨ field = vrVgicVmcr) do
          vcpuUpdate vc fun v => syncVgicStatus v fl4NumLrs fl4GicV3) σ =
        ({((), updKSc σ vc (.archObj (.vcpu (if field ≥ vrVgicLr0 ∨ field = vrVgicHcr ∨ field = vrVgicVmcr
          then syncVgicStatus (fl4VcpuRegSet field val v) fl4NumLrs fl4GicV3
          else fl4VcpuRegSet field val v))))}, False) := by
      rw [nd_bind_oneSc (fl4VcpuSet_eqA field val hkv)]
      by_cases hsync : field ≥ vrVgicLr0 ∨ field = vrVgicHcr ∨ field = vrVgicVmcr
      · rw [if_pos hsync, NonDet.when, if_pos hsync, vcpuUpdate_eqA _ (updKSc_same σ vc _), updKSc_updKSc]
      · rw [if_neg hsync, NonDet.when, if_neg hsync]; rfl
    rw [nd_bind_oneSc hinner]; rfl

theorem fl4PerformVcpuInv_injectIrq_eqA {σ : State Unit} {vc : ObjRef} {v : Vcpu}
    (index : Nat) (lr : Word) (hkv : σ.kheap vc = some (.archObj (.vcpu v))) :
    fl4PerformVcpuInv (Z := Unit) (.injectIrq vc index lr) σ =
      ({([], updKSc σ vc (.archObj (.vcpu (syncVgicStatus (fl4VcpuRegSet (vrVgicLr0 + index) lr v)
        fl4NumLrs fl4GicV3))))}, False) := by
  unfold fl4PerformVcpuInv; dsimp only
  rw [nd_bind_oneSc (fl4VcpuSet_eqA (vrVgicLr0 + index) lr hkv)]
  rw [nd_bind_oneSc (vcpuUpdate_eqA _ (updKSc_same σ vc _))]
  rw [updKSc_updKSc]; rfl

theorem fl4PerformVcpuInv_ackVppi_eqA {σ : State Unit} {vc : ObjRef} {v : Vcpu}
    (hcur : σ.archState.armCurrentVcpu = none) (hkv : σ.kheap vc = some (.archObj (.vcpu v))) :
    fl4PerformVcpuInv (Z := Unit) (.ackVppi vc) σ =
      ({([], updKSc σ vc (.archObj (.vcpu
        { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer false })))}, False) := by
  unfold fl4PerformVcpuInv; dsimp only
  rw [nd_bind_oneSc (fl4VcpuFlush_noneA hcur vc)]
  rw [nd_bind_oneSc (vcpuUpdate_eqA _ hkv)]
  rfl

end

end Fl4ProofsA64.P3.Vcpu

