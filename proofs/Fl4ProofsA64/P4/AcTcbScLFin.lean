/-
P4 (DESIGN.md §9), S2f-follow (`TcbScL`), AArch64: **finalisation keeps `TL`**: the rest of the instance tower (`AcTcbScLTower`:
architecture-state `modify`s, FPU / VCPU steps, the CDT and slot writes) and `finaliseCap` of every cap but the arch caps.
New module.
-/
import Fl4ProofsA64.P4.AcTcbScLTower
import Fl4ProofsA64.P4.AcFinArms

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

instance (g : State Unit → ArchState) : IsKS (NonDet.modify (fun s : State Unit => { s with archState := g s }) : SMonad Unit Unit) :=
  ⟨fun s x hx => by have : x = ((), _) := hx; subst this; exact SK.of_kheap rfl⟩
instance (g : State Unit → Cdt) : IsKS (NonDet.modify (fun s : State Unit => { s with cdt := g s }) : SMonad Unit Unit) :=
  ⟨fun s x hx => by have : x = ((), _) := hx; subst this; exact SK.of_kheap rfl⟩
instance (g : State Unit → CslotPtr → Bool) :
    IsKS (NonDet.modify (fun s : State Unit => { s with isOriginalCap := g s }) : SMonad Unit Unit) :=
  ⟨fun s x hx => by have : x = ((), _) := hx; subst this; exact SK.of_kheap rfl⟩
instance (g : ArchTcb → ArchTcb) : TK (fun tcb : Tcb => { tcb with tcbArch := g tcb.tcbArch }) := ⟨fun _ => rfl⟩
instance (g : Tcb → Cap) : TK (fun tcb : Tcb => { tcb with tcbCtable := g tcb }) := ⟨fun _ => rfl⟩
instance (g : Tcb → Cap) : TK (fun tcb : Tcb => { tcb with tcbVtable := g tcb }) := ⟨fun _ => rfl⟩
instance (g : Tcb → Cap) : TK (fun tcb : Tcb => { tcb with tcbIpcframe := g tcb }) := ⟨fun _ => rfl⟩
instance (g : Tcb → Cap) : TK (fun tcb : Tcb => { tcb with tcbFaultHandler := g tcb }) := ⟨fun _ => rfl⟩
instance (g : Tcb → Cap) : TK (fun tcb : Tcb => { tcb with tcbTimeoutHandler := g tcb }) := ⟨fun _ => rfl⟩

instance {α : Type} (f : ArchTcb → α) (t : ObjRef) : IsKT (archThreadGet f t : SMonad Unit α) := by unfold archThreadGet; kts
instance (f : ArchTcb → ArchTcb) (t : ObjRef) : IsKT (archThreadSet f t : SMonad Unit Unit) :=
  (inferInstance : IsKT (threadSet (fun tcb : Tcb => { tcb with tcbArch := f tcb.tcbArch }) t))
instance (p : ObjRef) : IsKT (getVcpu p : SMonad Unit Vcpu) := by unfold getVcpu; kts
instance (p : ObjRef) (v : Vcpu) : IsKT (setVcpu p v : SMonad Unit Unit) := by unfold setVcpu; infer_instance
instance (p : ObjRef) (f : Vcpu → Vcpu) : IsKT (vcpuUpdate p f : SMonad Unit Unit) := by unfold vcpuUpdate; kts
instance (p : ObjRef) (f : GicVcpuInterface → GicVcpuInterface) : IsKT (vgicUpdate p f : SMonad Unit Unit) := by
  unfold vgicUpdate; kts
instance (p : ObjRef) (r : VCPUReg) : IsKT (vcpuSaveReg p r : SMonad Unit Unit) := by unfold vcpuSaveReg; kts
instance (p : ObjRef) (a b : VCPUReg) : IsKT (vcpuSaveRegRange p a b : SMonad Unit Unit) := by unfold vcpuSaveRegRange; kts
instance (p : ObjRef) (i : Nat) (v : Virq) : IsKT (vgicUpdateLr p i v : SMonad Unit Unit) := by unfold vgicUpdateLr; kts
instance (o : Option ObjRef) : IsKT (disableVirtTimer o : SMonad Unit Unit) := by unfold disableVirtTimer; kts
instance (o : Option ObjRef) : IsKT (vcpuDisable o : SMonad Unit Unit) := by unfold vcpuDisable; kts
instance : IsKT (vcpuInvalidateActive : SMonad Unit Unit) := by unfold vcpuInvalidateActive; kts
instance (vb : Option (ObjRef × Bool)) : IsKT (vcpuSave vb : SMonad Unit Unit) := by unfold vcpuSave; kts
instance : IsKT (vcpuFlush : SMonad Unit Unit) := by unfold vcpuFlush; kts
instance (vc : ObjRef) : IsKT (fl4VcpuFlush vc : SMonad Unit Unit) := by unfold fl4VcpuFlush; kts
instance (t : ObjRef) : IsKT (saveFpuState t : SMonad Unit Unit) := by unfold saveFpuState; kts
instance (t : ObjRef) : IsKT (loadFpuState t : SMonad Unit Unit) := by unfold loadFpuState; kts
instance (o : Option ObjRef) : IsKT (setArmCurrentFpuOwner o : SMonad Unit Unit) := by unfold setArmCurrentFpuOwner; kts
instance (o : Option ObjRef) : IsKT (switchLocalFpuOwner o : SMonad Unit Unit) := by unfold switchLocalFpuOwner; kts
instance (t : ObjRef) : IsKT (fpuRelease t : SMonad Unit Unit) := by unfold fpuRelease; kts
instance (v t : ObjRef) : IsKT (dissociateVcpuTcb v t : SMonad Unit Unit) := by unfold dissociateVcpuTcb; kts
instance (v : ObjRef) : IsKT (vcpuFinalise v : SMonad Unit Unit) := by unfold vcpuFinalise; kts
instance (t : ObjRef) : IsKT (prepareThreadDelete t : SMonad Unit Unit) := by unfold prepareThreadDelete; kts
instance (vc : ObjRef) (i : Nat) : IsKT (fl4VcpuGet vc i : SMonad Unit Word) := by unfold fl4VcpuGet; kts
instance (vc fr : ObjRef) (rs : List Nat) : IsKT (copyRegsToFrame vc fr rs : SMonad Unit Unit) := by
  unfold copyRegsToFrame; kts
instance (vc fr : ObjRef) (m : Word) : IsKT (fl4ReadStateToFrame vc fr m : SMonad Unit Unit) := by
  unfold fl4ReadStateToFrame; kts
instance (t : ObjRef) : IsKT (getRunVcpu t : SMonad Unit (Option ObjRef)) := by unfold getRunVcpu; kts
instance (vc : ObjRef) (f : ExtVcpu → ExtVcpu) : IsKT (fl4VcpuExtUpdate vc f : SMonad Unit Unit) := by
  unfold fl4VcpuExtUpdate; kts
instance (t : ObjRef) (v : Option ObjRef) : IsKT (setRunVcpu t v : SMonad Unit Unit) := by unfold setRunVcpu; infer_instance
instance (t : ObjRef) : IsKT (fl4CancelRun t : SMonad Unit Unit) := by unfold fl4CancelRun; kts
instance (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) : IsKT (fl4CompleteRun ct stop w1 w2 w3 : SMonad Unit Unit) := by
  unfold fl4CompleteRun; kts
instance (vc : ObjRef) : IsKT (fl4VcpuEndRun vc : SMonad Unit Unit) := by unfold fl4VcpuEndRun; kts

theorem SK.setSame {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hk : σ.kheap p = some old)
    (ht : ∀ x, old = .tcb x → ∃ x', new = .tcb x' ∧ x'.tcbSchedContext = x.tcbSchedContext)
    (ht' : ∀ x', new = .tcb x' → ∃ x, old = .tcb x ∧ x'.tcbSchedContext = x.tcbSchedContext)
    (hs : ∀ s n, old = .schedContext s n → ∃ s' n', new = .schedContext s' n' ∧ s'.scTcb = s.scTcb)
    (hs' : ∀ s' n', new = .schedContext s' n' → ∃ s n, old = .schedContext s n ∧ s'.scTcb = s.scTcb) :
    SK σ (updHeap σ p new) where
  tb u x' h := by
    by_cases hu : u = p
    · subst hu
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      obtain ⟨x, e, e2⟩ := ht' x' h
      exact ⟨x, by rw [hk, e], e2⟩
    · exact ⟨x', by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
  tf u x h := by
    by_cases hu : u = p
    · subst hu
      rw [hk] at h
      obtain ⟨x', e, e2⟩ := ht x (Option.some.inj h)
      exact ⟨x', by simp [updHeap, e], e2⟩
    · exact ⟨x, by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
  sb u y k h := by
    by_cases hu : u = p
    · subst hu
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      obtain ⟨s, n, e, e2⟩ := hs' y k h
      exact ⟨s, n, by rw [hk, e], e2⟩
    · exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
  sf u y k h := by
    by_cases hu : u = p
    · subst hu
      rw [hk] at h
      obtain ⟨s', n', e, e2⟩ := hs y k (Option.some.inj h)
      exact ⟨s', n', by simp [updHeap, e], e2⟩
    · exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩

theorem SK.setNon {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hk : σ.kheap p = some old)
    (ho : ∀ x, old ≠ .tcb x) (ho' : ∀ s n, old ≠ .schedContext s n) (hn : ∀ x, new ≠ .tcb x)
    (hn' : ∀ s n, new ≠ .schedContext s n) : SK σ (updHeap σ p new) :=
  SK.setSame hk (fun x e => absurd e (ho x)) (fun x e => absurd e (hn x)) (fun s n e => absurd e (ho' s n))
    (fun s n e => absurd e (hn' s n))

theorem SK.tcbTo {σ : State Unit} {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (t' : Tcb)
    (h : t'.tcbSchedContext = x.tcbSchedContext) : SK σ (updHeap σ p (.tcb t')) := SK.updTcb hk (fun _ => t') h

/-- **`setCap`**: a write of a TCB slot field or of a CNode keeps the link fields. -/
instance ktSetCap (cap : Cap) (slot : CslotPtr) : IsKT (setCap cap slot : SMonad Unit Unit) :=
  ⟨fun τ x hx hl => by
    obtain ⟨oref, cref⟩ := slot
    unfold setCap at hx
    obtain ⟨⟨obj, s1⟩, h1, h2⟩ := bind_mem hx
    obtain ⟨old, hk, e1⟩ := getObject_memC h1
    have eo : obj = old := (Prod.mk.inj e1).1
    have e1' : s1 = τ := (Prod.mk.inj e1).2
    rw [e1', eo] at h2
    cases old with
    | cnode sz cn =>
      dsimp only at h2
      by_cases hc : cref ∈ dom cn ∧ wellFormedCnodeN sz cn
      · rw [if_pos hc] at h2
        obtain ⟨⟨o', s2⟩, g3, g4⟩ := bind_mem h2
        obtain ⟨e1, e2⟩ := Prod.mk.inj g3
        try simp only at e1 e2
        subst e1 e2
        obtain ⟨-, -, -, e4⟩ := setObject_aType g4
        subst e4
        exact hl.of_SK (SK.setNon hk (by simp) (by simp) (by simp) (by simp))
      · rw [if_neg hc] at h2
        obtain ⟨⟨o', s2⟩, g3, g4⟩ := bind_mem h2
        simp [NonDet.fail] at g3
    | tcb tc =>
      dsimp only at h2
      split_ifs at h2 <;> (
        obtain ⟨⟨o', s2⟩, g3, g4⟩ := bind_mem h2
        first
          | (simp [NonDet.fail] at g3; done)
          | (obtain ⟨e1, e2⟩ := Prod.mk.inj g3
             try simp only at e1 e2
             subst e1 e2
             obtain ⟨-, -, -, e4⟩ := setObject_aType g4
             subst e4
             exact hl.of_SK (SK.tcbTo hk _ rfl)))
    | _ =>
      dsimp only at h2
      obtain ⟨⟨o', s2⟩, g3, g4⟩ := bind_mem h2
      simp [NonDet.fail] at g3⟩

instance (g : State Unit → Irq → IrqState) :
    IsKS (NonDet.modify (fun s : State Unit => { s with interruptStates := g s }) : SMonad Unit Unit) :=
  ⟨fun s x hx => by have : x = ((), _) := hx; subst this; exact SK.of_kheap rfl⟩
instance (st : IrqState) (irq : Irq) : IsKT (setIrqState st irq : SMonad Unit Unit) := by unfold setIrqState; kts
instance (irq : Irq) : IsKT (getIrqSlot irq : SMonad Unit CslotPtr) := by unfold getIrqSlot; infer_instance
instance (irq : Irq) : IsKT (deletedIrqHandler irq : SMonad Unit Unit) := by unfold deletedIrqHandler; infer_instance
instance (c : Cap) : IsKT (postCapDeletion c : SMonad Unit Unit) := by
  unfold postCapDeletion; cases c <;> first | infer_instance | (unfold archPostCapDeletion; infer_instance)
instance (eop : DetExtMonad Unit) : IsKT (doExtendedOp eop : SMonad Unit Unit) := by unfold doExtendedOp; kts
instance (t : Cdt) : IsKT (setCdt t : SMonad Unit Unit) :=
  ⟨fun τ x hx hl => by
    unfold setCdt at hx
    obtain ⟨⟨s0, s1⟩, h1, h2⟩ := bind_mem hx
    have e0 : s0 = τ := (Prod.mk.inj h1).1
    have : x = ((), { s0 with cdt := t }) := h2
    subst this; subst e0
    exact hl.of_SK (SK.of_kheap rfl)⟩
instance (sl : CslotPtr) (v : Bool) : IsKT (setOriginal sl v : SMonad Unit Unit) := by unfold setOriginal; kts
instance (sl : CslotPtr) (c : Cap) : IsKT (emptySlot sl c : SMonad Unit Unit) := by unfold emptySlot; kts
instance (c : Cap) : IsKT (isFinalCap c : SMonad Unit Bool) := by unfold isFinalCap; kts
instance (c : Cap) (b : Bool) : IsKT (fastFinalise c b : SMonad Unit Unit) := by
  cases c <;> simp only [fastFinalise] <;> kts
instance (sl : CslotPtr) : IsKT (capDeleteOne sl : SMonad Unit Unit) := by unfold capDeleteOne; kts
instance (irq : Irq) : IsKT (deletingIrqHandler irq : SMonad Unit Unit) := by unfold deletingIrqHandler; kts

/-- **`finaliseCap` of every cap but an arch cap keeps `TL`.** -/
theorem finaliseCap_kt (cap : Cap) (final : Bool) (hna : ∀ a, cap ≠ .archObjectCap a) :
    IsKT (finaliseCap cap final : SMonad Unit (Cap × Cap)) := by
  cases cap with
  | archObjectCap a => exact absurd rfl (hna a)
  | _ => all_goals (simp only [finaliseCap]; kts)

/-- **`fl4FinaliseCap` keeps `TL`**, for every cap, given the arch finalisers other than the VCPU one do (`hA`, S4 **[W]**:
`ArchFinOk` for `TL`). -/
theorem fl4Finalise_kt
    (hA : ∀ a b, (∀ v, a ≠ .vcpuCap v) → IsKT (fl4FinaliseCap (.archObjectCap a) b : SMonad Unit (Cap × Cap)))
    (cap : Cap) (b : Bool) : IsKT (fl4FinaliseCap cap b : SMonad Unit (Cap × Cap)) := by
  cases cap with
  | archObjectCap a =>
    by_cases hv : ∃ v, a = .vcpuCap v
    · obtain ⟨v, rfl⟩ := hv
      cases b <;> (simp only [fl4FinaliseCap, finaliseCap, archFinaliseCap]; kts)
    · exact hA a b (fun v e => hv ⟨v, e⟩)
  | _ => all_goals (simp only [fl4FinaliseCap]; kts <;> exact finaliseCap_kt _ _ (fun a e => by cases e))

end

end Fl4ProofsA64.P4
