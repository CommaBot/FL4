/-
P4 (DESIGN.md §9), AArch64: **`VmFin` along the interrupt body** (`interrupt_body_vmfin`), hence `FinVm` at every
post-body state (`finVm_irqBody`). The signal branch is S1b's `sendSignal_sigK`; every other step of the body writes
neither the objects nor the arch state. The budget step's `VmFin` is an input (the J record at the post-budget state), with
no sufficient-refill premise. No new premises: `NoVirtNext` [S] is the interrupt top's.
-/
import Fl4ProofsA64.P4.AcIrqTop
import Fl4ProofsA64.P4.AcVmSched

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {S : Set ObjRef}

/-- One signal keeps `VmFin` (`hq`: the signalled notification's queue is blocked on it). -/
theorem vmFin_sendSignal {σ σ' : State Unit} {n : ObjRef} {b : Data} (h : VmFin σ) (hq : NtfnQueueBlockedA {n} σ)
    (hx : ((), σ') ∈ (sendSignal n b σ).1) : VmFin σ' := by
  have s := sendSignal_sigK h.2 hq hx
  exact ⟨{ lr := by rw [s.arch]; exact h.1.lr
           bound := s.bound h.1.bound
           boundN := fun p t n y hp hb hn => by
             obtain ⟨t0, hp0, e1, -⟩ := s.tcb p t hp
             obtain ⟨y0, hn0, e⟩ := s.ntfn n y hn
             rw [e]; exact h.1.boundN p t0 n y0 hp0 (e1 ▸ hb) hn0
           frame := s.k.frame }, s.k⟩

/-- What the body carries up to the signal. -/
def IrqVm (S : Set ObjRef) (σ : State Unit) : Prop := VmFin σ ∧ NtfnQueueBlockedA S σ ∧ NodesIn S σ

theorem IrqVm.keep {σ σ' : State Unit} (h : IrqVm S σ) (hk : σ'.kheap = σ.kheap)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (ha : σ'.archState = σ.archState) : IrqVm S σ' :=
  ⟨h.1.of_kheap hk ha, by unfold NtfnQueueBlockedA; rw [hk]; exact h.2.1,
    by unfold NodesIn IrqNtfnIn capsOfState; rw [hk, hi]; exact h.2.2⟩

theorem fl4HandleInterrupt_vmfin (aag : PASA L) (irq : Irq) {σ : State Unit} (h : IrqVm S σ)
    (hv : ¬ irq > maxIRQ → NoVirt irq) :
    ∀ x ∈ ((fl4HandleInterrupt irq : SMonad Unit Unit) σ).1, VmFin x.2 := by
  intro x hx
  have hns : (irq > maxIRQ ∨ σ.interruptStates irq = .irqTimer) → VmFin x.2 := fun c =>
    (fl4HandleInterrupt_nonSignal_iv (aag := aag) irq VmFin (fun _ _ h hk _ _ ha => h.of_kheap hk ha)
      σ ⟨h.1, c⟩ x hx).2
  by_cases hmax : irq > maxIRQ
  · exact hns (Or.inl hmax)
  have ack : ∀ s : State Unit, VmFin s → ∀ y ∈ ((doMachineOp (ackInterrupt irq) : SMonad Unit Unit) s).1, VmFin y.2 :=
    fun s hs y hy => (IV.doMachineOp' (aag := aag) (P := VmFin) (Q := fun _ => VmFin) _ (KeepOp.ack irq)
      (fun _ _ _ hs _ => hs.of_kheap rfl rfl) s hs y hy).2
  cases hst : σ.interruptStates irq with
  | irqTimer => exact hns (Or.inr hst)
  | irqInactive =>
    unfold fl4HandleInterrupt at hx
    rw [if_neg hmax] at hx
    obtain ⟨⟨st, s1⟩, h1, h2⟩ := bind_mem hx
    have e : (st, s1) = (σ.interruptStates irq, σ) := h1
    cases e
    rw [hst] at h2
    obtain ⟨y, hy, -⟩ := bind_mem h2
    exact hy.elim
  | irqReserved =>
    unfold fl4HandleInterrupt at hx
    rw [if_neg hmax] at hx
    obtain ⟨⟨st, s1⟩, h1, h2⟩ := bind_mem hx
    have e : (st, s1) = (σ.interruptStates irq, σ) := h1
    cases e
    rw [hst] at h2
    have e : handleReservedIrq irq = (Pure.pure () >>= fun _ => Pure.pure () : SMonad Unit Unit) := by
      unfold handleReservedIrq NonDet.when
      rw [if_neg (hv hmax).1, if_neg (by simp [(hv hmax).2])]
      try rfl
    change x ∈ ((handleReservedIrq irq >>= fun _ => doMachineOp (ackInterrupt irq) : SMonad Unit Unit) σ).1 at h2
    rw [e] at h2
    obtain ⟨⟨u, s2⟩, h3, h4⟩ := bind_mem h2
    obtain ⟨⟨u', s3⟩, h5, h6⟩ := bind_mem h3
    cases pure_mem h5
    cases pure_mem h6
    exact ack σ h.1 x h4
  | irqSignal =>
    unfold fl4HandleInterrupt at hx
    rw [if_neg hmax] at hx
    obtain ⟨⟨st, s1⟩, h1, h2⟩ := bind_mem hx
    have e : (st, s1) = (σ.interruptStates irq, σ) := h1
    cases e
    rw [hst] at h2
    change x ∈ ((getIrqSlot irq >>= fun slot => getCap slot >>= fun cap =>
      NonDet.when (isNtfnCap cap ∧ AllowSend ∈ capRights cap) (sendSignal (objRefOf cap) (capEpBadge cap)) >>= fun _ =>
      fl4ArchMaskIrqSignal irq >>= fun _ => doMachineOp (ackInterrupt irq) : SMonad Unit Unit) σ).1 at h2
    obtain ⟨⟨slot, s2⟩, h3, h4⟩ := bind_mem h2
    have e : (slot, s2) = ((σ.interruptIrqNode irq, []), σ) := h3
    cases e
    obtain ⟨⟨cap, s3⟩, h5, h6⟩ := bind_mem h4
    obtain ⟨es, hcap⟩ := getCap_mem h5
    dsimp only at es hcap h6
    rw [es] at h6
    obtain ⟨⟨u, s4⟩, h7, h8⟩ := bind_mem h6
    have V : VmFin s4 := by
      unfold NonDet.when at h7
      split at h7
      · rename_i hc
        have hn : objRefOf cap ∈ S := h.2.2 irq hmax cap hcap hc.1
        exact vmFin_sendSignal h.1 (fun m y q hm => h.2.1 m y q (by rw [show m = _ from hm]; exact hn)) h7
      · cases pure_mem h7; exact h.1
    obtain ⟨⟨u2, s5⟩, h9, h10⟩ := bind_mem h8
    have V5 : VmFin s5 :=
      (IV.doMachineOp' (aag := aag) (P := VmFin) (Q := fun _ => VmFin) _ (KeepOp.mask true irq)
        (fun _ _ _ hs _ => hs.of_kheap rfl rfl) s4 V _ h9).2
    exact ack s5 V5 x h10

/-- **The interrupt body keeps `VmFin`** from the post-budget state (`hV`), with `SigInv` / `NodesIn` before the body. -/
theorem interrupt_body_vmfin (aag : PASA L) (hm : aag.mayEditReadyQueues) {σ : State Unit} (hI : SigInv aag S σ)
    (hn : NodesIn S σ) (hB : BudP aag σ)
    (hV : ∀ x ∈ (fl4UpdateTimestamp σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1, VmFin y.2)
    (hNV : ∀ x ∈ (fl4UpdateTimestamp σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1, NoVirtNext y.2) :
    ∀ x ∈ ((fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false) : SMonad Unit Unit) σ).1, VmFin x.2 := by
  intro x hx
  unfold fl4AcceptedIrqBody at hx
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem hx
  have I1 := (fl4UpdateTimestamp_keep (aag := aag) (fun s => SigInv aag S s ∧ NodesIn S s)
    (fun s s' h hk hc hn ha => ⟨h.1.keep hk hc hn ha, by
      unfold NodesIn IrqNtfnIn capsOfState; rw [hk, hn]; exact h.2⟩) σ ⟨hI, hn⟩ _ h1).2
  obtain ⟨F, c⟩ := tsFrame h1
  obtain ⟨⟨c', s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨-, hI2, hn2⟩ := fl4CheckBudget_sig hm I1.1 I1.2 (hB.fck F c) h3
  have I2 : IrqVm S s2 ∧ NoVirtNext s2 := ⟨⟨hV _ h1 _ h3, hI2.qb, hn2⟩, hNV _ h1 _ h3⟩
  unfold fl4MaybeHandleInterrupt at h4
  obtain ⟨⟨o, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨-, ms', hmem, e⟩ := IV.doMachineOp (aag := aag) (P := fun s => s = s2)
    (Q := fun a s => ∃ ms', (a, ms') ∈ (getActiveIRQ false s2.machineState).1 ∧ s = { s2 with machineState := ms' })
    (getActiveIRQ false) (fun ms a ms' h => getActiveIRQ_keep false ms a ms' h)
    (fun a s ms' e h => by subst e; exact ⟨ms', h, rfl⟩) s2 rfl _ h5
  dsimp only at hmem e
  have I3 : IrqVm S s3 := by rw [e]; exact I2.1.keep rfl rfl rfl
  cases o with
  | none =>
    cases pure_mem h6
    exact I3.1
  | some irq =>
    refine fl4HandleInterrupt_vmfin aag irq I3 (fun hm => ?_) x h6
    rw [getActiveIRQ_some hmem] at hm ⊢
    exact I2.2 hm

/-- **`FinVm` at every post-body state of the interrupt entry.** -/
theorem finVm_irqBody (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hsend : aag.maySendIrqs) (limit : Nat) (view : State Unit → Fl4TimerView) {σ : State Unit}
    (hI : SigInv aag S σ) (hn : NodesIn S σ) (hB : BudP aag σ)
    (hV : ∀ x ∈ (fl4UpdateTimestamp σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1, VmFin y.2)
    (hNV : ∀ x ∈ (fl4UpdateTimestamp σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1, NoVirtNext y.2) :
    ∀ x ∈ ((fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false) : SMonad Unit Unit) σ).1, FinVm limit view x.2 :=
  fun x hx => postSchedVm_schedule hm hact hfire limit view
    (interrupt_body_sig hm hsend σ ⟨⟨hI, hn⟩, hB, hNV⟩ x hx).2 (interrupt_body_vmfin aag hm hI hn hB hV hNV x hx)

end

end Fl4ProofsA64.P4
