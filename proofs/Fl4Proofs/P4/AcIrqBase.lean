/-
P4 (DESIGN.md §9), S1, AArch64: **frame facts and the first entry steps.** Under the entry premise
`aag.mayEditReadyQueues` (l4v's `call_kernel_integrity` assumes it too) any change to the ready queues and the release
queue is integrity-neutral (`FrameQ`, `Integrity.of_frameQ`), so queue operations (`tcbSchedAppend`, `tcbReleaseEnqueue`,
`rescheduleRequired`, …) cost nothing at the integrity level.

* `PasRefined.of_frame`: a state change that keeps the heap, CDT, IRQ-node table and ASID table keeps `PasRefined`.
* machine-operation keeps (`MachineKeep`): `getActiveIRQ`, `maskInterrupt`, `ackInterrupt`, `ackDeadlineIRQ`,
  `fl4ReadRawCounter`.
* `fl4UpdateTimestamp` is an `IV` step that keeps `PasRefined`.
No premises beyond the stated `mayEditReadyQueues`.
-/
import Fl4Proofs.P4.AcHoare

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} 
variable {ioAbs : Fl4Spec.IoPort → L}

/-! ### Queue-neutral frames -/

/-- `Frame` without the ready and release queues. -/
structure FrameQ (σ σ' : State Z) : Prop where
  kheap : σ'.kheap = σ.kheap
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irqNode : σ'.interruptIrqNode = σ.interruptIrqNode
  irqState : σ'.interruptStates = σ.interruptStates
  machine : MachineKeep σ.machineState σ'.machineState
  arch : σ'.archState = σ.archState

theorem Frame.toQ {σ σ' : State Z} (h : Frame σ σ') : FrameQ σ σ' :=
  ⟨h.kheap, h.cdt, h.orig, h.irqNode, h.irqState, h.machine, h.arch⟩

theorem FrameQ.refl (σ : State Z) : FrameQ σ σ := Frame.toQ (Frame.refl σ)

theorem Integrity.of_frameQ {aag : PASX L} {σ σ' : State Z} (h : FrameQ σ σ') (hm : aag.mayEditReadyQueues) :
    Integrity aag ioAbs σ σ' where
  obj x := by rw [h.kheap] <;> exact IntegrityObj.refl _ _
  cdt q := Or.inl (by simp [cdtView, h.cdt, h.orig])
  irq i := by rw [h.irqNode, h.irqState] <;> exact IntegrityIrq.refl _ _ _ _
  rq d p := Or.inl hm
  relq := Or.inl hm
  mem x := .orefl (by rw [h.machine.mem])
  dev x := .orefl (by rw [h.machine.dev])
  asids x a := IntegrityAsids.of_eq h.kheap h.arch x a
  hyp x := by
    refine ⟨by rw [h.arch], fun _ => ?_⟩
    have hv : vcpuAt σ' x = vcpuAt σ x := by simp [vcpuAt, h.kheap]
    rw [hv, h.arch, h.machine.vcpu]
    exact ⟨rfl, VcpuRunRel.refl _ _⟩
  fpu x := fun _ => by
    have : tcbOf σ' = tcbOf σ := by funext p; simp [tcbOf, h.kheap]
    simp [fpuOfState, this, h.machine.fpu]

theorem IV.modify_frameQ {aag : PASX L} {P : State Z → Prop} {Qu : Unit → State Z → Prop}
    (hm : aag.mayEditReadyQueues) (f : State Z → State Z) (hF : ∀ s, P s → FrameQ s (f s))
    (hQ : ∀ s, P s → Qu () (f s)) : IV aag P (NonDet.modify f : SMonad Z Unit) Qu :=
  IV.modify f (fun s hs => Integrity.of_frameQ (hF s hs) hm) hQ

/-! ### `PasRefined` across a frame -/

theorem stateObjsToPolicy_of_eq {σ σ' : State Z} (hk : σ'.kheap = σ.kheap) (hc : σ'.cdt = σ.cdt)
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) {x a y}
    (h : StateObjsToPolicy σ' x a y) : StateObjsToPolicy σ x a y := by
  have cs : capsOfState σ' = capsOfState σ := by funext p; simp [capsOfState, hk]
  have ts : tcbStates σ' = tcbStates σ := by funext p; simp [tcbStates, tcbOf, hk]
  have tcbo : tcbOf σ' = tcbOf σ := by funext p; simp [tcbOf, hk]
  cases h with
  | caps _ _ _ _ h1 h2 h3 => exact .caps _ _ _ _ (cs ▸ h1) h2 h3
  | untyped _ _ _ h1 h2 => exact .untyped _ _ _ (cs ▸ h1) h2
  | threadSt _ _ _ _ h1 h2 => exact .threadSt _ _ _ _ (ts ▸ h1) h2
  | bound _ _ _ h1 h2 => exact .bound _ _ _ (tcbo ▸ h1) h2
  | cdt _ _ h1 => exact .cdt _ _ (hc ▸ h1)
  | cdtDel _ _ h1 => exact .cdtDel _ _ (hc ▸ h1)
  | hrefTcb _ _ h1 => exact .hrefTcb _ _ (tcbo ▸ h1)
  | hrefVcpu _ _ h1 => exact .hrefVcpu _ _ (hk ▸ h1)
  | runTcb _ _ h1 => exact .runTcb _ _ (tcbo ▸ h1)
  | runVcpu _ _ h1 => exact .runVcpu _ _ (hk ▸ h1)
  | scTcb _ _ h1 => exact .scTcb _ _ (hk ▸ h1)
  | scYieldFrom _ _ h1 => exact .scYieldFrom _ _ (hk ▸ h1)
  | tcbSc _ _ h1 => exact .tcbSc _ _ (tcbo ▸ h1)
  | ntfnSc _ _ h1 => exact .ntfnSc _ _ (hk ▸ h1)
  | replyTcb _ _ h1 => exact .replyTcb _ _ (hk ▸ h1)
  | replyCapTcb _ _ _ _ h1 => exact .replyCapTcb _ _ _ _ (by simpa [cs, hk] using h1)
  | scReply _ _ h1 => exact .scReply _ _ (hk ▸ h1)
  | vref _ _ _ h1 => exact .vref_of_keep (VsKeepA.of_heap hk ha) h1

theorem PasRefined.of_frame {aag : PASX L} {σ σ' : State Z} (hp : PasRefined aag ioAbs σ) (hk : σ'.kheap = σ.kheap)
    (hc : σ'.cdt = σ.cdt) (hi : σ'.interruptIrqNode = σ.interruptIrqNode)
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) : PasRefined aag ioAbs σ' where
  wf := hp.wf
  replyCapLabel := fun sl r rr h => hp.replyCapLabel sl r rr (by simpa [capsOfState, hk] using h)
  replyGrantLabel := fun sl r rr h hg => hp.replyGrantLabel sl r rr (by simpa [capsOfState, hk] using h) hg
  recvReplyLabel := fun t x ep r pl h => hp.recvReplyLabel t x ep r pl (hk ▸ h)
  irqMap := fun i => by rw [hi]; exact hp.irqMap i
  domMap := fun p t h => hp.domMap p t (hk ▸ h)
  objs := fun x a y h => hp.objs x a y (stateObjsToPolicy_of_eq hk hc ha h)
  asids := fun l a l' h => hp.asids l a l' (by
    cases h with
    | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by simpa [capsOfState, hk] using h1) h2
    | pool asid pp h1 h2 => exact .pool asid pp (by simpa [ha] using h1) h2
    | lookup asid pp root h1 h2 => exact .lookup_of_keep (VsKeepA.of_heap hk ha) h1 h2)
  irqs := fun l a l' h => hp.irqs l a l' (by
    cases h with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by simpa [capsOfState, hk] using h1) h2)

/-! ### Machine operations keep the integrity-visible machine state -/

theorem maskInterrupt_keep (m : Bool) (irq : Irq) (ms : MachineState) {a ms'}
    (h : (a, ms') ∈ (maskInterrupt m irq ms).1) : MachineKeep ms ms' := by
  simp only [maskInterrupt, NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem ackInterrupt_keep (irq : Irq) (ms : MachineState) {a ms'} (h : (a, ms') ∈ (ackInterrupt irq ms).1) :
    MachineKeep ms ms' := by
  simp only [ackInterrupt, Pure.pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact MachineKeep.refl _

theorem ackDeadlineIRQ_keep (ms : MachineState) {a ms'} (h : (a, ms') ∈ (ackDeadlineIRQ ms).1) :
    MachineKeep ms ms' := ackInterrupt_keep _ ms h

theorem fl4ReadRawCounter_keep (ms : MachineState) {a ms'} (h : (a, ms') ∈ (fl4ReadRawCounter ms).1) :
    MachineKeep ms ms' := by
  simp only [fl4ReadRawCounter, Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### The timestamp -/

theorem fl4TimestampState_frame (now : Ticks) (σ : State Z) : Frame σ (fl4TimestampState now σ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩

/-- `fl4UpdateTimestamp` is integrity-neutral and keeps `PasRefined`. -/
theorem fl4UpdateTimestamp_iv (aag : PASX L) :
    IV aag (PasRefined aag ioAbs) (fl4UpdateTimestamp : SMonad Z Unit) (fun _ s => PasRefined aag ioAbs s) := by
  unfold fl4UpdateTimestamp
  refine IV.bind (Q' := fun _ s => PasRefined aag ioAbs s) ?_ fun now => ?_
  · refine IV.doMachineOp _ (fun ms a ms' h => fl4ReadRawCounter_keep ms h) ?_
    intro a s ms' hs _
    exact PasRefined.of_frame hs rfl rfl rfl rfl
  · refine IV.modify_frame _ (fun s _ => fl4TimestampState_frame now s) fun s hs => ?_
    exact PasRefined.of_frame hs rfl rfl rfl rfl

end

end Fl4Proofs.P4
