/-
P3 (aarch64, A64-P3 Stage-3 integration, asmsig item 2): **the pending interrupt at a preemption point**
(`take_ofA`), the `take` of `afterPreemptA` proved from the interrupt entry's premises.

* `JStage3A.ownerA`: at the record, a thread bound to the current SC is outside the release queue while time is
  consumed (`BodyOKA.owner`): the SC's forward link `scBoundA` and the record's `ZeroConsA`. No frame of the interrupt
  service is needed: the record at the service's successor carries both.
* `BodyOKA.msA`: `BodyOKA` across a machine-state step that keeps the clock.
* `PollAgreeA`: [P] the poll.
* `take_ofA`: `mcs_preemption_point`'s successor, `take_pending_irq`, `check_interrupt`: `pendingIrq_refinesA` with
  `JStage3A.handleInterruptA` at the polled state; the post is `A64RelS3`.

Named premises (the interrupt entry's set `interrupt_serviceA`, same definitions and tags):
* [P] `PollAgreeA` (the poll agreement of `pendingIrq_refinesA`: the polled spec state differs from the previous one by
  a machine state with the same memory and clock, and the arch relation survives `take_pending_irq`; after
  fl4-kernel#154 the poll leaves the EL2 VGIC maintenance and virtual-timer PPIs pending at a preemption point, like
  REMOTE_CALL, so it never returns a reserved line: `PollAgreeA` carries this as its last clause, which gives
  `IrqLineA.reserved` on this path ([P]; the interrupt entry keeps `reserved` as [S]));
* [P] `IrqArchA ar AR (fun _ _ => True)` (mask / ack keep `AR` and are total), [P] `hMax`, [P] `ArchTotal`, `ArchPlat`
  (with `nA = hPl.ipa`), `hmb`, `hmax`, `htu`; `hCs`; [S] `numNodes = 1`;
* `line`: `IrqLineBaseA` at the polled line: [P] `num`; [J] `active`; [S] `noResched` (`reserved` comes from `PollAgreeA`, [P]).

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryIrqA
import Fl4ProofsA64.P3.Stage3DispBaseA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64 Fl4Spec Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`BodyOKA.owner` from the record**: a thread bound to the current SC is outside the release queue while time is
consumed (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.ownerA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (y : SchedContext) (k : Nat) (hk : σ.kheap σ.curSc = some (.schedContext y k)) (hc : σ.consumedTime ≠ 0)
    (o : ObjRef) (ho : y.scTcb = some o) : o ∉ σ.releaseQueue := by
  have e : σ.curSc = scRenA m (L.cscW s) := J.sr.toSchedSRN.currentScA
  obtain ⟨x, hx, hxs⟩ := J.scBoundA J.sr.cscC (y := y) (k := k) (o := o) (by rw [e] at hk; exact hk) ho
  exact fun hr => hc (J.sinv.zc o x hx (by rw [e]; exact hxs) hr)

end

/-- `BodyOKA` across a machine-state step that keeps the clock. -/
theorem Sched.BodyOKA.msA {σ : State Unit} {m : McState} (B : BodyOKA σ m) {ms : MachineState}
    (h : ms.lastMachineTime = σ.machineState.lastMachineTime) : BodyOKA { σ with machineState := ms } m :=
  ⟨⟨by unfold ValidMachineTimeA; show σ.curTime ≤ ms.lastMachineTime; rw [h]; exact B.validTime, B.budget,
    B.ctAct⟩, B.sw, B.scNotIdle, B.owner⟩

/-- [P] **The interrupt-controller facts the preempted exit and the interrupt entry share** (A64 P4 irqtop): `mask_irq` /
`ack_irq` keep the root relation and step the (trivial) machine relation as the spec's mask / ack (`IrqArchA` at
`MR := True`), and the platform's `maxIRQ` is 5375. One record, passed once: `HPreEnvA.irq` (the preemption poll's
`take_ofA`, `afterPreemptA`) and the interrupt top (`P3/Stage3KEntryIrqTopA`) both take it. -/
structure IrqEnvA {A : Type} (ar : machine.Arch A) (AR : A → HwRootA → Prop) : Prop where
  K : IrqArchA ar AR (fun _ _ => True)
  hMax : kernelConfig.maxIRQ = 5375

/-- [P] **The poll** (module docstring): `take_pending_irq` observes the spec's poll, whose successor changes the
machine state only, keeping memory and clock, and the arch relation survives. -/
def PollAgreeA {A : Type} (ar : machine.Arch A) (AR : A → HwRootA → Prop)
    (poll : SMonad Unit (Option Word)) : Prop :=
  ∀ (a : A) (c : HwRootA) (τ : State Unit), AR a c →
    ar.take_pending_irq a ⦃ r => ∃ τ', (if r.1 = syscall.NO_IRQ then none else some r.1.bv, τ') ∈ (poll τ).1 ∧
      (∃ ms : MachineState, τ' = { τ with machineState := ms } ∧
        ms.underlyingMemory = τ.machineState.underlyingMemory ∧
        ms.lastMachineTime = τ.machineState.lastMachineTime) ∧ AR r.2 c ∧
      (r.1 ≠ syscall.NO_IRQ → r.1.val < 5376 →
        (BitVec.ofNat 13 r.1.val : Irq) ≠ irqVGICMaintenance ∧ irqVppiEventIndex (BitVec.ofNat 13 r.1.val) = none) ⦄

/-- The accepted line without `reserved`: on the preemption path `reserved` comes from `PollAgreeA` ([P], #154). -/
structure IrqLineBaseA {S : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) (irq : U64) : Prop where
  num : irq.val < 8192
  active : irq.val < 5376 → L.mem s (irqWordA (L.ksb s) irq) ≠ 0#u64
  noResched : irq.val < 5376 → L.mem s (irqWordA (L.ksb s) irq) = 3#u64 → layout.irq.id irq ≠ ok 1#u64

theorem IrqLineBaseA.toLine {S : Type} {st : machine.Store S} [L : LawfulStore st] {s : S} {irq : U64}
    (B : IrqLineBaseA st s irq)
    (hres : irq.val < 5376 → (BitVec.ofNat 13 irq.val : Irq) ≠ irqVGICMaintenance ∧
      irqVppiEventIndex (BitVec.ofNat 13 irq.val) = none) : IrqLineA st s irq :=
  ⟨B.num, B.active, B.noResched, fun h _ _ => hres h⟩

/-- The spec's service of a polled line: `handle_interrupt` at its 13-bit number. -/
def preemptServiceA (w : Word) : SMonad Unit Unit := handleInterrupt (Z := Unit) (BitVec.ofNat 13 w.toNat)

set_option maxHeartbeats 2000000 in
/-- **The pending interrupt after `mcs_preemption_point`** (module docstring): `afterPreemptA`'s `take`, with
`pending := pendingIrqA poll preemptServiceA`. -/
theorem take_ofA {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
    {AR : A → HwRootA → Prop} {nA : U64} {Cs : Set U64} {m : McState} {s : S} {a : A}
    {poll : SMonad Unit (Option Word)}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa) (K : IrqArchA ar AR (fun _ _ => True))
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hMax : kernelConfig.maxIRQ = 5375)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hpoll : PollAgreeA ar AR poll)
    (line : ∀ (r : S × A) (τ : State Unit) (irq : U64) (a' : A) (τ' : State Unit),
      syscall.mcs_preemption_point st ar s a = ok r →
      A64RelS3 st AR ar nA fl4A64Platform.numNodes Cs r.1 r.2 τ m →
      ar.take_pending_irq r.2 = ok (irq, a') → irq ≠ syscall.NO_IRQ → (some irq.bv, τ') ∈ (poll τ).1 →
      IrqLineBaseA st r.1 irq) :
    ∀ r τ, syscall.mcs_preemption_point st ar s a = ok r →
      A64RelS3 st AR ar nA fl4A64Platform.numNodes Cs r.1 r.2 τ m →
      (do let (irq, a') ← ar.take_pending_irq r.2
          syscall.check_interrupt st ar r.1 a' irq) ⦃ out =>
        StepPostA (fun s' a' υ => A64RelS3 st AR ar nA fl4A64Platform.numNodes Cs s' a' υ m)
          (pendingIrqA poll preemptServiceA) τ out ⦄ := by
  subst hnA
  intro r τ hr R
  refine pendingIrq_refinesA (Rel := fun s' a' υ => A64RelS3 st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' υ m)
    ?take ?handle
  case take =>
    obtain ⟨m', hg, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, eCs, J, B⟩ := R
    refine WP.spec_mono (hpoll r.2 Z.hw τ J.j.1.ar) ?_
    rintro r' ⟨τ', mem, ⟨ms, rfl, hm, hl⟩, har, -⟩
    exact ⟨_, mem, m', hg, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, eCs,
      J.of_machA har ms hm, B.msA hl⟩
  case handle =>
    intro irq a' τ' e1 hne mem R'
    obtain ⟨m', hg, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, eCs, J, B⟩ := R'
    have hres : irq.val < 5376 → (BitVec.ofNat 13 irq.val : Irq) ≠ irqVGICMaintenance ∧
        irqVppiEventIndex (BitVec.ofNat 13 irq.val) = none := by
      obtain ⟨m0, hg0, Z0, H0, OS0, U0, Ac0, Pp0, Tb0, Lv0, ia0, ie0, N0, E0, Rp0, Bf0, stack0, κ0, eCs0, J0, B0⟩ := R
      have hq := hpoll r.2 Z0.hw τ J0.j.1.ar
      rw [e1, WP.spec_ok] at hq
      exact hq.choose_spec.2.2.2 hne
    have Ln : IrqLineA st r.1 irq := (line r τ irq a' τ' hr R e1 hne mem).toLine hres
    have J' := J.arSwapA (AR' := withMRA AR (fun _ _ => True) τ'.machineState) ⟨J.j.1.ar, trivial⟩
    refine WP.spec_mono (J'.handleInterruptA hA hPl K (eCs ▸ hCs) h1 hMax hmb hmax htu irq Ln) ?_
    rintro r' ⟨σ'', mem2, ⟨Q, Rl, co, cs, J1⟩, sw, bd, hcs⟩
    have B' : BodyOKA σ'' m' :=
      ⟨bd B.toBodyExitA, sw B.sw, fun h => by rw [hcs] at h ⊢; exact B.scNotIdle h,
        fun y k hk _ _ hc o ho => J1.ownerA y k hk hc o ho⟩
    exact ⟨σ'', mem2, m', hg, { Z with Q := Q, R := Rl, curOf := co, curScOf := cs }, H, OS, U, Ac, Pp, Tb, Lv, ia, ie,
      N, E, Rp, Bf, stack, κ, eCs, J1.arSwapA (AR' := AR) J1.j.1.ar.1, B'⟩

end

end Fl4ProofsA64.P3
