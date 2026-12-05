/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **interrupt service at the record**, the `handle`
hypothesis of the interrupt entry arm (`interrupt.handle_interrupt` against l4v's `handleInterrupt`), and the budget
entry facts at the next entry from the previous exit.

* `JStage3A.irqP1A`: A64 P1's walk bundle across the whole `handle_interrupt` (`handle_interrupt.sw`).
* `JStage3A.irqSignalQuietA`: `send_signal` on a record notification, the arms that wake no thread.
* `JStage3A.handleInterruptA`: every arm of `handle_interrupt` at the record, with `SwA` / `BodyExitA` kept (what
  `syscall.finish` takes): a number above `MAX` (mask, ack); a signal line (`send_signal` through the handler cap, mask,
  ack); a timer line (`REPROGRAM`, `ARMED`; the fires loop runs in `finish`); a reserved line and a remote-call IPI
  (ack).
* `interrupt_serviceA`: the interrupt entry arm (`P3/OuterEntryA.interruptEntry_refinesA`) with that service.
* `ChargeEntryA.ofExitA` / `.ofSchedExitA`: the budget entry facts of the next entry (an idle current thread included)
  from the exit's record, its `resume` action and its current-SC binding `HcA`; the two are what `fl4Schedule` and the
  activation leave.

The arch-to-spec machine relation stays outside the record (`P3/MachKeepA`): the record is at
`withMRA AR0 MR σ.machineState`, before and after.

Named premises:
* [P] `IrqArchA`: `mask_irq` / `ack_irq` keep `AR0` and step `MR` as the spec's mask / ack. Its `signalMask` is the
  GICv3 case of a signal line: FL4 masks the line, l4v's `arch_mask_irq_signal` leaves it (the active interrupt is not
  redelivered before its deactivation), so `MR` must allow a line masked by hardware only.
* [P] `hMax` (`maxIRQ = 5375`), [P] `ArchTotal`, `ArchPlat`, `hmb`, `hmax`, `htu`; `hCs`.
* `IrqLineA`: [P] `num` (13-bit numbers); [J] `active` (the accepted line is not inactive: l4v fails there); [S]
  `noResched` (no reschedule IPI on one core), `reserved` (VGIC maintenance and the virtual timer arrive at their own
  entries, S4).
* [J] `IrqSignalHypA` (Lift 2a): the record-level `send_signal` on the handler's notification when it is idle and its
  bound thread runs a guest (the other waking arms are `JStage3A.sigWakeA`; [S] `numNodes = 1`).

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryP1A
import Fl4ProofsA64.P3.Stage3KEntryTimerIrqA
import Fl4ProofsA64.P3.Stage3KEntryBudgetA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3SigWakeAnyA
import Fl4ProofsA64.P3.Stage3LiftMachA
import Fl4ProofsA64.P3.Stage3KEntryFinishA
import Fl4ProofsA64.P3.IrqInvokeSlotsA
import Fl4ProofsA64.P3.IrqInvokePerformA
import Fl4ProofsA64.P1.S1aCIrq
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- [P] **The interrupt controller operations** `handle_interrupt` uses (module docstring). -/
structure IrqArchA {A : Type} (ar : machine.Arch A) (AR0 : A → HwRootA → Prop) (MR : A → MachineState → Prop) :
    Prop where
  maskKeep : ∀ a h irq b, AR0 a h → ar.mask_irq a irq b ⦃ a' => AR0 a' h ⦄
  ackKeep : ∀ a h irq, AR0 a h → ar.ack_irq a irq ⦃ a' => AR0 a' h ⦄
  mask : ∀ a ms (irq : U64) b, MR a ms → irq.val < 8192 →
    ar.mask_irq a irq b ⦃ a' => ∃ ms', ((), ms') ∈ (maskInterrupt b (BitVec.ofNat 13 irq.val) ms).1 ∧ MR a' ms' ⦄
  ack : ∀ a ms irq, MR a ms → ar.ack_irq a irq ⦃ a' => MR a' ms ⦄
  signalMask : config_ARM_GIC_V3 = true → ∀ a ms (irq : U64), MR a ms → irq.val < 5376 →
    ar.mask_irq a irq true ⦃ a' => MR a' ms ⦄

/-- **The accepted line** (module docstring), at the state `handle_interrupt` runs in. -/
structure IrqLineA {S : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) (irq : U64) : Prop where
  num : irq.val < 8192
  active : irq.val < 5376 → L.mem s (irqWordA (L.ksb s) irq) ≠ 0#u64
  noResched : irq.val < 5376 → L.mem s (irqWordA (L.ksb s) irq) = 3#u64 → layout.irq.id irq ≠ ok 1#u64
  reserved : irq.val < 5376 → L.mem s (irqWordA (L.ksb s) irq) ≠ 1#u64 →
    L.mem s (irqWordA (L.ksb s) irq) ≠ 2#u64 →
    (BitVec.ofNat 13 irq.val : Irq) ≠ irqVGICMaintenance ∧ irqVppiEventIndex (BitVec.ofNat 13 irq.val) = none

/-- [J] (Lift 2a) **The signal arm on a bound thread running a guest, at the record** (module docstring). -/
def IrqSignalHypA {S A : Type} (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR0 : A → HwRootA → Prop) (MR : A → MachineState → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (nA : U64) (m : McState) (s : S) (a : A) (σ : State Unit) : Prop :=
  ∀ (p badge : U64) (x : Notification), p ∈ N → σ.kheap (specPtr p) = some (.notification x) → ¬ QuietSigA σ x →
    VmSigA σ x →
    notification.send_signal st ar s a p badge ⦃ r =>
      ∃ σ', sendSignal (Z := Unit) (specPtr p) badge.bv σ = ({((), σ')}, False) ∧
        (SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 →
          BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 →
          JStage3QA st ar (withMRA AR0 MR σ'.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes nA m r.1 r.2 σ') ⦄

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR0 : A → HwRootA → Prop} {MR : A → MachineState → Prop} {Z : XSetsA} {H : Heap}
  {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {nA : U64} {s s1 : S}
  {a a1 : A} {σ σ1 : State Unit} {m : McState}

/-- **A64 P1's invariants after `handle_interrupt` at the record** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.irqP1A (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m) (hc0 : 0#u64 ∈ Z.Cs) (irq : U64) :
    interrupt.handle_interrupt st ar s a irq ⦃ r => SysL st H Z.Cs OS ia ie r.1 ∧ SymL st H Z.Cs r.1 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ⦄ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have rv : RunVcpuInv st H.tcbs s := by rw [J.tcbs]; exact J.runVcpu
  refine WP.spec_mono (interrupt.handle_interrupt.sw (Vc := Z.V) (ia := ia) (ie := ie) (Ac := Ac) hA a irq I
    J.sys.sysl J.symL J.blkA J.ko J.irqPlaceA rv) ?_
  rintro ⟨s', a'⟩ W'
  simp only [WP.uncurry'_pair] at W' ⊢
  exact ⟨W'.1.sys, W'.1.sym, BlkOK.bxi W'.1.blk⟩

/-- **`send_signal` on a record notification, waking no thread** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.irqSignalQuietA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : QuietSigA σ x) (badge : U64) :
    notification.send_signal st ar s a p badge ⦃ r => r.2 = a ∧ ∃ x',
      sendSignal (Z := Unit) (specPtr p) badge.bv σ = ({((), updK σ (specPtr p) (.notification x'))}, False) ∧
      (SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 →
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.1 a (updK σ (specPtr p) (.notification x')) m) ⦄ := by
  have P := J.iplaced
  have pH : H p = some .ntfn := J.utIpc.ntfn p hp
  have rv1 : RunVcpuInv st H.tcbs s := J.tcbs ▸ J.runVcpu
  have rvi := Fl4ProofsA64.P1.notification.send_signal.rvi (ar := ar) hA s a p badge (BXI.blk J.sys.ent.bxi)
    (show p ∈ H.ntfns from pH) pH rv1
  have body := send_signal_quietA (st := st) (ar := ar) P.n s a σ J.ntfn hp hk hq badge
  refine WP.spec_mono (WP.spec_and body rvi) ?_
  rintro ⟨s', a'⟩ ⟨⟨ha, b, hs, R', w⟩, rv'⟩
  simp only [WP.uncurry'_pair] at ha R' w rv' ⊢
  subst ha
  refine ⟨rfl, quietNtfnA x b, hs, fun sysl symL bxi => ?_⟩
  have wN : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    w.mono fun c h => Or.inr (Or.inl ⟨p, hp, h.1, by unfold NObjW at h; omega⟩)
  have nq : ∀ q, x.ntfnObj ≠ .waitingNtfn q := fun q e => by
    rcases hq with ⟨h, -⟩ | ⟨_, h⟩ <;> rw [e] at h <;> cases h
  exact J.of_ntfnQuietA hc hmb hmax htu hp hk nq b w R' bxi (J.tcbs ▸ rv') sysl symL
    (J.sys.ent.user.ksb w.1) (J.j57_stepNWA wN _).2

/-- The spec state at another machine state: what `finish` takes besides the record is kept when the clock is. -/
private theorem bodyMsA {ms : MachineState} (h : ms.lastMachineTime = σ.machineState.lastMachineTime)
    (B : BodyExitA σ) : BodyExitA { σ with machineState := ms } :=
  ⟨by unfold ValidMachineTimeA; show σ.curTime ≤ ms.lastMachineTime; rw [h]; exact B.validTime, B.budget, B.ctAct⟩

/-- **The record across a machine-state step**, with the machine relation at the new state. -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.irqMsA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {a' : A} (ms : MachineState) (hm : ms.underlyingMemory = σ.machineState.underlyingMemory)
    (har : AR0 a' Z.hw) (hmr : MR a' ms) :
    JStage3A st (withMRA AR0 MR ms) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a' { σ with machineState := ms } m :=
  ((J.arSwapA (AR' := fun _ _ => True) trivial).of_machA (a2 := a') trivial ms hm).arSwapA
    (AR' := withMRA AR0 MR ms) ⟨har, hmr⟩

private theorem maskStepA {irq : Irq} {b : Bool} {ms ms' : MachineState}
    (h : ((), ms') ∈ (maskInterrupt b irq ms).1) :
    ms'.underlyingMemory = ms.underlyingMemory ∧ ms'.lastMachineTime = ms.lastMachineTime := by
  unfold maskInterrupt at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem ackSpecA (irq : Irq) (σ : State Unit) :
    ((), σ) ∈ (doMachineOp (Z := Unit) (ackInterrupt irq) σ).1 :=
  irqMachine_memA _ σ (ms' := σ.machineState) rfl

/-- **`ack_irq` at the record**: the spec's ack changes nothing. -/
private theorem ackRecA (K : IrqArchA ar AR0 MR)
    (J : JStage3A st (withMRA AR0 MR σ.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m) (irq : U64) :
    ∃ a', ar.ack_irq a irq = ok a' ∧
      JStage3A st (withMRA AR0 MR σ.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s a' σ m := by
  have har : withMRA AR0 MR σ.machineState a Z.hw := J.j.1.ar
  obtain ⟨a1, e1, p1⟩ := spec_existsA (K.ackKeep a _ irq har.1)
  obtain ⟨a2, e2, p2⟩ := spec_existsA (K.ack a _ irq har.2)
  have : a2 = a1 := by rw [e1] at e2; exact (ok_inj_ff e2).symm
  subst this
  have J' := J.irqMsA σ.machineState rfl p1 p2
  exact ⟨a2, e1, J'⟩

/-- **`mask_irq … true` then `ack_irq`** against the spec's mask and ack. -/
private theorem maskAckRecA (K : IrqArchA ar AR0 MR)
    (J : JStage3A st (withMRA AR0 MR σ.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m) (irq : U64) (hi : irq.val < 8192) :
    ∃ a1 a2 ms, ar.mask_irq a irq true = ok a1 ∧ ar.ack_irq a1 irq = ok a2 ∧
      ((), ms) ∈ (maskInterrupt true (BitVec.ofNat 13 irq.val) σ.machineState).1 ∧
      ms.lastMachineTime = σ.machineState.lastMachineTime ∧
      JStage3A st (withMRA AR0 MR ms) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s a2 { σ with machineState := ms } m := by
  have har : withMRA AR0 MR σ.machineState a Z.hw := J.j.1.ar
  obtain ⟨a1, e1, p1⟩ := spec_existsA (K.maskKeep a _ irq true har.1)
  obtain ⟨a1', e1', ms, hstep, hmr⟩ := spec_existsA (K.mask a _ irq true har.2 hi)
  have : a1' = a1 := by rw [e1] at e1'; exact (ok_inj_ff e1').symm
  subst this
  have J1 := J.irqMsA ms (maskStepA hstep).1 p1 hmr
  obtain ⟨a2, e2, J2⟩ := ackRecA (σ := { σ with machineState := ms }) K J1 irq
  exact ⟨a1', a2, ms, e1, e2, hstep, (maskStepA hstep).2, J2⟩

/-- **The tail of a signal line**: FL4's mask and ack against `arch_mask_irq_signal` and the ack. -/
private theorem signalTailA (K : IrqArchA ar AR0 MR)
    (J : JStage3A st (withMRA AR0 MR σ.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m) (irq : U64) (hi : irq.val < 5376) :
    ∃ a1 a2 σ2, ar.mask_irq a irq true = ok a1 ∧ ar.ack_irq a1 irq = ok a2 ∧
      ((), σ2) ∈ ((archMaskIrqSignal (Z := Unit) (BitVec.ofNat 13 irq.val) >>= fun _ =>
        doMachineOp (ackInterrupt (BitVec.ofNat 13 irq.val))) σ).1 ∧
      (SwA σ → SwA σ2) ∧ (BodyExitA σ → BodyExitA σ2) ∧
      JStage3A st (withMRA AR0 MR σ2.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s a2 σ2 m := by
  have har : withMRA AR0 MR σ.machineState a Z.hw := J.j.1.ar
  by_cases v3 : config_ARM_GIC_V3 = true
  · obtain ⟨a1, e1, p1⟩ := spec_existsA (K.maskKeep a _ irq true har.1)
    obtain ⟨a1', e1', p2⟩ := spec_existsA (K.signalMask v3 a _ irq har.2 hi)
    have : a1' = a1 := by rw [e1] at e1'; exact (ok_inj_ff e1').symm
    subst this
    have J1 := J.irqMsA σ.machineState rfl p1 p2
    obtain ⟨a2, e2, J2⟩ := ackRecA (σ := σ) K J1 irq
    refine ⟨a1', a2, σ, e1, e2, ?_, id, id, J2⟩
    refine mem_bind_ndD (x := ((), σ)) ?_ (ackSpecA _ σ)
    unfold archMaskIrqSignal
    simp only [v3, not_true_eq_false]
    exact rfl
  · obtain ⟨a1, a2, ms, e1, e2, hstep, ht, J2⟩ := maskAckRecA K J irq (by omega)
    refine ⟨a1, a2, { σ with machineState := ms }, e1, e2, ?_, id, bodyMsA ht, J2⟩
    refine mem_bind_ndD (x := ((), { σ with machineState := ms })) ?_ (ackSpecA _ _)
    unfold archMaskIrqSignal
    simp only [v3, not_false_eq_true]
    exact irqMachine_memA _ σ hstep

set_option maxHeartbeats 2000000 in
/-- **Interrupt service at the record** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.handleInterruptA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : IrqArchA ar AR0 MR)
    (J : JStage3A st (withMRA AR0 MR σ.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hMax : kernelConfig.maxIRQ = 5375)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (irq : U64) (Ln : IrqLineA st s irq)
    (hSig : IrqSignalHypA st ar AR0 MR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ) :
    interrupt.handle_interrupt st ar s a irq ⦃ r => ∃ σ',
      ((), σ') ∈ (handleInterrupt (Z := Unit) (BitVec.ofNat 13 irq.val) σ).1 ∧
      JStage3QA st ar (withMRA AR0 MR σ'.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes hPl.ipa m r.1 r.2 σ' ∧
      (SwA σ → SwA σ') ∧ (BodyExitA σ → BodyExitA σ') ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have hc0 : 0#u64 ∈ Z.Cs := by
    obtain ⟨c, hc, e⟩ := J.coresAll 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hcore)
    have : c = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
    exact this ▸ hc
  obtain ⟨r0, er, P1⟩ := spec_existsA (J.irqP1A hA hPl hc0 irq)
  rw [er, WP.spec_ok]
  obtain ⟨mx, emx, vmx⟩ := spec_existsA Fl4ProofsA64.P0.Consts.layout.irq.MAX.spec
  have vmx' : mx.val = 5375 := by rw [vmx]; rfl
  have specMax : ((BitVec.ofNat 13 irq.val : Irq) > maxIRQ) ↔ 5375 < irq.val := by
    unfold maxIRQ
    rw [hMax, gt_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show irq.val < 2 ^ 13 from Ln.num)]
  have run := er
  unfold interrupt.handle_interrupt at run
  rw [emx, bind_ok] at run
  by_cases big : irq > mx
  · -- a number above `MAX`
    have hb : 5375 < irq.val := by have : mx.val < irq.val := big; omega
    rw [if_pos big] at run
    obtain ⟨a1, a2, ms, e1, e2, hstep, ht, J2⟩ := maskAckRecA K J irq Ln.num
    rw [e1, bind_ok, e2, bind_ok] at run
    obtain rfl := ok_inj_ff run
    refine ⟨{ σ with machineState := ms }, ?_, J2.toQA, id, bodyMsA ht⟩
    unfold handleInterrupt
    split
    · exact irqMachine_memA _ σ (mem_bind_ndD (x := ((), ms)) hstep rfl)
    · rename_i h
      exact absurd (specMax.2 hb) h
  rw [if_neg big] at run
  have hi : irq.val < 5376 := by
    have : ¬ mx.val < irq.val := big
    omega
  have ns : ¬ (BitVec.ofNat 13 irq.val : Irq) > maxIRQ := fun h => by have := specMax.1 h; omega
  set w := L.mem s (irqWordA (L.ksb s) irq) with hw
  have eSt : interrupt.irq_state st s irq = ok w := by
    have const : layout.ks.IRQ_STATE = ok 224#u64 :=
      eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.ks.IRQ_STATE.spec
    have off : interrupt.state_off irq = ok (irqOffA irq) := by
      unfold interrupt.state_off irqOffA
      simp only [lift, bind_ok, const]
    unfold interrupt.irq_state
    rw [off, bind_ok, eq_of_spec_fd (obj.ks_get.spec (L := L) s _)]
    rfl
  have sSt : σ.interruptStates (BitVec.ofNat 13 irq.val) = irqStOfA w := J.j.1.irq.st irq hi
  have enter : ∀ x, irqStOfA w = x →
      (x, σ) ∈ (getIrqState (Z := Unit) (BitVec.ofNat 13 irq.val) σ).1 := fun x h => by
    rw [← h, ← sSt]; exact rfl
  rw [eSt, bind_ok] at run
  have c1 : interrupt.IRQ_SIGNAL = 1#u64 := by rw [interrupt.IRQ_SIGNAL]
  have c2 : interrupt.IRQ_TIMER = 2#u64 := by rw [interrupt.IRQ_TIMER]
  have c3 : interrupt.IRQ_IPI = 3#u64 := by rw [interrupt.IRQ_IPI]
  have c0 : interrupt.IRQ_INACTIVE = 0#u64 := by rw [interrupt.IRQ_INACTIVE]
  rw [c1, c2, c3, c0] at run
  by_cases w1 : w = 1#u64
  · -- a signal line
    rw [if_pos w1] at run
    have est : irqStOfA w = .irqSignal := by rw [w1]; simp [irqStOfA]
    obtain ⟨hAbs, eAddr, eSlot⟩ := irqSlot_relatedA (st := st) J.j.1.irq J.j.1.place hi
    obtain ⟨ac, hg, hace⟩ := getCapOne_eqA (st := st) J.j.1.st hAbs
    rw [eAddr] at hace
    have hxO : irqSlotA (L.ksb s) irq ∈ OS := J.irqOK.1 irq hi
    rw [eSlot, bind_ok, capA_eq, bind_ok] at run
    -- from the slot's cap to the tail
    have pre : ∀ (σ1 σ2 : State Unit),
        ((), σ1) ∈ (NonDet.when (isNtfnCap ac ∧ AllowSend ∈ capRights ac)
          (sendSignal (Z := Unit) (objRefOf ac) (capEpBadge ac)) σ).1 →
        ((), σ2) ∈ ((archMaskIrqSignal (Z := Unit) (BitVec.ofNat 13 irq.val) >>= fun _ =>
          doMachineOp (ackInterrupt (BitVec.ofNat 13 irq.val))) σ1).1 →
        ((), σ2) ∈ (handleInterrupt (Z := Unit) (BitVec.ofNat 13 irq.val) σ).1 := fun σ1 σ2 h1 h2 => by
      unfold handleInterrupt
      split
      · rename_i g
        exact absurd g ns
      refine mem_bind_ndD (x := (IrqState.irqSignal, σ)) (enter _ est) ?_
      dsimp only
      refine mem_bind_ndD (x := ((σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []), σ)) rfl ?_
      refine mem_bind_ndD (x := (ac, σ)) (by rw [hg]; exact rfl) ?_
      exact mem_bind_ndD (x := ((), σ1)) h1 h2
    have quiet : ¬ (isNtfnCap ac ∧ AllowSend ∈ capRights ac) →
        (do let (s1, a1) ← (do
              let a3 ← ar.mask_irq a irq true
              ok (s, a3))
            let a2 ← ar.ack_irq a1 irq
            ok (s1, a2)) = ok r0 →
        ∃ σ', ((), σ') ∈ (handleInterrupt (Z := Unit) (BitVec.ofNat 13 irq.val) σ).1 ∧
          JStage3QA st ar (withMRA AR0 MR σ'.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes hPl.ipa m r0.1 r0.2 σ' ∧
          (SwA σ → SwA σ') ∧ (BodyExitA σ → BodyExitA σ') := fun nc run => by
      obtain ⟨a1, a2, σ2, e1, e2, mem, sw, bd, J2⟩ := signalTailA K J irq hi
      simp only [e1, bind_ok, bind_tc_ok, uncurry_apply_pair, e2] at run
      obtain rfl := ok_inj_ff run
      refine ⟨σ2, pre σ σ2 ?_ mem, J2.toQA, sw, bd⟩
      unfold NonDet.when
      rw [if_neg nc]
      exact rfl
    have notN : (∀ p b0 b1 b2, capA st s (irqSlotA (L.ksb s) irq) ≠ .Notification p b0 b1 b2) →
        ¬ (isNtfnCap ac ∧ AllowSend ∈ capRights ac) := fun h hc => by
      rcases hace.eq_or_pt with e | ⟨_, _, _, e⟩
      · rw [e] at hc
        revert h hc
        generalize capA st s (irqSlotA (L.ksb s) irq) = c
        intro h hc
        cases c with
        | Notification p b0 b1 b2 => exact h p b0 b1 b2 rfl
        | _ => exact absurd hc.1 (by simp [absCapA, isNtfnCap])
      · rw [e] at hc
        exact absurd hc.1 (by simp [isNtfnCap])
    generalize hcap : capA st s (irqSlotA (L.ksb s) irq) = c at run
    cases c with
    | Notification p badge b x =>
      have eac : ac = .notificationCap (specPtr p) badge.bv (rightsOfA b x false false) := by
        rw [hcap] at hace
        exact (show absCapA (.Notification p badge b x) = ac from hace).symm
      have send : (AllowSend ∈ capRights ac) ↔ b = true := by
        rw [eac]; simp [capRights, rightsOfA, AllowSend]
      cases b with
      | false =>
        refine quiet (fun h => by have := send.1 h.2; cases this) ?_
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        try dsimp only at run
        simp only [bind_assoc_eq, bind_ok, bind_tc_ok, uncurry_apply_pair] at run
        exact run
      | true =>
        have hH : H p = some .ntfn := (J.capTy _ hxO).2.1 p badge true x hcap
        have hp : p ∈ N := J.ipcHeapCov.ntfn _ hH
        obtain ⟨y, hk, -⟩ := J.ntfn.ntfn p hp
        have sig : notification.send_signal st ar s a p badge ⦃ r =>
            ∃ σ1, sendSignal (Z := Unit) (specPtr p) badge.bv σ = ({((), σ1)}, False) ∧
              (SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 →
                BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 →
                JStage3QA st ar (withMRA AR0 MR σ1.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
                  fl4A64Platform.numNodes hPl.ipa m r.1 r.2 σ1) ⦄ := by
          by_cases q : QuietSigA σ y
          · refine WP.spec_mono (J.irqSignalQuietA hA hcore hmb hmax htu hp hk q badge) ?_
            rintro r ⟨ha, x', hs, k⟩
            refine ⟨_, hs, fun sysl symL bxi => ?_⟩
            obtain ⟨Q, Rl, J1⟩ := k sysl symL bxi
            rw [ha]
            exact ⟨Q, Rl, Z.curOf, Z.curScOf, J1⟩
          by_cases vm : VmSigA σ y
          · exact hSig p badge y hp hk q vm
          refine WP.spec_mono (J.sigWakeA hA hCs h1 hmb hmax htu hp hk q vm badge) ?_
          rintro r ⟨ha, σ1, hs, hms, k⟩
          refine ⟨σ1, hs, fun sysl symL _ => ?_⟩
          obtain ⟨Q, Rl, J1⟩ := k sysl symL
          rw [ha, hms]
          exact ⟨Q, Rl, Z.curOf, Z.curScOf, J1⟩
        obtain ⟨⟨s1, a1⟩, es, σ1, hs, k⟩ := spec_existsA sig
        simp only [↓reduceIte, es, bind_ok] at run
        try dsimp only at run
        simp only [es, bind_assoc_eq, bind_ok, bind_tc_ok, uncurry_apply_pair] at run
        simp only [WP.uncurry'_pair] at k
        obtain ⟨b1, eb1⟩ := spec_existsA (hA.mask_irq a1 irq true)
        obtain ⟨b2, eb2⟩ := spec_existsA (hA.ack_irq b1 irq)
        simp only [eb1.1, bind_ok, bind_tc_ok, uncurry_apply_pair, eb2.1] at run
        have e0 : r0 = (s1, b2) := (ok_inj_ff run).symm
        subst e0
        obtain ⟨Q, Rl, To, Co, J1⟩ := k P1.1 P1.2.1 P1.2.2
        obtain ⟨a2, a3, σ2, e1, e2, mem, sw, bd, J2⟩ := signalTailA K J1 irq hi
        have ea2 : a2 = b1 := by rw [eb1.1] at e1; exact (ok_inj_ff e1).symm
        subst ea2
        have ea3 : a3 = b2 := by rw [eb2.1] at e2; exact (ok_inj_ff e2).symm
        subst ea3
        have hQ : SigQ (specPtr p) σ := Sched.JStage3A.sigQA J hp
        have m1 : ((), σ1) ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ).1 := by
          rw [hs]; exact Set.mem_singleton _
        refine ⟨σ2, pre σ1 σ2 ?_ mem, ⟨Q, Rl, To, Co, J2⟩, fun h => sw (sendSignal_swa _ _ σ ⟨h, hQ⟩ _ m1),
          fun B => bd ?_⟩
        · unfold NonDet.when
          rw [if_pos ⟨by rw [eac]; rfl, send.2 rfl⟩, eac]
          exact m1
        · have idle : IdleSt σ := fun x hx => by
            obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
            rw [hx] at hy
            have := KernelObject.tcb.inj (Option.some.inj hy)
            subst this
            exact hs
          exact B.signal (SchedValidA.toFIA J.schedValid) (Sched.JStage3A.rqDomPrioA J) idle hQ J.sinv.curTcb hs
    | _ =>
      refine quiet (notN fun p b0 b1 b2 h => by rw [hcap] at h; cases h) ?_
      try dsimp only at run
      simp only [bind_assoc_eq, bind_ok, bind_tc_ok, uncurry_apply_pair] at run
      exact run
  rw [if_neg w1] at run
  by_cases w2 : w = 2#u64
  · -- a timer line
    rw [if_pos w2] at run
    have est : irqStOfA w = .irqTimer := by rw [w2]; simp [irqStOfA]
    obtain ⟨c, ec, hc⟩ := spec_existsA (LawfulStore.cur_cpu_spec (st := st) s)
    subst hc
    obtain ⟨s2, e2, h2⟩ := spec_existsA (obj.node_set.spec (st := st) s (L.cpu s) layout.node.REPROGRAM 1#u64)
    obtain ⟨s3, e3, h3⟩ := spec_existsA (obj.node_set.spec (st := st) s2 (L.cpu s) layout.node.ARMED 0#u64)
    have es3 : s3 = twStA st s := by
      subst h2 h3; unfold twStA; simp only [LawfulStore.cpu_wr]
    try simp only [ec, bind_ok] at run
    rw [e2, bind_ok, e3, bind_ok] at run
    try simp only [bind_ok, bind_tc_ok, uncurry_apply_pair] at run
    obtain ⟨b2, eb2⟩ := spec_existsA (hA.ack_irq a irq)
    try simp only [eb2.1, bind_ok, bind_tc_ok, uncurry_apply_pair] at run
    have e0 : r0 = (s3, b2) := (ok_inj_ff run).symm
    subst e0
    have J1 := J.timerIrq_recA (es3 ▸ BXI.blk P1.2.2) (es3 ▸ P1.1) (es3 ▸ P1.2.1)
    obtain ⟨a', ea', J2⟩ := ackRecA (σ := { σ with reprogramTimer := true }) K J1 irq
    have : a' = b2 := by rw [eb2.1] at ea'; exact (ok_inj_ff ea').symm
    subst this
    rw [← es3] at J2
    refine ⟨{ σ with reprogramTimer := true }, ?_, J2.toQA, id, BodyExitA.repr⟩
    unfold handleInterrupt
    split
    · rename_i g
      exact absurd g ns
    refine mem_bind_ndD (x := (IrqState.irqTimer, σ)) (enter _ est) ?_
    dsimp only
    refine mem_bind_ndD (x := ((), σ)) (irqMachine_memA _ σ (ms' := σ.machineState) rfl) ?_
    have md : ((), { σ with reprogramTimer := true }) ∈
        (NonDet.modify (fun k : State Unit => { k with reprogramTimer := true }) σ).1 := by
      unfold NonDet.modify
      exact rfl
    exact mem_bind_ndD (x := ((), { σ with reprogramTimer := true })) md (ackSpecA _ _)
  rw [if_neg w2] at run
  -- a reserved line, a remote-call IPI
  have w0 : w ≠ 0#u64 := Ln.active hi
  have est : irqStOfA w = .irqReserved := by unfold irqStOfA; rw [if_neg w0, if_neg w1, if_neg w2]
  have ack : r0.1 = s → ar.ack_irq a irq = ok r0.2 →
      ∃ σ', ((), σ') ∈ (handleInterrupt (Z := Unit) (BitVec.ofNat 13 irq.val) σ).1 ∧
        JStage3QA st ar (withMRA AR0 MR σ'.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
          fl4A64Platform.numNodes hPl.ipa m r0.1 r0.2 σ' ∧
        (SwA σ → SwA σ') ∧ (BodyExitA σ → BodyExitA σ') := fun es ea => by
    obtain ⟨a', ea', J2⟩ := ackRecA K J irq
    have : a' = r0.2 := by rw [ea] at ea'; exact (ok_inj_ff ea').symm
    subst this
    rw [es]
    refine ⟨σ, ?_, J2.toQA, id, id⟩
    obtain ⟨nv, np⟩ := Ln.reserved hi w1 w2
    have res : ((), σ) ∈ (handleReservedIrq (Z := Unit) (BitVec.ofNat 13 irq.val) σ).1 := by
      unfold handleReservedIrq NonDet.when
      refine mem_bind_ndD (x := ((), σ)) ?_ ?_ <;> split
      · rename_i h
        exact absurd h nv
      · exact rfl
      · rename_i h
        exact absurd np h
      · exact rfl
    unfold handleInterrupt
    split
    · rename_i g
      exact absurd g ns
    refine mem_bind_ndD (x := (IrqState.irqReserved, σ)) (enter _ est) ?_
    dsimp only
    exact mem_bind_ndD (x := ((), σ)) res (ackSpecA _ _)
  obtain ⟨b2, eb2⟩ := spec_existsA (hA.ack_irq a irq)
  have done : r0 = (s, b2) → _ := fun e => ack (by rw [e]) (by rw [e]; exact eb2.1)
  refine done ?_
  by_cases w3 : w = 3#u64
  · rw [if_pos w3] at run
    unfold smp.handle_ipi at run
    obtain ⟨i, ei⟩ := spec_existsA (P0.layout.irq.id.p0 irq)
    have ni : i ≠ layout.irq.RESCHEDULE_ID := fun e => by
      refine Ln.noResched hi w3 ?_
      rw [ei.1, e]; unfold layout.irq.RESCHEDULE_ID; rfl
    simp only [ei.1, bind_ok, bind_tc_ok, if_neg ni, uncurry_apply_pair] at run
    try simp only [eb2.1, bind_ok, bind_tc_ok, uncurry_apply_pair] at run
    exact (ok_inj_ff run).symm
  · rw [if_neg w3, if_neg w0] at run
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair] at run
    try simp only [eb2.1, bind_ok, bind_tc_ok, uncurry_apply_pair] at run
    exact (ok_inj_ff run).symm

/-- **The interrupt entry arm with its service at the record** (module docstring). -/
theorem interrupt_serviceA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : IrqArchA ar AR0 MR)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hMax : kernelConfig.maxIRQ = 5375)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (irq : U64) (limit : Nat) (view : State Unit → Fl4TimerView) {Final : S → A → State Unit → Prop}
    (budget : (do let (s1, a1) ← sched.update_timestamp st ar s a; sched.check_budget st ar s1 a1) ⦃ r => ∃ τ,
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar (withMRA AR0 MR τ.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes hPl.ipa m r.2.1 r.2.2 τ ⦄)
    (line : ∀ b s' a' τ,
      (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) = ok (b, s', a') →
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
      IrqLineA st s' irq ∧ ∀ Q Rl curOf curScOf,
        IrqSignalHypA st ar AR0 MR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv
          ia ie N E Rp Bf stack κ hPl.ipa m s' a' τ)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4AcceptedIrqBody (handleInterrupt (BitVec.ofNat 13 irq.val)) σ).1 →
      JStage3QA st ar (withMRA AR0 MR τ.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes hPl.ipa m s' a' τ →
      syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ r =>
      StepPostA Final (fl4AcceptedIrqBody (handleInterrupt (BitVec.ofNat 13 irq.val)) >>= fun _ =>
        fl4Finish limit view) σ r ⦄ := by
  refine interruptEntry_refinesA (Rel := fun s a σ => JStage3QA st ar (withMRA AR0 MR σ.machineState) Z H OS U Ac Pp
    Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes hPl.ipa m s a σ) irq limit view
    (handleInterrupt (BitVec.ofNat 13 irq.val)) budget (fun b s' a' τ eb sp R => ?_) finish
  obtain ⟨Ln, hSig⟩ := line b s' a' τ eb sp
  obtain ⟨Q, Rl, To, Co, J⟩ := R
  refine WP.spec_mono (J.handleInterruptA hA hPl K hCs h1 hMax hmb hmax htu irq Ln (hSig Q Rl To Co)) ?_
  rintro r ⟨σ', mem, ⟨Q', Rl', To', Co', J'⟩, -, -⟩
  exact ⟨σ', mem, Q', Rl', To', Co', J'⟩

end

/-! ## The next entry's budget facts from the exit -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The budget entry facts at the state an exit leaves**, the current thread idle or not (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.ChargeEntryA.ofExitA
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (act : σ.schedulerAction = .resumeCurThread) (hc : HcA σ)
    (user : σ.curThread ≠ σ.idleThread →
      JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ChargeEntryA st Ac s := by
  have Y := J.toJStage3A.yieldQueueA
  have actW : L.actionW s = 0#u64 := by
    have h := J.sr.sch.act
    rw [act] at h
    unfold actOfA at h
    by_cases h0 : L.actionW s = 0#u64
    · exact h0
    · rw [if_neg h0] at h
      by_cases h1 : L.actionW s = 1#u64
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h; cases h
  have ht := Y.sched.curT
  have hcur := Y.sched.sch.curThread
  obtain ⟨x, kx, ex⟩ := Y.sched.sch.tcb (L.curW s) ht
  have hx := hc x (by rw [hcur]; exact kx)
  rw [ex] at hx
  have nz : L.mem s (scA (L.curW s)) ≠ 0#u64 := by
    intro e; rw [optScA, if_pos e] at hx; cases hx
  have hs : σ.curSc = scRenA m (L.mem s (scA (L.curW s))) := by
    rw [optScA, if_neg nz] at hx; exact (Option.some.inj hx).symm
  have wC : L.mem s (scA (L.curW s)) ∈ Z.C := Y.sched.rest.scMem _ ht nz
  have hcs : σ.curSc = scRenA m (L.cscW s) := by
    have := Y.sched.sch
    rw [← this.csc, this.core]; exact this.curScOfW _ this.cpuCs
  have hcw : L.cscW s = L.mem s (scA (L.curW s)) := Y.sched.scp.inj _ Y.sched.cscC _ wC (hcs.symm.trans hs)
  refine ⟨actW, J.curNotVmA, by rw [hcw]; exact J.toJStage3A.curSc_act actW nz, fun hr => ?_⟩
  have ni : σ.curThread ≠ σ.idleThread := fun e => by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    rw [← e, ct] at hy
    have code := (J.ep.at_tcb J.sr.curT hy).st
    rw [hs] at code
    rcases hr with h | h | h <;> rw [h] at code <;>
      exact absurd code (by simp [Notif.tsCode, tsCode, sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM])
  exact ⟨(user ni).curSc, (user ni).cur.1, (user ni).cur.2⟩

/-- **The same from the exit's run**: `schedule`'s tail from the fired state, then the activation. -/
theorem _root_.Fl4ProofsA64.P3.ChargeEntryA.ofSchedExitA (limit : Nat) (timer : State Unit → Fl4TimerView)
    {σ0 σ1 τ1 : State Unit} (hf : fl4TimerFires σ0 σ1) (hR : FireRecA σ1)
    (h1 : ((), τ1) ∈ (SchedTail limit timer σ1).1) (h2 : ((), σ) ∈ (fl4ActivateThread (Z := Unit) τ1).1)
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (user : σ.curThread ≠ σ.idleThread →
      JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ChargeEntryA st Ac s :=
  ChargeEntryA.ofExitA J (exit_spec_at limit timer hf hR h1 h2).2.1
    (exit_hc limit timer (fl4Schedule_of_tail limit timer hf h1) h2) user

end

end

end Fl4ProofsA64.P3.Sched
