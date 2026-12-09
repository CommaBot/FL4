/-
P4 (DESIGN.md §9), S1, AArch64: **the interrupt entry's integrity at the Rust level.** `sigSet σ`: the notifications the
entry can signal (named by an in-range IRQ node's cap, or bound to a thread). `sigSet_queueBlocked` discharges the
[J-pending] `NtfnQueueBlockedA` from `JStage3EntryA` with no new premise: the IRQ path through `AcInvQcapA.ntfnCap`
(the IRQ node is a well-formed 0-radix CNode by `StateRelA.cnode`), the timer path through the bound-notification word
(`FinCovA.tcb`, `TcbRel`, `NtfnStateRel`). `kernelEntryIrq_integrityA` composes `interrupt_integrityA` with
`kernelEntryIrq_recGA`.
-/
import Fl4ProofsA64.P4.AcIrqTop
import Fl4ProofsA64.P4.AcCsMon
import Fl4ProofsA64.P4.AcIrqVm
import Fl4ProofsA64.P4.AcInvQBridgeA
import Fl4ProofsA64.P4.AcVfhBridgeA
import Fl4ProofsA64.P4.AcIpcInv
import Fl4ProofsA64.P3.Stage3KEntryIrqTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4AcBase
  Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64
open Classical

noncomputable section

/-- The notifications the interrupt entry can signal. -/
def sigSet (σ : State Unit) : Set ObjRef :=
  {n | (∃ irq : Irq, ¬ irq > maxIRQ ∧ ∃ b r, capsOfState σ (σ.interruptIrqNode irq, []) = some (.notificationCap n b r)) ∨
    ∃ t tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n}

theorem sigSet_nodesIn (σ : State Unit) : NodesIn (sigSet σ) σ := by
  intro irq hi cap hc hn
  cases cap <;> simp [isNtfnCap] at hn
  exact Or.inl ⟨irq, hi, _, _, hc⟩

theorem sigSet_bound (σ : State Unit) : ∀ t tc n, σ.kheap t = some (.tcb tc) → tc.tcbBoundNotification = some n →
    n ∈ sigSet σ := fun t tc _ h hb => Or.inr ⟨t, tc, h, hb⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem irqCap_ntfn (hMax : kernelConfig.maxIRQ = 5375)
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {irq : Irq} (hi : ¬ irq > maxIRQ) {p : ObjRef} {b r}
    (hc : capsOfState σ (σ.interruptIrqNode irq, []) = some (.notificationCap p b r)) :
    ∃ y, σ.kheap p = some (.notification y) ∧
      (∀ q, y.ntfnObj = .waitingNtfn q → ∀ u ∈ q, ∃ x, σ.kheap u = some (.tcb x) ∧
        x.tcbState = .blockedOnNotification p) ∧
      (∀ t, y.ntfnBoundTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbBoundNotification = some p) := by
  have hlt : irq.toNat < 5376 := by
    have : ¬ (BitVec.ofNat 13 5375 : Irq) < irq := by
      have e : (maxIRQ : Irq) = BitVec.ofNat 13 5375 := by
        unfold maxIRQ; rw [hMax]; try rfl
      rw [← e]; exact hi
    have h2 : irq.toNat ≤ (BitVec.ofNat 13 5375).toNat := BitVec.le_def.1 (BitVec.not_lt.1 this)
    have h3 : (BitVec.ofNat 13 5375).toNat = 5375 := by decide
    omega
  let i : U64 := ⟨BitVec.ofNat 64 irq.toNat⟩
  have hiv : i.val = irq.toNat := by
    show (BitVec.ofNat 64 irq.toNat).toNat = irq.toNat
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hirq : (BitVec.ofNat 13 i.val : Irq) = irq := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hiv]
    exact Nat.mod_eq_of_lt irq.isLt
  have hth := X.j.1.place.irq i (by omega)
  have hnode := X.j.1.irq.node i (by omega)
  obtain ⟨cs, hkc, hw, -⟩ := X.j.1.st.cnode _ 0 hth
  rw [hirq] at hnode
  have hh : HolderOkA σ (σ.interruptIrqNode irq) := Or.inr ⟨0, cs, by rw [hnode]; exact hkc, hw⟩
  exact (AcInvQcapA.ofEntry X).ntfnCap (σ.interruptIrqNode irq, []) p b r hh hc

theorem sigSet_queueBlocked (hMax : kernelConfig.maxIRQ = 5375)
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    NtfnQueueBlockedA (sigSet σ) σ := by
  intro p y q hp hy hq t ht
  rcases hp with ⟨irq, hi, b, r, hc⟩ | ⟨q0, x, hk, hb⟩
  · obtain ⟨y', hy', hbl, -⟩ := irqCap_ntfn hMax X hi hc
    rw [hy] at hy'
    cases hy'
    exact hbl q hq t ht
  · obtain ⟨hT, he⟩ := specTcb_mem X hk
    obtain ⟨x', hk2, hrel⟩ := X.ep.tcb _ hT
    have hxx : x' = x := by
      rw [he] at hk2
      exact KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hk))
    subst hxx
    have hb2 := hrel.bound
    rw [hb] at hb2
    have hw : L.mem s (Endp.tBoundA (fl4Ptr q0)) ≠ 0#u64 := fun h0 => by
      rw [h0] at hb2; simp [Notif.optRef] at hb2
    have hpn : p = specPtr (L.mem s (Endp.tBoundA (fl4Ptr q0))) := by
      simpa [Notif.optRef, hw] using hb2
    obtain ⟨-, -, hx, -, -⟩ := X.sys.ent.bxi
    have hTH : fl4Ptr q0 ∈ H.tcbs := X.tcbs ▸ hT
    have hN : L.mem s (Endp.tBoundA (fl4Ptr q0)) ∈ N := X.ipcHeapCov.ntfn _ (hx.2.2.toScExtra0.bnd _ hTH hw)
    obtain ⟨y', hy', hrel2⟩ := X.ntfn.ntfn _ hN
    rw [← hpn, hy] at hy'
    cases hy'
    have hob := hrel2.obj
    rw [hq] at hob
    obtain ⟨-, xs, -, rfl, hqr, hbl⟩ := hob
    obtain ⟨w, hwm, rfl⟩ := List.mem_map.1 ht
    obtain ⟨xt, hkt, hrelt⟩ := X.ntfn.tcb w (hqr.mem w hwm)
    refine ⟨xt, hkt, ?_⟩
    have h6 : Notif.tsCode xt.tcbState = 6 := by rw [← hrelt.st]; exact (hbl w hwm).1
    obtain ⟨m', hst⟩ := Notif.tsCode_six' h6
    have hb' := hrelt.blk m' hst
    rw [(hbl w hwm).2] at hb'
    rw [hst, ← hb', hpn]


/-- **`BoundShape` on the signalled set**: a thread bound to a signalled notification carries the link back. -/
theorem sigSet_boundShape (hMax : kernelConfig.maxIRQ = 5375)
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    BoundShape (sigSet σ) σ := by
  intro p hp y t tc hy hb hk
  rcases hp with ⟨irq, hi, b, r, hc⟩ | ⟨q0, x, hk0, hb0⟩
  · obtain ⟨y', hy', -, hlk⟩ := irqCap_ntfn hMax X hi hc
    rw [hy] at hy'
    cases hy'
    obtain ⟨xt, hkt, hxb⟩ := hlk t hb
    rw [hk] at hkt
    cases hkt
    exact hxb
  · obtain ⟨y', hy', hbt⟩ := tcbBound_of X hk0 hb0
    rw [hy] at hy'
    cases hy'
    rw [hb] at hbt
    cases hbt
    rw [hk0] at hk
    cases hk
    exact hb0

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState}

open Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

/-- **`NoVirtNext` from the entry glue** (S1 scope retired): the oracle's next line is the entry's line (`orc`), which is not a
VGIC / virtual-PPI line when in range (`hres`) and is a 13-bit number (`line`). -/
theorem noVirtNext_of {σ : State Unit} {irq : U64} (hMax : kernelConfig.maxIRQ = 5375) (hnum : irq.val < 8192)
    (hres : EntryIrqAgreeA irq) (ho : irqOracle (σ.machineState.irqState + 1) = BitVec.ofNat 13 irq.val) :
    NoVirtNext σ := by
  intro hnot
  rw [ho] at hnot ⊢
  have hlt : irq.val < 5376 := by
    have h1 : ¬ (BitVec.ofNat 13 5375 : Irq) < BitVec.ofNat 13 irq.val := by
      have e : (maxIRQ : Irq) = BitVec.ofNat 13 5375 := by unfold maxIRQ; rw [hMax]; try rfl
      rw [← e]; exact hnot
    have h2 := BitVec.le_def.1 (BitVec.not_lt.1 h1)
    have h3 : (BitVec.ofNat 13 5375).toNat = 5375 := by decide
    have h4 : (BitVec.ofNat 13 irq.val).toNat = irq.val := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  exact hres hlt

set_option maxHeartbeats 4000000 in
/-- **Integrity of the interrupt entry at the Rust level**: `kernelEntryIrq_recGA` with `PasRefined` and `Integrity` at
the related spec outcome. Premises beyond the refinement top: `PasRefined` and the policy flags; [P] `hl` (`numListRegs ≤ 64`
at entry; `FinVm` after the body follows, `finVm_irqBody`), the subject owns the current thread (`hown`, for the budget step's `BudP`). `NoVirtNext` is derived
(`noVirtNext_of`).
The entry record `X` replaces `J` (it extends it) and discharges the queue-blocked fact. -/
theorem kernelEntryIrq_integrityA {Cs : Set U64} {Clock : A → MachineState → Prop}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (IE : IrqEnvA ar AR')
    (h1 : fl4A64Platform.numNodes = 1)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (hZ : Z.Cs = Cs)
    (hmbA : ∀ a', Fl4MinBudgetAgreeA ar a') (hag : fl4MinBudget = MIN_BUDGET)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (v2 : config_ARM_GIC_V3 = false) (irq : U64)
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (sact : SActA σ) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hEnt : ChargeEntryA st Ac s)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      ActivateStateOKA x.tcbState)
    (hsch : ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      schedulable σ1.curThread σ1 = true)
    (hCharge : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) →
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes hPl.ipa m
          r.2.1 r.2.2 τ ⦄)
    (line : ∀ b s' a' τ,
      (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) = ok (b, s', a') →
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
      IrqLineBaseA st s' irq)
    (hres : EntryIrqAgreeA irq)
    (orc : ∀ b s' a' τ,
      (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) = ok (b, s', a') →
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
      OracleIrqA irq τ)
    (arch : ArchSwFA st ar) (PF : FinPlatA ar AR') {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hGap : ∀ s' a' τ, kBodyA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) = ok (s', a') →
      ((), τ) ∈ (kOpA (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    {Lb : Type} (aag : PASA Lb) (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hsend : aag.maySendIrqs) (hP : PasRefined aag σ) (hl : σ.archState.armGicvcpuNumlistregs ≤ 64)
    (hown : aag.objAbs σ.curThread = aag.subject) :
    kCodeA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ PasRefined aag τ ∧ Integrity aag σ τ)
        (fl4CallKernel kLimitA view false .interrupt) σ out ⦄ := by
  refine WP.spec_mono (kernelEntryIrq_recGA hA hPl IE h1 hCs hZ hmbA hag hmax htu v2 irq X.toJStage3A sact noSwitch hvp P hClock hnd V C CI R Act hNow hAr hEnt hni hct hsch hCharge line hres orc arch PF hGap) fun _ h => ?_
  obtain ⟨τ, hmem, hk⟩ := h
  have htc : ∃ x, σ.kheap σ.curThread = some (.tcb x) := by
    obtain ⟨x, hk, -⟩ := X.toJStage3A.ep.tcb _ X.toJStage3A.sr.curT
    exact ⟨x, by rw [X.toJStage3A.sr.sch.curThread]; exact hk⟩
  have hB : BudP aag σ := BudP.ofInv hP hown htc (IpcInvA.ofEntry X) (vfhSpec_of_entry X.toJStage3A)
  obtain ⟨⟨b, s', a'⟩, hrun, τ0, hspec, hJq, -⟩ := spec_existsA
    (X.toJStage3A.irqBudgetEndA sact noSwitch hvp P hClock hnd V C CI R Act hNow hAr hmbA hEnt hni hct hsch hCharge)
  have hy0 : ∀ x ∈ (fl4UpdateTimestamp (Z := Unit) σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1,
      y = (b, τ0) := fun x hx y hy => by
    have hm : y ∈ (((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ).1 := ⟨x, hx, hy⟩
    rw [hspec] at hm
    exact Set.mem_singleton_iff.1 hm
  have hNV : ∀ x ∈ (fl4UpdateTimestamp (Z := Unit) σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1,
      NoVirtNext y.2 := fun x hx y hy => by
    rw [hy0 x hx y hy]
    exact noVirtNext_of IE.hMax (line b s' a' τ0 hrun hspec).num hres (orc b s' a' τ0 hrun hspec).1
  have hV : ∀ x ∈ (fl4UpdateTimestamp (Z := Unit) σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1,
      VmFin y.2 := fun x hx y hy => by
    obtain ⟨F, c⟩ := tsFrame hx
    have ea := (fl4CheckBudget_sg (hB.fck F c) hy).arch
    rw [hy0 x hx y hy] at ea ⊢
    obtain ⟨_, _, _, _, Jq⟩ := hJq
    exact vmFin_of_rec Jq (by rw [ea, F.arch]; exact hl)
  have hI : SigInv aag (sigSet σ) σ :=
    { pas := hP, qb := sigSet_queueBlocked IE.hMax X.toJStage3A, bs := sigSet_boundShape IE.hMax X.toJStage3A, bnd := sigSet_bound σ }
  have key := interrupt_integrityA hm hact hfire hsend kLimitA view σ ⟨⟨hI, sigSet_nodesIn σ⟩, hB, hNV,
    finVm_irqBody hm hact hfire hsend kLimitA view hI (sigSet_nodesIn σ) hB hV hNV⟩ ((), τ)
    (by rw [← fl4CallKernel_interruptA]; exact hmem)
  exact ⟨τ, hmem, hk, key.2, key.1⟩

end

end

end Fl4ProofsA64.P4
