/-
P3 (aarch64, A64-P4 irqtop, S6 part 1): **the interrupt-entry witness state.**

The interrupt top (`kernelEntryIrq_recGA`) needs an accepted line that FL4's state does not call inactive (`IrqLineA.active`).
A64-Boot's `init_irq_states` already leaves the SGI / PPI lines `0 .. 31` at `IRQ_RESERVED` (`irqW`, word 4), so the
witness takes line `wIrq = 5` at the *same store* `witS` as the Send witness. The spec's machine state differs only by the
mask of that line (initially every line is masked; the accepted line must be unmasked: `OracleIrqA`), which is
`JStage3A.of_machA` away.

* `witISA`: `witSA` with line `wIrq` unmasked; `wit_irqJ`: the entry record `JSyscallA` there.
* `wit_hsufI`: the head refill is sufficient at the state the timestamp reaches (as `wit_hsuf`), so the exhausted-budget
  branch (`hCharge`, `hsch`) is vacuous.
* `wit_budgetIdI`: the budget prefix is the identity on the store, and its spec state.

Named premises: `OpaqueWA` [P]. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64Wit2TopA
import Fl4ProofsA64.P3.Stage3KEntryIrqTopA
import Fl4ProofsA64.P3.Stage3KEntryIrqVmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **A sufficient `check_budget` after a fixpoint of the timestamp is the identity** (`JSyscallA.budgetOkIdA` for the
interrupt entry's `check_budget`). -/
theorem _root_.Fl4ProofsA64.P3.JSyscallA.checkBudgetIdA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (C : CounterStepA σ)
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a') {a1 : A}
    (e1 : sched.update_timestamp st ar s a = ok (s, a1))
    (hsuf : ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(true, σ1)}, False)) :
    sched.check_budget st ar s a1 = ok (true, s, a1) ∧
      ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
        fl4CheckBudget (Z := Unit) σ1 = ({(true, σ1)}, False) := by
  have ts := J.toJStage3A.timestampA J.sact J.noSwitch hvp P hClock hnd J.validTime C J.curInv J.offReady J.actIdle
    hNow hAr
  obtain ⟨⟨s2, a2⟩, e2, σ1, e1σ, J1, sa1, -, V1, CI1, R1, Act1, Cl1, Ent1⟩ := spec_existsA ts
  have eq2 : (s2, a2) = (s, a1) := ok_inj_ff (e2.symm.trans e1)
  obtain ⟨hs2, ha2⟩ := Prod.mk.inj eq2
  obtain ⟨b, dec, spec, off⟩ := spec_existsA (entryBudgetDecisionA J1.sr.toSchedSRN CI1 J1.sinv.mc a2 (hmb a2))
  have hb : b = true := by
    have h := hsuf σ1 e1σ
    rw [spec] at h
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))).1
  subst hb
  rw [hs2, ha2] at dec
  obtain ⟨code, cb⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
  refine ⟨code, fun σ1' h => ?_⟩
  have : σ1' = σ1 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h.symm.trans e1σ)))).2
  subst this
  exact cb

end

/-- **The accepted line of the interrupt witness**: an SGI / PPI, `IRQ_RESERVED` after boot. -/
def wIrq : U64 := 5#u64

/-- **The spec state of the interrupt witness**: `witSA` with line `wIrq` unmasked. -/
def witISA (mt sl : U64) (uw : U64 → U64) : Fl4SpecA64.State Unit :=
  { witSA wNow mt sl uw with machineState := irqUnmaskedMsA (witSA wNow mt sl uw).machineState wIrq }

variable {r mt sl : U64} {uw : U64 → U64}

/-- **The entry record of the interrupt witness**: the Send witness's, at the machine state with the line unmasked. -/
theorem wit_irqJ (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) :
    JSyscallA bst (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Fl4SpecA64.fl4A64Platform.numNodes (J5A bst)
      (J7A bst (J7R2A bst AR1 Wit2.ar1_plat.ipa)) (witS r wNow mt sl uw) a (witISA mt sl uw) (w1MA IB 1) := by
  have Jo : JSyscallA bst (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Fl4SpecA64.fl4A64Platform.numNodes (J5A bst)
      (J7A bst (J7R2A bst AR1 Wit2.ar1_plat.ipa)) (witS r wNow mt sl uw) a (witSA wNow mt sl uw) (w1MA IB 1) := by
    rw [O.nodes]
    exact wit_syscallA (fun _ _ => True) Wit2.witArA (a := a) r wNow mt sl uw Wit2.ar1_plat.ipa trivial O.nodes hsl hr
  have Jn := Jo.toJStage3A.of_machA (a2 := a) trivial (irqUnmaskedMsA (witSA wNow mt sl uw).machineState wIrq) rfl
  obtain ⟨c1, c2, c3, c4⟩ := Jo.curInv
  obtain ⟨s1, s2⟩ := Jo.sact
  exact
    { toJStage3EntryA :=
        { toJStage3A := Jn, curInv := ⟨c1, c2, c3, c4⟩, offOK := Jo.offOK, offReady := Jo.offReady,
          actIdle := Jo.actIdle, curScNotIdle := Jo.curScNotIdle, validTime := Jo.validTime, sact := ⟨s1, s2⟩ }
      act := Jo.act, running := Jo.running, curSc := Jo.curSc, cur := Jo.cur }

/-- **The head refill is sufficient** at every state the timestamp reaches from the interrupt witness. -/
theorem wit_hsufI (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {σ1 : Fl4SpecA64.State Unit}
    (e : fl4UpdateTimestamp (Z := Unit) (witISA mt sl uw) = ({((), σ1)}, False)) :
    fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(true, σ1)}, False) := by
  have eτ := Sched.fl4UpdateTimestamp_eqA (witISA mt sl uw)
  rw [e] at eτ
  have h : σ1 = fl4TimestampState (Sched.rawNextA (witISA mt sl uw).machineState)
      { witISA mt sl uw with machineState := Sched.rawStateA (witISA mt sl uw).machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  have hk : σ1.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := by
    rw [h]
    exact (Function.update_of_ne sc_ne_rt _ _).trans w1KA_sc
  have hcs : σ1.curSc = specPtr (bwv SCb) := by rw [h]; rfl
  have hu : σ1.consumedTime = 0 := by
    rw [h]
    show (witSA wNow mt sl uw).consumedTime + (wTick - wNow.bv) = 0
    show (0 : Fl4SpecA64.Ticks) + (wTick - wTick) = 0
    simp
  rw [hcs, hu, Sched.fl4GetScRefillSufficient_eqA hk (by simp [rootScA]) 0]
  have hmin := O.hag
  simp [fl4RefillSufficient, refillCapacity, refillHd, rootScA, hmin, hsl, Fl4SpecA64.the]

/-- **The budget prefix at the interrupt witness**: the timestamp and the sufficient `check_budget` are the identity on
the store. -/
theorem wit_budgetIdI (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (witISA mt sl uw).machineState) :
    ∃ a1, sched.update_timestamp bst AR1 (witS r wNow mt sl uw) a = ok (witS r wNow mt sl uw, a1) ∧
      sched.check_budget bst AR1 (witS r wNow mt sl uw) a1 = ok (true, witS r wNow mt sl uw, a1) ∧
      ∀ σ1, fl4UpdateTimestamp (Z := Unit) (witISA mt sl uw) = ({((), σ1)}, False) →
        fl4CheckBudget (Z := Unit) σ1 = ({(true, σ1)}, False) := by
  have J := wit_irqJ O hsl hr a (uw := uw) (mt := mt) (r := r)
  have C : Sched.CounterStepA (witISA mt sl uw) := BitVec.le_refl _
  have hNow : fl4ReadRawCounter (witISA mt sl uw).machineState = getCurrentTime (witISA mt sl uw).machineState :=
    O.hNow _ rfl
  have hAr : sched.update_timestamp bst AR1 (witS r wNow mt sl uw) a ⦃ r => (fun _ _ => True) r.2 witZA.hw ⦄ :=
    WP.spec_mono (Fl4ProofsA64.P0.sched.update_timestamp.p0 bst AR1 _ a bstTotal Wit2.ar1_total) fun _ _ => trivial
  obtain ⟨a1, -, e1⟩ := J.budgetOkIdA (AR' := fun _ _ => True) wit_hvp Wit2.ar1_now ha O.nd C hNow hAr
    (Wit2.ar1_fl4MinBudget O) ((J.sr.sch.time).symm.trans rfl) (fun _ e => wit_hsufI O hsl e) (fun b => bwr_self _ b)
  obtain ⟨c1, c2⟩ := J.checkBudgetIdA (AR' := fun _ _ => True) wit_hvp Wit2.ar1_now ha O.nd C hNow hAr
    (Wit2.ar1_fl4MinBudget O) e1 (fun _ e => wit_hsufI O hsl e)
  exact ⟨a1, e1, c1, c2⟩

/-- **[P] `EntryIrqAgreeA` at the witness line**: line 5 is neither the VGIC maintenance interrupt nor the virtual timer. -/
theorem wit_hres : EntryIrqAgreeA wIrq := fun _ =>
  ⟨by
    intro h
    have h5 := congrArg BitVec.toNat h
    simp [wIrq, irqVGICMaintenance, irqLen, irqBits] at h5, by
    simp only [irqVppiEventIndex, irqVTimerEvent, wIrq]
    refine if_neg ?_
    intro h
    have h5 := congrArg BitVec.toNat h
    simp [irqLen, irqBits] at h5⟩

/-- `irq::id` of the witness line is the line. -/
theorem wit_id : layout.irq.id wIrq = ok wIrq := by
  obtain ⟨b, hb, vb⟩ := spec_existsA Fl4ProofsA64.P0.Consts.layout.irq.LPI_BASE.spec
  unfold layout.irq.id
  rw [hb, bind_ok]
  have h1 : ¬ (wIrq ≥ b) := by rw [vb]; decide
  have h2 : ¬ (wIrq ≥ layout.irq.BANKED_BASE) := by
    intro h
    simp only [wIrq] at h
    scalar_tac
  rw [if_neg h1, if_neg h2]

/-- **The accepted line is not inactive** (`IrqLineBaseA` at the witness store): A64-Boot leaves line 5 `IRQ_RESERVED`. -/
theorem wit_lineBase (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) : IrqLineBaseA bst (witS r wNow mt sl uw) wIrq := by
  have J := wit_irqJ O hsl hr a (uw := uw) (mt := mt) (r := r)
  have hi : wIrq.val < 5376 := by decide
  have e := J.toJStage3A.j.1.irq.st wIrq hi
  have e0 : (witISA mt sl uw).interruptStates (BitVec.ofNat 13 wIrq.val) = .irqReserved := by
    show irqStOfA (Fl4ProofsA64.P1.W7.R.ST.BootWit.irqW (BitVec.ofNat 13 wIrq.val).toNat) = .irqReserved
    first | decide | simp [irqStOfA, Fl4ProofsA64.P1.W7.R.ST.BootWit.irqW, wIrq]
  rw [e0] at e
  refine ⟨by decide, fun _ hz => ?_, fun _ h3 => ?_⟩
  · rw [hz] at e
    simp [irqStOfA] at e
  · rw [wit_id]
    intro h
    have := ok_inj_ff h
    revert this
    decide

/-- **The accepted interrupt is the oracle's** at the state the budget prefix reaches. -/
theorem wit_orc (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) {σ1 : Fl4SpecA64.State Unit}
    (e1σ : fl4UpdateTimestamp (Z := Unit) (witISA mt sl uw) = ({((), σ1)}, False)) : OracleIrqA wIrq σ1 := by
  refine ⟨hL _, ?_⟩
  have eτ := Sched.fl4UpdateTimestamp_eqA (witISA mt sl uw)
  rw [e1σ] at eτ
  have h : σ1 = fl4TimestampState (Sched.rawNextA (witISA mt sl uw).machineState)
      { witISA mt sl uw with machineState := Sched.rawStateA (witISA mt sl uw).machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  rw [h]
  simp [fl4TimestampState, Sched.rawStateA, witISA, irqUnmaskedMsA]
  exact Function.update_self ..

/-! ## No guest runs after the interrupt body -/

/-- The outcomes of a machine operation embedded in the kernel state. -/
theorem mem_doMachineOpA {α : Type} (mop : MachineMonad α) (σ : State Unit) {o : α} {σ2 : State Unit}
    (h : (o, σ2) ∈ (doMachineOp (Z := Unit) mop σ).1) :
    ∃ ms', (o, ms') ∈ (mop σ.machineState).1 ∧ σ2 = { σ with machineState := ms' } := by
  unfold doMachineOp at h
  rw [nd_gets_bindA] at h
  obtain ⟨⟨⟨r, ms'⟩, σ'⟩, h1, h2⟩ := mem_bindA.1 h
  obtain ⟨hm, e⟩ := h1
  have e' : σ' = σ := e
  rw [e'] at h2
  change (o, σ2) ∈ ((NonDet.modify (fun state : State Unit => { state with machineState := ms' }) >>= fun _ =>
    NonDet.pure r) σ).1 at h2
  rw [nd_modify_bindA] at h2
  have h3 : (o, σ2) = (r, { σ with machineState := ms' }) := h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
  exact ⟨ms', hm, rfl⟩

/-- **The oracle's only outcome**: with the oracle at `i` and the line unmasked, `getActiveIRQ false` yields `i` and
only counts the read. -/
theorem getActiveIRQ_eqA (ms : MachineState) (i : Irq) (ho : irqOracle (ms.irqState + 1) = i)
    (hm : ms.irqMasks i = false) : (getActiveIRQ false ms).1 = {(some i, irqBumpA ms)} := by
  unfold getActiveIRQ irqBumpA
  simp [NonDet.gets, NonDet.modify, NonDet.bind, NonDet.pure, Function.comp, ho, hm, Bind.bind, Pure.pure]

theorem handleReservedIrq_vm {i : Irq} (h1 : i ≠ irqVGICMaintenance) (h2 : irqVppiEventIndex i = none) :
    PresR VmKA (handleReservedIrq (Z := Unit) i) := by
  have e : handleReservedIrq (Z := Unit) i = pure () := by
    unfold handleReservedIrq NonDet.when
    simp [h1, h2]
    first | done | exact nd_pure_bindA () (fun _ => pure ())
  rw [e]
  exact PresR.pure _

instance (i : Irq) : VPresInst (getIrqState (Z := Unit) i) := ⟨by unfold getIrqState; exact PresR.gets _⟩
instance (i : Irq) : VPresInst (getIrqSlot (Z := Unit) i) := ⟨by unfold getIrqSlot; exact PresR.gets _⟩

instance (n : ObjRef) (b : Badge) : VPresInst (sendSignal (Z := Unit) n b) := ⟨sendSignal_vm n b⟩

theorem fl4HandleInterrupt_vm {i : Irq} (h1 : i ≠ irqVGICMaintenance) (h2 : irqVppiEventIndex i = none) :
    PresR VmKA (fl4HandleInterrupt (Z := Unit) i) := by
  haveI : VPresInst (handleReservedIrq (Z := Unit) i) := ⟨handleReservedIrq_vm h1 h2⟩
  unfold fl4HandleInterrupt fl4ArchMaskIrqSignal
  vmpres

/-- The service `fl4MaybeHandleInterrupt false` creates no `runningVM` thread when the oracle yields `i`. -/
theorem maybeHandle_vm (σ : State Unit) (i : Irq)
    (hg : (getActiveIRQ false σ.machineState).1 = {(some i, irqBumpA σ.machineState)})
    (h1 : i ≠ irqVGICMaintenance) (h2 : irqVppiEventIndex i = none) {τ : State Unit}
    (h : ((), τ) ∈ (fl4MaybeHandleInterrupt (Z := Unit) false σ).1) : VmKA σ τ := by
  unfold fl4MaybeHandleInterrupt at h
  obtain ⟨⟨o, σ3⟩, h5, h6⟩ := mem_bindA.1 h
  obtain ⟨ms', hms', rfl⟩ := mem_doMachineOpA _ _ h5
  rw [hg] at hms'
  have hms'' : (o, ms') = (some i, irqBumpA σ.machineState) := hms'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hms''
  have := fl4HandleInterrupt_vm (i := i) h1 h2 _ ((), τ) (by simpa using h6)
  exact fun p y hy v => this p y hy v

/-- **No thread runs a guest after any outcome of the witness's interrupt body.** -/
theorem wit_bodyNoVmI (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (O : OpaqueWA)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witISA mt sl uw).machineState) {τ : State Unit}
    (h : ((), τ) ∈ (kOpA (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)) (witISA mt sl uw)).1) :
    NoVmA τ := by
  obtain ⟨a1, e1, ecb, cbσ⟩ := wit_budgetIdI O hsl hr a ha (uw := uw) (mt := mt) (r := r)
  have eX := Sched.fl4UpdateTimestamp_eqA (witISA mt sl uw)
  have nv : NoVmA (witISA mt sl uw) := fun p x hp v =>
    wit_noVm (now := wNow) (mt := mt) (sl := sl) (uw := uw) p x hp v
  change ((), τ) ∈ ((fl4AcceptedIrqBody (fl4MaybeHandleInterrupt (Z := Unit) false)) (witISA mt sl uw)).1 at h
  unfold fl4AcceptedIrqBody at h
  obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 h
  rw [eX] at h1
  have h1' : (u, σ1) = ((), _) := h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
  have T : APres (fl4UpdateTimestamp (Z := Unit)) := by
    unfold fl4UpdateTimestamp
    exact PresR.bind (doMachineOp_apres _) fun _ => APres.modify_fix _ (fun _ =>
      ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, rfl, rfl, fun _ y _ h => ⟨y, h, rfl⟩⟩)
  have K := T (witISA mt sl uw) ((), _) (by rw [eX]; exact Set.mem_singleton _)
  have nv1 : NoVmA _ := fun p y hy v => nv p y ((K.2.2.2.1 p y).1 hy) v
  obtain ⟨⟨b, σ2⟩, h3, h4⟩ := mem_bindA.1 h2
  rw [cbσ _ eX] at h3
  have h3' : (b, σ2) = (true, _) := h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3'
  have hm := (wit_orc hL eX).2
  have hres := wit_hres (by decide : wIrq.val < 5376)
  exact (show NoVmA _ from fun p y hy v => nv1 p y hy v).of_vm
    (maybeHandle_vm _ _ (getActiveIRQ_eqA _ _ (hL _) hm) hres.1 hres.2 h4)


section
variable {S : Type} {A : Type}

/-- **The premises of `kernelEntryIrq_recGA`** (module docstring). -/
structure IrqEntryHyps (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (m : McState)
    (Cs : Set U64) (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) (tm : A → Nat → DeadlineViewA)
    (view : State Unit → Fl4TimerView) (irq : U64) : Type where
  hA : P0.ArchTotal ar
  hPl : ArchPlat ar
  IE : IrqEnvA ar AR'
  h1 : fl4A64Platform.numNodes = 1
  hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes
  hZ : Z.Cs = Cs
  hmbA : ∀ a', Fl4MinBudgetAgreeA ar a'
  hag : fl4MinBudget = MIN_BUDGET
  hmax : maxTicksToUs = core.num.U64.MAX.bv
  htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄
  v2 : config_ARM_GIC_V3 = false
  J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m
  sact : SActA σ
  noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u
  hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b
  P : NowAgreeA ar Clock
  hClock : Clock a σ.machineState
  hnd : numDomains = 1
  V : ValidMachineTimeA σ
  C : CounterStepA σ
  CI : CurInvA σ
  R : OffReadyA σ
  Act : ActIdleA σ
  hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState
  hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄
  hEnt : ChargeEntryA st Ac s
  hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc
  hct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      ActivateStateOKA x.tcbState
  hsch : ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      schedulable σ1.curThread σ1 = true
  hCharge : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) →
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes hPl.ipa m
          r.2.1 r.2.2 τ ⦄
  line : ∀ b s' a' τ,
      (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) = ok (b, s', a') →
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
      IrqLineBaseA st s' irq
  hres : EntryIrqAgreeA irq
  orc : ∀ b s' a' τ,
      (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) = ok (b, s', a') →
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
      OracleIrqA irq τ
  arch : ArchSwFA st ar
  PF : FinPlatA ar AR'
  hGap : ∀ s' a' τ, kBodyA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) = ok (s', a') →
      ((), τ) ∈ (kOpA (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view
  hNat : ∀ s' a' τ, kBodyA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) = ok (s', a') →
      ((), τ) ∈ (kOpA (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM

/-- The premises give `kernelEntryIrq_recGA`'s conclusion. -/
theorem IrqEntryHyps.concl {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
    {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {m : McState}
    {Cs : Set U64} {Clock : A → MachineState → Prop} {s : S} {a : A} {σ : State Unit}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView} {irq : U64}
    (h : IrqEntryHyps st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Cs Clock s a σ tm view irq) :
    kCodeA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
      StepPostA (KExitA st ar AR' h.hPl.ipa m) (fl4CallKernel kLimitA view false .interrupt) σ out ⦄ :=
  kernelEntryIrq_recGA h.hA h.hPl h.IE h.h1 h.hCs h.hZ h.hmbA h.hag h.hmax h.htu h.v2 irq h.J h.sact h.noSwitch h.hvp h.P h.hClock h.hnd h.V h.C h.CI h.R h.Act h.hNow h.hAr h.hEnt h.hni h.hct h.hsch h.hCharge h.line h.hres h.orc h.arch h.PF h.hGap h.hNat

end

section

/-- **`kernelEntryIrq_recGA` at the witness** (module docstring): the premises and the conclusion at one state. -/
theorem wit_top_irq (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (O : OpaqueWA)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witISA mt sl uw).machineState) :
    ∃ Hy : IrqEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        witZA.Cs WClock (witS r wNow mt sl uw) a (witISA mt sl uw) Wit2.witTm
        (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a
          (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))) wIrq,
      kCodeA bst AR1 (witS r wNow mt sl uw) a (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
        StepPostA (KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1))
          (fl4CallKernel kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a
              (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))) false .interrupt)
          (witISA mt sl uw) out ⦄ := by
  have J := wit_irqJ O hsl hr a (uw := uw) (mt := mt) (r := r)
  let Hy : IrqEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        witZA.Cs WClock (witS r wNow mt sl uw) a (witISA mt sl uw) Wit2.witTm
        (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a
          (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))) wIrq :=
    { hA := Wit2.ar1_total
      hPl := Wit2.ar1_plat
      IE := ⟨Wit2.ar1_irqArch O, O.maxIRQ⟩
      h1 := O.nodes
      hCs := wit_hCs O
      hZ := rfl
      hmbA := Wit2.ar1_fl4MinBudget O
      hag := O.hag
      hmax := O.max
      htu := (Wit2.ar1_faultEnv (st := bst) O witZA (wit_hCs O)).htu
      v2 := O.v2
      J := J.toJStage3A
      sact := J.sact
      noSwitch := J.noSwitch
      hvp := wit_hvp
      P := Wit2.ar1_now
      hClock := ha
      hnd := O.nd
      V := J.validTime
      C := BitVec.le_refl _
      CI := J.curInv
      R := J.offReady
      Act := J.actIdle
      hNow := O.hNow _ rfl
      hAr := WP.spec_mono (Fl4ProofsA64.P0.sched.update_timestamp.p0 bst AR1 _ a bstTotal Wit2.ar1_total)
        fun _ _ => trivial
      hEnt := J.chargeEntryA
      hni := J.curScNotIdle
      hct := fun _ x hx => (J.curRunA hx).elim Or.inl fun h => Or.inr (Or.inl h)
      hsch := fun σ1 e suf => by
        rw [wit_hsufI O hsl e] at suf
        exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide)
      hCharge := fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
        rw [wit_hsufI O hsl e] at suf
        exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide)
      line := fun b s' a' τ eb _ => by
        obtain ⟨a1, e1, ecb, -⟩ := wit_budgetIdI O hsl hr a ha (uw := uw) (mt := mt) (r := r)
        have hb : (do let (s0, a0) ← sched.update_timestamp bst AR1 (witS r wNow mt sl uw) a
                      sched.check_budget bst AR1 s0 a0) = ok (true, witS r wNow mt sl uw, a1) := by
          simp only [e1, bind_ok, uncurry_apply_pair]; exact ecb
        have e := ok_inj_ff (eb.symm.trans hb)
        have hs : s' = witS r wNow mt sl uw := congrArg (fun p => p.2.1) e
        subst hs
        exact wit_lineBase O hsl hr a
      hres := wit_hres
      orc := fun b s' a' τ eb ebs => by
        obtain ⟨a1, e1, ecb, cbσ⟩ := wit_budgetIdI O hsl hr a ha (uw := uw) (mt := mt) (r := r)
        have eX := Sched.fl4UpdateTimestamp_eqA (witISA mt sl uw)
        rw [nd_bind_oneSc eX, cbσ _ eX] at ebs
        have hτ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ebs))).2
        subst hτ
        exact wit_orc hL eX
      arch := Wit2.witArchSwOf
      PF := Wit2.ar1_finPlat O
      hGap := Wit2.wit2b_hGapA (st := bst) (AR' := fun _ _ => True) (m := w1MA IB 1) O Wit2.witArchSwOf (wit_hCs O)
        (witS r wNow mt sl uw) a (witISA mt sl uw)
        (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false))
      hNat := hNat_of_noVmA fun _ _ _ _ op _ => wit_bodyNoVmI hL O hsl hr a ha op }
  exact ⟨Hy, Hy.concl⟩

/-- **`kernelEntryIrq_recVmGA` at the witness** (A64 P6 guest-A A3): the guest-run-capable interrupt top, whose entry facts
are `ChargeEntryVmA` and which needs no `SActA`, is satisfied at `wit_top_irq`'s state (a root-TCB caller that is *not* in
`runningVM`). This shows the new binder list is consistent with the old witness; it does **not** inhabit a guest-run caller:
that needs the unified live-VCPU witness world (A1w). The exhausted-budget plug-in is vacuous here as in `wit_top_irq`. -/
theorem wit_top_irqVm (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (O : OpaqueWA)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witISA mt sl uw).machineState) :
    kCodeA bst AR1 (witS r wNow mt sl uw) a (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
      StepPostA (KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1))
        (fl4CallKernel kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a
            (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))) false .interrupt)
        (witISA mt sl uw) out ⦄ := by
  obtain ⟨Hy, -⟩ := wit_top_irq hL O hsl hr a ha (uw := uw) (mt := mt) (r := r)
  rw [fl4CallKernel_interruptA]
  exact kernelEntry_recGA Hy.hA Hy.hPl Hy.arch Hy.hCs Hy.PF _ a _ (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false))
    trivial
    (interruptBodyVmA Hy.hA Hy.hPl Hy.IE Hy.h1 Hy.hCs Hy.hZ Hy.hmbA Hy.hag Hy.hmax Hy.htu Hy.v2 wIrq Hy.J Hy.noSwitch
      Hy.hvp Hy.P Hy.hClock Hy.hnd Hy.V Hy.C Hy.CI Hy.R Hy.Act Hy.hNow Hy.hAr Hy.hEnt.toVm Hy.hni Hy.hct Hy.hsch
      (fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
        rw [wit_hsufI O hsl e] at suf
        exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
      Hy.line Hy.hres Hy.orc) Hy.hGap Hy.hNat

/-- **Non-vacuity of `kernelEntryIrq_recGA`**: with `OpaqueWA` and the oracle fact `hL` (the witness world `OpaqueWIrqA`),
every premise is satisfied at one state: the root TCB's entry, line 5 accepted. -/
theorem wit_irq_nonvacuous (O : OpaqueWA) (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      Nonempty (IrqEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        witZA.Cs WClock (witS r wNow mt sl uw) a (witISA mt sl uw) Wit2.witTm
        (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a
          (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))) wIrq) := by
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨Hy, -⟩ := wit_top_irq hL O (r := r) (mt := 0#u64) (sl := ⟨Fl4SpecA64.MIN_BUDGET⟩) (uw := fun _ => 0#u64)
    (BitVec.le_refl _) hr (witA0 (witISA 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ (fun _ => 0#u64)).machineState) rfl
  exact ⟨r, 0#u64, ⟨Fl4SpecA64.MIN_BUDGET⟩, fun _ => 0#u64, _, ⟨Hy⟩⟩

end

end

end Fl4ProofsA64.P3.Wit
