/-
P4 (DESIGN.md §9), confidentiality **W11-B1, AArch64: the guest-exit entry at the pair** (`ConfEntryRunExitA`, over `ConfEntryWitSA`).

The second closed AArch64 Rust-level two-run non-interference theorem, on `fl4CallKernelRunExit` (a `RunExit` with `stop ≠ vppi`, the root task
running with no VCPU: `complete_run`'s `none` arm), at the pair `witS … mt` / `witS … mt'` (the Rust stores differ in the idle SC's budget).

* `cere_outs`: the exact outcome set of `fl4HandleVcpuRunExit e >>= fl4Finish` from any state (of any extension `Z`) with the abstract part of `witSA`:
  the timestamp (`updateTimeStamp`), `fl4CompleteRun` (identity: no run VCPU), `checkBudget` (sufficient), then the finish (`outs_fl4Finish`).
  There is no interrupt: no oracle premise (`hL` of `witPair_closed` is dropped).
* `cere_detEmb`, `cere_hEV`: `DetEmb` and the `DetExt` two-run relation, as in `ConfEntryIrqA`.
* `witPair_runExit_closed`: P3's `wit_exitHyps.concl` at both runs and `conf2_spec`, at `aagW` / `Lb3.mid` (`ConfEntryWitSA`).

Named premises: [P] `OpaqueWA`, and the witness's clock / shape facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no free hook. New module.
-/
import Fl4ProofsA64.P4.ConfEntryIrqA
import Fl4ProofsA64.P4.ConfEntryWitSA
import Fl4ProofsA64.P3.A64Wit3TopA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

/-- **The guest-exit entry**: `fl4CallKernelRunExit` unfolded as the exit handler followed by the finish. -/
abbrev cereOp {Z : Type} [StateExt Z] (e : RunExit) (limit : Nat) (timer : State Z → Fl4TimerView) : SMonad Z Unit :=
  fl4HandleVcpuRunExit e >>= fun _ => fl4Finish limit timer

theorem cere_eq_callKernel {Z : Type} [StateExt Z] (e : RunExit) (limit : Nat) (timer : State Z → Fl4TimerView) :
    fl4CallKernelRunExit limit timer e = cereOp e limit timer := rfl

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

theorem cere_tsFacts {m : U64} {s : State Z} (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) :
    (tsS s).curSc = specPtr (bwv SCb) ∧ (tsS s).kheap = (witSA wNow m sl uw).kheap ∧ (tsS s).consumedTime = 0 := by
  have e : ∀ {α : Type} (f : AbstractState → α), f s.toAbstractState = f (witSA wNow m sl uw).toAbstractState :=
    fun f => congrArg f hW
  refine ⟨(e AbstractState.curSc).trans rfl, e AbstractState.kheap, ?_⟩
  have h1 := e AbstractState.consumedTime
  have h2 := e AbstractState.curTime
  have h3 := e AbstractState.machineState
  show s.consumedTime + (rawTick s.machineState - s.curTime) = 0
  rw [h1, h2, h3]
  have hr : rawTick (witSA wNow m sl uw).machineState = wNow.bv := rfl
  show (0 : Ticks) + (rawTick (witSA wNow m sl uw).machineState - wNow.bv) = 0
  rw [hr]; simp

theorem cere_finPre {m : U64} {s : State Z} (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) :
    FinPreI sl (tsS s) := by
  have e : ∀ {α : Type} (f : AbstractState → α), f s.toAbstractState = f (witSA wNow m sl uw).toAbstractState :=
    fun f => congrArg f hW
  have hk : s.kheap = (witSA wNow m sl uw).kheap := e AbstractState.kheap
  obtain ⟨-, -, hc⟩ := cere_tsFacts (sl := sl) (uw := uw) hW
  refine
    { ct := (e AbstractState.curThread).trans rfl
      cs := (e AbstractState.curSc).trans rfl
      rq := (e AbstractState.releaseQueue).trans rfl
      act := (e AbstractState.schedulerAction).trans rfl
      rt := (e AbstractState.reprogramTimer).trans rfl
      cons := hc
      tcb := ?_
      sc := ?_
      nb := ?_ }
  · show s.kheap _ = _
    rw [hk]
    show Function.update _ _ _ _ = _
    rw [Function.update_self]
  · show s.kheap _ = _
    rw [hk]
    show Function.update _ _ _ _ = _
    rw [Function.update_of_ne sc_ne_rt]
    exact w1KA_sc
  · intro t tc ht
    have h2 : s.kheap t = some (.tcb tc) := ht
    rw [hk] at h2
    have ht' : (witISA m sl uw).kheap t = some (.tcb tc) := h2
    rcases witI_kind ht' with ⟨-, -, t', ht1, e1⟩ | ⟨-, e1⟩ | ⟨-, e1⟩ | ⟨-, e1⟩ | ⟨-, -, e1 | e1 | e1 | ⟨-, e1⟩ | e1⟩
    · cases e1; rcases ht1 with rfl | rfl <;> rfl
    · cases e1
    · cases e1; rfl
    all_goals cases e1

/-- **`update_time_stamp`**: the state `tsS`. -/
theorem cere_outs_updateTimeStamp (O : OpaqueWA) {s : State Z}
    (hl : s.machineState.lastMachineTime = fl4RawCounterOracle (s.machineState.timeState + 1)) :
    Outs (Fl4SpecA64.updateTimeStamp : SMonad Z Unit) s {((), tsS s)} := by
  unfold Fl4SpecA64.updateTimeStamp
  have hN : Fl4SpecA64.getCurrentTime s.machineState = fl4ReadRawCounter s.machineState := (O.hNow _ hl).symm
  have h1 : Outs (doMachineOp Fl4SpecA64.getCurrentTime : SMonad Z Word64) s
      {(rawTick s.machineState, {s with machineState := rawMs s.machineState})} := by
    refine Outs.congr' (Outs.doMachineOp' Fl4SpecA64.getCurrentTime s) ?_
    rw [hN]
    ext y; constructor
    · rintro ⟨ms', hm, hy⟩
      have hm' : (y.1, ms') = (rawTick s.machineState, rawMs s.machineState) := hm
      obtain ⟨e1, e2⟩ := Prod.mk.inj hm'
      exact Prod.ext e1 (by rw [hy, e2])
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨rawMs s.machineState, by rw [hy]; rfl, by rw [hy]⟩
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curTime) s) ?_
  refine Outs.bind1 h1 ?_
  refine Outs.bind1 (Outs.pure' _ _) ?_
  refine Outs.bind1 (Outs.modify' _ _) ?_
  refine Outs.bind1 (Outs.modify' _ _) ?_
  refine Outs.bind1 (Outs.gets' _ _) ?_
  refine Outs.congr' (Outs.when_false (by rw [O.nd]; decide) _) ?_
  simp only [tsS, fl4TimestampState, O.nd]
  rfl

theorem cere_outs_checkBudget (O : OpaqueWA) {s : State Z} (hcs : s.curSc = specPtr (bwv SCb))
    (hsc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)) (hcons : s.consumedTime = 0)
    (hsuf : Fl4SpecA64.refillSufficient 0 (refillHd (rootScA wNow sl)) = true) :
    Outs (Fl4SpecA64.checkBudget : SMonad Z Bool) s {(true, s)} := by
  unfold Fl4SpecA64.checkBudget
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curSc) s) ?_
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.consumedTime) s) ?_
  have hf : Fl4SpecA64.readScRefillSufficient (Z := Z) s.curSc s.consumedTime s = some true := by
    have hne : (rootScA wNow sl).scRefills ≠ [] := by simp [rootScA]
    rw [hcs, hcons]
    simp [Fl4SpecA64.readScRefillSufficient, readRefillHead, readSchedContext, readObject, hsc, Lookup.oassert, Lookup.oreturn, Bind.bind, ReaderT.bind, hne] <;> first | exact hsuf | simpa using hsuf
  refine Outs.bind1 (m := Fl4SpecA64.getScRefillSufficient s.curSc s.consumedTime) (a := true) (s' := s) (Outs.getsThe' s hf) ?_
  rw [if_pos rfl]
  refine Outs.bind1 (Outs.gets' isCurDomainExpired s) ?_
  have : isCurDomainExpired s = false := by simp [isCurDomainExpired, O.nd]
  rw [this]
  exact Outs.pure' _ _

/-- **`complete_run` without a run VCPU** is the identity. -/
theorem cere_outs_complete {s : State Z} (hct : s.curThread = specPtr (bwv RTb))
    (htcb : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy))) (stop : RunStop) (w1 w2 w3 : Word) :
    Outs (fl4CompleteRun s.curThread stop w1 w2 w3 : SMonad Z Unit) s {((), s)} := by
  unfold fl4CompleteRun
  have hg : Outs (getRunVcpu s.curThread : SMonad Z (Option ObjRef)) s {(none, s)} := by
    unfold getRunVcpu threadGet
    have hg : getTcb (Z := Z) s.curThread s = some (witTcbA WitMsg.copy) := by simp [getTcb, readObject, hct, htcb]
    exact Outs.bind1 (m := NonDet.getsThe (getTcb s.curThread)) (a := witTcbA WitMsg.copy) (s' := s) (Outs.getsThe' s hg)
      (Outs.pure' _ _)
  refine Outs.bind1 hg ?_
  exact Outs.pure' _ _

/-- **The exit handler** (`stop ≠ vppi`, no run VCPU) leaves the state `tsS s`. -/
theorem cere_outs_handle (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (e : RunExit) (hne : e.stop ≠ .vppi) :
    Outs (fl4HandleVcpuRunExit e : SMonad Z Unit) s {((), tsS s)} := by
  have hms : s.machineState = (witSA wNow m sl uw).machineState := congrArg AbstractState.machineState hW
  have hl : s.machineState.lastMachineTime = fl4RawCounterOracle (s.machineState.timeState + 1) := by
    rw [hms]; rfl
  have hP := cere_finPre (sl := sl) (uw := uw) hW
  obtain ⟨hcs, hkh, hcons⟩ := cere_tsFacts (sl := sl) (uw := uw) hW
  have hsc : (tsS s).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := hP.sc
  have hsuf : Fl4SpecA64.refillSufficient 0 (refillHd (rootScA wNow sl)) = true := by
    simp [Fl4SpecA64.refillSufficient, Fl4SpecA64.refillCapacity, refillHd, rootScA, hsl, Fl4SpecA64.the]
  unfold fl4HandleVcpuRunExit
  refine Outs.bind1 (cere_outs_updateTimeStamp O hl) ?_
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) _) ?_
  refine Outs.bind1 (Outs.when_false hne _) ?_
  have hc := cere_outs_complete (s := tsS s) hP.ct hP.tcb e.stop e.w1 e.w2 e.w3
  refine Outs.bind1 hc ?_
  refine Outs.bind1 (cere_outs_checkBudget O (s := tsS s) hcs hsc hcons hsuf) ?_
  exact Outs.pure' _ _

/-- **The outcomes of the guest-exit entry at the pair's states**, for any extension. -/
theorem cere_outs (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (e : RunExit) (hne : e.stop ≠ .vppi) (limit : Nat)
    (timer : State Z → Fl4TimerView) :
    Outs (cereOp e limit timer) s (FinOut timer sl (tsS s)) :=
  Outs.bind1 (cere_outs_handle O hsl hW e hne) (outs_fl4Finish (cere_finPre hW) O.nd limit timer)

end

/-! ### The two-run relation of the entry (`DetExt`) -/

section
variable {L : Type}

theorem cere_states_ts {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) : StatesEquivFor P Q R S (tsS s) (tsS t) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem cere_reads_ts {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) : ReadsEquiv aag (tsS s) (tsS t) where
  states := fun d hd => cere_states_ts (h.states d hd)
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := h.irqState
  curTime := by show rawTick s.machineState = rawTick t.machineState; unfold rawTick; rw [h.timeState]
  consumedTime := by
    simp only [tsS, fl4TimestampState, rawMs, rawTick, h.timeState, h.consumedTime, h.curTime]
  domainTime := by
    simp only [tsS, fl4TimestampState, rawMs, rawTick]
    simp only [h.domainTime, h.curTime, h.timeState]
    all_goals first | rfl | congr
  domSched := h.domSched
  curSc := fun hc => h.curSc hc
  workUnits := h.workUnits
  timeState := by show s.machineState.timeState + 1 = t.machineState.timeState + 1; rw [h.timeState]
  lastMachineTime := by show rawTick s.machineState = rawTick t.machineState; unfold rawTick; rw [h.timeState]
  irqMasks := h.irqMasks
  releaseQueue := h.releaseQueue

theorem cere_affects_ts {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) :
    AffectsEquiv aag l (tsS s) (tsS t) := fun hc => cere_states_ts (h hc)

end

section
variable {L : Type} {r mt mt' sl : U64} {uw : U64 → U64} {a a' : WA} {stop : U64} {stopSpec : RunStop} {w1 w2 w3 : U64}

/-- The timer view of the exit run from `witS … m`. -/
abbrev cereView (r m sl : U64) (uw : U64 → U64) (a : WA) (stop : U64) (stopSpec : RunStop) (w1 w2 w3 : U64) :
    State Unit → Fl4TimerView :=
  gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow m sl uw) a (kRunExitE stop w1 w2 w3 stopSpec))

/-- The exit's spec entry at `Unit`, as P3's top states it, and its `DetExt` counterpart. -/
abbrev cereOpU (r m sl : U64) (uw : U64 → U64) (a : WA) (stop : U64) (stopSpec : RunStop) (w1 w2 w3 : U64) :
    NonDet (State Unit) Unit :=
  cereOp (Z := Unit) ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ kLimitA (cereView r m sl uw a stop stopSpec w1 w2 w3)

abbrev cereOpD (r m sl : U64) (uw : U64 → U64) (a : WA) (stop : U64) (stopSpec : RunStop) (w1 w2 w3 : U64) :
    NonDet (State DetExt) Unit :=
  cereOp (Z := DetExt) ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ kLimitA (fun s => cereView r m sl uw a stop stopSpec w1 w2 w3 (trunc s))

theorem cere_detEmb (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hne : stopSpec ≠ .vppi) :
    DetEmb (cereOpU r mt sl uw a stop stopSpec w1 w2 w3) (cereOpD r mt sl uw a stop stopSpec w1 w2 w3) (witSA wNow mt sl uw)
      (fun _ => True) := by
  intro τ hτ _
  have eU := cere_outs (Z := Unit) (s := witSA wNow mt sl uw) (m := mt) (uw := uw) O hsl rfl ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ hne kLimitA
    (cereView r mt sl uw a stop stopSpec w1 w2 w3)
  have eD := cere_outs (Z := DetExt) (s := emb (witSA wNow mt sl uw)) (m := mt) (uw := uw) O hsl rfl ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ hne kLimitA
    (fun s => cereView r mt sl uw a stop stopSpec w1 w2 w3 (trunc s))
  obtain ⟨x, hx, hxe⟩ := (eU ((), τ)).1 hτ
  have hτe : τ = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxe).2
  rcases hx with ⟨hk, hx⟩ | ⟨hk, ms', hms, hx⟩
  · refine ⟨{tsS (emb (witSA wNow mt sl uw)) with reprogramTimer := false},
      (eD _).2 ⟨((), tsS (emb (witSA wNow mt sl uw))), Or.inl ⟨hk, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl
  · refine ⟨{(({tsS (emb (witSA wNow mt sl uw)) with machineState := ms'}) : State DetExt) with reprogramTimer := false},
      (eD _).2 ⟨((), {tsS (emb (witSA wNow mt sl uw)) with machineState := ms'}), Or.inr ⟨hk, ms', hms, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl

theorem cere_hEV (aag : PASA L) (l : L) (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hne : stopSpec ≠ .vppi)
    (hRE : ReadsEquiv aag (witSA wNow mt sl uw) (witSA wNow mt' sl uw))
    (hAE : AffectsEquiv aag l (witSA wNow mt sl uw) (witSA wNow mt' sl uw)) :
    ∀ x ∈ (cereOpD r mt sl uw a stop stopSpec w1 w2 w3 (emb (witSA wNow mt sl uw))).1,
      ∀ y ∈ (cereOpD r mt' sl uw a' stop stopSpec w1 w2 w3 (emb (witSA wNow mt' sl uw))).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  have eD₁ := cere_outs (Z := DetExt) (s := emb (witSA wNow mt sl uw)) (m := mt) (uw := uw) O hsl rfl ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ hne kLimitA
    (fun s => cereView r mt sl uw a stop stopSpec w1 w2 w3 (trunc s))
  have eD₂ := cere_outs (Z := DetExt) (s := emb (witSA wNow mt' sl uw)) (m := mt') (uw := uw) O hsl rfl ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ hne kLimitA
    (fun s => cereView r mt' sl uw a' stop stopSpec w1 w2 w3 (trunc s))
  obtain ⟨r₁, h₁⟩ := finOut_mr ((eD₁ x).1 hx)
  obtain ⟨r₂, h₂⟩ := finOut_mr ((eD₂ y).1 hy)
  have hb : ReadsEquiv aag (tsS (emb (witSA wNow mt sl uw))) (tsS (emb (witSA wNow mt' sl uw))) := cere_reads_ts hRE.emb
  have ha : AffectsEquiv aag l (tsS (emb (witSA wNow mt sl uw))) (tsS (emb (witSA wNow mt' sl uw))) := cere_affects_ts hAE.emb
  rw [h₁, h₂]
  exact ⟨(ReadsEquiv.of_mr aag _ r₁ false).symm.trans (hb.trans (ReadsEquiv.of_mr aag _ r₂ false)),
    (AffectsEquiv.of_mr aag l _ r₁ false).symm.trans (ha.trans (AffectsEquiv.of_mr aag l _ r₂ false))⟩

/-- **The second closed AArch64 Rust-level two-run non-interference theorem** (the guest exit, `stop ≠ vppi`, no VCPU): P3's
`kernelEntry_runExitA` (`wit_exitHyps.concl`) at both Rust stores `witS … mt` / `witS … mt'`, with `conf2_spec` at the three-label policy
`aagW` and label `mid`, `DetEmb` (`cere_detEmb`) and `hEV` (`cere_hEV`) discharged. Named premises: [P] `OpaqueWA`, the witness clock / shape
facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. -/
theorem witPair_runExit_closed (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (h : mt ≠ mt') (a a' : WA)
    (ha : WClock a (witSA wNow mt sl uw).machineState) (ha' : WClock a' (witSA wNow mt' sl uw).machineState)
    (hstop : stop.bv = stopSpec.word) (hne : stopSpec ≠ .vppi) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (kRunExitE stop w1 w2 w3 stopSpec)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (kRunExitE stop w1 w2 w3 stopSpec)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ (cereOpU r mt sl uw a stop stopSpec w1 w2 w3 (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ (cereOpU r mt' sl uw a' stop stopSpec w1 w2 w3 (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have H₁ := (wit_exitHyps O hsl hr a ha hstop hne w1 w2 w3).concl
  have H₂ := (wit_exitHyps O hsl hr a' ha' hstop hne w1 w2 w3).concl
  exact conf2_spec aagW Lb3.mid H₁ H₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cere_detEmb O hsl hne) (cere_detEmb O hsl hne) (cere_hEV aagW Lb3.mid O hsl hne hRE hAE)

end

end

end Fl4ProofsA64.P4
