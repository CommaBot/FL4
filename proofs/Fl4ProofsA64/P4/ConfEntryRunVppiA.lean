/-
P4 (DESIGN.md §9), confidentiality **W11-B1', AArch64: the guest VPPI exit at the pair** (`ConfEntryRunVppiA`, over `ConfEntryRunExitA`).

`fl4CallKernelRunExit` with `stop = vppi` (`kRunVppiE irq`, the root task running with no VCPU): `fl4HandleVcpuRunExit` additionally masks the line
`ucast irqLen irq` (`maskInterrupt true`, a deterministic machine update of `irqMasks`), so its one outcome is `cervMask (tsS s) i`.

* `cerv_outs`: the exact outcome set of the entry (`outs_fl4Finish` from the masked state: `FinPreI` does not read the machine state).
* `cerv_detEmb`, `cerv_hEV`: as in `ConfEntryRunExitA`; the mask is the same update in both runs, so `ReadsEquiv` / `AffectsEquiv` carry over.
* `witPair_runVppi_closed`: P3's `wit_vppiHyps.concl` at both runs and `conf2_spec`, at `aagW` / `Lb3.mid`.

Named premises: [P] `OpaqueWA`, and the witness clock / shape facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. New module.
-/
import Fl4ProofsA64.P4.ConfEntryRunExitA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

/-- The state after the VPPI line `i` is masked. -/
def cervMask {Z : Type} [StateExt Z] (s : State Z) (i : Irq) : State Z :=
  {s with machineState := {s.machineState with irqMasks := Function.update s.machineState.irqMasks i true}}

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

theorem cerv_outs_mask (i : Irq) (s : State Z) :
    Outs (doMachineOp (maskInterrupt true i) : SMonad Z Unit) s {((), cervMask s i)} := by
  refine Outs.congr' (Outs.doMachineOp' (maskInterrupt true i) s) ?_
  ext y; constructor
  · rintro ⟨ms', hm, hy⟩
    have hm' : (y.1, ms') = ((), {s.machineState with irqMasks := Function.update s.machineState.irqMasks i true}) := hm
    obtain ⟨e1, e2⟩ := Prod.mk.inj hm'
    rw [Set.mem_singleton_iff]
    exact Prod.ext e1 (by rw [hy, e2]; rfl)
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    exact ⟨_, by rw [hy]; rfl, by rw [hy]; rfl⟩

theorem cerv_of_bind_gets {α β : Type} {g : State Z → α} {f : α → NonDet (State Z) β} {s : State Z} {S : Set (β × State Z)}
    (h : Outs (NonDet.bind (NonDet.gets g) f) s S) : Outs (f (g s)) s S :=
  fun x => ⟨fun hx => (h x).1 ⟨(g s, s), rfl, hx⟩, fun hx => by
    obtain ⟨y, hy, hy'⟩ := (h x).2 hx
    obtain rfl : y = (g s, s) := hy
    exact hy'⟩

theorem cerv_finPre {x : State Z} (h : FinPreI sl x) (i : Irq) : FinPreI sl (cervMask x i) :=
  { ct := h.ct, cs := h.cs, rq := h.rq, act := h.act, rt := h.rt, cons := h.cons, tcb := h.tcb, sc := h.sc, nb := h.nb }

/-- **The VPPI exit handler** (no run VCPU): the timestamp, the line masked, the budget check. -/
theorem cerv_outs_handle (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (irq : U64) :
    Outs (fl4HandleVcpuRunExit ⟨.vppi, irq.bv, 0, 0⟩ : SMonad Z Unit) s
      {((), cervMask (tsS s) (ucast irqLen irq.bv))} := by
  have hms : s.machineState = (witSA wNow m sl uw).machineState := congrArg AbstractState.machineState hW
  have hl : s.machineState.lastMachineTime = fl4RawCounterOracle (s.machineState.timeState + 1) := by
    rw [hms]; rfl
  have hP := cere_finPre (sl := sl) (uw := uw) hW
  have hP2 := cerv_finPre hP (ucast irqLen irq.bv)
  have hsuf : Fl4SpecA64.refillSufficient 0 (refillHd (rootScA wNow sl)) = true := by
    simp [Fl4SpecA64.refillSufficient, Fl4SpecA64.refillCapacity, refillHd, rootScA, hsl, Fl4SpecA64.the]
  unfold fl4HandleVcpuRunExit
  refine Outs.bind1 (cere_outs_updateTimeStamp O hl) ?_
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) _) ?_
  refine Outs.bind1 (a := ()) (s' := cervMask (tsS s) (ucast irqLen irq.bv)) ?_ ?_
  · unfold NonDet.when
    rw [if_pos (show RunExit.stop ⟨.vppi, irq.bv, 0, 0⟩ = RunStop.vppi from rfl)]
    have hg : Outs (getRunVcpu (tsS s).curThread : SMonad Z (Option ObjRef)) (tsS s) {(none, tsS s)} := by
      unfold getRunVcpu threadGet
      have hg : getTcb (Z := Z) (tsS s).curThread (tsS s) = some (witTcbA WitMsg.copy) := by
        simp [getTcb, readObject, hP.ct, hP.tcb]
      exact Outs.bind1 (m := NonDet.getsThe (getTcb (tsS s).curThread)) (a := witTcbA WitMsg.copy) (s' := tsS s)
        (Outs.getsThe' (tsS s) hg) (Outs.pure' _ _)
    refine Outs.bind1 hg ?_
    refine Outs.bind1 (Outs.pure' _ _) ?_
    have A := cerv_outs_mask (Z := Z) (ucast irqLen irq.bv) (tsS s)
    unfold doMachineOp at A
    exact cerv_of_bind_gets A
  · refine Outs.bind1 (cere_outs_complete (s := cervMask (tsS s) (ucast irqLen irq.bv)) hP2.ct hP2.tcb _ _ _ _) ?_
    have hsuf' := hsuf
    refine Outs.bind1 (cere_outs_checkBudget O (s := cervMask (tsS s) (ucast irqLen irq.bv)) hP2.cs hP2.sc hP2.cons hsuf) ?_
    exact Outs.pure' _ _

theorem cerv_outs (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (irq : U64) (limit : Nat)
    (timer : State Z → Fl4TimerView) :
    Outs (cereOp ⟨.vppi, irq.bv, 0, 0⟩ limit timer) s (FinOut timer sl (cervMask (tsS s) (ucast irqLen irq.bv))) :=
  Outs.bind1 (cerv_outs_handle O hsl hW irq)
    (outs_fl4Finish (cerv_finPre (cere_finPre hW) _) O.nd limit timer)

end

/-! ### The two-run relation of the entry (`DetExt`) -/

section
variable {L : Type}

theorem cerv_states_mask {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (i : Irq) : StatesEquivFor P Q R S (cervMask s i) (cervMask t i) where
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

theorem cerv_reads_mask {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (i : Irq) :
    ReadsEquiv aag (cervMask s i) (cervMask t i) where
  states := fun d hd => cerv_states_mask (h.states d hd) i
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := h.irqState
  curTime := h.curTime
  consumedTime := h.consumedTime
  domainTime := h.domainTime
  domSched := h.domSched
  curSc := fun hc => h.curSc hc
  workUnits := h.workUnits
  timeState := h.timeState
  lastMachineTime := h.lastMachineTime
  irqMasks := by
    show Function.update s.machineState.irqMasks i true = Function.update t.machineState.irqMasks i true
    rw [h.irqMasks]
  releaseQueue := h.releaseQueue

theorem cerv_affects_mask {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (i : Irq) :
    AffectsEquiv aag l (cervMask s i) (cervMask t i) := fun hc => cerv_states_mask (h hc) i

end

section
variable {L : Type} {r mt mt' sl : U64} {uw : U64 → U64} {a a' : WA} {irq : U64}

/-- The timer view of the VPPI run from `witS … m`. -/
abbrev cervView (r m sl : U64) (uw : U64 → U64) (a : WA) (irq : U64) : State Unit → Fl4TimerView :=
  gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow m sl uw) a (kRunVppiE irq))

abbrev cervOpU (r m sl : U64) (uw : U64 → U64) (a : WA) (irq : U64) : NonDet (State Unit) Unit :=
  cereOp (Z := Unit) ⟨.vppi, irq.bv, 0, 0⟩ kLimitA (cervView r m sl uw a irq)

abbrev cervOpD (r m sl : U64) (uw : U64 → U64) (a : WA) (irq : U64) : NonDet (State DetExt) Unit :=
  cereOp (Z := DetExt) ⟨.vppi, irq.bv, 0, 0⟩ kLimitA (fun s => cervView r m sl uw a irq (trunc s))

theorem cerv_detEmb (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) :
    DetEmb (cervOpU r mt sl uw a irq) (cervOpD r mt sl uw a irq) (witSA wNow mt sl uw) (fun _ => True) := by
  intro τ hτ _
  have eU := cerv_outs (Z := Unit) (s := witSA wNow mt sl uw) (m := mt) (uw := uw) O hsl rfl irq kLimitA (cervView r mt sl uw a irq)
  have eD := cerv_outs (Z := DetExt) (s := emb (witSA wNow mt sl uw)) (m := mt) (uw := uw) O hsl rfl irq kLimitA
    (fun s => cervView r mt sl uw a irq (trunc s))
  obtain ⟨x, hx, hxe⟩ := (eU ((), τ)).1 hτ
  have hτe : τ = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxe).2
  rcases hx with ⟨hk, hx⟩ | ⟨hk, ms', hms, hx⟩
  · refine ⟨{cervMask (tsS (emb (witSA wNow mt sl uw))) (ucast irqLen irq.bv) with reprogramTimer := false},
      (eD _).2 ⟨((), cervMask (tsS (emb (witSA wNow mt sl uw))) (ucast irqLen irq.bv)), Or.inl ⟨hk, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl
  · refine ⟨{(({cervMask (tsS (emb (witSA wNow mt sl uw))) (ucast irqLen irq.bv) with machineState := ms'}) : State DetExt) with
        reprogramTimer := false},
      (eD _).2 ⟨((), {cervMask (tsS (emb (witSA wNow mt sl uw))) (ucast irqLen irq.bv) with machineState := ms'}),
        Or.inr ⟨hk, ms', hms, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl

theorem cerv_hEV (aag : PASA L) (l : L) (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hRE : ReadsEquiv aag (witSA wNow mt sl uw) (witSA wNow mt' sl uw))
    (hAE : AffectsEquiv aag l (witSA wNow mt sl uw) (witSA wNow mt' sl uw)) :
    ∀ x ∈ (cervOpD r mt sl uw a irq (emb (witSA wNow mt sl uw))).1,
      ∀ y ∈ (cervOpD r mt' sl uw a' irq (emb (witSA wNow mt' sl uw))).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  have eD₁ := cerv_outs (Z := DetExt) (s := emb (witSA wNow mt sl uw)) (m := mt) (uw := uw) O hsl rfl irq kLimitA
    (fun s => cervView r mt sl uw a irq (trunc s))
  have eD₂ := cerv_outs (Z := DetExt) (s := emb (witSA wNow mt' sl uw)) (m := mt') (uw := uw) O hsl rfl irq kLimitA
    (fun s => cervView r mt' sl uw a' irq (trunc s))
  obtain ⟨r₁, h₁⟩ := finOut_mr ((eD₁ x).1 hx)
  obtain ⟨r₂, h₂⟩ := finOut_mr ((eD₂ y).1 hy)
  have hb : ReadsEquiv aag (cervMask (tsS (emb (witSA wNow mt sl uw))) (ucast irqLen irq.bv))
      (cervMask (tsS (emb (witSA wNow mt' sl uw))) (ucast irqLen irq.bv)) :=
    cerv_reads_mask (cere_reads_ts hRE.emb) _
  have ha : AffectsEquiv aag l (cervMask (tsS (emb (witSA wNow mt sl uw))) (ucast irqLen irq.bv))
      (cervMask (tsS (emb (witSA wNow mt' sl uw))) (ucast irqLen irq.bv)) :=
    cerv_affects_mask (cere_affects_ts hAE.emb) _
  rw [h₁, h₂]
  exact ⟨(ReadsEquiv.of_mr aag _ r₁ false).symm.trans (hb.trans (ReadsEquiv.of_mr aag _ r₂ false)),
    (AffectsEquiv.of_mr aag l _ r₁ false).symm.trans (ha.trans (AffectsEquiv.of_mr aag l _ r₂ false))⟩

/-- **The third closed AArch64 Rust-level two-run non-interference theorem** (the guest VPPI exit, no VCPU): P3's
`kernelEntry_runVppiA` (`wit_vppiHyps.concl`) at both Rust stores, with `conf2_spec` at `aagW` / `mid`. Named premises: [P] `OpaqueWA`,
`hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. -/
theorem witPair_runVppi_closed (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (h : mt ≠ mt') (a a' : WA)
    (ha : WClock a (witSA wNow mt sl uw).machineState) (ha' : WClock a' (witSA wNow mt' sl uw).machineState) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (kRunVppiE irq)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (kRunVppiE irq)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ (cervOpU r mt sl uw a irq (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ (cervOpU r mt' sl uw a' irq (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have H₁ := (wit_vppiHyps O hsl hr a ha irq).concl
  have H₂ := (wit_vppiHyps O hsl hr a' ha' irq).concl
  exact conf2_spec aagW Lb3.mid H₁ H₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cerv_detEmb O hsl) (cerv_detEmb O hsl) (cerv_hEV aagW Lb3.mid O hsl hRE hAE)

end

end

end Fl4ProofsA64.P4
