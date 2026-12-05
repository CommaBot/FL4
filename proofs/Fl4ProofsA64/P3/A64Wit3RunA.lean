/-
P3 (aarch64, A64-P4 non-vacuity witness for the VM-exit tops, part 3): **the reached state of the `runExit` entry at the
witness.**

At `witSA` (the root task running, no VCPU anywhere) the spec body `fl4HandleVcpuRunExit ⟨stopSpec, w1, w2, w3⟩` has one
outcome:

* `witTs`: the time stamp (`wit_ts`: `updateTimeStamp witSA = witTs`; heap, current thread and SC unchanged, consumed `0`);
* `WitLike σ`: a state that agrees with `witTs` on those (`witTs` itself, `witMk irq` = after the VPPI's IRQ mask); on it
  `complete_run` is the identity (no run VCPU), the head refill is sufficient (`sl ≥ MIN_BUDGET`), `checkBudget = true`
  and no thread runs a guest (`WitLike.completeRun`, `.getScSuff`, `.checkBudget`, `.noVm`);
* `wit_exitOp` / `wit_vppiOp`: each body has one outcome (`witTs` / `witMk`); `wit_exit_noVm` / `wit_vppi_noVm`: no
  thread of it runs a guest (`hNat`'s input, via `hNat_of_noVmA`);
* `wit_scPostD`: **the run-guarded `hScPost`** at the reached state: from `updateTimeStamp witSA = σ1` and `DrA σ1 σ2` (which
  pins `curSc`, `consumedTime` and the SC objects to `witTs`), `ScStateRelA`, an active current SC, `min_budget` and a
  sufficient head refill hold at `σ2`.

Named premises: [P] `OpaqueWA`, the witness parameters. New module.
-/
import Fl4ProofsA64.P3.A64Wit3ExitA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64

noncomputable section

variable {mt sl : U64} {uw : U64 → U64}

/-- **The time-stamp state at the witness** (the spec's `update_timestamp` on `witSA`). -/
def witTs (mt sl : U64) (uw : U64 → U64) : State Unit :=
  fl4TimestampState (rawNextA (witSA wNow mt sl uw).machineState)
    { witSA wNow mt sl uw with machineState := rawStateA (witSA wNow mt sl uw).machineState }

theorem wit_ts (O : Wit2.OpaqueWA) :
    updateTimeStamp (Z := Unit) (witSA wNow mt sl uw) = ({((), witTs mt sl uw)}, False) :=
  (fl4UpdateTimestamp_eq_l4vA _ O.nd (wit_hNow O)).symm.trans (fl4UpdateTimestamp_eqA _)

theorem witTs_curThread : (witTs mt sl uw).curThread = specPtr (bwv RTb) := rfl

theorem witTs_curSc : (witTs mt sl uw).curSc = specPtr (bwv SCb) := rfl

theorem witTs_consumed : (witTs mt sl uw).consumedTime = 0 := by
  show (witSA wNow mt sl uw).consumedTime + (wTick - wNow.bv) = 0
  show (0 : Fl4SpecA64.Ticks) + (wTick - wTick) = 0
  simp

theorem witTs_sc :
    (witTs mt sl uw).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) :=
  (Function.update_of_ne sc_ne_rt _ _).trans w1KA_sc

theorem witTs_tcb : (witTs mt sl uw).kheap (witTs mt sl uw).curThread = some (.tcb (witTcbA WitMsg.copy)) :=
  Function.update_self _ _ _

/-- **A state that agrees with the time-stamp state on the heap, the current thread and SC, and has consumed `0`**
(the time-stamp state itself, and the state after the VPPI mask). -/
def WitLike (mt sl : U64) (uw : U64 → U64) (σ : State Unit) : Prop :=
  σ.kheap = (witTs mt sl uw).kheap ∧ σ.curSc = (witTs mt sl uw).curSc ∧ σ.curThread = (witTs mt sl uw).curThread ∧
    σ.consumedTime = 0

theorem witTs_like : WitLike mt sl uw (witTs mt sl uw) := ⟨rfl, rfl, rfl, witTs_consumed⟩

variable {σ : State Unit}

theorem WitLike.sc (h : WitLike mt sl uw σ) :
    σ.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := by
  rw [h.1]; exact witTs_sc

theorem WitLike.tcb (h : WitLike mt sl uw σ) :
    σ.kheap (witTs mt sl uw).curThread = some (.tcb (witTcbA WitMsg.copy)) := by
  rw [h.1]; exact witTs_tcb

/-- **The head refill is sufficient** (the spec's `getScRefillSufficient`). -/
theorem WitLike.getScSuff (h : WitLike mt sl uw σ) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) :
    getScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(true, σ)}, False) := by
  rw [h.2.1, h.2.2.2, witTs_curSc, getScRefillSufficient_eqA h.sc (by simp [rootScA]) 0]
  simp [Fl4SpecA64.refillSufficient, Fl4SpecA64.refillCapacity, Fl4SpecA64.refillHd, rootScA, hsl, Fl4SpecA64.the]

/-- **`complete_run` of a thread with no run VCPU is the identity** (the root TCB has none). -/
theorem WitLike.completeRun (h : WitLike mt sl uw σ) (stop : RunStop) (w1 w2 w3 : Fl4SpecA64.Word) :
    fl4CompleteRun (Z := Unit) (witTs mt sl uw).curThread stop w1 w2 w3 σ = ({((), σ)}, False) := by
  have hr : getRunVcpu (Z := Unit) (witTs mt sl uw).curThread σ = ({(none, σ)}, False) := by
    rw [getRunVcpu_eqA h.tcb]
    rfl
  unfold fl4CompleteRun
  rw [nd_bind_oneSc hr]
  rfl

theorem WitLike.getRunVcpu (h : WitLike mt sl uw σ) :
    getRunVcpu (Z := Unit) (witTs mt sl uw).curThread σ = ({(none, σ)}, False) := by
  rw [getRunVcpu_eqA h.tcb]
  rfl

/-- **`checkBudget` answers `true` and keeps the state.** -/
theorem WitLike.checkBudget (h : WitLike mt sl uw σ) (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) :
    checkBudget (Z := Unit) σ = ({(true, σ)}, False) := by
  unfold Fl4SpecA64.checkBudget
  rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc (h.getScSuff hsl), if_pos rfl, nd_gets_bindSc]
  simp only [Fl4SpecA64.isCurDomainExpired, O.nd]
  rfl

theorem WitLike.noVm (h : WitLike mt sl uw σ) : NoVmA σ := by
  intro p x hp v
  rw [h.1] at hp
  exact wit_noVm (uw := uw) p x hp v

/-- **The `runExit` body at the witness has one outcome: the time-stamp state.** -/
theorem wit_exitOp (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {stopSpec : RunStop}
    (hne : stopSpec ≠ .vppi) (w1 w2 w3 : Fl4SpecA64.Word) :
    fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1, w2, w3⟩ (witSA wNow mt sl uw) =
      ({((), witTs mt sl uw)}, False) := by
  unfold fl4HandleVcpuRunExit
  rw [nd_bind_oneSc (wit_ts O), nd_bind_oneSc (m := NonDet.gets _) rfl]
  rw [nd_bind_oneSc (by unfold NonDet.when; rw [if_neg hne]; rfl)]
  rw [nd_bind_oneSc (witTs_like.completeRun _ _ _ _), nd_bind_oneSc (witTs_like.checkBudget O hsl)]
  rfl

/-- **No thread of the `runExit` body's outcome runs a guest** (the input of `hNat_of_noVmA`). -/
theorem wit_exit_noVm (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {stop : U64} {stopSpec : RunStop}
    (hne : stopSpec ≠ .vppi) (w1 w2 w3 : U64) {τ : State Unit}
    (op : ((), τ) ∈ (kOpA (kRunExitE stop w1 w2 w3 stopSpec) (witSA wNow mt sl uw)).1) : NoVmA τ := by
  have op' : ((), τ) ∈ (fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩
      (witSA wNow mt sl uw)).1 := op
  rw [wit_exitOp O hsl hne] at op'
  have e : τ = witTs mt sl uw := (Prod.mk.inj (Set.mem_singleton_iff.1 op')).2
  subst e
  exact witTs_like.noVm

/-- **The root SC's head refill is sufficient.** -/
theorem rootSc_suff (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) :
    refillSufficient 0 (refillHd (rootScA wNow sl)) = true := by
  simp [Fl4SpecA64.refillSufficient, Fl4SpecA64.refillCapacity, Fl4SpecA64.refillHd, rootScA, hsl, Fl4SpecA64.the]

/-- **The guarded `hScPost` at the witness** (`VcpuExitInA.hScPost`, both exits): from the time stamp at `witSA` and
`DrA σ1 σ2` (which pins `curSc`, `consumedTime` and the SC objects to the time-stamp state). -/
theorem wit_scPostD {S : Type} {st : machine.Store S} [L : LawfulStore st] (O : Wit2.OpaqueWA)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {m : McState} {s2 : S} {a2 : Wit2.WA} {hw2 : HwRootA} {σ1 σ2 : State Unit}
    (hts : updateTimeStamp (Z := Unit) (witSA wNow mt sl uw) = ({((), σ1)}, False)) (K : DrA σ1 σ2)
    (J2 : JStage3A st (fun _ _ => True) { Z with hw := hw2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st Wit2.AR1 Wit2.ar1_plat.ipa)) s2 a2 σ2 m) :
    ScStateRelA st Z.C m s2 σ2 ∧
    (∃ xsc nsc, σ2.kheap σ2.curSc = some (.schedContext xsc nsc) ∧ scActive xsc = true) ∧
    sporadic.min_budget Wit2.AR1 a2 ⦃ mb => mb.bv = MIN_BUDGET ⦄ ∧
    getScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2 = ({(true, σ2)}, False) := by
  have e1 : σ1 = witTs mt sl uw :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hts.symm.trans (wit_ts O))))).2
  subst e1
  have hcs : σ2.curSc = specPtr (bwv SCb) := K.csc
  obtain ⟨y, k, hk⟩ := J2.sinv.curSc
  have hk1 := K.sc _ y k hk
  rw [hcs] at hk hk1
  rw [witTs_sc] at hk1
  obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hk1)
  refine ⟨J2.sr.scr, ⟨_, _, by rw [hcs]; exact hk, by simp [rootScA, scActive, activeSc]⟩,
    Wit2.ar1_minBudget _, ?_⟩
  rw [hcs, K.cons, witTs_consumed, getScRefillSufficient_eqA hk (by simp [rootScA]) 0, rootSc_suff hsl]

/-! ## `runVppi` -/

/-- **The state after the VPPI's IRQ mask** (the time-stamp state with `irq` masked). -/
abbrev witMk (mt sl : U64) (uw : U64 → U64) (irq : Fl4SpecA64.Word) : State Unit :=
  { witTs mt sl uw with machineState :=
    { (witTs mt sl uw).machineState with
      irqMasks := Function.update (witTs mt sl uw).machineState.irqMasks (ucast irqLen irq) true } }

theorem witMk_like (irq : Fl4SpecA64.Word) : WitLike mt sl uw (witMk mt sl uw irq) :=
  ⟨rfl, rfl, rfl, witTs_consumed⟩

theorem witVppi_when_eq (ct : ObjRef) (irq : Word) (σ1 : State Unit) :
    (do let vcOpt ← getRunVcpu (Z := Unit) ct
        match vcOpt with
        | some vc => NonDet.when (irq = 27) do
            let v ← getVcpu vc
            let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
            setVcpu vc { v with vcpuVppiMasked := mk }
        | none => pure ()
        doMachineOp (maskInterrupt true (ucast irqLen irq))) σ1 =
    ((do let vcOpt ← getRunVcpu (Z := Unit) ct
         match vcOpt with
         | some vc => NonDet.when (irq = 27) do
             let v ← getVcpu vc
             let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
             setVcpu vc { v with vcpuVppiMasked := mk }
         | none => pure ()) >>= fun _ => doMachineOp (maskInterrupt true (ucast irqLen irq))) σ1 := by
  rw [nd_bind_assocSc]
  apply congrFun; apply congrArg (Bind.bind (getRunVcpu ct)); funext vcOpt
  cases vcOpt with
  | some vc => rfl
  | none => funext s; rw [nd_bind_oneSc (m := pure ()) rfl]

/-- **The `runVppi` body at the witness has one outcome: the masked time-stamp state.** -/
theorem wit_vppiOp (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (irq : Fl4SpecA64.Word) :
    fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq, 0, 0⟩ (witSA wNow mt sl uw) =
      ({((), witMk mt sl uw irq)}, False) := by
  have hsp_vp : (do let vcOpt ← getRunVcpu (Z := Unit) (witTs mt sl uw).curThread
                    match vcOpt with
                    | some vc => NonDet.when (irq = 27) do
                        let v ← getVcpu vc
                        let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
                        setVcpu vc { v with vcpuVppiMasked := mk }
                    | none => pure ()) (witTs mt sl uw) = ({((), witTs mt sl uw)}, False) := by
    rw [nd_bind_oneSc witTs_like.getRunVcpu]
    rfl
  unfold fl4HandleVcpuRunExit
  rw [nd_bind_oneSc (wit_ts O), nd_bind_oneSc (m := NonDet.gets _) rfl]
  rw [nd_bind_oneSc (by
    rw [NonDet.when, if_pos rfl]
    exact (witVppi_when_eq (witTs mt sl uw).curThread irq (witTs mt sl uw)).trans
      (by rw [nd_bind_oneSc hsp_vp, maskInterrupt_stateA]))]
  rw [nd_bind_oneSc ((witMk_like irq).completeRun _ _ _ _), nd_bind_oneSc ((witMk_like irq).checkBudget O hsl)]
  rfl

/-- **No thread of the `runVppi` body's outcome runs a guest.** -/
theorem wit_vppi_noVm (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (irq : U64) {τ : State Unit}
    (op : ((), τ) ∈ (kOpA (kRunVppiE irq) (witSA wNow mt sl uw)).1) : NoVmA τ := by
  have op' : ((), τ) ∈ (fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq.bv, 0, 0⟩ (witSA wNow mt sl uw)).1 := op
  rw [wit_vppiOp O hsl] at op'
  have e : τ = witMk mt sl uw irq.bv := (Prod.mk.inj (Set.mem_singleton_iff.1 op')).2
  subst e
  exact (witMk_like _).noVm

end

end Fl4ProofsA64.P3.Wit
