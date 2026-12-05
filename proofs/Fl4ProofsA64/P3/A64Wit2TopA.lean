/-
P3 (aarch64, A64-P3 non-vacuity witness 2, Tier B): **`kernelEntrySend_recGA` at the witness.**

* `SendEntryHyps`: *every* premise of `kernelEntrySend_recGA`, bundled as a structure (the binders copied verbatim);
  `SendEntryHyps.concl` applies the theorem to it, so the bundle is exactly the theorem's premises.
* `wit_top_send`: an inhabitant of `SendEntryHyps` at the witness together with the theorem's conclusion there:
  the store `witS`, the arch state `a`, the spec state `witSA`, the ghost sets `witZA`, `KtH ..`, `w1OS ..`, ... satisfy
  each premise (`ArchTotal`, `MaxSpi`, `ArchPlat`, `IrqPlatA`, `FaultEnvA`, the four platform agreements, `witArchSwOf`,
  `FinPlatA`, the call, `kRuns`, `KEntryFaultInA`, `SysChargeA`, the scope, `hGap`, `hNat`), and `kCodeA ... (.syscall ..)`
  ends in `StepPostA (KExitA ..)`.

Named premises: `OpaqueWA` [P], the witness parameters. New module.
-/
import Fl4ProofsA64.P3.A64Wit2TierA
import Fl4ProofsA64.P3.A64Wit2bBodyA
import Fl4ProofsA64.P3.A64Wit2bGapA
import Fl4ProofsA64.P3.A64ArchSwH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The premises of `kernelEntrySend_recGA`** (module docstring). -/
structure SendEntryHyps (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) (tm : A → Nat → DeadlineViewA)
    (view : State Unit → Fl4TimerView) (number : I64) (rep : Bool) (call : Syscall) : Type where
  plain : PlainStore st
  hA : P0.ArchTotal ar
  hM : MaxSpi ar
  hPl : ArchPlat ar
  hIP : IrqPlatA st ar
  Env : FaultEnvA st ar Z
  hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME
  hag : fl4MinBudget = MIN_BUDGET
  hconv : Fl4TicksToUsLegacyAgree
  v2 : config_ARM_GIC_V3 = false
  arch : ArchSwFA st ar
  P : FinPlatA ar AR'
  hnum : number = syscallNumberA call
  hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall
  run : kRuns st s (.syscall number rep call)
  I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      SendScopeA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes sb ab τ m Clock hPl rep (maybeHandleInterrupt true) call
  hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view
  hNat : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM

variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {m : McState} {Clock : A → MachineState → Prop} {s : S} {a : A} {σ : State Unit}
  {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView} {number : I64} {rep : Bool} {call : Syscall}

/-- The premises give `kernelEntrySend_recGA`'s conclusion. -/
theorem SendEntryHyps.concl (h : SendEntryHyps st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ
    tm view number rep call) :
    kCodeA st ar s a (.syscall number rep call) ⦃ out =>
      StepPostA (KExitA st ar AR' h.hPl.ipa m)
        (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  haveI := h.plain
  exact kernelEntrySend_recGA h.hA h.hM h.hPl h.hIP h.Env h.hlimit h.hag h.hconv h.v2 h.arch h.P number rep call h.hnum
    h.hc h.run h.I h.hCharge h.hScope h.hGap h.hNat

end

end

end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4Spec Fl4SpecA64

noncomputable section


set_option maxHeartbeats 4000000 in
/-- **`kernelEntrySend_recGA` at the witness** (module docstring): the premises and the conclusion at one state. -/
theorem wit_top_send (O : Wit2.OpaqueWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) {r mt sl : U64} {uw : U64 → U64} (U : WitUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : Wit2.WA)
    (ha : Wit2.WClock a (witSA wNow mt sl uw).machineState) (number : I64) (rep : Bool) (call : Fl4SpecA64.Syscall)
    (hnum : number = syscallNumberA call) (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall) :
    ∃ Hy : SendEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1) Wit2.WClock
        (witS r wNow mt sl uw) a (witSA wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witS r wNow mt sl uw) a (.syscall number rep call))) number rep call,
      kCodeA bst Wit2.AR1 (witS r wNow mt sl uw) a (.syscall number rep call) ⦃ out =>
        StepPostA (KExitA bst Wit2.AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1))
          (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witS r wNow mt sl uw) a (.syscall number rep call))))
          (witSA wNow mt sl uw) out ⦄ := by
  let Hy : SendEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1) Wit2.WClock
        (witS r wNow mt sl uw) a (witSA wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witS r wNow mt sl uw) a (.syscall number rep call))) number rep call :=
    { plain := ⟨fun _ => rfl⟩
      hA := Wit2.ar1_total
      hM := Wit2.ar1_spi
      hPl := Wit2.ar1_plat
      hIP := ⟨fun _ => (WP.spec_ok _).2 rfl⟩
      Env := Wit2.ar1_faultEnv O witZA (wit_hCs O)
      hlimit := O.hlimit
      hag := O.hag
      hconv := O.hconv
      v2 := O.v2
      arch := Wit2.witArchSwOf
      P := Wit2.ar1_finPlat O
      hnum := hnum
      hc := hc
      run := wit_kRuns number rep call hnum hc
      I := wit_entryIn O hsl hr a ha
      hCharge := wit_hCharge O hsl a
      hScope := fun Q Rl sb ab τ τPC _ eb _ Jr _ => by
        obtain ⟨a1, hb, -⟩ := wit_budget_id O hsl hr a ha
        rw [wit_faultIP_id, hb] at eb
        have e := ok_inj_ff eb
        have hsb : sb = witS r wNow mt sl uw := (congrArg (fun p => p.2.1) e).symm
        subst hsb
        exact wit_scope O hI U rep call Jr
      hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (.syscall number rep call)
      hNat := wit2b_hNatA O U hsl hr a ha number rep call hc }
  exact ⟨Hy, Hy.concl⟩


/-! ## Every witness-side parameter is satisfiable -/

/-- A concrete model arch state carrying a given machine state (the rest is the trivial view). -/
def witA0 (ms : MachineState) : Wit2.WA where
  ms := ms
  dl := ⟨.el1, 0, 0⟩
  dlO := ⟨.el1, 0, 0⟩
  s1 := (0#u64, 0#u64)
  hi := (0#u64, 0#u64)
  s2 := (0#u64, 0#u64)
  fpu := fun _ => ⟨none, fun _ => default, default, fun _ => 0, .enabled, false⟩
  vcpu := fun _ => ⟨none, false, fun _ => default, default, none, false, false⟩

/-- **Non-vacuity of `kernelEntrySend_recGA`** (module docstring): with `OpaqueWA` the only hypothesis, every witness-side
parameter is existential and instantiated by a concrete value: `r` from `wit_r_ex`, `uw` from `witUw_ex`, `sl = MIN_BUDGET`,
`mt = 0`, the arch state `witA0` of `witSA`'s machine state, `call = Send`, `number = syscallNumberA .sysSend`. -/
theorem wit_send_nonvacuous (O : Wit2.OpaqueWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : Wit2.WA) (number : I64) (rep : Bool) (call : Syscall),
      Nonempty (SendEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witS r wNow mt sl uw) a (witSA wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witS r wNow mt sl uw) a (.syscall number rep call)))
        number rep call) := by
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨uw, U⟩ := witUw_ex
  obtain ⟨Hy, -⟩ := wit_top_send O hI (r := r) (mt := 0#u64) (sl := ⟨Fl4SpecA64.MIN_BUDGET⟩) (uw := uw) U
    (BitVec.le_refl _) hr (witA0 (witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState) rfl
    (syscallNumberA .sysSend) true .sysSend rfl (Or.inl rfl)
  exact ⟨r, 0#u64, ⟨Fl4SpecA64.MIN_BUDGET⟩, uw, _, syscallNumberA .sysSend, true, .sysSend, ⟨Hy⟩⟩

end

end Fl4ProofsA64.P3.Wit
