/-
P3 (aarch64, A64-P4 non-vacuity witness for the VM-exit tops, part 2): **`ExitEntryHyps` / `VppiEntryHyps`, and
`VcpuExitInA` from the Send witness's entry record.**

* `ExitEntryHyps` / `VppiEntryHyps`: *every* premise of `kernelEntry_runExitA` / `kernelEntry_runVppiA` as a structure (the
  theorems' binders, copied verbatim, `tm` / `view` / `Cs` explicit); `.concl` applies the theorem to it, so the bundle is
  exactly the theorems' premises (the pattern of `SendEntryHyps`).
* `VcpuExitInA.ofWit`: the `VcpuExitInA` of the model arch from a `KEntryFaultInA` at `WClock` (the Send witness's entry
  record, `Wit.wit_entryIn`): every field but `hScPost` is proved from the record and `A64Wit3ClockA`; `hScPost` and the
  current thread's activation state (`ctAct`) are its two hypotheses (`hScPost` is the V1 premise of the Step 0 audit).

Named premises: [P] `OpaqueWA`. New module.
-/
import Fl4ProofsA64.P3.A64Wit2TopA
import Fl4ProofsA64.P3.A64Wit3ClockA
import Fl4ProofsA64.P3.Stage3VcpuExitWireA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The premises of `kernelEntry_runExitA`** (module docstring). -/
structure ExitEntryHyps (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) (Cs : Set U64)
    (tm : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView) (stop : U64) (stopSpec : RunStop)
    (w1 w2 w3 : U64) : Type where
  hA : P0.ArchTotal ar
  hPl : ArchPlat ar
  arch : ArchSwFA st ar
  hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes
  P : FinPlatA ar AR
  J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m
  I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hZ : Z.Cs = Cs
  hstop : stop.bv = stopSpec.word
  hne : stopSpec ≠ .vppi
  hGap : ∀ s' a' τ, kBodyA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) = ok (s', a') →
      ((), τ) ∈ (kOpA (kRunExitE stop w1 w2 w3 stopSpec) σ).1 →
      ∀ m', A64RelS3at st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view
  hNat : ∀ s' a' τ, kBodyA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) = ok (s', a') →
      ((), τ) ∈ (kOpA (kRunExitE stop w1 w2 w3 stopSpec) σ).1 →
      A64RelS3 st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM

/-- The premises give `kernelEntry_runExitA`'s conclusion. -/
theorem ExitEntryHyps.concl {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {m : McState} {Clock : A → MachineState → Prop} {s : S} {a : A}
    {σ : State Unit} {Cs : Set U64} {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    {stop : U64} {stopSpec : RunStop} {w1 w2 w3 : U64}
    (h : ExitEntryHyps st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ Cs tm view stop stopSpec
      w1 w2 w3) :
    kCodeA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) ⦃ out =>
      StepPostA (KExitA st ar AR h.hPl.ipa m)
        (kOpA (kRunExitE stop w1 w2 w3 stopSpec) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_runExitA h.hA h.hPl h.arch h.hCs h.P h.J h.I h.hZ h.hstop h.hne w1 w2 w3 h.hGap h.hNat

/-- **The premises of `kernelEntry_runVppiA`** (module docstring). -/
structure VppiEntryHyps (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) (Cs : Set U64)
    (tm : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView) (irq : U64) : Type where
  hA : P0.ArchTotal ar
  hPl : ArchPlat ar
  arch : ArchSwFA st ar
  hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes
  P : FinPlatA ar AR
  J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m
  I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hZ : Z.Cs = Cs
  hClMask : ∀ a' ms (irq : U64) (b : Bool), Clock a' ms → ar.mask_irq a' irq b ⦃ a'' => Clock a'' ms ⦄
  hGap : ∀ s' a' τ, kBodyA st ar s a (kRunVppiE irq) = ok (s', a') → ((), τ) ∈ (kOpA (kRunVppiE irq) σ).1 →
      ∀ m', A64RelS3at st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view
  hNat : ∀ s' a' τ, kBodyA st ar s a (kRunVppiE irq) = ok (s', a') → ((), τ) ∈ (kOpA (kRunVppiE irq) σ).1 →
      A64RelS3 st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM

/-- The premises give `kernelEntry_runVppiA`'s conclusion. -/
theorem VppiEntryHyps.concl {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {m : McState} {Clock : A → MachineState → Prop} {s : S} {a : A}
    {σ : State Unit} {Cs : Set U64} {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView} {irq : U64}
    (h : VppiEntryHyps st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ Cs tm view irq) :
    kCodeA st ar s a (kRunVppiE irq) ⦃ out =>
      StepPostA (KExitA st ar AR h.hPl.ipa m) (kOpA (kRunVppiE irq) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_runVppiA h.hA h.hPl h.arch h.hCs h.P h.J h.I h.hZ h.hClMask irq h.hGap h.hNat

end

/-! ## `VcpuExitInA` at the model arch -/

section ofWit
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {m : McState} {s : S} {a : Wit2.WA} {σ : State Unit}

/-- **`VcpuExitInA` at the model arch** (module docstring): all fields from the Send witness's entry record `E`, but
`hScPost` and `ctAct`. -/
theorem VcpuExitInA.ofWit (O : Wit2.OpaqueWA)
    (Ew : KEntryFaultInA st Wit2.AR1 (fun _ _ => True) (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m Wit2.WClock s a σ)
    (ctAct : ∀ x, σ.kheap σ.curThread = some (.tcb x) → ActivateStateOKA x.tcbState)
    (hScPost : ∀ (sp : S) (ap : Wit2.WA) (ct stop w1 w2 w3 : U64) (s2 : S) (a2 : Wit2.WA) (hw2 : HwRootA)
      (σ1 σa σ2 : State Unit) (ss : RunStop),
      vcpu.complete_run st Wit2.AR1 sp ap ct stop w1 w2 w3 = ok (s2, a2) →
      updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4CompleteRun (Z := Unit) (specPtr ct) ss w1.bv w2.bv w3.bv σa = ({((), σ2)}, False) → DrA σ1 σ2 →
      JStage3A st (fun _ _ => True) { Z with hw := hw2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st Wit2.AR1 Wit2.ar1_plat.ipa)) s2 a2 σ2 m →
      ScStateRelA st Z.C m s2 σ2 ∧
      (∃ xsc nsc, σ2.kheap σ2.curSc = some (.schedContext xsc nsc) ∧ scActive xsc = true) ∧
      sporadic.min_budget Wit2.AR1 a2 ⦃ mb => mb.bv = MIN_BUDGET ⦄ ∧
      getScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2 = ({(true, σ2)}, False)) :
    VcpuExitInA st Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ Wit2.ar1_plat.ipa m
      Wit3.WClock' s a σ where
  en := ⟨JStage3EntryA.toBase Ew.J.toJStage3EntryA, ctAct⟩
  hNoSw := Ew.J.noSwitch
  hNow := Wit3.ar1_now'
  hNowAR := fun _ _ _ => (WP.spec_ok _).2 trivial
  hClock := Wit3.WClock'.of_eq Ew.hClock
  hClVm := fun s' a' ms u h => Wit3.ar1_clVm s' a' ms u h
  hClFlushState := Wit3.ar1_clFlushState
  hClFr := Wit3.wclock'_fr
  hnd := O.nd
  hVMT := Ew.J.validTime
  hCS := Ew.C
  hNowEq := Ew.hNow
  hP := Wit3.ar1_vcpuPlat O
  hAK := Wit3.ar1_vcpuKeeps
  hVR := Wit3.ar1_vcpuVmRoot
  hMin := O.hag
  hScPost := hScPost

end ofWit

end

end Fl4ProofsA64.P3
