/-
P3 (AArch64, shared standalone module, delete-hooks line, contract §40): **the IPC scheduler interfaces at the per-step
record `JStage3TA`**, over `IpcSchedRelA` (the MCS line's scheduler relation with existential ready / release queues).

`SchedOpsEA` / `SchedOpsA` / `SchedFootEA` / `SchedFootNA` need no new scheduler lemma: the MCS producers
(`ipcSchedOpsA`, `schedFootEA_of_sched`, `schedFootNA_of_sched`, with the footprint `MWrA`) take exactly what the record
carries (`sr`, `iplaced`, `ipcPlace`), so this module only reads them off the record:

* **`JStage3TA.ipcSchedA`**: `IpcSchedRelA` at the record's `SchedSRA`.
* **`JStage3TA.schedOpsA`**: the five IPC interfaces (`SchedHypsA`, `SchedOpsA`, `SchedOpsEA`, `TimeoutScOpA`,
  `CompleteTailFrameA`) at the record.
* **`JStage3TA.schedOpsEA`** / **`.schedFootEA`** / **`.schedFootNA`**: the endpoint interface, its write footprint
  (`MWrA`) and the notification footprint.

The platform hypotheses are those of `ipcSchedOpsA` (the shared [P] set, as `TcbSuspendA` / `TcbRestartA` take them):
`hc` (`m.curCore < numNodes`), `hmb` (the minimum budget), `hmax` / `htu` (`ticks_to_us`); `schedFootNA` also takes
`hN` is now `J.ipcTh.1` (the entry line's `ipcTh` record field). No named premise of its own. New module.
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.Stage3TA
import Fl4ProofsA64.P3.IpcScFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`IpcSchedRelA` at the record**: its queues are the record's own. -/
theorem JStage3BA.ipcSchedA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    IpcSchedRelA st Z m κ s σ := ⟨Z.Q, Z.R, J.sr⟩

/-- `JStage3BA.ipcSchedA` at `JStage3TA`. -/
theorem JStage3TA.ipcSchedA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    IpcSchedRelA st Z m κ s σ :=
  J.toBA.ipcSchedA

/-- **`hc` from a platform [P]**: the record's current core is one of `Z.Cs` (`sch.core`, `sch.cpuCs`), so it is
below `numNodes` once every core of `Z.Cs` is. `csN` alone gives only `≤ 128`, so `hCs` is a shared platform [P]
(`Z.Cs ⊆ {c | c < numNodes}`; the boot cores are `numNodes` many). -/
theorem JStage3BA.curCore_lt
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) : m.curCore < fl4A64Platform.numNodes := by
  rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs

/-- `JStage3BA.curCore_lt` at `JStage3TA`. -/
theorem JStage3TA.curCore_lt
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) : m.curCore < fl4A64Platform.numNodes :=
  J.toBA.curCore_lt hCs

/-- **The five IPC scheduler interfaces at the record** (module docstring). -/
theorem JStage3BA.schedOpsA {ar : machine.Arch A}
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    Notif.SchedHypsA st N Z.T (IpcSchedRelA st Z m κ) ∧
    Notif.SchedOpsA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C) ∧
    SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) ∧
    TimeoutScOpA st ar Z.T E Rp Bf (IpcSchedRelA st Z m κ)
      (fun t => ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) ∧
    Notif.CompleteTailFrameA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C)
      (fun s σ => EpStateRel Z.T E Rp Bf (L.mem s) σ) :=
  ipcSchedOpsA J.iplaced J.ipcPlace hc hmb hmax htu

/-- `JStage3BA.schedOpsA` at `JStage3TA`. -/
theorem JStage3TA.schedOpsA {ar : machine.Arch A}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    Notif.SchedHypsA st N Z.T (IpcSchedRelA st Z m κ) ∧
    Notif.SchedOpsA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C) ∧
    SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) ∧
    TimeoutScOpA st ar Z.T E Rp Bf (IpcSchedRelA st Z m κ)
      (fun t => ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) ∧
    Notif.CompleteTailFrameA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C)
      (fun s σ => EpStateRel Z.T E Rp Bf (L.mem s) σ) :=
  J.toBA.schedOpsA hc hmb hmax htu

/-- **`SchedOpsEA` at the record.** -/
theorem JStage3BA.schedOpsEA {ar : machine.Arch A}
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
  (J.schedOpsA hc hmb hmax htu).2.2.1

/-- `JStage3BA.schedOpsEA` at `JStage3TA`. -/
theorem JStage3TA.schedOpsEA {ar : machine.Arch A}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
  J.toBA.schedOpsEA hc hmb hmax htu

/-- **The endpoint scheduler write footprint** (`MWrA`): independent of the record. -/
theorem JStage3BA.schedFootEA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
  schedFootEA_of_sched

/-- `JStage3BA.schedFootEA` at `JStage3TA`. -/
theorem JStage3TA.schedFootEA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
  J.toBA.schedFootEA

/-- **The notification scheduler write footprint** (`MWrA`). -/
theorem JStage3BA.schedFootNA {ar : machine.Arch A}
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) :
    Notif.SchedFootNA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C)
      (fun σ s => MWrA (st := st) Z m σ s) :=
  schedFootNA_of_sched J.iplaced.n hc hmb J.ipcTh.1

/-- `JStage3BA.schedFootNA` at `JStage3TA`. -/
theorem JStage3TA.schedFootNA {ar : machine.Arch A}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) :
    Notif.SchedFootNA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C)
      (fun σ s => MWrA (st := st) Z m σ s) :=
  J.toBA.schedFootNA hc hmb

end

end

end Fl4ProofsA64.P3
