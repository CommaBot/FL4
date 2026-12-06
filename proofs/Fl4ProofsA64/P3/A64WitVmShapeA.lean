/-
P3 (aarch64, A64 P6 guest-A E4, A1w, part 1): **the guest-B entries start from a `running` bound-VCPU thread, not `runningVM`.**

`KEntryFaultInA.J` is a `JSyscallA`, which extends `JStage3EntryA` and so carries `SActA σ` (`f2`: the current thread is
`running | restart | inactive | idleThreadState`). Every guest-B `*EntryHyps` has an `I : KEntryFaultInA` field, so none of
`VcpuFaultEntryHyps`, `VgicEntryHyps`, `VppiBoundEntryHyps` holds at a `runningVM` current thread. That is the design (B1: "the
caller of a bound-VCPU entry is not in `TS_RUNNING_VM`"), and `VcpuRelA.bind_run_disj` forces it (a bound VCPU thread has
`RUN_VCPU = 0`): the run-link exits (`runExit`, `runVppi`, the guest-resume `finish`) start from `KExitVmAt`; the bound-VCPU entries
from `KExitAt` at a thread with `tcbVcpu ≠ none`.

* `KEntryFaultInA.curNotVm`, `VcpuFaultEntryHyps.curNotVm`, `VgicEntryHyps.curNotVm`, `VppiBoundEntryHyps.curNotVm`.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryVcpuFaultA
import Fl4ProofsA64.P3.Stage3KEntryVgicA
import Fl4ProofsA64.P3.Stage3KEntryVppiA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {nA : U64}
  {m : McState} {Clock : A → MachineState → Prop} {s : S} {a : A} {σ : State Unit}

/-- **A fault-entry record has a non-`runningVM` current thread** (module docstring). -/
theorem KEntryFaultInA.curNotVm
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ) :
    ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM := by
  intro x hx
  obtain ⟨y, hy, hs⟩ := I.J.toJStage3EntryA.sact.f2
  rw [hy] at hx
  cases hx
  rcases hs with h | h | h | h <;> rw [h] <;> intro e <;> cases e

variable {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}

theorem VcpuFaultEntryHyps.curNotVm {hsr : U64}
    (h : VcpuFaultEntryHyps st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ tm view hsr) :
    ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM := h.I.curNotVm

theorem VgicEntryHyps.curNotVm {eisr : U64}
    (h : VgicEntryHyps st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ tm view eisr) :
    ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM := h.I.curNotVm

theorem VppiBoundEntryHyps.curNotVm {irq : U64}
    (h : VppiBoundEntryHyps st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ tm view irq) :
    ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM := h.I.curNotVm

end

end

end Fl4ProofsA64.P3.Wit
