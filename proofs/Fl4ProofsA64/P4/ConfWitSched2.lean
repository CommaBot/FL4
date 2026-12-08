/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for Slice C, part 2** on the pair `sS true` / `sS false` of `ConfWitSched`: `scAndTimer`.

`scAndTimer_witness`: on the pair, the current context `7` is the thread's own, nothing is to be reprogrammed: both runs leave the state alone, and `scAndTimer_rr` holds there.
-/
import Fl4ProofsA64.P4.ConfWitSched

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem getObj_mem {σ : State DetExt} {p : ObjRef} {ko : KernelObject} (hk : σ.kheap p = some ko) :
    (ko, σ) ∈ ((getObject p : SMonad DetExt KernelObject) σ).1 := by
  unfold getObject NonDet.getsThe readObject
  rw [hk]
  exact Set.mem_singleton _

theorem gSc_mem {σ : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext c n)) :
    (c, σ) ∈ ((getSchedContext p : SMonad DetExt SchedContext) σ).1 := by
  unfold getSchedContext
  exact bind_mem' ⟨(.schedContext c n, σ), getObj_mem hk, Set.mem_singleton _⟩

theorem bm {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} {x : β × σ}
    (h : ∃ y ∈ (m s).1, x ∈ (f y.1 y.2).1) : x ∈ ((m >>= f) s).1 := h

/-- Every machine-op lift has an outcome (`ignoreFailure` returns the unchanged state when the op has none). -/
theorem ml_ex (f : MachineRestMonad Unit) (ms : MachineState) : ∃ y, y ∈ ((machineOpLift f : MachineMonad Unit) ms).1 := by
  unfold machineOpLift machineRestLift
  have hs : ∃ z, z ∈ ((ignoreFailure f) ms.machineStateRest).1 := by
    unfold ignoreFailure
    by_cases h : (f ms.machineStateRest).1 = ∅
    · rw [if_pos h]; exact ⟨_, Set.mem_singleton _⟩
    · rw [if_neg h]; exact Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨z, hz⟩ := hs
  exact ⟨((), { ms with machineStateRest := z.2 }), bm ⟨(ms.machineStateRest, ms), Set.mem_singleton _,
    bm ⟨(z, ms), ⟨hz, rfl⟩, bm ⟨((), { ms with machineStateRest := z.2 }), Set.mem_singleton _, Set.mem_singleton _⟩⟩⟩⟩

theorem dl_ex (d : Word64) (σ : State DetExt) : ∃ y, y ∈ ((doMachineOp (setDeadline d : MachineMonad Unit) : SMonad DetExt Unit) σ).1 := by
  obtain ⟨y0, hy0⟩ := ml_ex (setDeadlineImpl d) σ.machineState
  exact ⟨((), { σ with machineState := y0.2 }), bm ⟨(σ.machineState, σ), Set.mem_singleton _,
    bm ⟨(y0, σ), ⟨hy0, rfl⟩, bm ⟨((), { σ with machineState := y0.2 }), Set.mem_singleton _, Set.mem_singleton _⟩⟩⟩⟩

end

end Fl4ProofsA64.P4
