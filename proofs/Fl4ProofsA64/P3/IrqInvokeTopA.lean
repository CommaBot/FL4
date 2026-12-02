/-
P3 (AArch64): accepted IRQ syscall perform posts after the actual
Restart state. [J] The entry projection supplies the IRQ/node and CSpace
facts at that state. The operation post carries the updated CDT ghost.
-/
import Fl4ProofsA64.P3.IrqInvokeFinalA
import Fl4ProofsA64.P3.IrqInvokeGhostA
import Fl4ProofsA64.P3.IrqInvokeUnbindA
import Fl4ProofsA64.P3.IpcInvokeDispatchA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

noncomputable section
section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The Set/Clear selector starts the same local Restart before operating
on the IRQ node. [J] The operation proof carries its CSpace and IRQ frames. -/
theorem irqHandlerSelected_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hr : runnable x.tcbState = true)
    {label irq : U64} {extra : Array obj.Slot 3#usize}
    {body : S → Result (S × A)} {op : IrqHandlerInvocation} {R : S → A → State Unit → Prop}
    (selected : interrupt.decode_irq_handler st ar s a label irq extra = ipcInvokeProgramA st s body)
    (step : ∀ s1 σ1, SchedSRA st Z m κ s1 σ1 → StEqA Z.T (L.mem s1) σ1 →
      σ1.kheap = (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart })).kheap →
      WritesIn st s s1 (fun b => SWrA (st := st) Z s b ∨ b = stA (L.curW s)) →
      body s1 ⦃ r => ∃ σ2, ((), σ2) ∈ (invokeIrqHandler (Z := Unit) op σ1).1 ∧ R r.1 r.2 σ2 ⦄) :
    interrupt.decode_irq_handler st ar s a label irq extra ⦃ r =>
      r.1 = .Ok () ∧ ∃ σ1 σ2,
        setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ2) ∈ (invokeIrqHandler (Z := Unit) op σ1).1 ∧ R r.2.1 r.2.2 σ2 ⦄ := by
  rw [selected]
  exact ipcInvokeProgram_refinesA H hst H.curT H.sch.curThread hk hr step

/-- Label 32 uses the exact clear body with the IRQ node read after Restart. -/
theorem irqClear_selectPerformA {s : S} {a : A} {irq : U64} {extra : Array obj.Slot 3#usize} :
    interrupt.decode_irq_handler st ar s a fl4_abi.label.IRQClearIRQHandler irq extra =
      ipcInvokeProgramA st s (fun s1 => do
        let sl ← interrupt.irq_slot st s1 irq
        cdt.delete_one st ar s1 a sl) := by
  rw [irqClear_programA]
  simp only [ipcInvokeProgramA, cur_thread_ok, bind_ok, Std.bind_assoc]

/-- Label 31 uses the decoded Notification and actual delete-then-insert
sequence on the IRQ node. -/
theorem irqSet_selectPerformA {s : S} {a : A} {irq slot p badge : U64}
    {extra : Array obj.Slot 3#usize} {recv : Bool}
    (he : Array.index_usize extra 0#usize = ok slot) (hx : slot ≠ 0#u64)
    (hc : obj.Slot.cap st slot s = ok (.Notification p badge true recv)) :
    interrupt.decode_irq_handler st ar s a fl4_abi.label.IRQSetIRQHandler irq extra =
      ipcInvokeProgramA st s (fun s1 => do
        let sl ← interrupt.irq_slot st s1 irq
        let (s2, a1) ← cdt.delete_one st ar s1 a sl
        let s3 ← cdt.insert st s2 (.Notification p badge true recv) slot sl
        ok (s3, a1)) := by
  rw [irqSet_programA he hx hc]
  simp only [ipcInvokeProgramA, cur_thread_ok, bind_ok, Std.bind_assoc]
  congr 1
  funext s1
  congr 1
  funext sl
  congr 1
  funext result
  rcases result with ⟨s2, a1⟩
  simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok]

/-- Compose a Plain or TriggerCore issue body with the actual caller Restart.
[J] The body post supplies the new CDT ghost after the machine and slot
steps. The decoder equality is supplied by the accepted label-29, -65 or
-66 selector. -/
theorem irqControlSelected_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hr : runnable x.tcbState = true)
    {label len src buf : U64} {extra : Array obj.Slot 3#usize}
    {body : S → Result (S × A)} {op : Fl4IrqControlInvocation} {R : S → A → State Unit → Prop}
    (selected : interrupt.decode_irq_control st ar s a label len src buf extra = ipcInvokeProgramA st s body)
    (step : ∀ s1 σ1, SchedSRA st Z m κ s1 σ1 → StEqA Z.T (L.mem s1) σ1 →
      σ1.kheap = (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart })).kheap →
      WritesIn st s s1 (fun b => SWrA (st := st) Z s b ∨ b = stA (L.curW s)) →
      body s1 ⦃ r => ∃ σ2, (.ok (), σ2) ∈ ((invokeFl4IrqControl (Z := Unit) op).run σ1).1 ∧ R r.1 r.2 σ2 ⦄) :
    interrupt.decode_irq_control st ar s a label len src buf extra ⦃ r =>
      r.1 = .Ok () ∧ ∃ σ1 σ2,
        setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        (.ok (), σ2) ∈ ((invokeFl4IrqControl (Z := Unit) op).run σ1).1 ∧ R r.2.1 r.2.2 σ2 ⦄ := by
  rw [selected]
  have code : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  have hcur := H.sch.curThread
  rw [hcur] at hk
  simp only [ipcInvokeProgramA, cur_thread_ok, bind_ok]
  refine WP.spec_bind (sc_set_runnable_stateA H hst H.curT hk hr (ts := .restart) rfl code) ?_
  rintro s1 ⟨σ1, h1, HS, HT, hh, hw⟩
  refine WP.spec_bind (step s1 σ1 HS HT hh hw) ?_
  rintro ⟨s2, a2⟩ ⟨σ2, h2, hR⟩
  change (ok (.Ok (), s2, a2) : Result (core.result.Result Unit error.Exc × S × A)) ⦃ _ ⦄
  rw [WP.spec_ok]
  exact ⟨rfl, σ1, σ2, by simpa only [hcur] using h1, h2, hR⟩

end
end
end Fl4ProofsA64.P3
