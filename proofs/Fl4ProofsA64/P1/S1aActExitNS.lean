import Fl4ProofsA64.P1.S1aActExit
import Fl4ProofsA64.P1.S1aActEntNS
import Fl4ProofsA64.P1.S1aActUnkX

/-!
P1 (aarch64, Wave 30 slot 5): **the three non-syscall entries from an entry state to an exit state.**

`S1aEntryState` (S1aActExit) is what a `Yield` entry starts from; `S1aExitState` what it ends in. This file gives the same shape for
`handle_interrupt_entry`, `handle_user_exception`, `handle_vm_fault` and `handle_vcpu_fault` (S1aActEntNS): from an entry state, the entry's per-run premise
`hpre` (the one of its `.chainK`) gives an exit state. `SchedAct` at the start is `SchedAct.ofCurRun` (S1aActUnkX) of the entry state's `CurRun`.

* **`syscall.handle_interrupt_entry.exit`**, **`syscall.handle_user_exception.exit`**, **`syscall.handle_vm_fault.exit`**.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (inside the states); each entry's per-run `hpre`. The `hpre` of these three entries is not
instantiated at a concrete state anywhere. No `[S]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq U Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **An entry's `entD` post is an exit state.** -/
theorem S1aExitState.ofEntD {s' : S}
    (h : (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s') :
    S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' := by
  obtain ⟨⟨hSE, hsa, hcr, hrv⟩, Ac', Ub', -, c⟩ := h
  exact ⟨⟨Ac', Ub', c⟩, hSE, hsa, hcr, hrv⟩

/-- **The interrupt entry from an entry state ends in an exit state** (module docstring). -/
theorem syscall.handle_interrupt_entry.exit (hA : P0.ArchTotal ar) {s : S} (a : A) (irq : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, -, -⟩ := E
  refine WP.spec_mono (syscall.handle_interrupt_entry.entD hA a irq D hU (SchedAct.ofCurRun hC) hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

/-- **The user-exception entry from an entry state ends in an exit state** (module docstring). -/
theorem syscall.handle_user_exception.exit (hA : P0.ArchTotal ar) {s : S} (a : A) (number code : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_user_exception st ar s a number code ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_user_exception.entD hA a number code D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

/-- **The VM-fault entry from an entry state ends in an exit state** (module docstring). -/
theorem syscall.handle_vm_fault.exit (hA : P0.ArchTotal ar) {s : S} (a : A) (addr code : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vm_fault st ar s a addr code ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vm_fault.entD hA a addr code D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

/-- **The vCPU-fault entry from an entry state ends in an exit state** (module docstring). -/
theorem syscall.handle_vcpu_fault.exit (hA : P0.ArchTotal ar) {s : S} (a : A) (hsr : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vcpu_fault.entD hA a hsr D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

end Fl4ProofsA64.P1.W7.R.ST
