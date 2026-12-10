import Fl4ProofsA64.P1.S1aActExh
import Fl4ProofsA64.P1.S1aActExitNS

/-!
P1 (aarch64, Wave 32 slot 5): **the user-exception, VM-fault and vCPU-fault entries with an insufficient budget.** Each is `if budget_ok { … }; finish`
(`handle_user_exception`, `handle_vm_fault`, `handle_vcpu_fault`), and `budget_ok` is false without `BudgetSuff`, so only `finish` runs after the charge.

* **`sched.update_timestamp.exhVm`**: from the per-run premise (`¬ BudgetSuff` and the caller not in `TS_RUNNING_VM` after `update_timestamp`), the
  caller is not in `TS_RUNNING_VM` at the entry state (`CurKeep`), and `¬ BudgetSuff` after `update_timestamp`.
* **`syscall.handle_{user_exception,vm_fault,vcpu_fault}.exh.exit`**: from `S1aEntryState`, the entry ends in `S1aExitState` (`syscall.budget_ok.exh`,
  S1aActExh; then `finish.entDK`). The per-run premise is instantiated at no concrete state here [V?].

**Not covered**: `handle_vgic_maintenance_entry`, `handle_vppi_event_entry`, `handle_vcpu_run_exit`, `handle_vcpu_run_vppi` and `handle_debug_exception`
(a different budget structure: they take `BudgetSuff` after `update_timestamp` or `complete_run`, or charge before the handler). No [S] / [W]; no new premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **The caller's state is not `TS_RUNNING_VM` already at the entry state** (`CurKeep`), and the budget is insufficient after `update_timestamp`. -/
theorem sched.update_timestamp.exhVm (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM ∧
      sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ⦄ := by
  refine ⟨?_, WP.spec_mono hpre fun r h => ?_⟩
  · obtain ⟨⟨s1, a1⟩, -, h⟩ := specEx (WP.spec_and hpre (sched.update_timestamp.curKeep hA a D))
    simp only [WP.uncurry'_pair] at h
    obtain ⟨⟨-, hv⟩, ck⟩ := h
    rwa [ck.1, ck.2.2.2.2.1] at hv
  · obtain ⟨s1, a1⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h.1

set_option maxHeartbeats 16000000 in
/-- **The user exception entry with an insufficient budget, from an entry state, ends in an exit state** (module docstring). -/
theorem syscall.handle_user_exception.exh.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number code : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_user_exception st ar s a number code ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  unfold syscall.handle_user_exception
  obtain ⟨nvm, hrest⟩ := sched.update_timestamp.exhVm hA a D hpre
  refine WP.spec_bind (syscall.budget_ok.exh hA a D Pz hC ni hRV nvm hrest) ?_
  rintro ⟨b, s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨hb, ⟨Ac3, Ub3, -, D3⟩, hs3, hRV3, k3⟩ := h3
  subst hb
  simp
  refine WP.spec_mono (finish.entDK hA a3 D3 hRV3 hs3 hU k3) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
  exact S1aExitState.ofEntD ⟨h1, Ac', Ub', hsub, c⟩

set_option maxHeartbeats 16000000 in
/-- **The vm fault entry with an insufficient budget, from an entry state, ends in an exit state** (module docstring). -/
theorem syscall.handle_vm_fault.exh.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (addr code : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vm_fault st ar s a addr code ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  unfold syscall.handle_vm_fault
  obtain ⟨nvm, hrest⟩ := sched.update_timestamp.exhVm hA a D hpre
  refine WP.spec_bind (syscall.budget_ok.exh hA a D Pz hC ni hRV nvm hrest) ?_
  rintro ⟨b, s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨hb, ⟨Ac3, Ub3, -, D3⟩, hs3, hRV3, k3⟩ := h3
  subst hb
  simp
  refine WP.spec_mono (finish.entDK hA a3 D3 hRV3 hs3 hU k3) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
  exact S1aExitState.ofEntD ⟨h1, Ac', Ub', hsub, c⟩

set_option maxHeartbeats 16000000 in
/-- **The vcpu fault entry with an insufficient budget, from an entry state, ends in an exit state** (module docstring). -/
theorem syscall.handle_vcpu_fault.exh.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (hsr : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  unfold syscall.handle_vcpu_fault
  obtain ⟨nvm, hrest⟩ := sched.update_timestamp.exhVm hA a D hpre
  refine WP.spec_bind (syscall.budget_ok.exh hA a D Pz hC ni hRV nvm hrest) ?_
  rintro ⟨b, s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨hb, ⟨Ac3, Ub3, -, D3⟩, hs3, hRV3, k3⟩ := h3
  subst hb
  simp
  refine WP.spec_mono (finish.entDK hA a3 D3 hRV3 hs3 hU k3) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
  exact S1aExitState.ofEntD ⟨h1, Ac', Ub', hsub, c⟩

end Fl4ProofsA64.P1.W7.R.ST
