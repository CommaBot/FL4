import Fl4ProofsA64.P1.S1aActExhS2
import Fl4ProofsA64.P1.S1aActCloseK

/-!
P1 (aarch64, Wave 32 slot 5): **the insufficient-budget entries are instantiated at `S2` with an empty budget** (companion of S1aActExhS2).

With `sl = 0`, `s2_notSuff` (S1aActExhS2): `BudgetSuff` fails after `update_timestamp` for every arch state. Combined with `sched.update_timestamp.entPre`
(S1aActIntrExh: `SysPlace`, [J] `RunVcpuInv` and `CurKeep` after `update_timestamp`):
* **`s2_intrExh`**: at `S2`, every `irq` ends `handle_interrupt_entry` in `S1aExitState` (`syscall.handle_interrupt_entry.exh.exit`).
* **`s2_nsExh`**: the same for `handle_user_exception`, `handle_vm_fault`, `handle_vcpu_fault` (every `number`, `code`, `addr`, `hsr`).
* **`s2_intrExh_run`**: `S1aRunK … S2 s'` has an inhabitant whose first step is `S1aStepAny.intrExh`, so the new constructor is not vacuous.

The witness state takes budget `sl = 0`, below `MIN_BUDGET`; the kernel's configuration paths do not produce such an SC.
The witness only shows that the constructor premises hold together.

No premise besides `P0.ArchTotal` (`Wit2.ar1_total`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt 0#u64 uw

/-- **The per-run premise of the insufficient-budget interrupt at `S2`** (module docstring). -/
theorem s2_intrExh_pre (Re bits KLv : U64 → Nat) (n : U64) (a : WA) :
    sched.update_timestamp bst AR1 S2 a ⦃ s1 a1 => ¬ BudgetSuff bst AR1 s1 a1 ∧
      SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s1
        witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s1 ∧
      bL.mem s1 (stA (bL.curW s1)) ≠ sched.TS_RUNNING_VM ⦄ := by
  have E := s2_entryState (r := r) (mt := mt) (sl := 0#u64) (uw := uw) Re bits KLv n
  have v : (core.num.U64.wrapping_add (bwv RTb) 3328#u64).val = (bwv RTb).val + 3328 := by
    rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have nvm : bL.mem S2 (stA (bL.curW S2)) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, stA_eq, wit_rtWords (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := 0#u64) (uw := uw) _ 3328
      (by norm_num) (by norm_num) v]
    simp [witRtW, rtW, sched.TS_RUNNING_VM]
  refine WP.spec_mono (WP.spec_and (s2_notSuff a) (sched.update_timestamp.entPre Wit2.ar1_total a E)) ?_
  rintro ⟨s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h
  obtain ⟨hx, Pz, hRV, ck⟩ := h
  exact ⟨hx, Pz, hRV, by rw [ck.1, ck.2.2.2.2.1]; exact nvm⟩

set_option maxHeartbeats 16000000 in
/-- **The four insufficient-budget entries from `S2` end in an exit state** (module docstring). -/
theorem s2_nsExh (Re bits KLv : U64 → Nat) (n : U64) (a : WA) (irq code addr hsr : U64) :
    (syscall.handle_interrupt_entry bst AR1 S2 a irq ⦃ s' _ =>
      S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt 0#u64 uw Re bits) s' ⦄) ∧
    (syscall.handle_user_exception bst AR1 S2 a irq code ⦃ s' _ =>
      S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt 0#u64 uw Re bits) s' ⦄) ∧
    (syscall.handle_vm_fault bst AR1 S2 a addr code ⦃ s' _ =>
      S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt 0#u64 uw Re bits) s' ⦄) ∧
    (syscall.handle_vcpu_fault bst AR1 S2 a hsr ⦃ s' _ =>
      S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt 0#u64 uw Re bits) s' ⦄) := by
  have E := s2_entryState (r := r) (mt := mt) (sl := 0#u64) (uw := uw) Re bits KLv n
  have T := s2_intrExh_pre (r := r) (mt := mt) (uw := uw) Re bits KLv n a
  have T2 : sched.update_timestamp bst AR1 S2 a ⦃ s1 a1 => ¬ BudgetSuff bst AR1 s1 a1 ∧
      bL.mem s1 (stA (bL.curW s1)) ≠ sched.TS_RUNNING_VM ⦄ :=
    WP.spec_mono T fun r h => by obtain ⟨s1, a1⟩ := r; simp only [WP.uncurry'_pair] at h ⊢; exact ⟨h.1, h.2.2.2⟩
  have T3 : sched.update_timestamp bst AR1 S2 a ⦃ s1 a1 => ¬ BudgetSuff bst AR1 s1 a1 ∧
      SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s1
        witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s1 ⦄ :=
    WP.spec_mono T fun r h => by obtain ⟨s1, a1⟩ := r; simp only [WP.uncurry'_pair] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨syscall.handle_interrupt_entry.exh.exit Wit2.ar1_total a irq E T3,
    syscall.handle_user_exception.exh.exit Wit2.ar1_total a irq code E T2,
    syscall.handle_vm_fault.exh.exit Wit2.ar1_total a addr code E T2,
    syscall.handle_vcpu_fault.exh.exit Wit2.ar1_total a hsr E T2⟩

/-- **A run from `S2` whose first step is the insufficient-budget interrupt** (module docstring). -/
theorem s2_intrExh_run (a : WA) (irq : U64) :
    ∃ s' : BS, S1aRunK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (s2entK r mt 0#u64 uw (fun _ => 0) (fun _ => 0)) S2 s' := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ :=
    s2_entryState (r := r) (mt := mt) (sl := 0#u64) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have T := s2_intrExh_pre (r := r) (mt := mt) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 a
  have T3 : sched.update_timestamp bst AR1 S2 a ⦃ s1 a1 => ¬ BudgetSuff bst AR1 s1 a1 ∧
      SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s1
        witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s1 ⦄ :=
    WP.spec_mono T fun r h => by obtain ⟨s1, a1⟩ := r; simp only [WP.uncurry'_pair] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hspec := syscall.handle_interrupt_entry.exh.entD Wit2.ar1_total a irq D hU (SchedAct.ofCurRun hC) hC ni T3
  obtain ⟨⟨s', a'⟩, e, -⟩ := spec_exists_u (P := fun _ => True) (WP.spec_mono hspec fun _ _ => trivial)
  exact ⟨s', S1aRunK.first Pz (S1aStepAny.intrExh T3 e)⟩

end

end Fl4ProofsA64.P3.Wit
