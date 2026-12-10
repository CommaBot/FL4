import Fl4ProofsA64.P1.S1aActRun2S2
import Fl4ProofsA64.P1.S1aActIdleYield
import Fl4ProofsA64.P1.S1aActIdleS2Yield

/-!
P1 (aarch64, Wave 33 slot 3): **the unconditional two-entry run from `S2`: the first `Yield`, then an interrupt entry on whichever branch `update_timestamp` takes.**

`s2_run2_suff` (S1aActRun2S2) carries `BudgetSuff` as an hypothesis [V?]. Here the second entry's arch state is the first entry's exit arch state `a'`, `update_timestamp bst AR1 s' a'`
is run (it is total: `sched.update_timestamp.place`), and the **actual result** `(s1, a1)` is split on `BudgetSuff`:
* (a) `BudgetSuff s1 a1`: `S1aRunK.intrExit`;
* (b) `¬ BudgetSuff ∧ idle ≠ cur` at `s'`: `S1aRunK.intrExhExit` (`handle_interrupt_entry.exh.exitX`);
* (c) `¬ BudgetSuff ∧ idle = cur` at `s'`: `S1aRunK.intrExhIdleExit` (`handle_interrupt_entry.exhI.exitX`), whose per-run premise needs `IdleSk s1`, got from `IdleInv s'`
  by `sched.update_timestamp.idleSk` (the placement facts `TcbPlaced`, `NodePlaced`, `idle ∈ T` come from the exit chain's `BlkOK`).

The first `Yield` has no error arm (its post-condition is `S2Run s'` with `= ok`); what the second entry actually *handles* depends on `irq` and is **not stated** (the interrupt is the constant `0`).

`S1aRunK` is a `Prop`, so which constructor ends the run cannot be stated as an equality of proofs; the conclusion instead gives the second entry's `update_timestamp` result and
the branch it falls in, then `S2Run s''`.

**No `[S]`, no `[V?]`**: `IdleInv bst s'` at the exit state of the first `Yield` is Slot 2's closed theorem `s2_yield_exit_idleInv` (S1aActIdleS2Yield), used for branch (c). The branch condition is a case split on the actual
`update_timestamp` result, not a hypothesis; which of (a)(b)(c) is taken is **not decided** here (the conclusion is the disjunction), and what the interrupt entry then does depends on `irq` and is not stated (`irq` is the constant `0`).
Premises: [P] `Wit2.OpaqueWA` and the witness parameters of `s2_run_exists`. The theorem is closed: it runs to the exit state `s''` with no hypothesis about the run.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

/-- **Unconditional two-entry run from `S2`** (module docstring): the first `Yield` exits in `s'` (`S2Run s'`), the second entry is an interrupt entry from `s'`, and
`update_timestamp` at `s'` returns `(s1, a1)` which is in exactly one of the branches (a) `BudgetSuff`, (b) `¬ BudgetSuff ∧ idle ≠ cur`, (c) `¬ BudgetSuff ∧ idle = cur`. -/
theorem s2_run2 (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    ∃ s' : BS, ∃ a' : WA, (∃ x, syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysYield false = ok (x, s', a')) ∧
      S2Run r mt sl uw s' ∧
      ∃ (s1 : BS) (a1 : WA), sched.update_timestamp bst AR1 s' a' = ok (s1, a1) ∧
        (BudgetSuff bst AR1 s1 a1 ∨ (¬ BudgetSuff bst AR1 s1 a1 ∧ bL.idleW s' ≠ bL.curW s') ∨
          (¬ BudgetSuff bst AR1 s1 a1 ∧ bL.idleW s' = bL.curW s')) ∧
        ∃ (irq : U64) (s'' : BS) (a'' : WA), syscall.handle_interrupt_entry bst AR1 s' a' irq = ok (s'', a'') ∧
          S2Run r mt sl uw s'' := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ :=
    s2_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hpre := s2_prefixB (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have hspec := WP.spec_and (syscall.syscall.yield.entD Wit2.ar1_total a D Pz hU hC ni hRV hpre)
    (syscall.syscall.yield.place Wit2.ar1_total a D Pz hU hC ni hRV hpre)
  obtain ⟨⟨x, s', a'⟩, e, h⟩ := spec_exists_u hspec
  simp only [WP.uncurry'_pair] at h
  obtain ⟨⟨⟨hSE, hsa, hcr, hrv⟩, Ac', Ub', -, c⟩, Pz'⟩ := h
  have Run1 : S2Run r mt sl uw s' := S1aRunK.first Pz (S1aStepAny.sys (S1aEntryOK.yield hpre) e)
  have E : S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' := ⟨⟨Ac', Ub', c⟩, hSE, hsa, hcr, hrv⟩
  obtain ⟨⟨s1, a1⟩, e1, hpl⟩ := spec_exists_u (sched.update_timestamp.place Wit2.ar1_total a' c Pz' hrv)
  simp only [WP.uncurry'_pair] at hpl
  refine ⟨s', a', ⟨x, e⟩, Run1, s1, a1, e1, ?_⟩
  by_cases hb : BudgetSuff bst AR1 s1 a1
  · have hp : sched.update_timestamp bst AR1 s' a' ⦃ s2 a2 => BudgetSuff bst AR1 s2 a2 ∧
        SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s2
          witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s2 ⦄ := by
      rw [e1]; simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨hb, hpl.1, hpl.2⟩
    obtain ⟨⟨s'', a''⟩, e2, -⟩ := spec_exists_u (P := fun _ => True)
      (WP.spec_mono (S1aExitState.intr (s := s') Wit2.ar1_total a' 0#u64 E hp) fun _ _ => trivial)
    exact ⟨Or.inl hb, 0#u64, s'', a'', e2, S1aRunK.intrExit Run1 hp e2⟩
  · by_cases hid : bL.idleW s' = bL.curW s'
    · have q := c.ch.blk.1.choose_spec.choose_spec
      have hsk := spec_of_eq (sched.update_timestamp.idleSk Wit2.ar1_total s' a' q.tcbs (q.nodes _ q.cur) q.idleT (s2_yield_exit_idleInv O hsl hr a ha e).1) e1
      have hp : sched.update_timestamp bst AR1 s' a' ⦃ s2 a2 => ¬ BudgetSuff bst AR1 s2 a2 ∧
          SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s2
            witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s2 ∧ IdleSk bst s2 ⦄ := by
        rw [e1]; simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨hb, hpl.1, hpl.2, hsk⟩
      obtain ⟨⟨s'', a''⟩, e2, -⟩ := spec_exists_u (P := fun _ => True)
        (WP.spec_mono (syscall.handle_interrupt_entry.exhI.exitX (s := s') Wit2.ar1_total a' 0#u64 E hid hp) fun _ _ => trivial)
      exact ⟨Or.inr (Or.inr ⟨hb, hid⟩), 0#u64, s'', a'', e2, S1aRunK.intrExhIdleExit Run1 hid hp e2⟩
    · have hp : sched.update_timestamp bst AR1 s' a' ⦃ s2 a2 => ¬ BudgetSuff bst AR1 s2 a2 ∧
          SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s2
            witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s2 ⦄ := by
        rw [e1]; simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨hb, hpl.1, hpl.2⟩
      obtain ⟨⟨s'', a''⟩, e2, -⟩ := spec_exists_u (P := fun _ => True)
        (WP.spec_mono (syscall.handle_interrupt_entry.exh.exitX (s := s') Wit2.ar1_total a' 0#u64 E hid hp) fun _ _ => trivial)
      exact ⟨Or.inr (Or.inl ⟨hb, hid⟩), 0#u64, s'', a'', e2, S1aRunK.intrExhExit Run1 hid hp e2⟩

end

end Fl4ProofsA64.P3.Wit
