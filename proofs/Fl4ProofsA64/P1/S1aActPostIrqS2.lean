import Fl4ProofsA64.P1.S1aActNsS2
import Fl4ProofsA64.P1.S1aActPostUnkS2

/-!
P1 (aarch64, Wave 34 slot 5): **which branch the interrupt-like entries at `S2` take**
(`s2_ns_closed` of `S1aActNsS2` states only an `S1aExitState`).

* **`s2_irqHi_closed`**: for every `irq` above `irq::MAX` (5375), `handle_interrupt_entry` from `S2` takes the **out-of-range
  branch** of `handle_interrupt` (mask and acknowledge in the arch state, no kernel-memory write): the run ends in
  `S1aExitState` with the root thread **current and `TS_RUNNING`** and every root TCB word as at `S2`.
* **`s2_virq_closed`**: `handle_vgic_maintenance_entry` (every `eisr`) and `handle_vppi_event_entry` (every `irq_id`) from `S2`
  **deliver no fault**: no VCPU is bound to the root thread (`s2_bound0`), so the VCPU handler returns at once; the same post.

Not covered: `irq ≤ irq::MAX` (the branch depends on the `IRQ_STATE` word of `irq`, not read at `S2` here).
Premises: [P] `Wit2.OpaqueWA`. Closed to the exit state. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)

/-- `irq::MAX` is 5375. -/
theorem irq_max_val : layout.irq.MAX = ok 5375#u64 := by
  have mul : layout.irq.BANKED_CORES * layout.irq.NUM_BANKED = ok 4096#u64 := by
    unfold layout.irq.BANKED_CORES layout.irq.NUM_BANKED; rfl
  have base : layout.irq.LPI_BASE = ok 5120#u64 := by
    unfold layout.irq.LPI_BASE
    rw [mul, bind_ok]
    unfold layout.irq.BANKED_BASE; rfl
  have add : (5120#u64 + 256#u64 : Result U64) = ok 5376#u64 := by rfl
  have sub : (5376#u64 - 1#u64 : Result U64) = ok 5375#u64 := by rfl
  unfold layout.irq.MAX
  rw [base, bind_ok]
  unfold layout.irq.NUM_LPIS
  rw [add, bind_ok, sub]

/-- **At `S2` the budget check of the interrupt entry succeeds and writes nothing** (for the arch state of `wit_budget_id`). -/
theorem s2_checkBudget {r mt sl : U64} {uw : U64 → U64} {a1 : WA} {a : WA}
    (hb : syscall.budget_ok bst AR1 (witS r wNow mt sl uw) a = ok (true, witS r wNow mt sl uw, a1))
    (hup : sched.update_timestamp bst AR1 (witS r wNow mt sl uw) a = ok (witS r wNow mt sl uw, a1)) :
    sched.check_budget bst AR1 (witS r wNow mt sl uw) a1 = ok (true, witS r wNow mt sl uw, a1) := by
  unfold syscall.budget_ok at hb
  rw [hup] at hb
  simp only [bind_ok, uncurry_apply_pair] at hb
  unfold sched.check_budget_restart at hb
  obtain ⟨⟨b, s1, a2⟩, hcb, h⟩ := bind_eq_ok hb
  simp only [uncurry_apply_pair] at h
  obtain ⟨ct, -, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    have := ok_inj_ff h
    simp only [Prod.mk.injEq] at this
    rw [hcb, this.2.1, this.2.2]
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨b', -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨s2, -, h⟩ := bind_eq_ok h
      have := ok_inj_ff h
      simp at this
    · have := ok_inj_ff h
      simp at this

set_option maxHeartbeats 16000000 in
/-- **Out-of-range branch, closed** (module docstring): an `irq` above `irq::MAX` leaves the root thread current and running. -/
theorem s2_irqHi_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      ∀ irq : U64, 5375 < irq.val →
        syscall.handle_interrupt_entry bst AR1 (witS r wNow mt sl uw) a irq ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.curW s' = RT ∧ bL.mem s' (stA RT) = sched.TS_RUNNING ∧
          ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → bL.mem s' (core.num.U64.wrapping_add RT K) =
            bL.mem (witS r wNow mt sl uw) (core.num.U64.wrapping_add RT K) ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, 0#u64, sl, uw, a, E, fun irq hirq => ?_⟩
  have E' := E
  obtain ⟨⟨Ac, Ub, D⟩, -, -, hC, ni, -⟩ := E'
  have T := s2_tsPre (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
  have T3 : sched.update_timestamp bst AR1 (witS r wNow 0#u64 sl uw) a ⦃ s1 a1 => BudgetSuff bst AR1 s1 a1 ∧
      SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s1
        witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s1 ⦄ :=
    WP.spec_mono T fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨⟨y, a'⟩, erun, hexit⟩ := spec_exists_u (syscall.handle_interrupt_entry.exit Wit2.ar1_total a irq E T3)
  simp only [WP.uncurry'_pair] at hexit
  obtain ⟨a1, hb, hup⟩ := wit_budget_id (c0 := WitMsg.copy) (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
  have e := erun
  unfold syscall.handle_interrupt_entry at e
  rw [hup, bind_ok] at e
  simp only [uncurry_apply_pair] at e
  rw [s2_checkBudget hb hup, bind_ok] at e
  simp only [uncurry_apply_pair] at e
  unfold interrupt.handle_interrupt at e
  rw [irq_max_val, bind_ok, if_pos (show irq > 5375#u64 from by simpa using hirq)] at e
  obtain ⟨⟨s3, a3⟩, hi, hfin⟩ := bind_eq_ok e
  obtain ⟨a4, -, hi⟩ := bind_eq_ok hi
  obtain ⟨a5, -, hi⟩ := bind_eq_ok hi
  have h3 := ok_inj_ff hi
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  simp only [uncurry_apply_pair] at hfin
  obtain ⟨cy, ty⟩ := s2c_finish WitMsg.copy r 0#u64 sl uw D hC ni hfin
  rw [erun, WP.spec_ok]
  simp only [WP.uncurry'_pair]
  refine ⟨hexit, cy, ?_, ty⟩
  rw [stA_eq, ty 3328#u64 (by simp) (by simp), ← stA_eq]
  exact s2_rt_running

set_option maxHeartbeats 16000000 in
/-- **No-VCPU branch, closed** (module docstring): the VGIC maintenance and virtual PPI entries leave the root thread current and
running; no fault is delivered. -/
theorem s2_virq_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      ∀ x : U64,
        (syscall.handle_vgic_maintenance_entry bst AR1 (witS r wNow mt sl uw) a x ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.curW s' = RT ∧ bL.mem s' (stA RT) = sched.TS_RUNNING ∧
          ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → bL.mem s' (core.num.U64.wrapping_add RT K) =
            bL.mem (witS r wNow mt sl uw) (core.num.U64.wrapping_add RT K) ⦄) ∧
        (syscall.handle_vppi_event_entry bst AR1 (witS r wNow mt sl uw) a x ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.curW s' = RT ∧ bL.mem s' (stA RT) = sched.TS_RUNNING ∧
          ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → bL.mem s' (core.num.U64.wrapping_add RT K) =
            bL.mem (witS r wNow mt sl uw) (core.num.U64.wrapping_add RT K) ⦄) := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, 0#u64, sl, uw, a, E, fun x => ?_⟩
  have E' := E
  obtain ⟨⟨Ac, Ub, D⟩, -, -, hC, ni, -⟩ := E'
  have T := s2_tsPre (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
  have T4 : sched.update_timestamp bst AR1 (witS r wNow 0#u64 sl uw) a ⦃ s1 a1 => BudgetSuff bst AR1 s1 a1 ∧
      SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s1
        witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s1 ∧
      (vcpu.handle_vppi_event bst AR1 s1 a1 x ⦃ s3 _ => SchedAct bst s3 ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s3 ⦄ ∨
        bL.mem s1 (stA (bL.curW s1)) ≠ sched.TS_RUNNING_VM) ⦄ :=
    WP.spec_mono T fun _ h => ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2⟩
  obtain ⟨a1, hb, hup⟩ := wit_budget_id (c0 := WitMsg.copy) (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
  have cb := s2_checkBudget hb hup
  have ct : sched.cur_thread bst (witS r wNow 0#u64 sl uw) = ok RT := by rw [cur_thread_ok, curW2]
  have post : ∀ (y : BS) (a2 a' : WA), syscall.finish bst AR1 (witS r wNow 0#u64 sl uw) a2 = ok (y, a') →
      bL.curW y = RT ∧ bL.mem y (stA RT) = sched.TS_RUNNING ∧
      ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → bL.mem y (core.num.U64.wrapping_add RT K) =
        bL.mem (witS r wNow 0#u64 sl uw) (core.num.U64.wrapping_add RT K) := fun y a2 a' hfin => by
    obtain ⟨cy, ty⟩ := s2c_finish WitMsg.copy r 0#u64 sl uw D hC ni hfin
    refine ⟨cy, ?_, ty⟩
    rw [stA_eq, ty 3328#u64 (by simp) (by simp), ← stA_eq]
    exact s2_rt_running
  constructor
  · obtain ⟨⟨y, a'⟩, erun, hexit⟩ := spec_exists_u (syscall.handle_vgic_maintenance_entry.exit Wit2.ar1_total a x E T)
    simp only [WP.uncurry'_pair] at hexit
    have e := erun
    unfold syscall.handle_vgic_maintenance_entry at e
    rw [hup, bind_ok] at e
    simp only [uncurry_apply_pair] at e
    rw [cb, bind_ok] at e
    simp only [uncurry_apply_pair] at e
    unfold vcpu.handle_vgic_maintenance at e
    rw [ct, bind_ok, s2_bound0, bind_ok, if_pos rfl, bind_ok] at e
    simp only [uncurry_apply_pair] at e
    rw [erun, WP.spec_ok]
    simp only [WP.uncurry'_pair]
    exact ⟨hexit, post _ _ _ e⟩
  · obtain ⟨⟨y, a'⟩, erun, hexit⟩ := spec_exists_u (syscall.handle_vppi_event_entry.exitX Wit2.ar1_total a x E T4)
    simp only [WP.uncurry'_pair] at hexit
    have e := erun
    unfold syscall.handle_vppi_event_entry at e
    rw [hup, bind_ok] at e
    simp only [uncurry_apply_pair] at e
    rw [cb, bind_ok] at e
    simp only [uncurry_apply_pair] at e
    unfold vcpu.handle_vppi_event at e
    rw [ct, bind_ok, s2_bound0, bind_ok, if_pos rfl, bind_ok] at e
    simp only [uncurry_apply_pair] at e
    rw [erun, WP.spec_ok]
    simp only [WP.uncurry'_pair]
    exact ⟨hexit, post _ _ _ e⟩

end

end Fl4ProofsA64.P3.Wit
