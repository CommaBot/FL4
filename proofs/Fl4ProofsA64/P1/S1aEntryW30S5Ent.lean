/-
P1 (aarch64, Wave 30 slot 5): **`S1aEntryState` is satisfiable at the root-current state `S2`, and `Yield; user; Yield` is instantiated there** (prefix `s2ent_`).

W29's `S1aEntryState` / `syscall.syscall.yield.user.yield` (`S1aActExit`) had no witness: nothing showed that some state meets the entry state. At
`S2 = witS r wNow mt sl uw` (A64-P3: `w1` with the root TCB current) over `AR1`:
* **`s2_entryState`**: `S1aEntryState` with `extra := witExtra`, `slot := SL2` (any `Re bits KLv n`). Parts: the chain with `DelIn` is `s2_chainAR1`;
  `SysPlace` is `s2_sysPlace`; `UserOK` is `s2_decPre.user`; `CurRun`, `idle ≠ cur` and `RunVcpuInv` come from `s2_decPre` (`DecPre.act/run/hcsc`,
  `CanBlock.nb/nrp/nq/nr/ni`) and `s2_runVcpu_zero`.
* **`s2_prefixB`**: `s2_prefix` without its innermost fact `Q` (the per-run prefix of `syscall.syscall` is the identity at `S2` and `BudgetSuff` holds).
* **`s2_yield_closed`**: under [P] `OpaqueWA` alone, witness parameters and an arch state exist with `S1aEntryState … S2` and the first `Yield` entry ending in `S1aExitState`.
* **`s2_yield_user_yield`**: `syscall.syscall.yield.user.yield` at `S2` (hence the first `Yield` entry is concrete). Its conclusion's own hypotheses (`idle ≠ cur`,
  the user's write set [W], the second entry's `SysPlace` and prefix) are conditions on the state after the first entry, which is not concrete.

Premises: [P] `Wit2.OpaqueWA` (for `s2_prefixB`, `s2_yield_user_yield`; `s2_entryState` has none); witness parameters as W20's (`MIN_BUDGET ≤ sl.bv`,
`specPtr r = armGlobalPtPtr`, `WClock a …`). No [J]/[S]. New file only.
-/
import Fl4ProofsA64.P1.S1aActExit
import Fl4ProofsA64.P1.S1aEntryW22S3Yield

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))

/-- The state predicate `Ty` of `s2_chainAR1`. -/
abbrev s2entK (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) : BS → Prop :=
  fun q => VsTyR bst KB (PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw)) ∅ w1Tb w1Lv q ∧
    S2TyR bst Wit2.ar1_plat.ipa (PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw)) ∅ ∅ Re bits q

/-- **`S1aEntryState` at `S2`** (module docstring). -/
theorem s2_entryState (Re bits KLv : U64 → Nat) (n : U64) :
    S1aEntryState bst AR1 (H1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
      (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt sl uw Re bits) witExtra SL2 S2 := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    Re bits KLv n
  have dp := s2_decPre (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  refine ⟨⟨(H1).scs, Ub', D⟩, s2_sysPlace, dp.user, ?_, dp.cb.ni, ?_⟩
  · exact fun _ => ⟨dp.act, dp.run, dp.cb.nb, dp.cb.nrp, dp.cb.nq, dp.cb.nr, dp.hcsc⟩
  · exact fun t ht h => absurd (s2_runVcpu_zero ht) h

/-- **The entry prefix at `S2` as `Yield` needs it** (`s2_prefix` without the innermost fact). -/
theorem s2_prefixB (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    obj.Tcb.reg bst (bL.curW S2) S2 layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg bst (bL.curW S2) S2 layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags bst (bL.curW S2) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp bst AR1 s1 a ⦃ s2 a2 => BudgetSuff bst AR1 s2 a2 ⦄ ⦄ ⦄ ⦄ := by
  obtain ⟨a1, hb, hu⟩ := wit_budget_id (c0 := WitMsg.copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  have bs : BudgetSuff bst AR1 S2 a1 := by
    unfold syscall.budget_ok at hb
    rw [hu] at hb
    simp only [bind_ok] at hb
    exact budgetSuff_of_restart hb
  rw [tcb_reg_eqA]
  refine (WP.spec_ok _).2 ?_
  rw [ut_set_regA]
  refine (WP.spec_ok _).2 ?_
  have fid := wit_faultIP_id (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [fid, flags_ok, curW2]
  refine (WP.spec_ok _).2 ⟨?_, ?_⟩
  · rw [s2_flags0 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    first | simp | (apply UScalar.eq_of_val_eq; simp)
  · rw [hu]
    exact (WP.spec_ok _).2 bs

/-- **`Yield; user; Yield` at the root-current state `S2`** (module docstring). -/
theorem s2_yield_user_yield (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 S2 a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      bL.idleW s' ≠ bL.curW s' → ∀ {W : Set U64},
        (∀ b ∈ W, b ∈ w1Ub ∧ FrBw (H1) (w1OS KB IB 1) b ∧ FrCw bst (w1OS KB IB 1) s' b) →
        ∀ s'' : BS, WritesIn bst s' s'' (fun b => b ∈ W) →
          SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s'' witExtra SL2 →
          ∀ a2 : WA,
          (obj.Tcb.reg bst (bL.curW s'') s'' layout.reg.NEXT_IP ⦃ next =>
            obj.Tcb.set_reg bst (bL.curW s'') s'' layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
              obj.Tcb.flags bst (bL.curW s'') s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
                sched.update_timestamp bst AR1 s1 a2 ⦃ s2 a3 => BudgetSuff bst AR1 s2 a3 ⦄ ⦄ ⦄ ⦄) →
          syscall.syscall bst AR1 s'' a2 fl4_abi.syscall.SysYield false ⦃ _ s3 _ =>
            S1aExitState bst AR1 (H1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
              (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
              S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s3 ⦄ ⦄ :=
  syscall.syscall.yield.user.yield Wit2.ar1_total a
    (s2_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64)
    (s2_prefixB O hsl hr a ha)

/-- **The closed statement** (module docstring): under [P] `OpaqueWA` alone, there are witness parameters and an arch state for which `S2` is an entry state and
the first `Yield` entry from it ends in an exit state. -/
theorem s2_yield_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (H1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra SL2 (witS r wNow mt sl uw) ∧
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
        S1aExitState bst AR1 (H1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
          (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
          S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, 0#u64, sl, uw, a, E, ?_⟩
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  refine WP.spec_mono (syscall.syscall.yield.entD Wit2.ar1_total a D Pz hU hC ni hRV
    (s2_prefixB O hsl hr a ha)) fun res h => ?_
  obtain ⟨x, y, z⟩ := res
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨hSE, hsa, hcr, hrv⟩, Ac', Ub', -, c⟩ := h
  exact ⟨⟨Ac', Ub', c⟩, hSE, hsa, hcr, hrv⟩

end

end Fl4ProofsA64.P3.Wit
