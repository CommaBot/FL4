/-
P1 (aarch64, A64-P1 Wave-20 slot 2, root-current witness, part 3): **the entry prefix at the root-current state `S2` is the identity, with a closed `BudgetSuff`**
(prefix `s2pre_`).

A64-P3's `witS` / `S2` (`P3/A64WitStA`) is `w1` with the current thread the root TCB; its `witM` writes the root TCB's `FAULT_IP` word to
`NEXT_IP − 4` and (`wNow`) the timestamp reads the stored `CUR_TIME` (`P3/A64Wit2EntryA`: `wit_faultIP_id`, `wit_budget_id`). So at
`ar := AR1` (`P3/A64Wit2ArchA`) the per-run prefix of `syscall.syscall` — `reg NEXT_IP`, `set_reg FAULT_IP`, `flags`, `update_timestamp` — returns to `S2`
itself, and the budget suffices (`BudgetSuff`, closed: no clock premise).
* **`s2_prefix`**: `∃ a1, BudgetSuff bst AR1 S2 a1 ∧ ∀ Q, Q S2 a1 → <the `SnPreC` prefix with `Q` as the innermost fact>`; `a1` is the arch state
  `update_timestamp` returns (`wit_budget_id`); the inner fact is stated at the literal `S2`.
* **`s2_chainAR1`**: `S1aChainD` at `S2` at `ar := AR1` (`s2_s1aChainD` with `ar1_total`, `ar1_plat`).
* **`s2_cap_reg`** / **`s2_cap_two`**: the root TCB's `CAP` register reads `c0.x0` (`2#u64` at `witS`, `WitMsg.copy`).
* **`budgetSuff_of_restart`** (generic): a `check_budget_restart` returning `true` gives `BudgetSuff`.

Premises: [P] `Wit2.OpaqueWA` (P3's bundle of facts about `opaque` constants; for `s2_prefix` only). Witness-parameter conditions (not [P]): `now := wNow`,
`MIN_BUDGET ≤ sl.bv`, `specPtr r = armGlobalPtPtr` (P3's `wit_r_ex`), `a : WA` with `WClock a (witSAc c0 wNow mt sl uw).machineState` (any `a` of the
clock: `a.ms` is the spec machine state). No [J]/[S]/[W]. New file only.
-/
import Fl4ProofsA64.P3.A64Wit2EntryA
import Fl4ProofsA64.P1.S1aEntryW19S2Chain

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

set_option maxRecDepth 100000

open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- A bind that returns `ok` has an `ok` first step. -/
theorem bind_eq_ok' {α β : Type _} {m : Result α} {f : α → Result β} {v : β} (h : Std.bind m f = ok v) :
    ∃ x, m = ok x ∧ f x = ok v := by
  cases m <;> simp_all

/-- **A `check_budget_restart` that returns `true` has a sufficient budget** (`check_budget` returns `false` unless `sufficient`). -/
theorem budgetSuff_of_restart {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
    {s s' : S} {a a' : A} (h : sched.check_budget_restart st ar s a = ok (true, s', a')) : BudgetSuff st ar s a := by
  unfold sched.check_budget_restart at h
  obtain ⟨⟨r, s1, a1⟩, hcb, h⟩ := bind_eq_ok' h
  have h' : (do
      let ct ← sched.cur_thread st s1
      if r = true then ok (r, s1, a1)
      else do
        let b ← sched.is_runnable st s1 ct
        if b = true then do
          let s2 ← sched.set_thread_state st s1 ct sched.TS_RESTART
          ok (r, s2, a1)
        else ok (r, s1, a1)) = ok (true, s', a') := h
  rw [cur_thread_ok] at h'
  simp only [bind_ok] at h'
  have hr : r = true := by
    cases r
    · exfalso
      try simp only [↓reduceIte, Bool.false_eq_true] at h'
      obtain ⟨b, h6, h'⟩ := bind_eq_ok' h'
      cases b
      · try simp only [↓reduceIte, Bool.false_eq_true] at h'
        simp at h'
      · try simp only [↓reduceIte] at h'
        obtain ⟨s2, h7, h'⟩ := bind_eq_ok' h'
        simp at h'
    · rfl
  subst hr
  unfold sched.check_budget at hcb
  obtain ⟨sc, h1, hcb⟩ := bind_eq_ok' hcb
  obtain ⟨c, h2, hcb⟩ := bind_eq_ok' hcb
  obtain ⟨b, h3, hcb⟩ := bind_eq_ok' hcb
  cases b
  · exfalso
    try simp only [↓reduceIte, Bool.false_eq_true] at hcb
    obtain ⟨⟨s3, a3⟩, h4, hcb⟩ := bind_eq_ok' hcb
    simp at hcb
  · exact ⟨sc, c, h1, h2, h3⟩

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "T2" => witSc c0 r now mt sl uw
local notation "S2" => witSc c0 r wNow mt sl uw
local notation "H1" => w1H KB IB 1

/-- **The chain with `DelIn` at `S2`, at the model arch `AR1`.** -/
theorem s2_chainAR1 (Re bits KLv : U64 → Nat) (n : U64) :
    ∃ Ub', Ub' ⊆ w1Ub ∧
      S1aChainD bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub' w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv Re bits KLv n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (w1H KB IB 1).scs S2Q
        (fun q => VsTyR bst KB (PoolSet bst Set.univ (w1S KB IB 1 r now mt sl uw)) ∅ w1Tb w1Lv q ∧
          S2TyR bst Wit2.ar1_plat.ipa (PoolSet bst Set.univ (w1S KB IB 1 r now mt sl uw)) ∅ ∅ Re bits q)
        T2 :=
  s2_s1aChainD (c0 := c0) Wit2.ar1_total Wit2.ar1_plat Re bits KLv n

/-- **The root TCB's `CAP` register at `S2`** is `x0` of the message (`2` for `WitMsg.copy`). -/
theorem s2_cap_reg : obj.Tcb.reg bst (bL.curW T2) T2 layout.reg.CAP = ok c0.x0 := by
  rw [curW2, tcb_reg_eqA, wit_regWord _ (by simp)]
  simp [witRtW]

/-- **The root TCB's `CAP` register at the CNode Copy witness `witS` reads `2#u64`** (the root CNode cap's CPtr). -/
theorem s2_cap_two : obj.Tcb.reg bst (bL.curW (witS r now mt sl uw)) (witS r now mt sl uw) layout.reg.CAP = ok 2#u64 :=
  s2_cap_reg (c0 := WitMsg.copy)

/-- **The root TCB's `FLAGS` word at `S2` is `0`.** -/
theorem s2_flags0 : bL.mem T2 (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 := by
  have v : (core.num.U64.wrapping_add (bwv RTb) 3456#u64).val = (bwv RTb).val + 3456 := by
    rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
  have := wit_rtWords (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) _ 3456 (by norm_num) (by norm_num) v
  rw [this]; simp [witRtW, rtW]

/-- **The entry prefix at `S2` is the identity and the budget suffices** (module docstring). -/
theorem s2_prefix (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc c0 wNow mt sl uw).machineState) :
    ∃ a1, BudgetSuff bst AR1 S2 a1 ∧ ∀ Q : BS → WA → Prop, Q S2 a1 →
      obj.Tcb.reg bst (bL.curW S2) S2 layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg bst (bL.curW S2) S2 layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
          obj.Tcb.flags bst (bL.curW S2) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
            sched.update_timestamp bst AR1 s1 a ⦃ s2 a2 => BudgetSuff bst AR1 s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄ := by
  obtain ⟨a1, hb, hu⟩ := wit_budget_id (c0 := c0) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  have bs : BudgetSuff bst AR1 S2 a1 := by
    unfold syscall.budget_ok at hb
    rw [hu] at hb
    simp only [bind_ok] at hb
    exact budgetSuff_of_restart hb
  refine ⟨a1, bs, fun Q hQ => ?_⟩
  rw [tcb_reg_eqA]
  refine (WP.spec_ok _).2 ?_
  rw [ut_set_regA]
  refine (WP.spec_ok _).2 ?_
  have fid := wit_faultIP_id (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [fid, flags_ok, curW2]
  refine (WP.spec_ok _).2 ⟨?_, ?_⟩
  · rw [s2_flags0 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    first | simp | (apply UScalar.eq_of_val_eq; simp)
  · rw [hu]
    exact (WP.spec_ok _).2 ⟨bs, hQ⟩

end

end Fl4ProofsA64.P3.Wit
