import Fl4ProofsA64.P1.S1aEntryW30S5Ent
import Fl4ProofsA64.P1.S1aActFastWit

/-!
P1 (aarch64, Wave 34 slot 1): **`FastPre` at `S2` and the `fast = true` `Yield` entry: the DECLINE branch** (no fast path answers).

`StoreExt bst` holds (`BootWit.bs_ext`, Wave 33), so the `fast = true` theorems of Wave 16 (`syscall.syscall.fast_of_general`, `fast.exit`,
`sysFast`) can be instantiated at the witness store. This module gives the read facts `FastPre` needs at `S2 = witS r wNow mt sl uw` and the
resulting `fast = true` entry:

* **`s2_replyCaps_none`**: `fastpath.reply_caps bst S2 RT = ok none`. The root thread's `REPLY` register (`x6`) is `0`, which resolves in the
  root CNode to slot `0`, a `Null` cap, so there is no reply candidate.
* **`s2_fastPre_yield`**: `FastPre bst AR1 S2 a SysYield`. **`FastPre.rr` holds VACUOUSLY**: its premise `reply_caps … = ok (some (rptr, ep))`
  is false here (`s2_replyCaps_none`); `trap` is vacuous (the root thread's `FLAGS` word is `0`: `TRAP_SYSCALLS` clear) and `unk` is vacuous
  (`Yield` is in range).
* **`s2_yield_fast_decline`**: the `fast = true` run of `Yield` from `S2` ends `(false, s', a')`: **the fast path did not answer**; the run is the
  general entry (it ends where the `fast = false` run ends) and `s'` is an `S1aExitState`.

**What this is not**: a witness of a fast-path HIT. The `ReplyRecv` fast path (`fastpath.reply_recv`) has no witness: `S2` has no reply cap, so
`reply_caps = ok none`. This module shows that `sysFast`'s premises (`hX`, `FastPre`) are satisfiable at `S2` for a declining call.

Premises: [P] `Wit2.OpaqueWA` (as `s2_yield_closed`). No new [J]/[S]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

/-- **The root thread has no reply candidate at `S2`**: its `REPLY` register (`x6`) is `0`, which resolves to root CNode slot `0`, a `Null` cap. -/
theorem s2_replyCaps_none : fastpath.reply_caps bst S2 RT = ok none := by
  have ct : layout.tcb.SLOT_CTABLE = 0#u64 := by simp [layout.tcb.SLOT_CTABLE]
  have c : capA bst S2 (slotIdx RT 0#u64) = RC := by
    rw [capS2_ts (by simp), cap_rt lay1 (by simp)]
    simp
  have w : cspace.WORD_BITS = 64#u64 := by simp [cspace.WORD_BITS]
  have x6 : bL.mem S2 (regWA RT layout.reg.REPLY) = 0#u64 := by
    have h := wit_regWord (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      layout.reg.REPLY (by simp [layout.reg.REPLY, layout.reg.X6])
    rw [h]
    simp [witRtW, layout.reg.REPLY, layout.reg.X6]
  have nul : capA bst S2 (bwv RRb) = .Null := by
    rw [capS2_rs (i := 0) (by omega) (by rw [vRR])]
    unfold capOf
    rw [slotC_lo (by omega)]
    simp [fixC]
  have res := wit_resolve (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (cptr := 0#u64) (by simp) (slot := bwv RRb) (by rw [vRR]; simp)
  unfold fastpath.reply_caps
  rw [ct, tcbSlot_ok 0#u64 (by simp), bind_ok, capA_eq, c, bind_ok, tcb_reg_eqA, x6, bind_ok, w, res, bind_ok]
  simp only [capA_eq, nul, bind_ok]

/-- **The entry prefix at `S2` is the identity**: the current thread is the root thread and the `FAULT_IP` write leaves the state. -/
theorem s2_prefix_eq {t nx : U64} {s1 : BS} (ht : sched.cur_thread bst S2 = ok t)
    (hnx : obj.Tcb.reg bst t S2 layout.reg.NEXT_IP = ok nx)
    (hs1 : obj.Tcb.set_reg bst t S2 layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1) :
    t = RT ∧ s1 = S2 := by
  rw [cur_thread_ok, curW2] at ht
  have e : RT = t := by simpa using ht
  subst e
  rw [tcb_reg_eqA] at hnx
  have e2 : bL.mem S2 (regWA RT layout.reg.NEXT_IP) = nx := by simpa using hnx
  subst e2
  rw [ut_set_regA] at hs1
  have e3 : bL.wr S2 (Endp.regA RT layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem S2 (regWA RT layout.reg.NEXT_IP)) 4#u64) = s1 := by simpa using hs1
  have fid := wit_faultIP_id (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [curW2] at fid
  exact ⟨rfl, e3.symm.trans fid⟩

/-- **`FastPre` at `S2` for `Yield`** (module docstring): `rr` holds vacuously (`reply_caps = ok none`), `trap` and `unk` are vacuous. -/
theorem s2_fastPre_yield (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    FastPre (st := bst) AR1 S2 a fl4_abi.syscall.SysYield where
  rr := by
    intro t nx s1 s2 a2 ht hnx hs1 hb
    obtain ⟨rfl, rfl⟩ := s2_prefix_eq ht hnx hs1
    obtain ⟨a1, hb', -⟩ := wit_budget_id (c0 := WitMsg.copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
    rw [hb'] at hb
    simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hb
    obtain ⟨e1, e2⟩ := hb
    subst e1 e2
    intro t' rptr ep u usc X1 X2 a1' b9 X3 hct hrc
    rw [cur_thread_ok, curW2] at hct
    have e : RT = t' := by simpa using hct
    subst e
    rw [s2_replyCaps_none] at hrc
    simp at hrc
  trap := by
    intro t nx i1 x8 s1 ht hnx hs1 hf hc _
    obtain ⟨rfl, rfl⟩ := s2_prefix_eq ht hnx hs1
    rw [flags_ok, s2_flags0 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at hf
    have e : (0#u64 : U64) = i1 := by simpa using hf
    subst e
    revert hc
    simp [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]
  unk := by
    intro t nx i1 s1 ht hnx hs1 hf hc hn
    exfalso
    rcases hn with h | h <;> revert h <;>
      simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]

/-- **The `fast = true` `Yield` entry from `S2`: the DECLINE branch** (module docstring). `Yield` is not `ReplyRecv`, the root thread's `FLAGS` has
`TRAP_SYSCALLS` clear and `Yield` is in range, so no fast path can answer: the run ends `(false, s', a')`, equals the `fast = false` run, and ends in an
`S1aExitState`. `FastPre` (`s2_fastPre_yield`) holds at `S2`, with `rr` vacuous (no reply candidate). **There is no witness of a fast-path hit.** -/
theorem s2_yield_fast_decline (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (H1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra SL2 (witS r wNow mt sl uw) ∧
      FastPre (st := bst) AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysYield ∧
      ∃ (s' : BS) (a' : WA),
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysYield true = ok (false, s', a') ∧
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysYield false = ok (false, s', a') ∧
        S1aExitState bst AR1 (H1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
          (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
          S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hP := s2_fastPre_yield (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
  refine ⟨r, 0#u64, sl, uw, a, E, hP, ?_⟩
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  have hgen := syscall.syscall.yield.entD Wit2.ar1_total a D Pz hU hC ni hRV (s2_prefixB O hsl hr a ha)
  have hfast := syscall.syscall.fast_of_general AR1 bstTotal Wit2.ar1_total BootWit.bs_ext hP hgen
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := spec_ex_fd (P0.syscall.syscall.p0 bst AR1 (witS r wNow 0#u64 sl uw) a
    fl4_abi.syscall.SysYield true bstTotal Wit2.ar1_total)
  -- no fast path answered: the `fast = true` run of `Yield` is the general dispatch
  have hb : b = false := by
    have h' := spec_of_eq_fd e
    unfold syscall.syscall at h'
    simp only [lift, bind_ok] at h'
    obtain ⟨t, et, h'⟩ := spec_bind_inv h'
    obtain ⟨nx, enx, h'⟩ := spec_bind_inv h'
    obtain ⟨s1, es1, h'⟩ := spec_bind_inv h'
    obtain ⟨i1, ef, h'⟩ := spec_bind_inv h'
    obtain ⟨rfl, rfl⟩ := s2_prefix_eq et enx es1
    rw [flags_ok, s2_flags0 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := 0#u64) (sl := sl) (uw := uw)] at ef
    have e0 : (0#u64 : U64) = i1 := by simpa using ef
    subst e0
    have c1 : ¬ ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true := by
      simp [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]
    have c2 : ¬ fl4_abi.syscall.SysYield < fl4_abi.syscall.SYSCALL_MIN := by
      simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN]
    have c3 : ¬ fl4_abi.syscall.SysYield > fl4_abi.syscall.SYSCALL_MAX := by
      simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MAX]
    have c4 : ¬ fl4_abi.syscall.SysYield = fl4_abi.syscall.SysReplyRecv := by
      simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysReplyRecv]
    simp only [if_neg c1, if_neg c2, if_neg c3] at h'
    obtain ⟨⟨b0, s2, a1⟩, eb, h'⟩ := spec_bind_inv h'
    try simp only [uncurry_apply_pair] at h'
    cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte] at h'
      obtain ⟨⟨s3, a2⟩, e3, h'⟩ := spec_bind_inv h'
      simp [WP.spec_ok] at h'
      exact h'.1
    · simp only [↓reduceIte, if_neg c4] at h'
      obtain ⟨⟨s3, a2⟩, e3, h'⟩ := spec_bind_inv h'
      try simp only [uncurry_apply_pair] at h'
      obtain ⟨⟨s4, a3⟩, e4, h'⟩ := spec_bind_inv h'
      simp [WP.spec_ok] at h'
      exact h'.1
  subst hb
  have eg := syscall_decline bst AR1 e
  rw [e, WP.spec_ok] at hfast
  simp only [WP.uncurry'_pair] at hfast
  obtain ⟨⟨hSE, hsa, hcr, hrv⟩, Ac', Ub', -, c⟩ := hfast
  exact ⟨s', a', e, eg, ⟨Ac', Ub', c⟩, hSE, hsa, hcr, hrv⟩

end

end Fl4ProofsA64.P3.Wit
