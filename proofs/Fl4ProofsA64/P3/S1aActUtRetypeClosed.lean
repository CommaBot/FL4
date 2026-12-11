import Fl4ProofsA64.P3.S1aActUtEndWitU
import Fl4ProofsA64.P1.S1aActUtS2
import Fl4ProofsA64.P1.S1aActUtEntD

/-!
P3 (aarch64, Wave 34 slot 2): **the closed witness of `syscall.syscall.utRetype.entD`** (`utRetype_closed`; clears the `[V?]` of `UtRetHook`).

At the Retype witness `witSu r wNow mt sl uw` (the root task's `Untyped_Retype` of the RAM Untyped in root slot `53`, an Endpoint into root slot `1000`):

* **`ut_hpre`**: the prefix of `syscall` leaves the state unchanged and the `CAP` register is `53`; its conclusion also states `budget_ok … a = ok (true, SU, a1)` for the arch state `a1` the hook speaks of (Wave 35: before, `a1` was not tied to the entry's `a`); so `S1aPre … (S1aCapArm Arm ∧ Ca)` holds for
  `Arm := fun s c => s = witSu … ∧ c = 53` and `Ca := (· = a1)` (the arch state the prefix returns).
* **`ut_hRet`**: `UtRetHook` holds at `Arm` / `Ca`, for the creation record of `ut_rtEndU` (the decode's run at the arch state `a1`): its `q`, `H'`, `OS1`, `aligned nt us win`
  are the hook's outer parameters, `nt = 2`, and `H'` has the new Endpoint at `UTb`.
  `UtRetHook` is satisfiable only for an `Arm` that pins the prefix's result state (the decode's `q` is one state) and a `Ca` that pins the arch state
  (a pending interrupt makes the reset return `Preempted`); this witness takes exactly those.
* **`utRetype_closed`**: `utRetype.entD` instantiated at the witness: `Send`, `NBSend` and `Call` (Wave 35) end in the chain over `H'` (`S1aStepEnt`, `SchedAct`, `CurRun`, [J] `RunVcpuInv`).
  Its conclusion also pins the run: `budget_ok … a = ok (true, SU, a1)` (the `a1` of the decode), the decode `untyped.decode … a1 = ok (.Ok (), q, a')` at the prefix's arch state `a1` that `q` is the end state of, the object at
  `UTb` absent before (`HK UTb = none`) and an `ep` in `H'`, and `H'` equal to `HK` off `UTb`.

Premises (those of `ut_retype_closed`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. No [S], no [V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "H1" => w1H KB IB 1
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "SU" => witSu r wNow mt sl uw
local notation "SLU" => (bwv (RRb + 32 * 53))

/-- **The prefix of `syscall` at the Retype state** (module docstring). -/
theorem ut_hpre (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) :
    ∃ a1 : WA, syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) ∧ S1aPre bst AR1 SU a
      (fun s2 a2 => S1aCapArm bst (fun s c => s = SU ∧ c = 53#u64) s2 a2 ∧ a2 = a1) := by
  obtain ⟨a1, hb, hu⟩ := wit_budget_id (c0 := WitMsg.retype) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  have bs : BudgetSuff bst AR1 SU a1 := by
    have hb' := hb
    unfold syscall.budget_ok at hb'
    rw [hu] at hb'
    simp only [bind_ok] at hb'
    exact budgetSuff_of_restart hb'
  refine ⟨a1, hb, ?_⟩
  have fid := wit_faultIP_id (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  unfold S1aPre
  rw [tcb_reg_eqA]
  refine (WP.spec_ok _).2 ?_
  rw [ut_set_regA]
  refine (WP.spec_ok _).2 ?_
  rw [fid, flags_ok, curW2]
  refine (WP.spec_ok _).2 ⟨?_, ?_⟩
  · rw [s2_flags0 (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    simp
  · rw [hu]
    refine (WP.spec_ok _).2 ⟨bs, ?_, rfl⟩
    intro cptr h
    rw [s2_cap_reg (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at h
    have e := ok_inj_ff h
    subst e
    exact ⟨rfl, rfl⟩

set_option maxHeartbeats 16000000 in
/-- **`UtRetHook` at the Retype state** (module docstring). -/
theorem ut_hRet (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a1 : WA) (blk : Bool) :
    ∃ (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64), H' (bwv UTb) = some .ep ∧ nt.val = 2 ∧
      ((∀ x, x ≠ bwv UTb → H' x = HK x) ∧ HK (bwv UTb) = none ∧
        ∃ a' : WA, untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb)
          witExtra = ok (.Ok (), q, a')) ∧
      UtRetHook bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub (IB : U64).val ((IB : U64).val + 1 * 8192) w1U witExtra SLU blk
        (fun s c => s = SU ∧ c = 53#u64) (· = a1) H' OS1 q aligned nt us win := by
  obtain ⟨q, a', H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, run, E, two, absent, ep, frame⟩ :=
    ut_rtEndU O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a1
  refine ⟨H', OS1, q, aligned, nt, us, win, ep, two, ⟨frame, absent, a', run⟩, ?_⟩
  rintro s2 a2 cptr ⟨rfl, rfl⟩ rfl
  have einfo : msg.msg_info bst SU (bL.curW SU) = ok witInfoU := by rw [curW2]; exact wit_msgInfoU
  have ebuf : msg.lookup_ipc_buffer bst SU false (bL.curW SU) = ok (bwv IPb) := by
    rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.retype)
  have elr : cspace.lookup_slot bst SU (bL.curW SU) 53#u64 = ok (.Ok { slot := SLU, bits_left := 0#u64 }) := by
    rw [curW2]; exact wit_slotU
  have eex : ipc.lookup_extra_caps bst SU (bL.curW SU) (bwv IPb) witInfoU = ok (.Ok witExtra) := by
    rw [curW2]; exact wit_extraCapsU U
  have source : obj.Slot.cap bst SLU SU = ok (.Untyped (bwv UTb) 20#u64 0#u64 false) :=
    (capA_eq _ _).trans (congrArg ok wit_capU)
  have elen : (if witInfoU.length > msg.N_MSG_REGISTERS then
      if bwv IPb = 0#u64 then ok msg.N_MSG_REGISTERS else ok witInfoU.length
      else ok witInfoU.length) = ok 6#u64 := by
    have ne : bwv IPb ≠ 0#u64 := fun h => by
      have := congrArg UScalar.val h
      rw [bwv_val (n := IPb) (by norm_num)] at this
      revert this
      norm_num
    have long : witInfoU.length > msg.N_MSG_REGISTERS := by
      show (6#u64 : U64) > msg.N_MSG_REGISTERS
      simp [msg.N_MSG_REGISTERS]
    rw [ite_eq_left long, ite_eq_right ne]
    rfl
  refine ⟨{ slot := SLU, bits_left := 0#u64 }, bwv UTb, 20#u64, 0#u64, witInfoU, bwv IPb, 6#u64, dest, off, a', lo, hi,
    (H1).scs, Ac', s1, rfl, elr, source, einfo, ebuf, eex, elen, ut_decPreK, wit_frameMasksU,
    fun _ => rfl, ?_, fun _ h c _ f => E.mono (UbFr.subUq c.uf f h), Or.inl (Or.inl two)⟩
  rw [syscall.decode_invocation.untyped_eq]
  exact run

set_option maxHeartbeats 16000000 in
/-- **`utRetype.entD` at the Retype state: `Send`, `NBSend` and `Call` end in the chain over the grown heap** (module docstring). -/
theorem utRetype_closed (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) (number : Std.I64)
    (hn : number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysCall) :
    ∃ (a1 : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64),
      syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) ∧ H' (bwv UTb) = some .ep ∧
      nt.val = 2 ∧
      ((∀ x, x ≠ bwv UTb → H' x = HK x) ∧ HK (bwv UTb) = none ∧
        ∃ a' : WA, untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb)
          witExtra = ok (.Ok (), q, a')) ∧
      syscall.syscall bst AR1 SU a number false ⦃ _ s' _ =>
        (S1aStepEnt bst H' (bootCs 1) (s1aRtSlots OS1 false nt us aligned win) (rtUserSet w1U aligned nt us win)
            (IB : U64).val ((IB : U64).val + 1 * 8192) s' ∧
          SchedAct bst s' ∧ CurRun bst s' ∧ RunVcpuInv bst H'.tcbs s') ∧
        ∃ Ac'' Ub', Ub' ⊆ w1Ub ∧
          S1aChainD bst AR1 H' (bootCs 1) (s1aRtSlots OS1 false nt us aligned win) ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp
            (insert (bwv KTb) w1Tb) (HvRt bst (s1aRtSlots OS1 false nt us aligned win) q) ∅ {bwv KTb}
            (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192)
            Ac'' S2Q (utTyK r mt sl uw Re bits) s' ⦄ ∧ Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) := by
  obtain ⟨a1, hbud, hpre⟩ := ut_hpre O hsl hr a ha
  obtain ⟨Pp, D0, hPp⟩ := ut_chainKU_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have hC : CurRun bst SU := (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.1
  have ni : bL.idleW SU ≠ bL.curW SU := (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.2.1
  have nvm : bL.mem SU (stA (bL.curW SU)) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, s2c_rt_running (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hRV : RunVcpuInv bst (HK).tcbs SU := fun t ht h => absurd ((D0.I.vty.run t ht).resolve_right id) h
  have hal : ∀ b ∈ w1Ub, Aligned b := fun b hb => hb.1
  rcases hn with rfl | rfl | rfl
  · obtain ⟨H', OS1, q, aligned, nt, us, win, ep, two, ex, hRet⟩ := ut_hRet O OU U hsl hr a1 false
    exact ⟨a1, Pp, H', OS1, q, aligned, nt, us, win, hbud, ep, two, ex,
      syscall.syscall.utRetype.entD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) a (Or.inr (Or.inl ⟨rfl, rfl⟩)) D0 ut_sysPlaceK
        ut_decPreK.user hC ni nvm hRV hpre hal hRet, hPp⟩
  · obtain ⟨H', OS1, q, aligned, nt, us, win, ep, two, ex, hRet⟩ := ut_hRet O OU U hsl hr a1 true
    exact ⟨a1, Pp, H', OS1, q, aligned, nt, us, win, hbud, ep, two, ex,
      syscall.syscall.utRetype.entD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) a (Or.inl ⟨rfl, rfl⟩) D0 ut_sysPlaceK
        ut_decPreK.user hC ni nvm hRV hpre hal hRet, hPp⟩
  · obtain ⟨H', OS1, q, aligned, nt, us, win, ep, two, ex, hRet⟩ := ut_hRet O OU U hsl hr a1 true
    exact ⟨a1, Pp, H', OS1, q, aligned, nt, us, win, hbud, ep, two, ex,
      syscall.syscall.utRetype.entD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) a (Or.inr (Or.inr ⟨rfl, rfl⟩)) D0 ut_sysPlaceK
        ut_decPreK.user hC ni nvm hRV hpre hal hRet, hPp⟩

end

end Fl4ProofsA64.P3.Wit
