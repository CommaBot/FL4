import Fl4ProofsA64.P3.S1aActUtWitN
import Fl4ProofsA64.P3.S1aActUtRunWit
import Fl4ProofsA64.P1.S1aActUtEntD
import Fl4ProofsA64.P1.S1aActYieldPlace

/-!
P3 (aarch64, Wave 36 slot 1): **the closed Retype witness of `utRetype.entD`, and a run that creates the object, for any type `(mn, mu)`** (R5: `ut_hpreN`, `ut_hRetN`, `utRetype_closedN`, `utRetype_runN`).

The generic forms of `ut_hpre`, `ut_hRet`, `utRetype_closed` (`S1aActUtRetypeClosed`) and `utRetype_run` (`S1aActUtRunWit`) at `witSuN mn mu`, from `hpin : UtPin mn mu ot sz` (`S1aActUtSpec`) and `hfam : RtFam mn (bwv UTb) 20#u64`
(the type is creatable by the entry; today only the Endpoint / Notification). The conclusions are those of the Endpoint forms with `nt.val = mn.val` (and `us.val = mu.val` for CNode / SC) and
`∃ k, newKind nt.val us.val = some k ∧ H' (bwv UTb) = some k` in place of `H' (bwv UTb) = some .ep`.

Premises: those of `utRetype_closed` / `utRetype_run`, plus [W] `UtPin mn mu ot sz` and `RtFam`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

variable {mn mu r mt sl : U64} {uw : U64 → U64}

local notation "H1" => w1H KB IB 1
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "SU" => witSuN mn mu r wNow mt sl uw
local notation "SLU" => (bwv (RRb + 32 * 53))

/-- **The prefix of `syscall` at the Retype state** (module docstring). -/
theorem ut_hpreN (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN mn mu) wNow mt sl uw).machineState) :
    ∃ a1 : WA, syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) ∧ S1aPre bst AR1 SU a
      (fun s2 a2 => S1aCapArm bst (fun s c => s = SU ∧ c = 53#u64) s2 a2 ∧ a2 = a1) := by
  obtain ⟨a1, hb, hu⟩ := wit_budget_id (c0 := WitMsg.retypeN mn mu) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  have bs : BudgetSuff bst AR1 SU a1 := by
    have hb' := hb
    unfold syscall.budget_ok at hb'
    rw [hu] at hb'
    simp only [bind_ok] at hb'
    exact budgetSuff_of_restart hb'
  refine ⟨a1, hb, ?_⟩
  have fid := wit_faultIP_id (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  unfold S1aPre
  rw [tcb_reg_eqA]
  refine (WP.spec_ok _).2 ?_
  rw [ut_set_regA]
  refine (WP.spec_ok _).2 ?_
  rw [fid, flags_ok, curW2]
  refine (WP.spec_ok _).2 ⟨?_, ?_⟩
  · rw [s2_flags0 (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    simp
  · rw [hu]
    refine (WP.spec_ok _).2 ⟨bs, ?_, rfl⟩
    intro cptr h
    rw [s2_cap_reg (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at h
    have e := ok_inj_ff h
    subst e
    exact ⟨rfl, rfl⟩


set_option maxHeartbeats 16000000 in
/-- **`UtRetHook` at the Retype state** (module docstring). -/
theorem ut_hRetN {ot : ApiObjectType} {sz : Nat} (hpin : UtPin mn mu ot sz) (hfam : RtFam0 mn (bwv UTb) 20#u64) (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a1 : WA) (blk : Bool) :
    ∃ (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64), (∃ k, newKind nt.val us.val = some k ∧ H' (bwv UTb) = some k) ∧
      nt.val = mn.val ∧ (nt.val = 4 ∨ nt.val = 5 → us.val = mu.val) ∧
      ((∀ x, x ≠ bwv UTb → H' x = HK x) ∧ HK (bwv UTb) = none ∧
        ∃ a' : WA, untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb)
          witExtra = ok (.Ok (), q, a')) ∧
      RtNewFacts q OS1 aligned nt us win ∧
      UtRetHook bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub (IB : U64).val ((IB : U64).val + 1 * 8192) w1U witExtra SLU blk
        (fun s c => s = SU ∧ c = 53#u64) (· = a1) H' OS1 q aligned nt us win := by
  obtain ⟨q, a', H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, run, E, two, hus, absent, ep, frame, facts⟩ :=
    ut_rtEndUN hpin hfam O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a1
  refine ⟨H', OS1, q, aligned, nt, us, win, ep, two, hus, ⟨frame, absent, a', run⟩, facts, ?_⟩
  rintro s2 a2 cptr ⟨rfl, rfl⟩ rfl
  have einfo : msg.msg_info bst SU (bL.curW SU) = ok witInfoU := by rw [curW2]; exact wit_msgInfoU
  have ebuf : msg.lookup_ipc_buffer bst SU false (bL.curW SU) = ok (bwv IPb) := by
    rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.retypeN mn mu)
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
    fun _ => rfl, ?_, fun _ h c _ f => E.mono (UbFr.subUq c.uf f h), by rw [UScalar.eq_of_val_eq two]; exact hfam.fam⟩
  rw [syscall.decode_invocation.untyped_eq]
  exact run


set_option maxHeartbeats 16000000 in
/-- **`utRetype.entD` at the Retype state: `Send`, `NBSend` and `Call` end in the chain over the grown heap** (module docstring). -/
theorem utRetype_closedN {ot : ApiObjectType} {sz : Nat} (hpin : UtPin mn mu ot sz) (hfam : RtFam0 mn (bwv UTb) 20#u64) (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN mn mu) wNow mt sl uw).machineState) (number : Std.I64)
    (hn : number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysCall) :
    ∃ (a1 : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64),
      syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) ∧ (∃ k, newKind nt.val us.val = some k ∧ H' (bwv UTb) = some k) ∧
      nt.val = mn.val ∧ (nt.val = 4 ∨ nt.val = 5 → us.val = mu.val) ∧
      ((∀ x, x ≠ bwv UTb → H' x = HK x) ∧ HK (bwv UTb) = none ∧
        ∃ a' : WA, untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb)
          witExtra = ok (.Ok (), q, a')) ∧
      RtNewFacts q OS1 aligned nt us win ∧
      syscall.syscall bst AR1 SU a number false ⦃ _ s' _ =>
        (S1aStepEnt bst H' (bootCs 1) (s1aRtSlots OS1 false nt us aligned win) (rtUserSet w1U aligned nt us win)
            (IB : U64).val ((IB : U64).val + 1 * 8192) s' ∧
          SchedAct bst s' ∧ CurRun bst s' ∧ RunVcpuInv bst H'.tcbs s') ∧
        ∃ Ac'' Ub', Ub' ⊆ w1Ub ∧
          S1aChainD bst AR1 H' (bootCs 1) (s1aRtSlots OS1 false nt us aligned win) ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp
            (insert (bwv KTb) w1Tb) (HvRt bst (s1aRtSlots OS1 false nt us aligned win) q) ∅ {bwv KTb}
            (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192)
            Ac'' S2Q (utTyK r mt sl uw Re bits) s' ⦄ ∧ Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) := by
  obtain ⟨a1, hbud, hpre⟩ := ut_hpreN O hsl hr a ha
  obtain ⟨Pp, hPp, D0⟩ := ut_chainKUN_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have hC : CurRun bst SU := (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.1
  have ni : bL.idleW SU ≠ bL.curW SU := (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.2.1
  have nvm : bL.mem SU (stA (bL.curW SU)) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, s2c_rt_running (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hRV : RunVcpuInv bst (HK).tcbs SU := fun t ht h => absurd ((D0.I.vty.run t ht).resolve_right id) h
  have hal : ∀ b ∈ w1Ub, Aligned b := fun b hb => hb.1
  rcases hn with rfl | rfl | rfl
  · obtain ⟨H', OS1, q, aligned, nt, us, win, ep, two, hus, ex, facts, hRet⟩ := ut_hRetN hpin hfam O OU U hsl hr a1 false
    exact ⟨a1, Pp, H', OS1, q, aligned, nt, us, win, hbud, ep, two, hus, ex, facts,
      syscall.syscall.utRetype.entD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) a (Or.inr (Or.inl ⟨rfl, rfl⟩)) D0 ut_sysPlaceK
        ut_decPreK.user hC ni nvm hRV hpre hal hRet, hPp⟩
  · obtain ⟨H', OS1, q, aligned, nt, us, win, ep, two, hus, ex, facts, hRet⟩ := ut_hRetN hpin hfam O OU U hsl hr a1 true
    exact ⟨a1, Pp, H', OS1, q, aligned, nt, us, win, hbud, ep, two, hus, ex, facts,
      syscall.syscall.utRetype.entD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) a (Or.inl ⟨rfl, rfl⟩) D0 ut_sysPlaceK
        ut_decPreK.user hC ni nvm hRV hpre hal hRet, hPp⟩
  · obtain ⟨H', OS1, q, aligned, nt, us, win, ep, two, hus, ex, facts, hRet⟩ := ut_hRetN hpin hfam O OU U hsl hr a1 true
    exact ⟨a1, Pp, H', OS1, q, aligned, nt, us, win, hbud, ep, two, hus, ex, facts,
      syscall.syscall.utRetype.entD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) a (Or.inr (Or.inr ⟨rfl, rfl⟩)) D0 ut_sysPlaceK
        ut_decPreK.user hC ni nvm hRV hpre hal hRet, hPp⟩


set_option maxHeartbeats 16000000 in
/-- **Closed** (success path): a run whose one step retypes an Untyped into an Endpoint (module docstring). -/
theorem utRetype_runN_pp {ot : ApiObjectType} {sz : Nat} (hpin : UtPin mn mu ot sz) (hfam : RtFam0 mn (bwv UTb) 20#u64) (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN mn mu) wNow mt sl uw).machineState) (number : Std.I64)
    (hn : number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysCall) :
    ∃ (Pp : Set U64), Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) ∧
    ∃ (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : _) (s' : BS) (a' a1 a2 : WA),
      nt.val = mn.val ∧ (nt.val = 4 ∨ nt.val = 5 → us.val = mu.val) ∧ (utG r mt sl uw Re bits Pp).H (bwv UTb) = none ∧
      (∃ k, newKind nt.val us.val = some k ∧ g'.H (bwv UTb) = some k) ∧
      g'.H ≠ (utG r mt sl uw Re bits Pp).H ∧
      (∀ x, x ≠ bwv UTb → g'.H x = (utG r mt sl uw Re bits Pp).H x) ∧
      g' = { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } ∧
      untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a2) ∧
      RtNewFacts q OS1 aligned nt us win ∧
      syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) ∧
      syscall.syscall bst AR1 SU a number false = ok (res, s', a') ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) SU g' s' ∧
      S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty s' ∧
      (number = fl4_abi.syscall.SysSend →
        SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS s' witExtra SLU) ∧
      (nt.val = 5 → s1aRtSlots OS1 false nt us aligned win = w1OS KB IB 1) := by
  obtain ⟨a1, hbud, hpre⟩ := ut_hpreN O hsl hr a ha
  obtain ⟨Pp, hPp, D0⟩ := ut_chainKUN_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have hC : CurRun bst SU := (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.1
  have ni : bL.idleW SU ≠ bL.curW SU := (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.2.1
  have nvm : bL.mem SU (stA (bL.curW SU)) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, s2c_rt_running (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hRV : RunVcpuInv bst (HK).tcbs SU := fun t ht h => absurd ((D0.I.vty.run t ht).resolve_right id) h
  have hal : ∀ b ∈ w1Ub, Aligned b := fun b hb => hb.1
  have E : S1aEntryState bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅ {bwv KTb}
      w1U (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (utTyK r mt sl uw Re bits) witExtra SLU SU :=
    ⟨⟨_, _, D0⟩, ut_sysPlaceK, ut_decPreK.user, hC, ni, hRV⟩
  obtain ⟨blk, hnum⟩ : ∃ blk : Bool, (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨
      (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨ (number = fl4_abi.syscall.SysCall ∧ blk = true) :=
    hn.elim (fun h => ⟨false, Or.inr (Or.inl ⟨h, rfl⟩)⟩) fun h =>
      h.elim (fun h => ⟨true, Or.inl ⟨h, rfl⟩⟩) (fun h => ⟨true, Or.inr (Or.inr ⟨h, rfl⟩)⟩)
  obtain ⟨H', OS1, q, aligned, nt, us, win, ep, two, hus, ⟨frame, absent, a2, hrun⟩, facts, hRet⟩ := ut_hRetN hpin hfam O OU U hsl hr a1 blk
  have hspec := syscall.syscall.utRetype.entD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) a hnum D0 ut_sysPlaceK
    ut_decPreK.user hC ni nvm hRV hpre hal hRet
  obtain ⟨⟨res, s', a'⟩, e, -⟩ := spec_exists_u (P := fun _ => True) (WP.spec_mono hspec fun _ _ => trivial)
  have run : S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (utG r mt sl uw Re bits Pp) SU
      { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } s' :=
    S1aRunG.first ut_sysPlaceK
      (S1aStepG.utRetype (g := utG r mt sl uw Re bits Pp) (w1Ar_ktab Wit2.witArA) hnum nvm hpre hRet e)
  have ne : H' ≠ HK := fun h => by
    obtain ⟨k, -, hk⟩ := ep
    rw [h, absent] at hk
    cases hk
  have place : number = fl4_abi.syscall.SysSend →
      SysPlace bst H' (bootCs 1) H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 false nt us aligned win) s' witExtra SLU := by
    intro hsend
    subst hsend
    have hblk : blk = true := by
      rcases hnum with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h (by simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend])
      · exact absurd h (by simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysCall])
    subst hblk
    obtain ⟨r1, p, sb, fi, info, buf, length, dest, off, a5, lo, hi, Ac0, Ac', s1r, hslot, hlk, hcap, hinfo, hbuf, hex,
      hlen, hdp, masks, hfr, hdec, hE, ntok⟩ := hRet (s2 := SU) (a2 := a1) (cptr := 53#u64) ⟨rfl, rfl⟩ rfl
    have Pz : SysPlace bst HK (bootCs 1) (HK).frame (HK).replies (HK).ntfns (w1OS KB IB 1) SU witExtra r1.slot :=
      hslot ▸ ut_sysPlaceK
    have hsa0 : SchedAct bst SU := fun _ hn =>
      have f := hC hn
      ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
    have hdec' : untyped.decode bst AR1 SU a1 info.label length r1.slot (.Untyped p sb fi false) buf witExtra =
        ok (core.result.Result.Ok (), q, a5) := by
      rw [← syscall.decode_invocation.untyped_eq]; exact hdec
    have hsq : SchedAct bst q := by
      have h := untyped.decode.schedAct Wit2.ar1_total hdp Pz D0.ch.sys hcap masks (fun _ => hfr) hsa0 a1 info.label length buf
      rw [hdec', WP.spec_ok] at h
      exact h
    have E2 := hE _ (fun b hb => hal b hb) D0.ch.kc D0.ch.col D0.ch.fu
    have hrunX := syscall.handle_invocation.untyped.runXG Wit2.ar1_total (w1Ar_ktab Wit2.witArA) E2 D0
      (E2.sysPlace_fam D0 ntok rfl) (E2.rvi_fam D0 ntok hRV) (E2.tcbs_sub D0 ntok) (E2.tcbZero D0 ntok hRV)
      (E2.chainD_fam Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 masks D0.ch.col.«case».slot (fun _ => hfr) hdec' ntok)
      hlk hcap hinfo hbuf hex hlen hdec hsq ut_decPreK.user
    obtain ⟨⟨res1, X1, a2h⟩, hand, hx⟩ := specEx hrunX
    simp only [WP.uncurry'_pair] at hx
    obtain ⟨⟨H2, OS2, Hr2, Ac2, U2, ⟨eH, eO, -, -⟩, eres, -, -, kd, PX, -, hafter⟩, -⟩ := hx
    subst eres
    have cur0 : bL.curW SU = bwv RTb := curW2
    have creg : obj.Tcb.reg bst (bwv RTb) SU layout.reg.CAP = ok 53#u64 := by
      have h := s2_cap_reg (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      rw [curW2] at h
      exact h
    have eafter : syscall.after_invocation bst AR1 X1 a2h (core.result.Result.Ok ()) = ok (true, X1, a2h) := rfl
    have dsp1 : syscall.dispatch_syscall bst AR1 SU a1 fl4_abi.syscall.SysSend = ok (X1, a2h) := by
      unfold syscall.dispatch_syscall
      rw [cur_thread_ok, cur0, bind_ok, creg, bind_ok, tcb_reg_eqA, bind_ok]
      simp only [↓reduceIte]
      rw [hand, bind_ok]
      show (syscall.after_invocation bst AR1 X1 a2h (core.result.Result.Ok ()) >>= fun x => ok (x.2.1, x.2.2)) = ok (X1, a2h)
      rw [eafter]
      simp only [bind_tc_ok]
    have pre : syscall.syscall bst AR1 SU a fl4_abi.syscall.SysSend false =
        (do let (s4, a3) ← syscall.finish bst AR1 X1 a2h; ok (false, s4, a3)) := by
      have fid := wit_faultIP_id (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      rw [show witSc (WitMsg.retypeN mn mu) r wNow mt sl uw = SU from rfl, cur0] at fid
      have fl0 : bL.mem SU (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 :=
        s2_flags0 (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      have trap0 : ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by
        simp only [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]; rfl
      have mn' : ¬ fl4_abi.syscall.SysSend < fl4_abi.syscall.SYSCALL_MIN := by
        simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MIN]
      have mx' : ¬ fl4_abi.syscall.SysSend > fl4_abi.syscall.SYSCALL_MAX := by
        simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MAX]
      unfold syscall.syscall
      rw [cur_thread_ok, cur0, bind_ok, tcb_reg_eqA, bind_ok]
      simp only [lift, bind_ok]
      rw [ut_set_regA, bind_ok, fid, flags_ok, bind_ok, fl0]
      simp only [lift, bind_ok, trap0, Bool.false_eq_true, if_false, if_neg mn', if_neg mx']
      rw [show syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) from hbud, bind_ok]
      simp only [uncurry_apply_pair, if_true, Bool.false_eq_true, if_false]
      rw [dsp1, bind_ok]
      simp only [uncurry_apply_pair]
    rw [eafter, WP.spec_ok] at hafter
    simp only [WP.uncurry'_pair] at hafter
    obtain ⟨UbX, -, DX, -⟩ := kd
    have keep := syscall.finish.osKeep Wit2.ar1_total a2h DX hafter
    obtain ⟨⟨y, af⟩, hfin, keepY⟩ := specEx keep
    have esys : syscall.syscall bst AR1 SU a fl4_abi.syscall.SysSend false = ok (false, y, af) := by
      rw [pre, hfin]; simp only [bind_ok, uncurry_apply_pair]
    have ey := ok_inj_ff (e.symm.trans esys)
    simp only [Prod.mk.injEq] at ey
    obtain ⟨-, rfl, -⟩ := ey
    subst eH eO
    rw [hslot] at PX
    have wuY : WuApart (s1aRtSlots OS1 false nt us aligned win) (bL.ksb s') := by
      rw [keepY.2]
      exact PX.wu
    exact { PX with ty := PX.ty.keep keepY.1, wu := wuY }
  have osEq : nt.val = 5 → s1aRtSlots OS1 false nt us aligned win = w1OS KB IB 1 := by
    intro h5
    obtain ⟨r1, p, sb, fi, info, buf, length, dest, off, a5, lo, hi, Ac0, Ac', s1r, hslot, hlk, hcap, hinfo, hbuf, hex,
      hlen, hdp, masks, hfr, hdec, hE, ntok⟩ := hRet (s2 := SU) (a2 := a1) (cptr := 53#u64) ⟨rfl, rfl⟩ rfl
    exact (hE _ (fun b hb => hal b hb) D0.ch.kc D0.ch.col D0.ch.fu).rt.slots_sc h5 rfl D0.ch.col.«case».slot
  exact ⟨Pp, hPp, H', OS1, q, aligned, nt, us, win, _, res, s', a', a1, a2, two, hus, absent, ep, ne, frame, rfl, hrun, facts, hbud, e, run,
    S1aRunG.exit Wit2.ar1_total E run, place, osEq⟩

/-- `utRetype_runN_pp` without the value of the pool pages. -/
theorem utRetype_runN {ot : ApiObjectType} {sz : Nat} (hpin : UtPin mn mu ot sz) (hfam : RtFam0 mn (bwv UTb) 20#u64) (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN mn mu) wNow mt sl uw).machineState) (number : Std.I64)
    (hn : number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysCall) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : _) (s' : BS) (a' a1 a2 : WA),
      nt.val = mn.val ∧ (nt.val = 4 ∨ nt.val = 5 → us.val = mu.val) ∧ (utG r mt sl uw Re bits Pp).H (bwv UTb) = none ∧
      (∃ k, newKind nt.val us.val = some k ∧ g'.H (bwv UTb) = some k) ∧
      g'.H ≠ (utG r mt sl uw Re bits Pp).H ∧
      (∀ x, x ≠ bwv UTb → g'.H x = (utG r mt sl uw Re bits Pp).H x) ∧
      g' = { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } ∧
      untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a2) ∧
      RtNewFacts q OS1 aligned nt us win ∧
      syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) ∧
      syscall.syscall bst AR1 SU a number false = ok (res, s', a') ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) SU g' s' ∧
      S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty s' ∧
      (number = fl4_abi.syscall.SysSend →
        SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS s' witExtra SLU) ∧
      (nt.val = 5 → s1aRtSlots OS1 false nt us aligned win = w1OS KB IB 1) := by
  obtain ⟨Pp, -, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, h⟩ := utRetype_runN_pp (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw) hpin hfam O OU U hsl hr Re bits n a ha number hn
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, h⟩

end

end Fl4ProofsA64.P3.Wit
