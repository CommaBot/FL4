import Fl4ProofsA64.P3.S1aActUtThenSend
import Fl4ProofsA64.P3.S1aActUtRunWit
import Fl4ProofsA64.P3.S1aActUtFin2Sup
import Fl4ProofsA64.P1.S1aSysPlaceLk
import Fl4ProofsA64.P1.S1aActYieldPlace

/-!
P3 (aarch64, Wave 34 slot 4): **a two-step run of `S1aRunG`: create an Endpoint, then send on it** (`ut_retype_send_run`).

From the Retype witness `witSu`:
1. `S1aRunG.first` over `S1aStepG.utRetype` (`Send` of `Untyped_Retype`), changing the quantities to those with the new Endpoint at `UTb`;
2. a user step (no frame write; two saved registers, `ut_retype_then_send`);
3. `S1aRunG.next` over `S1aStepG.same`: `NBSend` on the new Endpoint.

**The two-step run is unconditional**: for every arch state `a2` it exists, whichever way the budget goes. The step is chosen by `BudgetSuff` after `update_timestamp`:
it holds, `S1aStepAny.sys (S1aEntryOK.sendE …)`; it fails, `S1aStepAny.sysExhausted`. The run ends in an exit state of the new quantities.

What the second syscall does is stated by what `check_budget_restart` returns; the two results are exhaustive (`ut_restartCases`):
* `true` (the sufficient branch): `send_ipc` on the new Endpoint finds no receiver and returns without a write, and the syscall is `finish` of a state `X` in which the root thread is current and `Running`
  and the Endpoint is idle (`FreshEp`). These facts are about `X`, **before** that `finish`; the state after it is only known to be an exit state.
* `false`: the syscall is `finish` with no send. (`BudgetSuff` does not by itself give `true`: an expired domain gives `false`.)

**Which of the two happens is not decided**, so the branch that uses the new object is **not shown to be reachable**. Deciding it needs facts the first step does not give at its end state:
`CUR_TIME` and `CONSUMED` (the creation record `UtEnd.w1` allows writes to them), the SC's refills, the domain time, and the second clock reading.

The conclusion pins the first step's record (`g'` is a record update of `utG` with the new heap `H'`, the `OS`, `Hr`, `U` of the creation record, and equals it off `EP`), the quantities that record is built from (`nt = 2`; `budget_ok … a = ok (true, witSu …, a1)`; the decode at `a1` returns `Ok` with end state `q`; and the creation record `S1aRtEnd` of that step, which relates `H'`, `OS1`, `q`, `aligned`, `nt`, `us`, `win` to the witness's source slot and Untyped cap; that these are the only values satisfying it is not proved) and, on the `true` branch, keeps the `set_thread_state t RT TS_RESTART = ok s1`, `set_thread_state s1 RT TS_RUNNING = ok X` and `dispatch_syscall t a3 … = ok (X, a3)` equations that tie `s1` and `X` to `t`.

The first step is built from `ut_hpre` / `ut_hRet`, as in `utRetype_run`, because `SysPlace` at its end state (needed by the second step) needs the creation record of the same heap:
it comes from `handle_invocation.untyped.runX`, carried through `finish`, and then re-pointed at root slot `1000` (`SysPlace.ofLookups`, no extra caps).

Premises (those of `utRetype_run`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`. No [S], no [V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "SL" => (bwv (RRb + 32 * 1000))
local notation "EP" => (bwv UTb)
local notation "SLU" => (bwv (RRb + 32 * 53))
local notation "wa" => core.num.U64.wrapping_add

/-- **The two budget cases are exhaustive**: `check_budget_restart` returns, and when it returns `true` it has changed neither state. -/
theorem ut_restartCases (t : BS) (a : WA) :
    sched.check_budget_restart bst AR1 t a = ok (true, t, a) ∨
      ∃ (t' : BS) (a4 : WA), sched.check_budget_restart bst AR1 t a = ok (false, t', a4) := by
  obtain ⟨⟨b, t', a4⟩, e, -⟩ := specEx (P0.sched.check_budget_restart.p0 bst AR1 t a bL.total Wit2.ar1_total)
  cases b
  · exact Or.inr ⟨t', a4, e⟩
  refine Or.inl ?_
  have h := e
  unfold sched.check_budget_restart at h
  obtain ⟨⟨c, s1, a1⟩, e1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨ct, -, h⟩ := bind_eq_ok h
  cases c
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨s2, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (ok_inj_ff h)).1
    · cases (Prod.mk.inj (ok_inj_ff h)).1
  simp only [ite_true] at h
  obtain ⟨es, ea⟩ := Prod.mk.inj (Prod.mk.inj (ok_inj_ff h)).2
  unfold sched.check_budget at e1
  obtain ⟨sc, -, e1⟩ := bind_eq_ok e1
  obtain ⟨cons, -, e1⟩ := bind_eq_ok e1
  obtain ⟨suff, -, e1⟩ := bind_eq_ok e1
  cases suff
  · simp only [Bool.false_eq_true, ite_false] at e1
    obtain ⟨⟨s2, a2⟩, -, e1⟩ := bind_eq_ok e1
    simp only [uncurry_apply_pair] at e1
    cases (Prod.mk.inj (ok_inj_ff e1)).1
  simp only [ite_true] at e1
  obtain ⟨expired, -, e1⟩ := bind_eq_ok e1
  obtain ⟨es1, ea1⟩ := Prod.mk.inj (Prod.mk.inj (ok_inj_ff e1)).2
  rw [e, ← es, ← ea, ← es1, ← ea1]

set_option maxHeartbeats 32000000 in
/-- **Closed** as a two-step run: Retype, user step, `NBSend` on the new Endpoint. Which budget branch the second syscall takes is not decided (module docstring). -/
theorem ut_retype_send_run (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (y u : BS) (a' a1 ad : WA),
      (utG r mt sl uw Re bits Pp).H EP = none ∧ g'.H EP = some .ep ∧
      g' = { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } ∧
      (∀ x, x ≠ EP → g'.H x = (utG r mt sl uw Re bits Pp).H x) ∧
      nt.val = 2 ∧
      syscall.budget_ok bst AR1 (witSu r wNow mt sl uw) a = ok (true, witSu r wNow mt sl uw, a1) ∧
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a1 1#u64 6#u64 SLU (.Untyped EP 20#u64 0#u64 false) (bwv IPb)
        witExtra = ok (.Ok (), q, ad) ∧
      (∃ (dest off : U64) (lo hi : Nat) (Ac0 Ac' : Set U64) (s1r : BS),
        S1aRtEnd bst HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1U Ac0 (witSu r wNow mt sl uw) (IB : U64).val ((IB : U64).val + 1 * 8192)
          SLU EP 20#u64 0#u64 false witExtra H' OS1 Ac' s1r q lo hi aligned nt us dest off win) ∧
      syscall.syscall bst AR1 (witSu r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      UserRegs bst g'.H.tcbs y u ∧ bL.mem u (regWA RT layout.reg.CAP) = 1000#u64 ∧ FreshEp bst SL EP u ∧
      (∀ a2 : WA, ∃ (res : Bool) (s' : BS) (a'' : WA),
        syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false = ok (res, s', a'') ∧
        S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
          (utG r mt sl uw Re bits Pp) (witSu r wNow mt sl uw) g' s' ∧
        S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
          (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty s' ∧
        ∃ (t : BS) (a3 : WA),
          sched.update_timestamp bst AR1 (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
            (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64)) a2 = ok (t, a3) ∧
          (sched.check_budget_restart bst AR1 t a3 = ok (true, t, a3) ∨
            ∃ (t' : BS) (a4 : WA), sched.check_budget_restart bst AR1 t a3 = ok (false, t', a4)) ∧
          (∀ (t' : BS) (a4 : WA), sched.check_budget_restart bst AR1 t a3 = ok (false, t', a4) →
            syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false =
              (do let (y2, a5) ← syscall.finish bst AR1 t' a4; ok (false, y2, a5))) ∧
          (sched.check_budget_restart bst AR1 t a3 = ok (true, t, a3) →
            ∃ s1 X : BS,
              sched.set_thread_state bst t RT sched.TS_RESTART = ok s1 ∧
              endpoint.send_ipc bst AR1 s1 a3 false false 0#u64 true true false RT EP = ok (s1, a3) ∧
              sched.set_thread_state bst s1 RT sched.TS_RUNNING = ok X ∧
              syscall.dispatch_syscall bst AR1 t a3 fl4_abi.syscall.SysNBSend = ok (X, a3) ∧
              syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false =
                (do let (y2, a4) ← syscall.finish bst AR1 X a3; ok (false, y2, a4)) ∧
              bL.curW X = RT ∧ bL.mem X (stA RT) = sched.TS_RUNNING ∧ FreshEp bst SL EP X ∧ Fin2Ch X)) ∧
      Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) := by
  obtain ⟨a', y, u, esys, user, curu, capU, -, freshU, stU, after2⟩ := ut_retype_then_send O OU U hsl hr a ha
  obtain ⟨a1e, a2e, af, X, y2, hb, dsp, hfin, esys2, cury2, -, -, -, look2, -, kyy, -⟩ := ut_exit_closed O OU U hsl hr a ha
  have same := Prod.mk.inj (Prod.mk.inj (ok_inj_ff (esys.symm.trans esys2))).2
  obtain ⟨ey, ea⟩ := same
  subst ey ea
  -- the first step, with its hook in hand
  obtain ⟨a1, hbud, hpre⟩ := ut_hpre O hsl hr a ha
  obtain ⟨H', OS1, q, aligned, nt, us, win, ep, two, ⟨frame, -, ad, hrun⟩, hRet⟩ := ut_hRet O OU U hsl hr a1 true
  obtain ⟨Pp, D0, hPp⟩ := ut_chainKU_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have hC : CurRun bst (witSu r wNow mt sl uw) :=
    (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.1
  have ni0 : bL.idleW (witSu r wNow mt sl uw) ≠ bL.curW (witSu r wNow mt sl uw) :=
    (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.2.1
  have cur0 : bL.curW (witSu r wNow mt sl uw) = RT := curW2
  have nvm0 : bL.mem (witSu r wNow mt sl uw) (stA (bL.curW (witSu r wNow mt sl uw))) ≠ sched.TS_RUNNING_VM := by
    rw [cur0, s2c_rt_running (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hRV : RunVcpuInv bst (HK).tcbs (witSu r wNow mt sl uw) :=
    fun t ht h => absurd ((D0.I.vty.run t ht).resolve_right id) h
  have hal : ∀ b ∈ w1Ub, Aligned b := fun b hb => hb.1
  have absent : HK EP = none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, h, -, -⟩ :=
      ut_rtEndU O OU U hsl hr (r := r) (mt := mt) (sl := sl) (fun _ => 0) (fun _ => 0) 0#u64 a
    exact h
  have E0 : S1aEntryState bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
      {bwv KTb} w1U (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (utTyK r mt sl uw Re bits) witExtra SLU (witSu r wNow mt sl uw) :=
    ⟨⟨_, _, D0⟩, ut_sysPlaceK, ut_decPreK.user, hC, ni0, hRV⟩
  have run1 : S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (utG r mt sl uw Re bits Pp) (witSu r wNow mt sl uw)
      { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } y :=
    S1aRunG.first ut_sysPlaceK
      (S1aStepG.utRetype (g := utG r mt sl uw Re bits Pp) (w1Ar_ktab Wit2.witArA) (Or.inl ⟨rfl, rfl⟩) nvm0 hpre hRet esys)
  have exit1 := S1aRunG.exit Wit2.ar1_total E0 run1
  -- the arch state after `budget_ok` is the one the hook speaks of
  obtain ⟨aw, hbw, huw⟩ := wit_budget_id (c0 := WitMsg.retype) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have e1 : a1e = aw := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (hb.symm.trans hbw))).2).2
  have fid : bL.wr (witSu r wNow mt sl uw) (Endp.regA RT layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem (witSu r wNow mt sl uw) (regWA RT layout.reg.NEXT_IP)) 4#u64) =
      witSu r wNow mt sl uw := by
    have h := wit_faultIP_id (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [show bL.curW (witSc WitMsg.retype r wNow mt sl uw) = RT from curW2] at h
    exact h
  have e2 : aw = a1 := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (hbw.symm.trans hbud))).2).2
  rw [e1, e2] at dsp
  -- `handle_invocation` of the first step: `SysPlace` and the chain at its end
  obtain ⟨r1, p, sb, fi, info, buf, length, dest, off, a5, lo, hi, Ac0, Ac', s1r, hslot, hlk, hcap, hinfo, hbuf, hex,
    hlen, hdp, masks, hfr, hdec, hE, -⟩ := hRet (s2 := witSu r wNow mt sl uw) (a2 := a1) (cptr := 53#u64) ⟨rfl, rfl⟩ rfl
  have Er := hE _ (fun b hb => hal b hb) D0.ch.kc D0.ch.col D0.ch.fu
  have Pz : SysPlace bst HK (bootCs 1) (HK).frame (HK).replies (HK).ntfns (w1OS KB IB 1) (witSu r wNow mt sl uw)
      witExtra r1.slot := hslot ▸ ut_sysPlaceK
  have hsa0 : SchedAct bst (witSu r wNow mt sl uw) := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have hdec' : untyped.decode bst AR1 (witSu r wNow mt sl uw) a1 info.label length r1.slot (.Untyped p sb fi false) buf
      witExtra = ok (core.result.Result.Ok (), q, a5) := by
    rw [← syscall.decode_invocation.untyped_eq]; exact hdec
  have hsq : SchedAct bst q := by
    have h := untyped.decode.schedAct Wit2.ar1_total hdp Pz D0.ch.sys hcap masks (fun _ => hfr) hsa0 a1 info.label length buf
    rw [hdec', WP.spec_ok] at h
    exact h
  have hrunX := syscall.handle_invocation.untyped.runX Wit2.ar1_total (w1Ar_ktab Wit2.witArA)
    Er D0 two hRV hlk hcap hinfo hbuf hex hlen hdec
    masks hfr hsq ut_decPreK.user
  obtain ⟨⟨res1, X1, a2h⟩, hand, hx⟩ := specEx hrunX
  simp only [WP.uncurry'_pair] at hx
  obtain ⟨⟨H2, OS2, Hr2, Ac2, U2, ⟨eH, eO, -, -⟩, eres, -, -, kd, PX, -, hafter⟩, -⟩ := hx
  subst eres
  have creg : obj.Tcb.reg bst RT (witSu r wNow mt sl uw) layout.reg.CAP = ok 53#u64 := by
    have h := s2_cap_reg (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [curW2] at h
    exact h
  have eafter : syscall.after_invocation bst AR1 X1 a2h (core.result.Result.Ok ()) = ok (true, X1, a2h) := rfl
  have dsp1 : syscall.dispatch_syscall bst AR1 (witSu r wNow mt sl uw) a1 fl4_abi.syscall.SysSend = ok (X1, a2h) := by
    unfold syscall.dispatch_syscall
    rw [cur_thread_ok, cur0, bind_ok, creg, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [↓reduceIte]
    rw [hand, bind_ok]
    show (syscall.after_invocation bst AR1 X1 a2h (core.result.Result.Ok ()) >>= fun x => ok (x.2.1, x.2.2)) = ok (X1, a2h)
    rw [eafter]
    simp only [bind_tc_ok]
  obtain ⟨eX, ea2⟩ := Prod.mk.inj (ok_inj_ff (dsp.symm.trans dsp1))
  rw [eX, ea2] at hfin
  rw [eafter, WP.spec_ok] at hafter
  simp only [WP.uncurry'_pair] at hafter
  obtain ⟨UbX, -, DX, -⟩ := kd
  have keep := syscall.finish.osKeep Wit2.ar1_total a2h DX hafter
  rw [hfin, WP.spec_ok] at keep
  simp only [WP.uncurry'_pair] at keep
  have Py : SysPlace bst H2 (bootCs 1) H2.frame H2.replies H2.ntfns OS2 y witExtra r1.slot :=
    { heap := PX.heap, os := PX.os, win := PX.win, ty := PX.ty.keep keep.1, core0 := PX.core0, ext := PX.ext,
      src := PX.src, slotw := PX.slotw, wu := by rw [keep.2]; exact PX.wu }
  subst eH eO
  obtain ⟨⟨Acy, Uby, Dy⟩, -, -, -, -⟩ := id exit1
  have eT : H2.tcbs = (HK).tcbs := Er.rt.tcbs_en (Or.inl two) rfl
  have curIn : bL.curW y ∈ H2.tcbs := Dy.ch.blk.1.choose_spec.choose_spec.curT
  have P2 := SysPlace.ofLookups Py Py.ty Dy.ch.sys Dy.ch.ts curIn (cptr := 1000#u64) (buf := 0#u64) (info := utEmptyInfo)
    (r1 := { slot := SL, bits_left := 0#u64 }) (e := ipc.NO_EXTRA_CAPS)
    (by rw [cury2]; exact look2) (by rw [cury2]; exact ut_noExtra y 0#u64)
  have ni : bL.idleW y ≠ bL.curW y := fun e => by
    have h := Dy.ch.sys.ly.idleIn
    have vib : (IB : U64).val = 18446603338368679936 := by simp
    rw [e, cury2, vRT, vib] at h
    omega
  have userH : UserRegs bst H2.tcbs y u := by rw [eT]; exact user
  have Eu := (S1aEntryState.userRegs (S1aExitState.user exit1 ni (W := ∅) (fun _ h => h.elim) (WritesIn.refl _ _) P2) userH).1
  -- the creation record of the first step, at the witness's source slot and cap
  have source : obj.Slot.cap bst SLU (witSu r wNow mt sl uw) = ok (.Untyped EP 20#u64 0#u64 false) :=
    (capA_eq _ _).trans (congrArg ok wit_capU)
  rw [hslot, source] at hcap
  cases ok_inj_ff hcap
  rw [hslot] at Er
  refine ⟨Pp, _, OS1, q, aligned, nt, us, win, { utG r mt sl uw Re bits Pp with
      H := _, OS := s1aRtSlots OS1 false nt us aligned win, Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q, U := rtUserSet w1U aligned nt us win },
    y, u, a', a1, ad, absent, ep, rfl, frame, two, hbud, hrun, ⟨_, _, _, _, _, _, _, Er⟩, esys, userH, capU, freshU, fun a2 => ?_, hPp⟩
  obtain ⟨t, a3, eut, flf, curT, creg', arm, bfalse, btrue⟩ := after2 a2
  have pre : ∀ Q : BS → WA → Prop, Q t a3 →
      obj.Tcb.reg bst (bL.curW u) u layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg bst (bL.curW u) u layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
          obj.Tcb.flags bst (bL.curW u) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
            sched.update_timestamp bst AR1 s1 a2 ⦃ s2 a2' => Q s2 a2' ⦄ ⦄ ⦄ ⦄ := fun Q hq => by
    rw [curu, tcb_reg_eqA, WP.spec_ok, ut_set_regA, WP.spec_ok, flags_ok, WP.spec_ok]
    refine ⟨by rw [flf]; simp only [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]; rfl, ?_⟩
    rw [eut, WP.spec_ok]
    simp only [WP.uncurry'_pair]
    exact hq
  have nvm : bL.mem u (stA (bL.curW u)) ≠ sched.TS_RUNNING_VM := by
    rw [curu, stU]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have step : ∃ (res : Bool) (s' : BS) (a'' : WA),
      syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false = ok (res, s', a'') ∧
      S1aStepG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q ipc.NO_EXTRA_CAPS SL
        { utG r mt sl uw Re bits Pp with
          H := H2, OS := s1aRtSlots OS1 false nt us aligned win,
          Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
          U := rtUserSet w1U aligned nt us win } u
        { utG r mt sl uw Re bits Pp with
          H := H2, OS := s1aRtSlots OS1 false nt us aligned win,
          Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
          U := rtUserSet w1U aligned nt us win } s' := by
    by_cases bs : BudgetSuff bst AR1 t a3
    · have hp : S1aPre bst AR1 u a2 (S1aCapArm bst fun s c => EpArm bst s c) :=
        pre _ ⟨bs, fun c hc => by
          rw [curT, creg'] at hc
          cases ok_inj_ff hc
          exact arm⟩
      obtain ⟨⟨Ac, Ub, Du⟩, Pu, hUu, hCu, niu, hRVu⟩ := id Eu
      have spec := syscall.syscall.sendE.entD Wit2.ar1_total a2 (number := fl4_abi.syscall.SysNBSend) (blk := false)
        (Or.inr ⟨rfl, rfl⟩) Du Pu hUu hCu niu nvm hRVu hp
      obtain ⟨⟨res, s', a''⟩, e, -⟩ := specEx spec
      exact ⟨res, s', a'', e, S1aStepG.same (S1aStepAny.sys (S1aEntryOK.sendE (blk := false) (Or.inr ⟨rfl, rfl⟩) nvm hp) e)⟩
    · have mm : ¬ fl4_abi.syscall.SysNBSend < fl4_abi.syscall.SYSCALL_MIN ∧
          ¬ fl4_abi.syscall.SysNBSend > fl4_abi.syscall.SYSCALL_MAX := by
        simp [fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
      have hp := pre (fun s2 a2' => ¬ BudgetSuff bst AR1 s2 a2') bs
      have spec := syscall.syscall.exh.exit Wit2.ar1_total a2 mm Eu nvm hp
      obtain ⟨⟨res, s', a''⟩, e, -⟩ := specEx spec
      exact ⟨res, s', a'', e, S1aStepG.same (S1aStepAny.sysExhausted mm nvm hp e)⟩
  obtain ⟨res, s', a'', e, k⟩ := step
  have run2 := S1aRunG.next (g1 := { utG r mt sl uw Re bits Pp with
      H := H2, OS := s1aRtSlots OS1 false nt us aligned win, Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q, U := rtUserSet w1U aligned nt us win })
    (s2 := y) (s3 := u) (s4 := u) (W := ∅) run1 ni (fun _ h => h.elim) (WritesIn.refl _ _) P2 userH (UserVcpu.refl u) k
  refine ⟨res, s', a'', e, run2, S1aRunG.exit Wit2.ar1_total E0 run2, t, a3, eut, ut_restartCases t a3, bfalse, fun h => ?_⟩
  obtain ⟨s1, X2, hset, send, hrunning, hdisp, esc, curX, stX, fr⟩ := btrue h
  -- the chain facts at `X2` (`Fin2Ch`)
  have hp : S1aPre bst AR1 u a2 (S1aCapArm bst fun s c => EpArm bst s c) :=
    pre _ ⟨ut_suffOfRestart h, fun c hc => by
      rw [curT, creg'] at hc
      cases ok_inj_ff hc
      exact arm⟩
  obtain ⟨⟨Ac, Ub, Du⟩, Pu, hUu, hCu, niu, hRVu⟩ := id Eu
  have px := syscall.syscall.sendE.prefixX Wit2.ar1_total a2 (blk := false) Du Pu hUu hCu niu nvm hRVu hp
  rw [curu, tcb_reg_eqA, WP.spec_ok, ut_set_regA, WP.spec_ok, flags_ok, WP.spec_ok] at px
  obtain ⟨-, px⟩ := px
  rw [eut, WP.spec_ok] at px
  simp only [WP.uncurry'_pair] at px
  obtain ⟨-, ⟨Ub2, -, D2⟩, -, hQ⟩ := px
  obtain ⟨Ub3, -, D3, rv3⟩ := syscall.dispatch_syscall.sendE.chainX Wit2.ar1_total a3 (Or.inr ⟨rfl, rfl⟩) D2 hQ hdisp
  obtain ⟨q', ad', -, -, -, -, -, -, run', -, -, null1000, ⟨badge, xx, y0, zz, w0, cap⟩, -, -⟩ :=
    ut_retype_closed O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a1
  have hq : q' = q := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (run'.symm.trans hrun))).2).1
  subst hq
  obtain ⟨hx, out⟩ := ut_epFacts Er null1000 cap
  have q0y := Dy.ch.blk.1.choose_spec.choose_spec
  have hcTy : bL.curW y ∈ H2.tcbs := q0y.curT
  rw [cury2] at hcTy
  have kX := ut_ksbX hcTy (q0y.tcbs _ hcTy) q0y.tcbs (q0y.nodes _ q0y.cur) userH eut hset hrunning
  have hk : bL.ksb X2 = bL.ksb q' := kX.1.trans (kyy.trans Er.rt.ksb.symm)
  have hcT2 : RT ∈ H2.tcbs := by
    have this : bL.curW X2 ∈ H2.tcbs := D3.ch.blk.1.choose_spec.choose_spec.curT
    rwa [curX] at this
  exact ⟨s1, X2, hset, send, hrunning, hdisp, esc, curX, stX, fr,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, D3, rv3, hcT2, hx,
      fun b al inside => ⟨(out b al inside).1.ksb hk, (out b al inside).2⟩⟩⟩

end

end Fl4ProofsA64.P3.Wit
