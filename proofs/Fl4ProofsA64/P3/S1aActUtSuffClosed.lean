import Fl4ProofsA64.P3.S1aActUtSendRun
import Fl4ProofsA64.P3.S1aActUtFin2Hop
import Fl4ProofsA64.P3.A64UtHyWit

/-!
P3 (aarch64, Wave 35 slot 2): **the Endpoint created by a Retype is used by the next `NBSend`, closed** (`ut_retype_send_closed`).

From the Retype witness `witSu`, two syscalls: `Send` of `Untyped_Retype` (it creates an Endpoint at `UTb` in the root CNode's slot 1000), a user step, and `NBSend` on that slot.
`ut_retype_send_run` (`P3/S1aActUtSendRun`) is the two-step run of `S1aRunG` for **every** arch state `a2`, without deciding which way the second syscall's budget check goes. This theorem decides it:

for **every** arch state `a2` whose clock reads `wNow` (`AR1.now a2 = ok (wNow, a1')`) the second syscall's `update_timestamp` leaves the state unchanged
and `check_budget_restart` returns **`true`** (`ut_secondBudget`: the first syscall's exit state `y` has `CUR_TIME = wNow`, `CONSUMED = 0`, and the root SC's head refill `sl ≥ MIN_BUDGET`),
so the syscall runs the **sufficient branch**: `send_ipc` on the new Endpoint finds no receiver and returns without a write (`= ok (s1, a1')`), the root thread is set `Running`, and the syscall is `finish` of that state `X`.
That `finish` is computed (`ut_hop_at` gives the words it reads at `X`, `ut_finish2_of_chain` runs it): it returns `y2` in which **the root thread is current and `Running` and the new Endpoint is still idle (`FreshEp`)**.
The run is one `S1aRunG` from the entry quantities to `y2`, which is an exit state of the new quantities.

* **`UtSendClosedC`**: the conclusion, as a predicate of the witness parameters, `a`, `a2`, `a1'`.
* **`ut_retype_send_closed`**: `UtSendClosedC … a a2 a1'` for every `a2` with `AR1.now a2 = ok (wNow, a1')`.
  **What is pinned:** `g'` is the record update of `utG` with the creation record's `H'`, `OS`, `Hr`, `U`, and equals `utG` off `EP`; `nt = 2`; the first step's `budget_ok` and `decode` equations (`q`, `ad`);
  the creation record `S1aRtEnd … q` (as in `ut_retype_send_run`); the second step's `f`, `s1`, `X`, `y2`, `a4` by their equations.
  **What is not pinned:** `Pp` is only the existential of `ut_chainKU`; that `S1aRtEnd` determines `OS1`, `aligned`, `us`, `win` uniquely is not proved (they are fixed only by the record update and `S1aRtEnd`).
* **`ut_retype_send_closed_ex`**: the corollary: `∃ a2 a1', AR1.now a2 = ok (wNow, a1') ∧ UtSendClosedC … a a2 a1'` (`a2 := a`, `ut_clockEntry`).

**Reading of the arch states.** The run relation `S1aRunG` does not thread the arch state, and the witness model does not either: the second entry is taken at the arch state `a2`, whose clock reads the same tick `wNow` as the first entry's;
**no time passes between the two entries**, and the arch state returned by the first entry is not used. The corollary takes `a2 := a`, the first entry's input arch state.

Premises (those of `ut_retype_send_run`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`; and `AR1.now a2 = ok (wNow, a1')`. No [S], no [V?].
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

/-- **The conclusion of `ut_retype_send_closed`**, a predicate of the witness parameters, the first entry's arch state `a`, and the second entry's arch state `a2` with its clock reading `a1'`
(shared by the theorem and its existence corollary; module docstring). -/
def UtSendClosedC (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (n : U64) (a a2 a1' : WA) : Prop :=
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
      ∃ (y2 : BS) (a4 : WA),
        syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false = ok (false, y2, a4) ∧
        S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
          (utG r mt sl uw Re bits Pp) (witSu r wNow mt sl uw) g' y2 ∧
        S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
          (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty y2 ∧
        ∃ (f s1 X : BS),
          f = bL.wr u (Endp.regA RT layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64) ∧
          sched.update_timestamp bst AR1 f a2 = ok (f, a1') ∧
          sched.check_budget_restart bst AR1 f a1' = ok (true, f, a1') ∧
          sched.set_thread_state bst f RT sched.TS_RESTART = ok s1 ∧
          endpoint.send_ipc bst AR1 s1 a1' false false 0#u64 true true false RT EP = ok (s1, a1') ∧
          sched.set_thread_state bst s1 RT sched.TS_RUNNING = ok X ∧
          syscall.dispatch_syscall bst AR1 f a1' fl4_abi.syscall.SysNBSend = ok (X, a1') ∧
          syscall.finish bst AR1 X a1' = ok (y2, a4) ∧
          bL.curW y2 = RT ∧ bL.mem y2 (stA RT) = sched.TS_RUNNING ∧ FreshEp bst SL EP y2

set_option maxHeartbeats 16000000 in
/-- **Closed**: the second `NBSend` takes the sufficient branch and uses the created Endpoint (module docstring). -/
theorem ut_retype_send_closed (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) {a2 a1' : WA}
    (hnow : AR1.now a2 = ok (wNow, a1')) :
    UtSendClosedC r mt sl uw Re bits n a a2 a1' := by
  unfold UtSendClosedC
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', y, u, a', a1, ad, absent, ep, grec, frame, two, budget, hdec, hrt, esys, user,
    capU, fresh, hrun, -⟩ := ut_retype_send_run O OU U hsl hr Re bits n a ha
  have hrt' := hrt
  obtain ⟨dest, off, lo, hi, Ac0, Ac', s1r, E⟩ := hrt
  have eT : g'.H.tcbs = (HK).tcbs := by
    rw [grec]
    exact E.rt.tcbs_en (Or.inl two) rfl
  have user' : UserRegs bst (HK).tcbs y u := eT ▸ user
  obtain ⟨res, s', a'', esyn, run, exit, t, a3, eut, -, -, btrue⟩ := hrun a2
  obtain ⟨hut', hchk⟩ := ut_secondBudget O OU U hsl hr a ha esys user' hnow
    (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64)
  have eq1 := ok_inj_ff (eut.symm.trans hut')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq1
  obtain ⟨s1, X, hs1, hsend, hX, hdsp, hsyn, curX, stX, fresh2, F2⟩ := btrue hchk
  obtain ⟨act, tm, rh, csc, yl, scf⟩ := ut_hop_at O OU U hsl hr a ha (ut_Hy O OU U hsl hr a ha) esys user' eut hs1 hX
  obtain ⟨y2, a4, hfin, c2, s2, fr2, -, -⟩ := ut_finish2_of_chain a3 F2 curX stX fresh2 act tm rh csc yl scf
  have e2 : syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false = ok (false, y2, a4) := by
    rw [hsyn, hfin]; simp only [bind_ok]; rfl
  have e3 := ok_inj_ff (esyn.symm.trans e2)
  obtain ⟨rfl, e4⟩ := Prod.mk.inj e3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', y, u, a', a1, ad, absent, ep, grec, frame, two, budget, hdec, hrt', esys, user, capU,
    fresh, s', a'', e2, run, exit, _, s1, X, rfl, eut, hchk, hs1, hsend, hX, hdsp, hfin, c2, s2, fr2⟩

/-- **The corollary**: such an `a2` exists, the first entry's input arch state, and the whole conclusion holds there (module docstring). -/
theorem ut_retype_send_closed_ex (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) :
    ∃ a2 a1' : WA, AR1.now a2 = ok (wNow, a1') ∧ UtSendClosedC r mt sl uw Re bits n a a2 a1' := by
  obtain ⟨a1', hn⟩ := ut_clockEntry (mt := mt) (sl := sl) (uw := uw) a ha
  exact ⟨a, a1', hn, ut_retype_send_closed O OU U hsl hr Re bits n a ha hn⟩

end

end Fl4ProofsA64.P3.Wit
