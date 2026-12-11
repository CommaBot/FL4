import Fl4ProofsA64.P3.S1aActUtExitSc2
import Fl4ProofsA64.P3.S1aRunStab
import Fl4ProofsA64.P3.S1aActUtScFacts
import Fl4ProofsA64.P3.S1aActUtScPre2

/-!
P3 (aarch64, Wave 36 slot 1): **`Post_rtSC`, the exit state of the Scheduling Context Retype in `RunCtx` form** (`ut_postSc`).

At the exit state `y` of the witness's SC Retype (`ut_exitSc`, `ut_yWordsSc`):
* **`RunCtx bst T RT SCb RRb IPb y`** (S4's per-step context, `S1aRunCtx`): the root thread is current and running with `SC` field `SCb`, its slot 0 is the root CNode cap, its IPC buffer word / slot 2 are the entry's, the core's node has `CUR_SC = SCb`, `SCHED_ACTION = 0`
  and `REPROGRAM = TIMER_MIN = RELEASE_HEAD = 0` (the value after `finish`);
* the root SC's window words are `rscW wNow sl` (`CUR_TIME = wNow`, `CONSUMED = 0`, `CUR_SC = SCb`);
* the new SC's window `[UTb, UTb + 2^7)` is zero at `y` and slot `1000` holds the new SC cap;
* slot `53` holds the Untyped cap `(UTb, 20, nfi)` with a new free index `nfi`; every other slot of the witness's CNodes (and the TCB's cap slots) except `1000` is the entry's.

Premises: those of `ut_exitSc`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "wa" => core.num.U64.wrapping_add

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

/-- **The words the SC Retype writes** (from the entry state `SU` to the exit state `y`): the restart's `STATE` word of the root thread, the creation's word-level footprint (`RFw'` at the explicit parameters: type `SchedContext`, source slot `53`, destination slot `1000`, the object `[UTb, UTb + 2^7)`), and `finish`'s five scheduler words. -/
def ScW (s : BS) (b : U64) : Prop :=
  b = stA (bwv RTb) ∨ SchedResW s b ∨
  RFw' bst (KtH (w1H KB IB 1) {bwv KTb}) (bL.wr s (stA (bwv RTb)) sched.TS_RESTART) (WKA 5#u64) (bwv (RRb + 32 * 53))
    (nxA bst (bL.wr s (stA (bwv RTb)) sched.TS_RESTART) (bwv (RRb + 32 * 53))) (bwv UTb) 7#u64 (djA (bwv RRb) 1000#u64) 1 b

set_option maxHeartbeats 16000000 in
/-- **`Post_rtSC`**: the exit state of the SC Retype is a `RunCtx` state, with the new SC's facts (module docstring). -/
theorem ut_postSc (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (a' : WA) (y : BS),
      syscall.syscall bst AR1 SU a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      RunCtx bst (HK).tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y ∧
      bL.mem y (bL.nodeAt SU (bL.cpu SU) layout.node.CUR_TIME) = wNow ∧
      bL.mem y (bL.nodeAt SU (bL.cpu SU) layout.node.CONSUMED) = 0#u64 ∧
      (∀ K : U64, K.val < 128 → K.val % 8 = 0 → bL.mem y (wa (bwv SCb) K) = rscW wNow sl K.val) ∧
      cspace.lookup_slot bst y RT 1000#u64 = ok (.Ok { slot := bwv (RRb + 32 * 1000), bits_left := 0#u64 }) ∧
      (∀ b : U64, Aligned b → UTb ≤ b.val → b.val < UTb + 128 → bL.mem y b = 0#u64) ∧
      (∃ nfi, capA bst y (bwv (RRb + 32 * 53)) = .Untyped (bwv UTb) 20#u64 nfi false) ∧
      (∀ x ∈ w1OS KB IB 1, x ≠ bwv (RRb + 32 * 1000) → x ≠ bwv (RRb + 32 * 53) → capA bst y x = capA bst SU x) ∧
      capA bst y (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 ∧
      (∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3584 →
        bL.mem y (wa RT K) = bL.mem SU (wa RT K)) ∧
      bL.ksb y = KB ∧ bL.cpu y = 0#u64 ∧
      -- the write set (no existential) and the source Untyped's new free index
      WritesIn bst SU y (ScW SU) ∧
      capA bst y (bwv (RRb + 32 * 53)) = .Untyped (bwv UTb) 20#u64 128#u64 false := by
  obtain ⟨a1, a2, a', X, y, hb, dsp, hfin, esys, curY, stY, flY, look, rootY, kY, cY,
    ⟨tmY, rhY, y3472, sc3464, saY, q, ad, hdec, wX, curX, actX, stX, yX, scX, inqX⟩,
    winY, e3, capE, cap2y, ibY, idleX, plY, hcT, ht, cap1000y, tcbSame, ⟨q0, ad0, hdec0, atq⟩⟩ := ut_exitSc O OU U hsl hr a ha
  obtain ⟨-, -, timeY, consY, cscY, scY, inqY, reprY, idleY, a1', q1, ad1, hbud1, hdec1, WQ⟩ :=
    ut_yWordsSc O OU U hsl hr a ha esys
  have nY : ∀ o : U64, bL.nodeAt y (bL.cpu y) o = bL.nodeAt SU (bL.cpu SU) o := fun o => by
    rw [cY]; exact nodeAt_of_ksb kY _ _
  -- the decode of the witness is the one `ut_scFacts` describes (budget and decode are functions)
  have ea : a1 = a1' := by
    have e := okinj (hb.symm.trans hbud1)
    simp only [Prod.mk.injEq, true_and] at e
    exact e
  subst ea
  obtain ⟨q2, ad2, hdec2, WF, nfi, hnfi, hcapq⟩ := ut_scFacts (r := r) (mt := mt) (sl := sl) (uw := uw) U a1 sc_empty1000 sc_noChildren
    sc_stsRestart sc_capRestart
  have eq1 := okinj (hdec0.symm.trans hdec1)
  have eq2 := okinj (hdec2.symm.trans hdec1)
  simp only [Prod.mk.injEq, true_and] at eq1 eq2
  obtain ⟨h1, -⟩ := eq1
  obtain ⟨h2, -⟩ := eq2
  subst h1
  have h2' : q0 = q2 := h2.symm
  subst h2'
  have n128 : nfi = 128#u64 := UScalar.eq_of_val_eq (by simpa using hnfi)
  have hz : zA (5#u64).val 7#u64 = 7#u64 := by first | rfl | (simp [zA]) | (unfold zA; simp)
  have e1 : (1#u64 : U64).val = 1 := rfl
  have aS : Aligned (stA RT) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have W0 : WritesIn bst SU (bL.wr SU (stA RT) sched.TS_RESTART) (fun b => b = stA RT) := writesIn_wr aS
  have W1 : WritesIn bst (bL.wr SU (stA RT) sched.TS_RESTART) q0 (fun b => RFw' bst (KtH (w1H KB IB 1) {bwv KTb})
      (bL.wr SU (stA RT) sched.TS_RESTART) (WKA 5#u64) (bwv (RRb + 32 * 53))
      (nxA bst (bL.wr SU (stA RT) sched.TS_RESTART) (bwv (RRb + 32 * 53))) (bwv UTb) 7#u64 (djA (bwv RRb) 1000#u64) 1 b) := by
    rw [hz, e1] at WF
    exact WF
  have hW : WritesIn bst SU y (ScW SU) :=
    ((W0.trans W1).trans WQ).mono fun b h => by
      rcases h with (h | h) | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hcap : capA bst y (bwv (RRb + 32 * 53)) = .Untyped (bwv UTb) 20#u64 128#u64 false := by
    rw [atq, hcapq, n128]
  refine ⟨a', y, esys, ?_, timeY, consY, scY, look, winY, e3, capE, cap1000y, tcbSame,
    kY.trans (show bL.ksb SU = KB from rfl), cY.trans cpu2, hW, hcap⟩
  have vIB : (bwv IPb).val = IPb := vIP
  exact
    { inT := hcT
      taddr := ht
      cur := curY
      nidle := fun e => by
        have h : bL.mem y (bL.nodeAt SU (bL.cpu SU) layout.node.IDLE_THREAD) = bL.idleW y := by
          show _ = bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.IDLE_THREAD)
          rw [nY]
        rw [idleY] at h
        exact absurd (h.trans e) (by first | decide | (simp [bwv]; omega) | simp [bwv])
      run := stY
      flags := flY
      yld := y3472
      scw := sc3464
      inq := inqY
      cnode := rootY
      ibv := ⟨bwv 4198400, ibY, by rfl⟩
      ibcap := by first | exact cap2y | simpa using cap2y
      placed := plY
      csc := by
        show bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.CUR_SC) = _
        rw [nY]; exact cscY
      act := by
        show bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.SCHED_ACTION) = _
        rw [saY]; unfold sched.ACTION_RESUME_CURRENT; rfl
      repr := by
        show bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.REPROGRAM) = _
        rw [nY]; exact reprY
      tmin := tmY
      rhd := rhY }

end

end Fl4ProofsA64.P3.Wit
