import Fl4ProofsA64.P3.S1aActUtClosedF

/-!
P3 (aarch64, Wave 34 slot 4): **the Retype witness's bundle at the user words `Ub = w1Ub` themselves** (`ut_rtEndU`).

`ut_chainK` gives the chain at the Retype state with the columns over some `Ub' ⊆ w1Ub`. The message writes between `w1` and that state touch no cap slot and no ASID-table word,
so the two columns over `w1Ub` carry over unchanged:

* **`ut_chainKU`**: the chain at the Retype state with `Ub = w1Ub`.
* **`ut_rtEndU`**: `ut_rtEnd` with `Ub = w1Ub`, also with the grown heap equal to the start heap away from `UTb`. The success path (the decode returns `Ok`).

Premises of `ut_rtEndU` (those of `ut_retype_closed`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. `ut_chainKU` has none. No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "wa" => core.num.U64.wrapping_add
local notation "H1" => w1H KB IB 1
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

set_option maxHeartbeats 8000000 in
/-- **The chain at the Retype state over `Ub = w1Ub`** (module docstring). -/
theorem ut_chainKU_pp {r mt sl : U64} {uw : U64 → U64} (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64,
      S1aChainD bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Ub (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (H1).scs S2Q (utTyK r mt sl uw Re bits) (witSu r wNow mt sl uw) ∧ Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) := by
  obtain ⟨Pp, hPp, D1⟩ := ut_chainK1_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have X := w1K_out (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
  have X2 := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have P := SysPlace.addKt X (w1_sysPlace0 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 canon1.1
    canon1.2.1 canon1.2.2) ut_ktWin
  have sys := s2_sys (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have blk := BlkOK.addOther X2.addOKP (w1H_ok lay1)
    (s2_bxi (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).blk
  have d := DFB.addKt X (s2_dfb_lv (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).1
  obtain ⟨_, -, D'⟩ := S1aChainD.ofDFB D1 P d ⟨SysL.addKt X2 sys.1, SymL.addKt X2 sys.2⟩ blk
  -- the ASID-table words are kept
  have q := D1.ch.blk.1.choose_spec.choose_spec
  have F := TabF.of D1.I.del.vr q D1.ch.sys.ly.ksw P.core0
  have tab := TabKeep.ofW D1.I.del.vr d.w fun b hb =>
    hb.elim (fun g => DfW.notAsW P.heap F D1.I.del.vr (fun c hc => q.nodes c hc) g) False.elim
  -- and so are the slot words
  have osk : OSKeep bst (w1OS KB IB 1) (w1S KB IB 1 r wNow mt sl uw) (witSu r wNow mt sl uw) := by
    intro y hy
    have hk := kbv
    have hi := ibv
    have loc : y.val + 40 ≤ KBn + 223488 ∨ (KBn + 223520 ≤ y.val ∧ y.val + 40 ≤ RTb + 256) := by
      rcases w1OS_val lay1 hy with ⟨t, c, i, -, hc, et, hi', -, ex⟩ | ⟨i, hi', -, ex⟩ | ⟨i, hi', ex⟩ | ⟨j, hj, -, ex⟩
      · right; have := ibv; omega
      · right; omega
      · right; omega
      · left; omega
    have word : ∀ o : U64, o.val < 32 →
        bL.mem (witSu r wNow mt sl uw) (wa y o) = bL.mem (w1S KB IB 1 r wNow mt sl uw) (wa y o) := fun o ho => by
      have v : (wa y o).val = y.val + o.val := wadd_val (by omega)
      exact ks_keep (c0 := WitMsg.retype) (by rw [v]; omega)
    exact ⟨ks_keep (c0 := WitMsg.retype) (by omega), word 8#u64 (by simp), word 16#u64 (by simp),
      word 24#u64 (by simp)⟩
  exact ⟨Pp,
    { ch := S1aChain.ofParts D'.ch.del D'.ch.fu D'.ch.vcc D'.ch.sys D'.ch.sym D'.ch.blk D'.ch.hc0 D'.ch.ts D'.ch.hks
        (S1aArmCol.ofTab tab D1.ch.col) (S1aCapCol.ofOSK osk D1.ch.kc) D'.ch.df D'.ch.r2 D'.ch.sep D'.ch.hik
      I := D'.I }, hPp⟩

/-- `ut_chainKU_pp` without the value of the pool pages. -/
theorem ut_chainKU {r mt sl : U64} {uw : U64 → U64} (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64,
      S1aChainD bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Ub (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (H1).scs S2Q (utTyK r mt sl uw Re bits) (witSu r wNow mt sl uw) := by
  obtain ⟨Pp, D, -⟩ := ut_chainKU_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  exact ⟨Pp, D⟩

set_option maxHeartbeats 8000000 in
/-- **Closed** (success path): the Retype's bundle with `Ub = w1Ub` (module docstring). -/
theorem ut_rtEndU (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (n : U64) (a : WA) :
    ∃ (q : BS) (a' : WA) (H' : Heap) (OS1 Ac' : Set U64) (s1 : BS) (lo hi : Nat) (aligned nt us dest off win : U64),
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      S1aRtEnd bst HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1U (H1).scs (witSu r wNow mt sl uw)
        (IB : U64).val ((IB : U64).val + 1 * 8192) (bwv (RRb + 32 * 53)) (bwv UTb) 20#u64 0#u64 false witExtra
        H' OS1 Ac' s1 q lo hi aligned nt us dest off win ∧
      nt.val = 2 ∧ HK (bwv UTb) = none ∧ H' (bwv UTb) = some .ep ∧ (∀ x, x ≠ bwv UTb → H' x = HK x) := by
  obtain ⟨q, a', -, -, -, -, -, -, run, absent, -, null1000, ⟨badge, x, y, z, w, cap⟩, -, -⟩ :=
    ut_retype_closed O OU U hsl hr Re bits n a
  obtain ⟨_, D0⟩ := ut_chainKU (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have X := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have source : obj.Slot.cap bst (bwv (RRb + 32 * 53)) (witSu r wNow mt sl uw) =
      ok (.Untyped (bwv UTb) 20#u64 0#u64 false) := (capA_eq _ _).trans (congrArg ok wit_capU)
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  rcases S1aRtEnd.ofExec Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 ut_decPreK ut_sysPlaceK source rfl ut_poolNamed
    (fun b hb => hb.1) (fun _ _ => rfl) run with ⟨H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, E⟩ | same
  swap
  · rw [same, null1000] at cap
    cases cap
  have rootObj : HK (bwv RRb) = some (.other 18) := X.hg _ _ (w1H_cn vRR)
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR, p18] at h
    rw [v1000]
    omega
  obtain ⟨two, ep⟩ := E.rt.endpointOf rfl mem1000 offHole null1000 cap
  exact ⟨q, a', H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, run, E, two, absent, ep,
    ut_rtEnd_heap O OU U hsl hr a run E two⟩

end

end Fl4ProofsA64.P3.Wit
