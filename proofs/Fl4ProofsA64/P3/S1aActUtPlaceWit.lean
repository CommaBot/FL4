import Fl4ProofsA64.P3.S1aActUtClosed
import Fl4ProofsA64.P1.S1aActUtPlace

/-!
P3 (aarch64, Wave 33 slot 4, W34 first shot): **`SlotTy` and `SysPlace` at the end state of the closed Retype witness** (`ut_retype_place`).

At the end state `q` of the decode of `ut_retype_closed`, over a grown heap `H'` that has the new Endpoint at `UTb`: `SlotTy`, `SysPlace` at the decode's extra caps and invoked slot, and the chain with `DelIn`, all at the same `H'` and slot set.

**Closed** (one concrete run of the decode, no assumed hook). It is not a syscall entry and adds no step to the run relation.

Premises (those of `ut_retype_closed`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

set_option maxHeartbeats 16000000 in
/-- **Closed**: after the witness's Retype, `SlotTy` and `SysPlace` hold over the grown heap (module docstring). -/
theorem ut_retype_place (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (n : U64) (a : WA) :
    ∃ (q : BS) (a' : WA) (H' : Heap) (OS' : Set U64),
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      H' (bwv UTb) = some .ep ∧
      SlotTy bst H'.tcbs H'.omega H'.frame H' H'.replies H'.ntfns OS' q ∧
      SysPlace bst H' (bootCs 1) H'.frame H'.replies H'.ntfns OS' q witExtra (bwv (RRb + 32 * 53)) ∧
      ∃ Pp Ub' Hr' Ac' : Set U64, Ub' ⊆ w1Ub ∧
        S1aChainD bst AR1 H' (bootCs 1) OS' ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) Hr' ∅ {bwv KTb}
          (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q
          (utTyK r mt sl uw Re bits) q ∧ Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) := by
  obtain ⟨q, a', -, -, -, -, -, -, hdec, -, -, null1000, ⟨badge, x, y, z, w, cap⟩, -, -⟩ :=
    ut_retype_closed O OU U hsl hr Re bits n a
  obtain ⟨Pp, Ub', hUb, g, hPp⟩ := ut_growChainK_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n a 1#u64 6#u64
    (bwv IPb)
  rw [hdec, WP.spec_ok] at g
  obtain ⟨H', OS', g⟩ := g
  rcases g with ⟨H1', OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, rfl, chain⟩ | ⟨-, -, same⟩
  swap
  · rw [show q = witSu r wNow mt sl uw from same, null1000] at cap
    cases cap
  have fresh : H1' = HK := rt.heap1_fresh rfl rfl
  have X := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  have vRR' : (bwv RRb).val = RRb := vRR
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := rt.creation.hole (bwv RRb) (.other 18) (by rw [fresh]; exact X.hg _ _ (w1H_cn vRR'))
    rw [vRR', p18] at h
    rw [v1000]
    omega
  obtain ⟨two, ep⟩ := rt.endpointOf rfl mem1000 offHole null1000 cap
  obtain ⟨Hr', Ac', D'⟩ := chain (Or.inl two) fresh
  obtain ⟨_, _, _, D0⟩ := ut_chainK (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have hsp : SlotPlaced HK (w1OS KB IB 1) := D0.ch.col.«case».slot
  exact ⟨q, a', H', _, hdec, ep, rt.slotTy_en (Or.inl two) fresh rfl hsp D'.ch.sys,
    rt.sysPlace_ep two fresh rfl hsp D'.ch.sys, Pp, _, Hr', Ac', hUb, D', hPp⟩

end

end Fl4ProofsA64.P3.Wit
