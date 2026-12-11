import Fl4ProofsA64.P3.S1aActUtClosed
import Fl4ProofsA64.P1.S1aActUtEnd

/-!
P3 (aarch64, Wave 34 slot 4): **`S1aRtEnd` at the Retype state over `AR1`** (`ut_rtEnd`).

All premises of `S1aRtEnd.ofExec` and `S1aRtEnd.chainD` hold together at the run of `ut_retype_closed` (the success path: the decode returns `Ok`):
there is a bundle ending at that run's end state, its `new_type` is `2`, the object at the Untyped's base is absent before and an `ep` over the bundle's heap, and the chain holds over that heap.

Premises (those of `ut_retype_closed`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "H1" => w1H KB IB 1
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

set_option maxHeartbeats 8000000 in
/-- **Closed** (success path): the bundle at the Retype witness, with `new_type = 2` and a new `ep` object (module docstring). -/
theorem ut_rtEnd (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (n : U64) (a : WA) :
    ∃ (q : BS) (a' : WA) (H' : Heap) (OS1 Ub' Ac' : Set U64) (s1 : BS) (lo hi : Nat) (aligned nt us dest off win : U64),
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      S1aRtEnd bst HK (bootCs 1) (w1OS KB IB 1) ∅ Ub' w1U (H1).scs (witSu r wNow mt sl uw)
        (IB : U64).val ((IB : U64).val + 1 * 8192) (bwv (RRb + 32 * 53)) (bwv UTb) 20#u64 0#u64 false witExtra
        H' OS1 Ac' s1 q lo hi aligned nt us dest off win ∧
      nt.val = 2 ∧ HK (bwv UTb) = none ∧ H' (bwv UTb) = some .ep ∧ Ub' ⊆ w1Ub ∧
      (∃ Pp : Set U64,
        S1aChainD bst AR1 H' (bootCs 1) (s1aRtSlots OS1 false nt us aligned win) ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp
          (insert (bwv KTb) w1Tb) (HvRt bst (s1aRtSlots OS1 false nt us aligned win) q) ∅ {bwv KTb}
          (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q
          (utTyK r mt sl uw Re bits) q ∧ Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw)) := by
  obtain ⟨q, a', -, -, -, -, -, -, run, absent, -, null1000, ⟨badge, x, y, z, w, cap⟩, -, -⟩ :=
    ut_retype_closed O OU U hsl hr Re bits n a
  obtain ⟨Pp, Ub', hUb, D0, hPp⟩ := ut_chainK_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have X := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have hsp : SlotPlaced HK (w1OS KB IB 1) := fun x hx => by
    obtain ⟨h1, q', k, hq, rest⟩ := w1_slotPlaced lay1 x hx
    exact ⟨h1, q', k, X.hg _ _ hq, rest⟩
  have source : obj.Slot.cap bst (bwv (RRb + 32 * 53)) (witSu r wNow mt sl uw) =
      ok (.Untyped (bwv UTb) 20#u64 0#u64 false) := (capA_eq _ _).trans (congrArg ok wit_capU)
  have hfresh : false = false →
      cdt.ensure_no_children bst (witSu r wNow mt sl uw) (bwv (RRb + 32 * 53)) = ok (.Ok ()) →
        (0#u64 : U64) = 0#u64 := fun _ _ => rfl
  have hal : ∀ b ∈ Ub', Aligned b := fun b hb => (hUb hb).1
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  rcases S1aRtEnd.ofExec Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 ut_decPreK ut_sysPlaceK source rfl ut_poolNamed
    hal hfresh run with ⟨H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, E⟩ | same
  swap
  · rw [same, null1000] at cap
    cases cap
  have vRR' : (bwv RRb).val = RRb := vRR
  have rootObj : HK (bwv RRb) = some (.other 18) := X.hg _ _ (w1H_cn vRR')
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR', p18] at h
    rw [v1000]
    omega
  obtain ⟨two, ep⟩ := E.rt.endpointOf rfl mem1000 offHole null1000 cap
  exact ⟨q, a', H', OS1, Ub', Ac', s1, lo, hi, aligned, nt, us, dest, off, win, run, E, two, absent, ep, hUb, Pp,
    E.chainD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 rfl hsp hfresh run (Or.inl two), hPp⟩

end

end Fl4ProofsA64.P3.Wit
