import Fl4ProofsA64.P3.S1aActUtSpec
import Fl4ProofsA64.P1.S1aActUtKtS2
import Fl4ProofsA64.P1.S1aActUtPin

/-!
P3 (aarch64, Wave 33 slot 4): **a closed Retype witness: at `S2`'s own arch `AR1` the decode succeeds, creates an Endpoint, and the chain holds over the grown heap** (`ut_retype_closed`).

At the Retype state `witSu r wNow mt sl uw` (the root task's `Untyped_Retype` of the RAM Untyped in root slot `53`, one Endpoint into root slot `1000`):

* `untyped::decode` returns **`Ok`** (the success path, not an error leaf);
* the object at the Untyped's base `UTb` is absent before (`HK UTb = none`) and an **`ep`** after (`H' UTb = some .ep`);
* root slot `1000` is `Null` before and an **Endpoint cap on `UTb`** after;
* **`S1aChainD`** (with `DelIn`) holds at the end state over the grown heap `H'`.

The decode's `reset` flag is **`true`** here (the Untyped has no CDT child). What is proved is that the reset drops no object (`S1aRtIn.heap1_fresh`: free index `0`, so no object lay in the region), not that there is no reset.

`new_type` is not read from the registers (`UtArgs` abstracts the reads): it is recovered from the end state. The spec side says slot `1000` ends as an Endpoint cap (`ut_scopeSlot`), the state relation carries that to FL4 (`ut_capOfRel`), and a `Null` slot ending as an Endpoint cap was written by the creation (`S1aRtIn.endpointOf`).

Wave 34: the first half of the proof is the theorem `ut_decodeRel` (the decode succeeds; its end state is related to a spec state with these root slots), so that `ut_retype_closedF` (`S1aActUtClosedF`) can use it.

This is one concrete run of the decode. It adds no step to the run relation, which is still over a fixed heap.

Premises (those of `wit_decodeOkU`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw` (the three IPC-buffer words of the message); `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`.
No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "H1" => w1H KB IB 1
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

set_option maxHeartbeats 16000000 in
/-- **The witness's decode succeeds and its end state is related to a spec state** whose root CNode holds the default Endpoint cap in slot `1000` and is unchanged apart from slots `53` and `1000`. -/
theorem ut_decodeRel (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) :
    ∃ (q : BS) (a' : WA) (AR : WA → HwRootA → Prop) (nA : U64) (N : Nat) (Cs : Set U64) (σ' : State Unit)
      (m : McState) (cs : CnodeContents),
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      bL.curW q = bwv RTb ∧ A64RelS3 bst AR AR1 nA N Cs q a' σ' m ∧
      σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) ∧
      cs (natToCref 13 1000) = some (defaultCap .endpointObject (specPtr (bwv UTb)) 0 false) ∧
      (∀ i < 8192, i ≠ 53 → i ≠ 1000 → cs (natToCref 13 i) = rootCsA 1 (natToCref 13 i)) := by
  -- the decode succeeds and refines the spec's invocation
  have J0 := wit_JU (mn := 2#u64) (mu := 0#u64) (mt := mt) (uw := uw) O hsl hr a
  have einfo : msg.msg_info bst (witSu r wNow mt sl uw) (bL.curW (witSu r wNow mt sl uw)) = ok witInfoU := by
    rw [curW2]; exact wit_msgInfoU
  have ebuf : msg.lookup_ipc_buffer bst (witSu r wNow mt sl uw) false (bL.curW (witSu r wNow mt sl uw)) =
      ok (bwv IPb) := by rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.retype)
  have elr : cspace.lookup_slot bst (witSu r wNow mt sl uw) (bL.curW (witSu r wNow mt sl uw))
      (bL.mem (witSu r wNow mt sl uw) (regWA (bL.curW (witSu r wNow mt sl uw)) layout.reg.CAP)) =
      ok (.Ok { slot := bwv (RRb + 32 * 53), bits_left := 0#u64 }) := by
    rw [curW2, wit_capWordU]; exact wit_slotU
  have eex : ipc.lookup_extra_caps bst (witSu r wNow mt sl uw) (bL.curW (witSu r wNow mt sl uw)) (bwv IPb)
      witInfoU = ok (.Ok witExtra) := by
    rw [curW2]; exact wit_extraCapsU U
  obtain ⟨mi, sl', c, excaps, buffer, argsU, Q⟩ := J0.siteA einfo ebuf elr eex
  obtain ⟨Out, S⟩ := wit_utScopeU ut_decPin_ep (Z := witZA) O OU U rfl rfl rfl rfl einfo ebuf elr eex Q a false false false
  obtain ⟨s', a', σ', hdec, hOut, hcur, hrel⟩ := UtScopeA.soundOk Wit2.ar1_total Wit2.ar1_plat J0 wit_frameMasksU S
  have hrr : specPtr (bwv RRb) ≠ specPtr (bwv RTb) := fun h => by
    have := congrArg UScalar.val (specPtr_inj h)
    rw [vRR, vRT] at this
    revert this
    norm_num
  have hk : (witSAu wNow mt sl uw).kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)) :=
    (Function.update_of_ne hrr _ _).trans w1KA_rr
  have hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb) := fun h => by
    have := congrArg UScalar.val (specPtr_inj h)
    rw [vRR, bwv_val (n := UTb) (by norm_num)] at this
    revert this
    norm_num
  obtain ⟨cs, hk', hs, hrest⟩ := ut_scopeSlotF OU U Q.place rfl hk hne S rfl rfl rfl rfl rfl hOut
  have hl : msgLenA witInfoU (bwv IPb) = 6#u64 := wit_msgLenU
  rw [hl, wit_capU, show witInfoU.label = 1#u64 from rfl] at hdec
  have hdec' : untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
      (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), s', a') := by
    obtain ⟨ct, ect, -⟩ := spec_exists_dut (sched.cur_thread.spec (st := bst) (witSu r wNow mt sl uw))
    unfold syscall.decode_invocation at hdec
    rw [ect] at hdec
    simpa only [bind_tc_ok, bind_ok] using hdec
  exact ⟨s', a', _, _, _, _, σ', _, cs, hdec', hcur.trans curW2, hrel, hk', hs, hrest⟩

set_option maxHeartbeats 16000000 in
/-- **Closed** (to the end state of the decode, no assumed hook): the Retype at `AR1` succeeds, creates an Endpoint at `UTb`, and the chain holds over the grown heap (module docstring). -/
theorem ut_retype_closed_pp (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (n : U64) (a : WA) :
    ∃ (q : BS) (a' : WA) (H' : Heap) (OS' Pp Ub' Hr' Ac' : Set U64),
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      HK (bwv UTb) = none ∧ H' (bwv UTb) = some .ep ∧
      capA bst (witSu r wNow mt sl uw) (bwv (RRb + 32 * 1000)) = .Null ∧
      (∃ badge x y z w, capA bst q (bwv (RRb + 32 * 1000)) = .Endpoint (bwv UTb) badge x y z w) ∧
      Ub' ⊆ w1Ub ∧
      S1aChainD bst AR1 H' (bootCs 1) OS' ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) Hr' ∅ {bwv KTb}
        (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q
        (utTyK r mt sl uw Re bits) q ∧ Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) := by
  obtain ⟨s', a', _, _, _, _, _, _, _, hdec', hcur', hrel, hk', hs, -⟩ := ut_decodeRel O OU U hsl hr a
  -- the root TCB's CNode cap and root slot `1000` at the start
  have rtMem : slotIdx (bwv RTb) 0#u64 ∈ w1OS KB IB 1 := Or.inl (Or.inr ⟨0#u64, by simp, rfl⟩)
  have root0 : capA bst (witSu r wNow mt sl uw) (slotIdx (bwv RTb) 0#u64) =
      .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
    rw [ut_osKeep rtMem, cap_rt lay1 (i := 0#u64) (by simp)]
    simp
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  have null1000 : capA bst (witSu r wNow mt sl uw) (bwv (RRb + 32 * 1000)) = .Null := by
    rw [capS2_rs (c0 := WitMsg.retype) (i := 1000) (by norm_num) v1000]
    exact (capOf_null 1 1000).2 (capOf_big (by norm_num))
  -- the decode's creation record
  obtain ⟨Pp, Ub', hUb, g, hPp⟩ := ut_growChainK_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n a 1#u64 6#u64
    (bwv IPb)
  rw [hdec', WP.spec_ok] at g
  obtain ⟨H', OS', g⟩ := g
  rcases g with ⟨H1', OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, rfl, chain⟩ | ⟨-, -, same⟩
  swap
  · have root' : capA bst s' (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
      rw [show s' = witSu r wNow mt sl uw from same]; exact root0
    obtain ⟨badge, x, y, z, w, cap⟩ := ut_capOfRel hrel hcur' root' hk' hs
    rw [show s' = witSu r wNow mt sl uw from same, null1000] at cap
    cases cap
  have notSrc : slotIdx (bwv RTb) 0#u64 ≠ bwv (RRb + 32 * 53) := fun e => by
    have h := root0
    rw [e, wit_capU] at h
    cases h
  have root' : capA bst s' (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 :=
    (rt.capKeep rtMem (by rw [root0]; simp) notSrc).2.trans root0
  obtain ⟨badge, x, y, z, w, cap⟩ := ut_capOfRel hrel hcur' root' hk' hs
  have fresh : H1' = HK := rt.heap1_fresh rfl rfl
  have X := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have vRR' : (bwv RRb).val = RRb := vRR
  have rootObj : H1' (bwv RRb) = some (.other 18) := by
    rw [fresh]; exact X.hg _ _ (w1H_cn vRR')
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := rt.creation.hole _ _ rootObj
    rw [vRR', p18] at h
    rw [v1000]
    omega
  obtain ⟨two, ep⟩ := rt.endpointOf rfl mem1000 offHole null1000 cap
  obtain ⟨Hr', Ac', D'⟩ := chain (Or.inl two) fresh
  have none : HK (bwv UTb) = Option.none := by
    cases e : HK (bwv UTb) with
    | none => rfl
    | some k =>
      have valid := rt.sys.sys.stz.1.2.2.1 _ rt.place.src (bwv UTb) 20#u64 0#u64 rt.sourceCap (bwv UTb) k e
      have := Nat.two_pow_pos k.bits
      have z0 : (0#u64 : U64).val = 0 := rfl
      have z20 : (20#u64 : U64).val = 20 := rfl
      have e20 : (2 : Nat) ^ 20 = 1048576 := by norm_num
      rw [z0, z20, e20] at valid
      omega
  exact ⟨s', a', H', _, Pp, Ub', Hr', Ac', hdec', none, ep, null1000, ⟨badge, x, y, z, w, cap⟩, hUb, D', hPp⟩

/-- `ut_retype_closed_pp` without the value of the pool pages. -/
theorem ut_retype_closed (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (n : U64) (a : WA) :
    ∃ (q : BS) (a' : WA) (H' : Heap) (OS' Pp Ub' Hr' Ac' : Set U64),
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      HK (bwv UTb) = none ∧ H' (bwv UTb) = some .ep ∧
      capA bst (witSu r wNow mt sl uw) (bwv (RRb + 32 * 1000)) = .Null ∧
      (∃ badge x y z w, capA bst q (bwv (RRb + 32 * 1000)) = .Endpoint (bwv UTb) badge x y z w) ∧
      Ub' ⊆ w1Ub ∧
      S1aChainD bst AR1 H' (bootCs 1) OS' ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) Hr' ∅ {bwv KTb}
        (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q
        (utTyK r mt sl uw Re bits) q := by
  obtain ⟨q, a', H', OS', Pp, Ub', Hr', Ac', h1, h2, h3, h4, h5, h6, h7, -⟩ := ut_retype_closed_pp O OU U hsl hr (r := r) (mt := mt) (sl := sl) Re bits n a
  exact ⟨q, a', H', OS', Pp, Ub', Hr', Ac', h1, h2, h3, h4, h5, h6, h7⟩

end

end Fl4ProofsA64.P3.Wit
