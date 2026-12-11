import Fl4ProofsA64.P3.S1aActUtEndWit

/-!
P3 (aarch64, Wave 34 slot 4): **the closed Retype witness, with the grown heap pinned everywhere** (`ut_retype_closedF`).

The conclusion of `ut_retype_closed` plus: **the grown heap `H'` agrees with the start heap at every address other than the Untyped's base**. So the one Endpoint at `UTb` is all the run adds to the heap.

The creation record's window length is not read from the registers (`UtArgs` abstracts the reads). It is `1` because the spec's invocation leaves the root CNode unchanged apart from slots `53` and `1000`:
a second new cap would sit in the slot next to `1000`, which stays `Null` (`ut_notEpOfRel`).

**`ut_rtEnd_heap`** (the same fact for any `S1aRtEnd` of this run) is what the proof rests on.

The success path (the decode returns `Ok`). Premises (those of `ut_retype_closed`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "H1" => w1H KB IB 1
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

/-- **In an FL4 state related to a spec state whose root slot `i ≥ 54` is as at the start, that slot holds no Endpoint cap.** -/
theorem ut_notEpOfRel {s' : BS} {a' : WA} {σ' : State Unit} {AR : WA → HwRootA → Prop} {ar : machine.Arch WA}
    {nA : U64} {n : Nat} {Cs : Set U64} {m : McState} (hrel : A64RelS3 bst AR ar nA n Cs s' a' σ' m)
    (hcur : bL.curW s' = bwv RTb)
    (hroot : capA bst s' (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64)
    {cs : CnodeContents} (hk : σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs))
    {i : Nat} (hi : i < 8192) (h54 : 54 ≤ i) (hs : cs (natToCref 13 i) = rootCsA 1 (natToCref 13 i))
    {x : U64} (hx : x.val = RRb + 32 * i) (p badge : U64) (a b c d : Bool) :
    capA bst s' x ≠ .Endpoint p badge a b c d := by
  obtain ⟨m', -, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, -, J, -⟩ := hrel
  have hT : bL.curW s' ∈ Z.T := J.sr.curT
  rw [hcur] at hT
  have hth : Z.th (bwv RTb) = some .tcb := (J.j.1.thT _).2 hT
  have slot0 : slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 0) = slotIdx (bwv RTb) 0#u64 :=
    rtSlot_eqA (i := 0) (by decide)
  have valid := J.j.1.cv _ ⟨bwv RTb, Or.inr ⟨hth, 0, by decide, rfl⟩⟩
  rw [capAtA_eq (st := bst), slot0, hroot] at valid
  have thRR : Z.th (bwv RRb) = some (.cnode 13) := valid.1
  obtain ⟨cs', hk', -, rel⟩ := J.j.1.st.cnode _ _ thRR
  have ecs : cs' = cs := by
    have := hk'.symm.trans hk
    injection this with this
    injection this
  have len : (natToCref 13 i).length = 13 := natToCref_length_utA 13 i (by norm_num)
  have idx : blvA (natToCref 13 i) = i := by
    rw [natToCref_utA 13 i (by norm_num), Nat.mod_eq_of_lt (by omega), blvA_bitsOfA]
    exact Nat.mod_eq_of_lt (by omega)
  have isNull : rootCsA 1 (natToCref 13 i) = some .nullCap := by
    unfold rootCsA
    rw [ite_eq_left len, idx, (capOf_null 1 i).2 (capOf_big (by omega))]
    rfl
  obtain ⟨ac, e1, -, eq⟩ := rel _ len
  rw [ecs, hs, isNull] at e1
  have eac := (Option.some.inj e1).symm
  have addr : slotAddrA (specPtr (bwv RRb)) (Fl4SpecA64.ofBl (natToCref 13 i)) = x := by
    apply UScalar.eq_of_val_eq
    rw [ofBlA_eq (by omega), idx, slotAddrA_valN (by rw [vRR]; omega), vRR, hx]
  rw [addr, eac, capAtA_eq (st := bst)] at eq
  intro isEp
  rcases CapEqA.eq_or_pt eq with h | ⟨_, _, _, h⟩
  · rw [isEp] at h
    simp [absCapA] at h
  · simp at h

/-- The address of the `k`-th destination slot. -/
theorem ut_djA_val (dest off : U64) {k : Nat} (hk : k < 2 ^ 64) :
    (djA dest off k).val = (dest.val + (off.val + k) * 32) % 2 ^ 64 := by
  have kv : (⟨BitVec.ofNat 64 k⟩ : U64).val = k := by
    show (BitVec.ofNat 64 k).toNat = k
    simp; omega
  unfold djA slotIdx
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, kv]

set_option maxHeartbeats 8000000 in
/-- **Any bundle of the witness's Retype has the heap `HK` away from `UTb`** (module docstring: the window length is `1`). -/
theorem ut_rtEnd_heap (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    {q : BS} {a' : WA} {H' : Heap} {OS1 Ub' Ac' : Set U64} {s1 : BS} {lo hi : Nat} {aligned nt us dest off win : U64}
    (run : untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
      (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a'))
    (E : S1aRtEnd bst HK (bootCs 1) (w1OS KB IB 1) ∅ Ub' w1U (H1).scs (witSu r wNow mt sl uw)
      (IB : U64).val ((IB : U64).val + 1 * 8192) (bwv (RRb + 32 * 53)) (bwv UTb) 20#u64 0#u64 false witExtra
      H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
    (two : nt.val = 2) : ∀ t, t ≠ bwv UTb → H' t = HK t := by
  obtain ⟨q1, a1, -, -, -, -, -, -, run1, -, -, null1000, cap1000, -, -⟩ :=
    ut_retype_closed O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a
  obtain rfl : q1 = q := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (run1.symm.trans run))).2).1
  obtain ⟨q2, a2, _, _, _, _, _, _, cs, run2, hcur, hrel, hk, -, hrest⟩ := ut_decodeRel O OU U hsl hr a
  obtain rfl : q2 = q1 := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (run2.symm.trans run))).2).1
  have rtMem : slotIdx (bwv RTb) 0#u64 ∈ w1OS KB IB 1 := Or.inl (Or.inr ⟨0#u64, by simp, rfl⟩)
  have root0 : capA bst (witSu r wNow mt sl uw) (slotIdx (bwv RTb) 0#u64) =
      .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
    rw [ut_osKeep rtMem, cap_rt lay1 (i := 0#u64) (by simp)]
    simp
  have notSrc : slotIdx (bwv RTb) 0#u64 ≠ bwv (RRb + 32 * 53) := fun e => by
    have h := root0
    rw [e, wit_capU] at h
    cases h
  have root' := (E.rt.capKeep rtMem (by rw [root0]; simp) notSrc).2.trans root0
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  have X := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have rootObj : HK (bwv RRb) = some (.other 18) := X.hg _ _ (w1H_cn vRR)
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR, p18] at h
    rw [v1000]
    omega
  obtain ⟨badge, x, y, z, w, cap⟩ := cap1000
  have member : bwv (RRb + 32 * 1000) ∈ s1aRtSlots OS1 false nt us aligned win :=
    Or.inl (E.rt.creation.kin _ mem1000 offHole)
  -- slot `1000` is the `j0`-th destination of the creation
  obtain ⟨j0, hj0, at1000, new0⟩ : ∃ j, j < win.val ∧ bwv (RRb + 32 * 1000) = djA dest off j ∧
      (capability.Cap.Endpoint (bwv UTb) badge x y z w) = newCapA nt.val (bjA aligned (zA nt.val us) j) us false := by
    rcases E.rt.capAt member cap (by simp) (by intros; simp) with ⟨-, -, old⟩ | new
    · rw [null1000] at old; cases old
    · exact new
  have base0 : bwv UTb = bjA aligned (zA nt.val us) j0 := (newCapA_endpoint new0.symm).2
  -- no other destination: its slot would be next to `1000` and hold an Endpoint cap
  have winLt : win.val < 2 ^ 64 := by scalar_tac
  have noNext : ∀ j, j < win.val → ∀ i, 54 ≤ i → i < 8192 → i ≠ 1000 → (djA dest off j).val ≠ RRb + 32 * i := by
    intro j hj i h54 hi h1000 at_i
    have new := E.rt.creation.E.new j hj
    rw [two] at new
    exact ut_notEpOfRel hrel hcur root' hk hi h54 (hrest i hi (by omega) h1000) at_i _ _ _ _ _ _ new
  have v0 : (djA dest off j0).val = RRb + 32 * 1000 := by rw [← at1000]; exact v1000
  have first : j0 = 0 := by
    by_contra h
    obtain ⟨k, rfl⟩ : ∃ k, j0 = k + 1 := ⟨j0 - 1, by omega⟩
    have prev : (djA dest off k).val = RRb + 32 * 999 := by
      rw [ut_djA_val dest off (by omega)] at v0 ⊢
      omega
    exact noNext k (by omega) 999 (by norm_num) (by norm_num) (by norm_num) prev
  have one : ∀ j, j < win.val → j = 0 := by
    intro j hj
    by_contra h
    have next : (djA dest off 1).val = RRb + 32 * 1001 := by
      rw [first, ut_djA_val dest off (by norm_num)] at v0
      rw [ut_djA_val dest off (by norm_num)]
      omega
    exact noNext 1 (by omega) 1001 (by norm_num) (by norm_num) (by norm_num) next
  have heap : ∀ t, t ≠ bwv UTb → H' t = HK t := by
    intro t ne
    cases e : H' t with
    | some k =>
      rcases E.rt.creation.ex t k e with old | ⟨-, j, hj, at_j, -⟩
      · exact old.symm
      · rw [one j hj, ← first, ← base0] at at_j
        exact absurd at_j ne
    | none =>
      cases e0 : HK t with
      | none => rfl
      | some k =>
        rw [E.rt.creation.grow t k e0] at e
        cases e
  exact heap

set_option maxHeartbeats 8000000 in
/-- **Closed** (success path): `ut_retype_closed` with `H' = HK` away from `UTb` (module docstring). -/
theorem ut_retype_closedF (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (n : U64) (a : WA) :
    ∃ (q : BS) (a' : WA) (H' : Heap) (OS' Pp Ub' Hr' Ac' : Set U64),
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      HK (bwv UTb) = none ∧ H' (bwv UTb) = some .ep ∧ (∀ x, x ≠ bwv UTb → H' x = HK x) ∧
      capA bst (witSu r wNow mt sl uw) (bwv (RRb + 32 * 1000)) = .Null ∧
      (∃ badge x y z w, capA bst q (bwv (RRb + 32 * 1000)) = .Endpoint (bwv UTb) badge x y z w) ∧
      Ub' ⊆ w1Ub ∧
      S1aChainD bst AR1 H' (bootCs 1) OS' ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) Hr' ∅ {bwv KTb}
        (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q
        (utTyK r mt sl uw Re bits) q ∧ Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) := by
  obtain ⟨q, a', H', OS1, Ub', Ac', s1, lo, hi, aligned, nt, us, dest, off, win, run, E, two, absent, ep, hUb, Pp,
    chain, hPp⟩ := ut_rtEnd O OU U hsl hr Re bits n a
  obtain ⟨q1, a1, -, -, -, -, -, -, run1, -, -, null1000, cap1000, -, -⟩ := ut_retype_closed O OU U hsl hr Re bits n a
  obtain rfl : q1 = q := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (run1.symm.trans run))).2).1
  have heap := ut_rtEnd_heap O OU U hsl hr a run E two
  obtain ⟨badge, x, y, z, w, cap⟩ := cap1000
  exact ⟨_, _, H', _, Pp, Ub', _, Ac', run, absent, ep, heap, null1000, ⟨badge, x, y, z, w, cap⟩, hUb, chain, hPp⟩

end

end Fl4ProofsA64.P3.Wit
