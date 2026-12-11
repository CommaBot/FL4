import Fl4ProofsA64.P3.S1aActUtClosedF
import Fl4ProofsA64.P3.S1aActUtEndWitU
import Fl4ProofsA64.P1.S1aActUtFam

/-!
P3 (aarch64, Wave 36 slot 1): **the Retype witness for any object type `(mn, mu)`** (R5: the generic form of `ut_decodeRel`, `ut_retype_closed`, `ut_rtEnd`, `ut_rtEnd_heap`, `ut_chainKU`, `ut_rtEndU`).

At the Retype state `witSuN mn mu r wNow mt sl uw` (the root task's `Untyped_Retype` of the RAM Untyped in root slot `53`, a window of `1` object of type `mn` / size `mu` into root slot `1000`), given `hpin : UtPin mn mu ot sz`
(the type-specific spec facts, `S1aActUtSpec`; `ut_pin_ep` for the Endpoint):

* **`ut_decodeRelN`**: the decode succeeds and its end state is related to a spec state whose root CNode holds `defaultCap ot` in slot `1000` and is unchanged apart from slots `53` and `1000`;
* **`ut_retype_closedN`**: `untyped::decode` returns `Ok`, the object at `UTb` was absent, slot `1000` was `Null` and ends as a non-null, non-Untyped cap `cc` all of whose `newCapA` forms have type `mn` on `UTb` (`hpin.cap`);
  the chain over the grown heap is not part of it (it comes from `S1aRtEnd.chainD_fam`, in `ut_rtEndN`);
* **`ut_rtEndN`**: `S1aRtEnd` at the run: `new_type = mn`, the new object at `UTb` has the kind `newKind mn us`, the chain over the grown heap (for `RtFam nt p sb`, supplied as a premise `hfam`);
* **`ut_rtEnd_heapN`**: the grown heap is `HK` away from `UTb` (the window has length `1`);
* **`ut_chainKUN`**, **`ut_rtEndUN`**: the same at `Ub = w1Ub`.

Premises: [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; [W] `UtPin mn mu ot sz`; `RtFam` for the chain. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "wa" => core.num.U64.wrapping_add
local notation "H1" => w1H KB IB 1
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

set_option maxHeartbeats 16000000 in
/-- **The witness's decode succeeds and its end state is related to a spec state** whose root CNode holds the default cap of `ot` in slot `1000` and is unchanged apart from slots `53` and `1000`. -/
theorem ut_decodeRelN {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpin : UtPin mn mu ot sz) (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) :
    ∃ (q : BS) (a' : WA) (AR : WA → HwRootA → Prop) (nA : U64) (N : Nat) (Cs : Set U64) (σ' : State Unit)
      (m : McState) (cs : CnodeContents),
      untyped.decode bst AR1 (witSuN mn mu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      bL.curW q = bwv RTb ∧ A64RelS3 bst AR AR1 nA N Cs q a' σ' m ∧
      σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) ∧
      cs (natToCref 13 1000) = some (defaultCap ot (specPtr (bwv UTb)) sz false) ∧
      (∀ i < 8192, i ≠ 53 → i ≠ 1000 → cs (natToCref 13 i) = rootCsA 1 (natToCref 13 i)) := by
  -- the decode succeeds and refines the spec's invocation
  have J0 := wit_JU (mn := mn) (mu := mu) (mt := mt) (uw := uw) O hsl hr a
  have einfo : msg.msg_info bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw)) = ok witInfoU := by
    rw [curW2]; exact wit_msgInfoU
  have ebuf : msg.lookup_ipc_buffer bst (witSuN mn mu r wNow mt sl uw) false (bL.curW (witSuN mn mu r wNow mt sl uw)) =
      ok (bwv IPb) := by rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.retypeN mn mu)
  have elr : cspace.lookup_slot bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw))
      (bL.mem (witSuN mn mu r wNow mt sl uw) (regWA (bL.curW (witSuN mn mu r wNow mt sl uw)) layout.reg.CAP)) =
      ok (.Ok { slot := bwv (RRb + 32 * 53), bits_left := 0#u64 }) := by
    rw [curW2, wit_capWordU]; exact wit_slotU
  have eex : ipc.lookup_extra_caps bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw)) (bwv IPb)
      witInfoU = ok (.Ok witExtra) := by
    rw [curW2]; exact wit_extraCapsU U
  obtain ⟨mi, sl', c, excaps, buffer, argsU, Q⟩ := J0.siteA einfo ebuf elr eex
  obtain ⟨Out, S⟩ := wit_utScopeU hpin.toUtDecPin (Z := witZA) O OU U rfl rfl rfl rfl einfo ebuf elr eex Q a false false false
  obtain ⟨s', a', σ', hdec, hOut, hcur, hrel⟩ := UtScopeA.soundOk Wit2.ar1_total Wit2.ar1_plat J0 wit_frameMasksU S
  have hrr : specPtr (bwv RRb) ≠ specPtr (bwv RTb) := fun h => by
    have := congrArg UScalar.val (specPtr_inj h)
    rw [vRR, vRT] at this
    revert this
    norm_num
  have hk : (witSAuN mn mu wNow mt sl uw).kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)) :=
    (Function.update_of_ne hrr _ _).trans w1KA_rr
  have hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb) := fun h => by
    have := congrArg UScalar.val (specPtr_inj h)
    rw [vRR, bwv_val (n := UTb) (by norm_num)] at this
    revert this
    norm_num
  obtain ⟨cs, hk', hs, hrest⟩ := ut_scopeSlotFN hpin OU U Q.place rfl hk hne S rfl rfl rfl rfl rfl hOut
  have hl : msgLenA witInfoU (bwv IPb) = 6#u64 := wit_msgLenU
  rw [hl, wit_capU, show witInfoU.label = 1#u64 from rfl] at hdec
  have hdec' : untyped.decode bst AR1 (witSuN mn mu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
      (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), s', a') := by
    obtain ⟨ct, ect, -⟩ := spec_exists_dut (sched.cur_thread.spec (st := bst) (witSuN mn mu r wNow mt sl uw))
    unfold syscall.decode_invocation at hdec
    rw [ect] at hdec
    simpa only [bind_tc_ok, bind_ok] using hdec
  exact ⟨s', a', _, _, _, _, σ', _, cs, hdec', hcur.trans curW2, hrel, hk', hs, hrest⟩


set_option maxHeartbeats 16000000 in
/-- **Closed** (to the end state of the decode, no chain): the Retype at `AR1` succeeds from a free `UTb`, and slot `1000` goes from `Null` to a cap of type `mn` on `UTb` (module docstring). -/
theorem ut_retype_closedN {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpin : UtPin mn mu ot sz) (O : OpaqueWA)
    (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (n : U64) (a : WA) :
    ∃ (q : BS) (a' : WA) (cc : capability.Cap),
      untyped.decode bst AR1 (witSuN mn mu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      HK (bwv UTb) = none ∧
      capA bst (witSuN mn mu r wNow mt sl uw) (bwv (RRb + 32 * 1000)) = .Null ∧
      capA bst q (bwv (RRb + 32 * 1000)) = cc ∧ cc ≠ .Null ∧ (∀ a b d e, cc ≠ .Untyped a b d e) ∧
      (∀ {k : Nat} {base us : U64} {dev : Bool}, cc = newCapA k base us dev → (k = 5 → 7 ≤ us.val) →
        k = mn.val ∧ base = bwv UTb ∧ (k = 4 ∨ k = 5 → us.val = mu.val)) := by
  obtain ⟨s', a', _, _, _, _, _, _, _, hdec', hcur', hrel, hk', hs, -⟩ := ut_decodeRelN hpin O OU U hsl hr a
  have rtMem : slotIdx (bwv RTb) 0#u64 ∈ w1OS KB IB 1 := Or.inl (Or.inr ⟨0#u64, by simp, rfl⟩)
  have root0 : capA bst (witSuN mn mu r wNow mt sl uw) (slotIdx (bwv RTb) 0#u64) =
      .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
    rw [ut_osKeep rtMem, cap_rt lay1 (i := 0#u64) (by simp)]
    simp
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have null1000 : capA bst (witSuN mn mu r wNow mt sl uw) (bwv (RRb + 32 * 1000)) = .Null := by
    rw [capS2_rs (c0 := WitMsg.retypeN mn mu) (i := 1000) (by norm_num) v1000]
    exact (capOf_null 1 1000).2 (capOf_big (by norm_num))
  obtain ⟨Pp, Ub', hUb, g⟩ := ut_growChainK (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n a 1#u64 6#u64
    (bwv IPb)
  rw [hdec', WP.spec_ok] at g
  obtain ⟨H', OS', g⟩ := g
  rcases g with ⟨H1', OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, rfl, chain⟩ | ⟨-, -, same⟩
  swap
  · have root' : capA bst s' (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
      rw [show s' = witSuN mn mu r wNow mt sl uw from same]; exact root0
    obtain ⟨cc, hcc, hnn, -, -⟩ := hpin.cap hrel hcur' root' hk' hs
    rw [show s' = witSuN mn mu r wNow mt sl uw from same, null1000] at hcc
    exact absurd hcc.symm hnn
  have notSrc : slotIdx (bwv RTb) 0#u64 ≠ bwv (RRb + 32 * 53) := fun e => by
    have h := root0
    rw [e, wit_capU] at h
    cases h
  have root' : capA bst s' (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 :=
    (rt.capKeep rtMem (by rw [root0]; simp) notSrc).2.trans root0
  obtain ⟨cc, hcc, hnn, hnu, hty⟩ := hpin.cap hrel hcur' root' hk' hs
  have fresh : H1' = HK := rt.heap1_fresh rfl rfl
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
  exact ⟨s', a', cc, hdec', none, null1000, hcc, hnn, hnu, hty⟩

/-- **In an FL4 state related to a spec state whose root slot `i ≥ 54` is as at the start, that slot holds no cap whose abstraction is not the null cap.** -/
theorem ut_notCapOfRel {s' : BS} {a' : WA} {σ' : State Unit} {AR : WA → HwRootA → Prop} {ar : machine.Arch WA}
    {nA : U64} {n : Nat} {Cs : Set U64} {m : McState} (hrel : A64RelS3 bst AR ar nA n Cs s' a' σ' m)
    (hcur : bL.curW s' = bwv RTb)
    (hroot : capA bst s' (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64)
    {cs : CnodeContents} (hk : σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs))
    {i : Nat} (hi : i < 8192) (h54 : 54 ≤ i) (hs : cs (natToCref 13 i) = rootCsA 1 (natToCref 13 i))
    {x : U64} (hx : x.val = RRb + 32 * i) (c : capability.Cap) (habs : absCapA c ≠ .nullCap) :
    capA bst s' x ≠ c := by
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
  intro isC
  rcases CapEqA.eq_or_pt eq with h | ⟨_, _, _, h⟩
  · rw [isC] at h
    exact habs h.symm
  · simp at h



set_option maxHeartbeats 8000000 in
/-- **Closed** (success path): the bundle at the Retype witness, with `new_type = mn`, the new object of kind `newKind` at `UTb`, and the chain over the grown heap (module docstring). -/
theorem ut_rtEndN {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpin : UtPin mn mu ot sz) (hfam : RtFam0 mn (bwv UTb) 20#u64)
    (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (n : U64) (a : WA) :
    ∃ (q : BS) (a' : WA) (H' : Heap) (OS1 Ub' Ac' : Set U64) (s1 : BS) (lo hi : Nat) (aligned nt us dest off win : U64),
      untyped.decode bst AR1 (witSuN mn mu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      S1aRtEnd bst HK (bootCs 1) (w1OS KB IB 1) ∅ Ub' w1U (H1).scs (witSuN mn mu r wNow mt sl uw)
        (IB : U64).val ((IB : U64).val + 1 * 8192) (bwv (RRb + 32 * 53)) (bwv UTb) 20#u64 0#u64 false witExtra
        H' OS1 Ac' s1 q lo hi aligned nt us dest off win ∧
      nt.val = mn.val ∧ (nt.val = 4 ∨ nt.val = 5 → us.val = mu.val) ∧ HK (bwv UTb) = none ∧
      (∃ k, newKind nt.val us.val = some k ∧ H' (bwv UTb) = some k) ∧ Ub' ⊆ w1Ub ∧
      (∃ Pp : Set U64,
        S1aChainD bst AR1 H' (bootCs 1) (s1aRtSlots OS1 false nt us aligned win) ∅ w1Ub Ub' (w1Pt ∪ {bwv KTb}) Pp
          (insert (bwv KTb) w1Tb) (HvRt bst (s1aRtSlots OS1 false nt us aligned win) q) ∅ {bwv KTb}
          (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q
          (utTyK r mt sl uw Re bits) q ∧ Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw)) := by
  obtain ⟨q, a', cc, run, absent, null1000, hcc, hnn, hnu, hty⟩ :=
    ut_retype_closedN hpin O OU U hsl hr Re bits n a
  obtain ⟨Pp, Ub', hUb, D0, hPp⟩ := ut_chainK_pp (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have X := ut_ktOut (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have hsp : SlotPlaced HK (w1OS KB IB 1) := fun x hx => by
    obtain ⟨h1, q', k, hq, rest⟩ := w1_slotPlaced lay1 x hx
    exact ⟨h1, q', k, X.hg _ _ hq, rest⟩
  have source : obj.Slot.cap bst (bwv (RRb + 32 * 53)) (witSuN mn mu r wNow mt sl uw) =
      ok (.Untyped (bwv UTb) 20#u64 0#u64 false) := (capA_eq _ _).trans (congrArg ok wit_capU)
  have hfresh : false = false →
      cdt.ensure_no_children bst (witSuN mn mu r wNow mt sl uw) (bwv (RRb + 32 * 53)) = ok (.Ok ()) →
        (0#u64 : U64) = 0#u64 := fun _ _ => rfl
  have hal : ∀ b ∈ Ub', Aligned b := fun b hb => (hUb hb).1
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  rcases S1aRtEnd.ofExec Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 (ut_decPreK (mn := mn) (mu := mu))
    (ut_sysPlaceK (mn := mn) (mu := mu)) source rfl (ut_poolNamed (mn := mn) (mu := mu))
    hal hfresh run with ⟨H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, E⟩ | same
  swap
  · rw [same, null1000] at hcc
    exact absurd hcc.symm hnn
  have vRR' : (bwv RRb).val = RRb := vRR
  have rootObj : HK (bwv RRb) = some (.other 18) := X.hg _ _ (w1H_cn vRR')
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR', p18] at h
    rw [v1000]
    omega
  have member : bwv (RRb + 32 * 1000) ∈ s1aRtSlots OS1 false nt us aligned win :=
    Or.inl (E.rt.creation.kin _ mem1000 offHole)
  obtain ⟨j, hj, -, new⟩ : ∃ j, j < win.val ∧ bwv (RRb + 32 * 1000) = djA dest off j ∧
      cc = newCapA nt.val (bjA aligned (zA nt.val us) j) us false := by
    rcases E.rt.capAt member hcc hnn hnu with ⟨-, -, old⟩ | new
    · exact absurd (null1000.symm.trans old).symm hnn
    · exact new
  obtain ⟨hnt, hbase, hus⟩ := hty new E.rt.creation.A.sc
  have hk : ∃ k, newKind nt.val us.val = some k ∧ H' (bwv UTb) = some k := by
    obtain ⟨k, hkk⟩ := hpin.kind us
    have hkk' : newKind nt.val us.val = some k := by rw [hnt]; exact hkk
    exact ⟨k, hkk', by rw [← hbase]; exact E.rt.creation.hn rfl j hj k hkk'⟩
  have ntm : nt = mn := UScalar.eq_of_val_eq hnt
  have hfam' : RtFam0 nt (bwv UTb) 20#u64 := by rw [ntm]; exact hfam
  exact ⟨q, a', H', OS1, Ub', Ac', s1, lo, hi, aligned, nt, us, dest, off, win, run, E, hnt, hus, absent, hk, hUb, Pp,
    E.chainD_fam Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 rfl hsp hfresh run hfam'.fam, hPp⟩

/-- **What a RAM Retype of one object leaves at the end state `q`** (Wave 36): the object is at `UTb` (`aligned = UTb`, window `1`), root slot `1000` holds the new cap `newCapA nt.val UTb us`, it is one of the end slots, and,
for a type that writes nothing but zeros (`¬ WKA nt`: not a TCB, VCPU or `HighVSpace`), every word of the object is zero at `q`. -/
def RtNewFacts (q : BS) (OS1 : Set U64) (aligned nt us win : U64) : Prop :=
  aligned = bwv UTb ∧ win.val = 1 ∧ capA bst q (bwv (RRb + 32 * 1000)) = newCapA nt.val (bwv UTb) us false ∧
  bwv (RRb + 32 * 1000) ∈ s1aRtSlots OS1 false nt us aligned win ∧
  (¬ WKA nt → ∀ b : U64, Aligned b → (bwv UTb).val ≤ b.val → b.val < (bwv UTb).val + 2 ^ (zA nt.val us).val →
    bL.mem q b = 0#u64)

set_option maxHeartbeats 8000000 in
/-- **Any bundle of the witness's Retype has the heap `HK` away from `UTb`** (module docstring: the window length is `1`). -/
theorem ut_rtEnd_heapN {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpin : UtPin mn mu ot sz) (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    {q : BS} {a' : WA} {H' : Heap} {OS1 Ub' Ac' : Set U64} {s1 : BS} {lo hi : Nat} {aligned nt us dest off win : U64}
    (run : untyped.decode bst AR1 (witSuN mn mu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
      (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a'))
    (E : S1aRtEnd bst HK (bootCs 1) (w1OS KB IB 1) ∅ Ub' w1U (H1).scs (witSuN mn mu r wNow mt sl uw)
      (IB : U64).val ((IB : U64).val + 1 * 8192) (bwv (RRb + 32 * 53)) (bwv UTb) 20#u64 0#u64 false witExtra
      H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = mn.val) :
    (∀ t, t ≠ bwv UTb → H' t = HK t) ∧ RtNewFacts q OS1 aligned nt us win := by
  obtain ⟨q1, a1, cc, run1, -, null1000, hcc, hnn, hnu, hty⟩ :=
    ut_retype_closedN hpin O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a
  obtain rfl : q1 = q := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (run1.symm.trans run))).2).1
  obtain ⟨q2, a2, _, _, _, _, _, _, cs, run2, hcur, hrel, hk, -, hrest⟩ := ut_decodeRelN hpin O OU U hsl hr a
  obtain rfl : q2 = q1 := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (run2.symm.trans run))).2).1
  have rtMem : slotIdx (bwv RTb) 0#u64 ∈ w1OS KB IB 1 := Or.inl (Or.inr ⟨0#u64, by simp, rfl⟩)
  have root0 : capA bst (witSuN mn mu r wNow mt sl uw) (slotIdx (bwv RTb) 0#u64) =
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
  have X := ut_ktOut (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have rootObj : HK (bwv RRb) = some (.other 18) := X.hg _ _ (w1H_cn vRR)
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR, p18] at h
    rw [v1000]
    omega
  have member : bwv (RRb + 32 * 1000) ∈ s1aRtSlots OS1 false nt us aligned win :=
    Or.inl (E.rt.creation.kin _ mem1000 offHole)
  -- slot `1000` is the `j0`-th destination of the creation
  obtain ⟨j0, hj0, at1000, new0⟩ : ∃ j, j < win.val ∧ bwv (RRb + 32 * 1000) = djA dest off j ∧
      cc = newCapA nt.val (bjA aligned (zA nt.val us) j) us false := by
    rcases E.rt.capAt member hcc hnn hnu with ⟨-, -, old⟩ | new
    · exact absurd (null1000.symm.trans old).symm hnn
    · exact new
  have base0 : bwv UTb = bjA aligned (zA nt.val us) j0 := ((hty new0 E.rt.creation.A.sc).2.1).symm
  -- no other destination: its slot would be next to `1000` and hold an Endpoint cap
  have winLt : win.val < 2 ^ 64 := by scalar_tac
  have noNext : ∀ j, j < win.val → ∀ i, 54 ≤ i → i < 8192 → i ≠ 1000 → (djA dest off j).val ≠ RRb + 32 * i := by
    intro j hj i h54 hi h1000 at_i
    have new := E.rt.creation.E.new j hj
    rw [hnt] at new
    exact ut_notCapOfRel hrel hcur root' hk hi h54 (hrest i hi (by omega) h1000) at_i _ hpin.nonNull new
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
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans E.rt.creation.A.aw E.rt.creation.A.pf
  have hA : aligned = bwv UTb := by
    apply UScalar.eq_of_val_eq
    have hb := (bj_facts hj0 hfit).1
    have b0 := base0
    rw [first] at hb b0
    have : (bwv UTb).val = aligned.val := by rw [b0]; simpa using hb
    omega
  have hwin : win.val = 1 := by
    by_contra hne
    have := one (win.val - 1) (by omega)
    omega
  refine ⟨heap, hA, hwin, ?_, member, fun hW b hb h1 h2 => ?_⟩
  · rw [hcc, new0, ← base0]
  · exact E.rt.creation.E.zero rfl hW b hb (by rw [hA]; exact h1) (by rw [hA, hwin]; omega)


set_option maxHeartbeats 8000000 in
/-- **The chain at the Retype state over `Ub = w1Ub`** (module docstring). -/
theorem ut_chainKUN_pp {mn mu : U64} {r mt sl : U64} {uw : U64 → U64} (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64, Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) ∧
      S1aChainD bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Ub (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (H1).scs S2Q (utTyK r mt sl uw Re bits) (witSuN mn mu r wNow mt sl uw) := by
  obtain ⟨Pp, hPp, D1⟩ := ut_chainK1_pp (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have X := w1K_out (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
  have X2 := ut_ktOut (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have P := SysPlace.addKt X (w1_sysPlace0 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 canon1.1
    canon1.2.1 canon1.2.2) ut_ktWin
  have sys := s2_sys (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have blk := BlkOK.addOther X2.addOKP (w1H_ok lay1)
    (s2_bxi (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).blk
  have d := DFB.addKt X (s2_dfb_lv (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).1
  obtain ⟨_, -, D'⟩ := S1aChainD.ofDFB D1 P d ⟨SysL.addKt X2 sys.1, SymL.addKt X2 sys.2⟩ blk
  -- the ASID-table words are kept
  have q := D1.ch.blk.1.choose_spec.choose_spec
  have F := TabF.of D1.I.del.vr q D1.ch.sys.ly.ksw P.core0
  have tab := TabKeep.ofW D1.I.del.vr d.w fun b hb =>
    hb.elim (fun g => DfW.notAsW P.heap F D1.I.del.vr (fun c hc => q.nodes c hc) g) False.elim
  -- and so are the slot words
  have osk : OSKeep bst (w1OS KB IB 1) (w1S KB IB 1 r wNow mt sl uw) (witSuN mn mu r wNow mt sl uw) := by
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
        bL.mem (witSuN mn mu r wNow mt sl uw) (wa y o) = bL.mem (w1S KB IB 1 r wNow mt sl uw) (wa y o) := fun o ho => by
      have v : (wa y o).val = y.val + o.val := wadd_val (by omega)
      exact ks_keep (c0 := WitMsg.retypeN mn mu) (by rw [v]; omega)
    exact ⟨ks_keep (c0 := WitMsg.retypeN mn mu) (by omega), word 8#u64 (by simp), word 16#u64 (by simp),
      word 24#u64 (by simp)⟩
  exact ⟨Pp, hPp,
    { ch := S1aChain.ofParts D'.ch.del D'.ch.fu D'.ch.vcc D'.ch.sys D'.ch.sym D'.ch.blk D'.ch.hc0 D'.ch.ts D'.ch.hks
        (S1aArmCol.ofTab tab D1.ch.col) (S1aCapCol.ofOSK osk D1.ch.kc) D'.ch.df D'.ch.r2 D'.ch.sep D'.ch.hik
      I := D'.I }⟩

/-- `ut_chainKUN_pp` without the value of the pool pages. -/
theorem ut_chainKUN {mn mu : U64} {r mt sl : U64} {uw : U64 → U64} (Re bits : U64 → Nat) (n : U64) :
    ∃ Pp : Set U64,
      S1aChainD bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Ub (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅
        {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) (H1).scs S2Q (utTyK r mt sl uw Re bits) (witSuN mn mu r wNow mt sl uw) := by
  obtain ⟨Pp, -, h⟩ := ut_chainKUN_pp (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  exact ⟨Pp, h⟩

set_option maxHeartbeats 8000000 in
/-- **Closed** (success path): the Retype's bundle with `Ub = w1Ub` (module docstring). -/
theorem ut_rtEndUN {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpin : UtPin mn mu ot sz) (hfam : RtFam0 mn (bwv UTb) 20#u64)
    (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (n : U64) (a : WA) :
    ∃ (q : BS) (a' : WA) (H' : Heap) (OS1 Ac' : Set U64) (s1 : BS) (lo hi : Nat) (aligned nt us dest off win : U64),
      untyped.decode bst AR1 (witSuN mn mu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      S1aRtEnd bst HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1U (H1).scs (witSuN mn mu r wNow mt sl uw)
        (IB : U64).val ((IB : U64).val + 1 * 8192) (bwv (RRb + 32 * 53)) (bwv UTb) 20#u64 0#u64 false witExtra
        H' OS1 Ac' s1 q lo hi aligned nt us dest off win ∧
      nt.val = mn.val ∧ (nt.val = 4 ∨ nt.val = 5 → us.val = mu.val) ∧ HK (bwv UTb) = none ∧
      (∃ k, newKind nt.val us.val = some k ∧ H' (bwv UTb) = some k) ∧ (∀ x, x ≠ bwv UTb → H' x = HK x) ∧
      RtNewFacts q OS1 aligned nt us win := by
  obtain ⟨q, a', cc, run, absent, null1000, hcc, hnn, hnu, hty⟩ :=
    ut_retype_closedN hpin O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a
  obtain ⟨_, D0⟩ := ut_chainKUN (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have X := ut_ktOut (mn := mn) (mu := mu) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have source : obj.Slot.cap bst (bwv (RRb + 32 * 53)) (witSuN mn mu r wNow mt sl uw) =
      ok (.Untyped (bwv UTb) 20#u64 0#u64 false) := (capA_eq _ _).trans (congrArg ok wit_capU)
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  rcases S1aRtEnd.ofExec Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 (ut_decPreK (mn := mn) (mu := mu))
    (ut_sysPlaceK (mn := mn) (mu := mu)) source rfl (ut_poolNamed (mn := mn) (mu := mu))
    (fun b hb => hb.1) (fun _ _ => rfl) run with ⟨H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, E⟩ | same
  swap
  · rw [same, null1000] at hcc
    exact absurd hcc.symm hnn
  have rootObj : HK (bwv RRb) = some (.other 18) := X.hg _ _ (w1H_cn vRR)
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR, p18] at h
    rw [v1000]
    omega
  have member : bwv (RRb + 32 * 1000) ∈ s1aRtSlots OS1 false nt us aligned win :=
    Or.inl (E.rt.creation.kin _ mem1000 offHole)
  obtain ⟨j, hj, -, new⟩ : ∃ j, j < win.val ∧ bwv (RRb + 32 * 1000) = djA dest off j ∧
      cc = newCapA nt.val (bjA aligned (zA nt.val us) j) us false := by
    rcases E.rt.capAt member hcc hnn hnu with ⟨-, -, old⟩ | new
    · exact absurd (null1000.symm.trans old).symm hnn
    · exact new
  obtain ⟨hnt, hbase, hus⟩ := hty new E.rt.creation.A.sc
  have hk : ∃ k, newKind nt.val us.val = some k ∧ H' (bwv UTb) = some k := by
    obtain ⟨k, hkk⟩ := hpin.kind us
    have hkk' : newKind nt.val us.val = some k := by rw [hnt]; exact hkk
    exact ⟨k, hkk', by rw [← hbase]; exact E.rt.creation.hn rfl j hj k hkk'⟩
  obtain ⟨heap, facts⟩ := ut_rtEnd_heapN hpin O OU U hsl hr a run E hnt
  exact ⟨q, a', H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, run, E, hnt, hus, absent, hk, heap, facts⟩

end

end Fl4ProofsA64.P3.Wit
