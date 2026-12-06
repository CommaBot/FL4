/-
P3 (aarch64, A64 P7, line `rich`, E5b): **`ptMapHi` / `ptMapS2` end-to-end at the rich post-`schedule` state.**

`JSyscallA.ptMapHiA` / `JSyscallA.ptMapS2A` (`Stage3T3ArmPtHiA`, `Stage3T3ArmPtS2A`) instantiated at `rich_syscallA`
(`P3/A64WitRichPostA`, cur = root); `fin` comes from `J.decodeFinA`. `hTO` / `hEO` are the record's `tabS1` / `tabExt`.

* `VsAg`: a state whose current thread, ASID-table word and `w1v` block words are `w1v`'s;
  `findRawG` .. `ptMapS2G`: `VsPremA`'s walks and FL4 runs, restated for any such state.

Named premises: [P] the arch's (`ArchTotal`, `MaxSpi`, `ArchPlat`, `S2IpaE`, `s2_ipa_bits = 40`), `OpaqueWA`-style
`s2IpaBits = 40`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichPostA
import Fl4ProofsA64.P3.A64WitVsArmsA
import Fl4ProofsA64.P3.Stage3T3ArmPtS2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- **A state with `w1v`'s VSpace words**: the current thread is the root TCB, the ASID table word and every word of the
`w1v` block (pool, tables, Stage-2 root, window) are `w1vM`'s. -/
structure VsAg (r now mt sl : U64) (uw : U64 → U64) (s : BS) : Prop where
  cur : bL.curW s = bwv RTn
  asid : bL.mem s (atAF KB 0#u64) = bwv PLb
  vs : ∀ {b : U64}, RRn + 397312 ≤ b.val → (b.val < RTn ∨ S2n ≤ b.val) → b.val < TVn →
    bL.mem s b = w1vM (w1M KB IB 1 r now mt sl uw) b

section gen
variable {r now mt sl : U64} {uw : U64 → U64} {s : BS}

theorem zeroG (ag : VsAg r now mt sl uw s) {b : U64} {n : Nat} (hb : b.val = n) (h1 : S2n ≤ n) (h2 : n < NEn)
    (h3 : n ≠ S2n) (h4 : n ≠ HWn + 4088) : bL.mem s b = 0#u64 := by
  rw [ag.vs (by omega) (Or.inr (by omega)) (by omega)]
  exact w1vM_zero (by omega) (by omega) (by omega) (by omega)

/-- **`find_asid_raw`** at ASID 2 (the Stage-2 root) and 3 (the window). -/
theorem findRawG (ag : VsAg r now mt sl uw s) {asid : U64} (h : asid = 2#u64 ∨ asid = 3#u64) :
    vspace.find_asid_raw bst s asid =
      ok (.Ok (if asid = 2#u64 then bwv (S2n + 1) else bwv (HWn + 2))) := by
  have hlo : asid.val < 512 := by rcases h with rfl | rfl <;> simp
  have b16 : asid >>> vspace.ASID_BITS = ok 0#u64 := by
    rcases h with rfl | rfl <;> simp [vspace.ASID_BITS] <;> rfl
  have b9 : asid >>> vspace.ASID_LOW_BITS = ok 0#u64 := by
    rcases h with rfl | rfl <;> simp [vspace.ASID_LOW_BITS] <;> rfl
  have m : (asid &&& 511#u64) = asid := by rcases h with rfl | rfl <;> rfl
  have t : vspace.asid_table bst s 0#u64 = ok (bwv PLb) := by
    rw [asid_table_eq, show (0#u64 &&& 127#u64) = 0#u64 from rfl]
    exact congrArg ok (ag.asid)
  have pv : (bwv PLb).val = PLn := vPL
  have pa : wa (bwv PLb) (core.num.U64.wrapping_mul asid 8#u64) = peAF (bwv PLb) asid := rfl
  have pe : (peAF (bwv PLb) asid).val = PLn + 8 * asid.val := by
    rw [peAF_valA (by rw [pv]; norm_num) hlo, pv]
  have word : bL.mem s (peAF (bwv PLb) asid) = if asid = 2#u64 then bwv (S2n + 1) else bwv (HWn + 2) := by
    rw [ag.vs (by omega) (Or.inl (by omega)) (by omega), w1v_poolW lay1 hlo]
    rcases h with rfl | rfl <;> simp
  have pne : bwv PLb ≠ 0#u64 := fun e => by have := congrArg UScalar.val e; rw [pv] at this; simp at this
  have wne : (if asid = 2#u64 then bwv (S2n + 1) else bwv (HWn + 2)) ≠ 0#u64 := by
    intro e
    have := congrArg UScalar.val e
    split_ifs at this <;> rw [bwv_val (by norm_num)] at this <;> simp at this
  unfold vspace.find_asid_raw
  rw [b16, bind_ok, if_neg (by simp), b9, bind_ok, t, bind_ok, if_neg pne]
  simp only [lift, bind_ok, m, pa, LawfulStore.read_eq, word]
  rw [if_neg wne]

/-- **`hrt`**: the Stage-2 root cap resolves. -/
theorem eptRootG (ag : VsAg r now mt sl uw s) :
    ept.root bst s (.Ept (bwv S2n) 0#u64 true 2#u64 0#u64) 1#u64 =
      ok (core.result.Result.Ok (bwv S2n, 2#u64)) := by
  have f := findRawG ag
    (asid := 2#u64) (Or.inl rfl)
  rw [if_pos rfl] at f
  have tag : (bwv (S2n + 1) &&& vspace.ROOT_TAG) = vspace.ROOT_S2 := by
    simp only [vspace.ROOT_TAG, vspace.ROOT_S2]; rfl
  have un : (bwv (S2n + 1) &&& ~~~ vspace.ROOT_TAG) = bwv S2n := by simp only [vspace.ROOT_TAG]; rfl
  have fd : ept.find bst s 2#u64 = ok (.Ok (bwv S2n)) := by
    unfold ept.find
    rw [f, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, tag, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, un]
  unfold ept.root
  simp [fd, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
  rfl

/-- The window cap resolves (`map_high_page_table`'s `check_high_vspace`). -/
theorem checkHighG (ag : VsAg r now mt sl uw s) :
    vspace.check_high_vspace bst s (.HighVSpace (bwv HWn) true 3#u64) 1#u64 =
      ok (core.result.Result.Ok (bwv HWn, 3#u64)) := by
  have f := findRawG ag
    (asid := 3#u64) (Or.inr rfl)
  rw [if_neg (by decide)] at f
  have tag : (bwv (HWn + 2) &&& vspace.ROOT_TAG) = vspace.ROOT_HIGH := by
    simp only [vspace.ROOT_TAG, vspace.ROOT_HIGH]; rfl
  have un : (bwv (HWn + 2) &&& ~~~ vspace.ROOT_TAG) = bwv HWn := by simp only [vspace.ROOT_TAG]; rfl
  have fd : vspace.find_high_asid bst s 3#u64 = ok (.Ok (bwv HWn)) := by
    unfold vspace.find_high_asid
    rw [f, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, tag, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, un]
  unfold vspace.check_high_vspace
  simp [fd]

theorem lookupHiG (ag : VsAg r now mt sl uw s) :
    vspace.lookup_pt_slot bst s (bwv HWn) VAhi =
      ok { slot := peAF (bwv H1n) (idxA VAhi 30#u64), shift := 30#u64 } := by
  have i39 : idxA VAhi 39#u64 = 511#u64 := by
    apply UScalar.eq_of_val_eq; rw [idxA_val]; rfl
  have i30 : (idxA VAhi 30#u64).val = 384 := by rw [idxA_val]; rfl
  have top : vspace.TOP_LEVEL_SHIFT = 39#u64 := by simp [vspace.TOP_LEVEL_SHIFT]
  have w0 : bL.mem s (peAF (bwv HWn) 511#u64) = bwv (tabE H1n) := by
    have v : (peAF (bwv HWn) 511#u64).val = HWn + 4088 := by
      rw [peAF_valA (by rw [vHW]; norm_num) (by decide), vHW]; rfl
    rw [ag.vs (by omega) (Or.inr (by omega)) (by omega)]
    exact w1vM_wl v
  have w1 : bL.mem s (peAF (bwv H1n) (idxA VAhi 30#u64)) = 0#u64 := by
    have v : (peAF (bwv H1n) (idxA VAhi 30#u64)).val = H1n + 3072 := by
      rw [peAF_valA (by rw [vH1]; norm_num) (by omega), vH1, i30]
    exact zeroG ag v (by omega) (by omega) (by omega) (by omega)
  unfold vspace.lookup_pt_slot
  rw [top, entry_addr_eqA _ _ _ (by simp), bind_ok, i39,
    loop_cont (body_tab (t := H1n) (lv1 := 2#u64) (sh1 := 30#u64) (Or.inr rfl) (by simp) (by decide) w0
      (by rfl) (by rfl) (by simp)),
    loop_done (body_zero (by simp) (by decide) w1), bind_ok]
  rfl

theorem ptMapHiG (ag : VsAg r now mt sl uw s) :
    ∃ s3, vspace.map_high_page_table bst s (rsV (53 + 1 + 3)) (bwv UPn)
      (.HighVSpace (bwv HWn) true 3#u64) VAhi = ok (core.result.Result.Ok (), s3) := by
  have base : fl4_abi.consts.HIGH_VSPACE_BASE = VAhi := by simp [fl4_abi.consts.HIGH_VSPACE_BASE]
  have topv : fl4_abi.consts.HIGH_VSPACE_TOP = 18446744056529682432#u64 := by
    simp [fl4_abi.consts.HIGH_VSPACE_TOP]
  have w1 : bL.mem s (peAF (bwv H1n) (idxA VAhi 30#u64)) = 0#u64 := by
    have i30 : (idxA VAhi 30#u64).val = 384 := by rw [idxA_val]; rfl
    have v : (peAF (bwv H1n) (idxA VAhi 30#u64)).val = H1n + 3072 := by
      rw [peAF_valA (by rw [vH1]; norm_num) (by omega), vH1, i30]
    exact zeroG ag v (by omega) (by omega) (by omega) (by omega)
  exact map_high_ok (by rw [cur_thread_ok, ag.cur]) (checkHighG ag) (by rw [base]; exact lt_irrefl _)
    (by rw [topv]; scalar_tac) (lookupHiG ag) w1

theorem lookupS2ptG (ag : VsAg r now mt sl uw s) :
    ept.lookup_slot bst s (bwv S2n) IPApt 40#u64 =
      ok { slot := peAF (bwv S2n) 1#u64, shift := 30#u64 } := by
  have i1 : idxME IPApt 30#u64 10 = 1#u64 := by apply UScalar.eq_of_val_eq; rfl
  have w : bL.mem s (peAF (bwv S2n) 1#u64) = 0#u64 := by
    have v : (peAF (bwv S2n) 1#u64).val = S2n + 8 := by
      rw [peAF_valA (by rw [vS2]; norm_num) (by decide), vS2]; rfl
    exact zeroG ag v (by omega) (by omega) (by omega) (by omega)
  unfold ept.lookup_slot
  rw [eptGeom40, bind_ok]
  simp only []
  rw [eptTop _ _ i1, bind_ok]
  simp only [lift, bind_ok]
  rw [ept_lookup_loopE, show core.num.U64.wrapping_sub 3#u64 1#u64 = 2#u64 from rfl,
    loop_done (body_zero (by simp) (by decide) w), bind_ok]
  rfl

/-- **`ptMapS2`'s run.** -/
theorem ptMapS2G (ag : VsAg r now mt sl uw s) {A : Type} (ar : machine.Arch A) (a : A) (hA : P0.ArchTotal ar)
    (hI : ar.s2_ipa_bits a = ok 40#u64) :
    ∃ s3 a3, ept.map_table bst ar s a (bwv S2n) 2#u64 IPApt (bwv UPn) (rsV (53 + 1 + 3)) =
      ok (core.result.Result.Ok (), s3, a3) := by
  have hS := LawfulStore.total (st := bst)
  have dv : ept.D_VALID = ok 1#u64 := eq_of_spec_fd P0.Consts.ept.D_VALID.spec
  have ne1 : ¬ (30#u64 : U64) = ept.PAGE_BITS := by simp [ept.PAGE_BITS]
  have w : bL.mem s (peAF (bwv S2n) 1#u64) = 0#u64 := by
    have v : (peAF (bwv S2n) 1#u64).val = S2n + 8 := by
      rw [peAF_valA (by rw [vS2]; norm_num) (by decide), vS2]; rfl
    exact zeroG ag v (by omega) (by omega) (by omega) (by omega)
  have z : (0#u64 &&& 1#u64) = 0#u64 := rfl
  suffices h : ept.map_table bst ar s a (bwv S2n) 2#u64 IPApt (bwv UPn) (rsV (53 + 1 + 3))
      ⦃ x => x.1 = core.result.Result.Ok () ⦄ by
    obtain ⟨⟨c, s3, a3⟩, e, hc⟩ := spec_exists_u h
    exact ⟨s3, a3, by rw [e]; simp only at hc; rw [hc]⟩
  unfold ept.map_table
  rw [hI, bind_ok, ipaLimit40, bind_ok, if_neg (by scalar_tac), lookupS2ptG ag, bind_ok]
  simp only []
  rw [if_neg ne1, bL.read_eq, bind_ok, w, dv, bind_ok]
  simp only [lift, bind_ok, z]
  rw [if_neg (by simp)]
  step*


end gen

/-! ## The rich post-`schedule` state -/

section s2
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => richWS c0 1 r now mt sl uw
local notation "S1" => richS KB IB 1 r now mt sl uw
local notation "RT" => (bwv RTb)

theorem memV2 {b : U64} (h : RRn + 397312 ≤ b.val) (h' : b.val < RTn ∨ S2n ≤ b.val) (h2 : b.val < TVn) :
    bL.mem S2 b = w1vM (w1M KB IB 1 r now mt sl uw) b := by
  have hw : ¬ WitW b := by unfold WitW; omega
  rw [RP.mem2 hw, richMem, richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact w1vFM_out (by omega)

theorem vsAg_s2 : VsAg r now mt sl uw S2 where
  cur := RP.curW2
  asid := by
    have v : (atAF KB 0#u64).val = KBn + 772352 := by rw [atAF_valA lay1.w0.kbw (by simp)]; simp
    have hw : ¬ WitW (atAF KB 0#u64) := by unfold WitW; omega
    rw [RP.mem2 hw, richMem, richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    show w1vFM 1 _ _ = _
    rw [w1vFM_out (Or.inl (by omega)), w1v_asidW lay1 (by simp)]; simp
  vs := fun h h' h2 => memV2 h h' h2

end s2

end

end Fl4ProofsA64.P3.Wit
