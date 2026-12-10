/-
P3 (aarch64, A64 P7, line `rich`, E5b): **`ptMapHi` / `ptMapS2` end-to-end at the rich post-`schedule` state.**

`JSyscallA.ptMapHiA` / `JSyscallA.ptMapS2A` (`Stage3T3ArmPtHiA`, `Stage3T3ArmPtS2A`) instantiated at `rich_syscallA`
(`P3/A64WitRichPostA`, cur = root); `fin` comes from `J.decodeFinA`. `hTO` / `hEO` are the record's `tabS1` / `tabExt`.

* `VsAg`: a state whose current thread, ASID-table word and `w1v` block words are `w1v`'s;
  `findRawG` .. `ptMapS2G`: `VsPremA`'s walks and FL4 runs, restated for any such state.

* `rich_ptMapHi_wit`, `rich_ptMapS2_wit`: the two arms' conclusions at `rich_syscallA` (cur = root; messages `MsgHi`,
  `MsgS2` carry `MR0` only: the decode-site facts do not read the other registers).

No [J] binder left: `hTO` / `hEO` are the record's `tabS1` / `tabExt`, `fin` is `J.decodeFinA`'s.
Named premises: [P] the arch's (`ArchTotal`, `MaxSpi`, `ArchPlat` with `ipa = 40`, `S2IpaE`, `s2_ipa_bits = 40`),
`fl4A64Platform.s2IpaBits = 40`, `numNodes = 1` and `rich_syscallA`'s. New module; no existing statement changed.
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
  asid : bL.mem s (atAF (bL.ksb s) 0#u64) = bwv PLb
  vs : ∀ {b : U64}, Aligned b → RRn + 397312 ≤ b.val → (b.val < RTn ∨ S2n ≤ b.val) → b.val < TVn →
    bL.mem s b = w1vM (w1M KB IB 1 r now mt sl uw) b

section gen
variable {r now mt sl : U64} {uw : U64 → U64} {s : BS}

theorem zeroG (ag : VsAg r now mt sl uw s) {b : U64} {n : Nat} (hb : b.val = n) (h1 : S2n ≤ n) (h2 : n < NEn)
    (h3 : n ≠ S2n) (h4 : n ≠ HWn + 4088) : bL.mem s b = 0#u64 := by
  by_cases hal : Aligned b
  swap; exact BS.m_un _ hal
  rw [ag.vs hal (by omega) (Or.inr (by omega)) (by omega)]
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
    rw [ag.vs (b := peAF (bwv PLb) asid) (by show (peAF (bwv PLb) asid).val % 8 = 0; rw [pe]; omega) (by omega) (Or.inl (by omega)) (by omega), w1v_poolW lay1 hlo]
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
    rw [ag.vs (b := peAF (bwv HWn) 511#u64) (by show (peAF (bwv HWn) 511#u64).val % 8 = 0; rw [v]) (by omega) (Or.inr (by omega)) (by omega)]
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

theorem memV2 {b : U64} (hal : Aligned b) (h : RRn + 397312 ≤ b.val) (h' : b.val < RTn ∨ S2n ≤ b.val) (h2 : b.val < TVn) :
    bL.mem S2 b = w1vM (w1M KB IB 1 r now mt sl uw) b := by
  have hw : ¬ WitW b := by unfold WitW; omega
  rw [RP.mem2 hw, richMem hal, richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact w1vFM_out (by omega)

theorem vsAg_s2 : VsAg r now mt sl uw S2 where
  cur := RP.curW2
  asid := by
    show bL.mem S2 (atAF KB 0#u64) = _
    have v : (atAF KB 0#u64).val = KBn + 772352 := by rw [atAF_valA lay1.w0.kbw (by simp)]; simp
    have hw : ¬ WitW (atAF KB 0#u64) := by unfold WitW; omega
    rw [RP.mem2 hw, richMem (by show (atAF KB 0#u64).val % 8 = 0; rw [v]), richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    show w1vFM 1 _ _ = _
    rw [w1vFM_out (Or.inl (by omega)), w1v_asidW lay1 (by simp)]; simp
  vs := fun hal h h' h2 => memV2 hal h h' h2

/-! ## Reads at `S2` -/

theorem rs2 {x : U64} {i : Nat} (hi : i < 8192) (hx : x.val = RRb + 32 * i) : capA bst S2 x = capA bst S1 x := by
  have h8 : (wa x 8#u64).val = RRb + 32 * i + 8 := by rw [wa_valm, hx]; simp; omega
  unfold capA
  rw [RP.ks_keep (b := x) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    RP.ks_keep (b := wa x 8#u64) (Or.inr (Or.inl ⟨by omega, by omega⟩))]

theorem cap2_new {k : Nat} (hk : k < 5) : capA bst S2 (rsV (53 + 1 + k)) = newC k := by
  rw [rs2 (i := 53 + 1 + k) (by omega) (rsV_val (by omega))]
  exact capR_newR lay1 hk

theorem ts2 {i : U64} (hi : i.val < 7) :
    capA bst S2 (slotIdx RT i) = capA bst (w1S KB IB 1 r now mt sl uw) (slotIdx RT i) := by
  have v : (slotIdx RT i).val = RTb + 32 * i.val := by
    have e : slotIdx RT i = ts i := rfl
    rw [e, ts_val (by omega)]; omega
  rw [RP.capS2_ts hi, richCapR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    capV_keep (by omega) (by omega) (by omega) (by omega)]

theorem slotCov2 {j : Nat} (hj : j < 8192) : SlotCov bst (richOS KB IB 1) S2 (rsV j) := by
  have hz : slotIdx RT 0#u64 ∈ richOS KB IB 1 := Or.inl (Or.inl (Or.inr ⟨0#u64, by simp, rfl⟩))
  refine ⟨_, hz, bwv RRn, 13#u64, 51#u64, 0#u64, ?_, bwv j, ?_, ?_⟩
  · rw [ts2 (by simp), cap_rt lay1 (i := 0#u64) (by simp)]; rfl
  · rw [bwv_val (by omega)]; simp; omega
  · apply UScalar.eq_of_val_eq
    have a : (bwv j).val = j := bwv_val (by omega)
    have b : (bwv RRn).val = RRn := bwv_val (by norm_num)
    rw [slotIdx_valG (by rw [a, b]; omega), a, b, rsV_val hj]

theorem hnvm2 : bL.mem S2 (stA (bL.curW S2)) ≠ sched.TS_RUNNING_VM := by
  rw [RP.curW2, RP.stA2 RP.rtMem1, RP.rt_stA1]
  intro h
  have := congrArg UScalar.val h
  simp [sched.TS_RUNNING_VM] at this

theorem reg2 (i : U64) (hi : i.val < 6) : obj.Tcb.reg bst RT S2 i = ok (witRtW c0 (256 + 8 * i.val)) := by
  rw [tcb_reg_eqA]
  have v : (regWA RT i).val = RTb + (256 + 8 * i.val) := by
    have h := Endp.regA_val (t := RT) (i := i) RP.rtAddr (by omega)
    rw [vRT] at h
    show (Endp.regA RT i).val = _
    omega
  refine congrArg ok ?_
  have h : bL.mem S2 (regWA RT i) = RP.richRtW c0 (256 + 8 * i.val) :=
    RP.wit_rtWords (regWA RT i) (256 + 8 * i.val) (by omega) (by omega) (by rw [v, vRT])
  rw [h]; unfold RP.richRtW; rw [if_neg (by omega)]

theorem arg2 (buf : U64) : msg.syscall_arg bst S2 RT buf 0#u64 = ok c0.x2 := by
  unfold msg.syscall_arg
  rw [show msg.N_MSG_REGISTERS = 4#u64 by simp [msg.N_MSG_REGISTERS], if_pos (by decide),
    show msg.msg_register 0#u64 = ok 2#u64 by simp [msg.msg_register, layout.reg.X2], bind_ok,
    reg2 2#u64 (by decide)]
  simp [witRtW]

theorem ktTcbs {t : U64} (h : t ∈ (KtH (richH KB IB 1) {bwv KTb}).tcbs) : t ∈ (richH KB IB 1).tcbs := by
  rcases Heap.add_eq_some.1 h with ⟨-, e⟩ | ⟨-, e⟩
  · cases e
  · exact e

theorem kh_up : (richWSA c0 KB IB 1 now mt sl uw).kheap (specPtr (bwv UPn)) = some (.archObj (.pageTable w1vPtA)) := by
  have n : ∀ x : U64, x.val ≠ UPn → specPtr (bwv UPn) ≠ specPtr x := fun x hx e => by
    have := congrArg UScalar.val (specPtr_inj e); rw [vUP] at this; exact hx this.symm
  show Function.update _ _ _ (specPtr (bwv UPn)) = _
  rw [Function.update_of_ne (n _ (by rw [vRT']; omega))]
  unfold richKA
  rw [if_neg (n _ (by rw [vTV]; omega)), if_neg (n _ (by rw [vVR]; omega)), if_neg (n _ (by rw [vVB]; omega)),
    if_neg (n _ (by rw [vRT']; omega)), if_neg (n _ (by rw [vRR]; omega)), if_neg (n _ (by rw [vFR]; omega))]
  exact w1vK_up

/-- **`UnmPtA` of the unmapped table at `S2`** (`ptMapHi`, `ptMapS2`). -/
theorem unmPt2 : UnmPtA w1Tb w1vY (richOS KB IB 1) (KtH (richH KB IB 1) {bwv KTb}).tcbs (bL.mem S2)
    (richWSA c0 KB IB 1 now mt sl uw) (bwv UPn) := by
  have hkb := lay1.kbR
  have hib := lay1.ibR
  have pv : ∀ i : U64, i.val < 512 → (peAF (bwv UPn) i).val = UPn + 8 * i.val := fun i hi => by
    rw [peAF_valA (by rw [vUP]; norm_num) hi, vUP]
  refine ⟨fun h => ?_, by rw [vUP]; norm_num, fun y hy e => ?_, ?_, fun i hi => ?_, fun i hi ⟨y, hy, h1, h2⟩ => ?_,
    fun i hi t ht => ?_, ⟨w1vPtA, kh_up, rfl, fun _ _ => rfl⟩⟩
  · have := w1Tb_val h; rw [vUP] at this; omega
  · obtain rfl : y = bwv HWn := hy
    rw [waHW] at e
    have := congrArg UScalar.val e
    rw [vH1, vUP] at this; omega
  · have e : (core.num.U64.wrapping_sub (bwv UPn) layout.PPTR_BASE).val = UPn - 18446603336221196288 := by
      have b : (layout.PPTR_BASE : U64) = 18446603336221196288#u64 := by simp [layout.PPTR_BASE]
      rw [b]; rfl
    rw [e]; norm_num
  · rw [zeroG vsAg_s2 (pv i hi) (by omega) (by omega) (by omega) (by omega)]
    exact dBitA_zero 0
  · have a := pv i hi
    rcases hy with hy | ⟨k, hk, ey⟩
    · have : y.val + 32 ≤ RRn + 262144 ∨ y.val + 32 ≤ RTn + 224 := by
        rcases w1OS_val lay1 hy with ⟨t, c, k, -, hc, et, hk, -, ex⟩ | ⟨k, hk, -, ex⟩ | ⟨k, hk, ex⟩ | ⟨j, hj, -, ex⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      omega
    · have := slotIdx_val (t := bwv TVn) (by rw [vTV]; norm_num) (i := k) (by omega)
      rw [← ey, vTV] at this
      omega
  · rw [pv i hi]
    rcases RP.tcbLoc (ktTcbs ht) with ⟨h1, h2⟩ | e | e
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)


end s2

/-! ## The two arms -/

/-- `ptMapHi`'s message: `MR0` is the window address (the other registers do not enter the arm's premises). -/
abbrev MsgHi : WitMsg := ⟨0#u64, 0#u64, VAhi, 0#u64, 0#u64, 0#u64, 0#u64⟩
/-- `ptMapS2`'s message: `MR0 = 2^30`. -/
abbrev MsgS2 : WitMsg := ⟨0#u64, 0#u64, IPApt, 0#u64, 0#u64, 0#u64, 0#u64⟩

theorem absRr57 : AbsSlotA (richThA KB IB 1) (w1RrSlotA (53 + 1 + 3)) :=
  rich_absLift layA layK lay1 ⟨bwv RRn, rfl, Or.inl (by
    rw [show (w1RrSlotA (53 + 1 + 3)).2.length = 13 from length_bitsOfA (53 + 1 + 3) 13]; exact w1ThA_rr)⟩

theorem extra1 (x0 : U64) : ∀ x ∈ (extraV x0).val, x ≠ 0#u64 → x = x0 := by
  intro x hx hne
  have e : (extraV x0).val = [x0, 0#u64, 0#u64] := rfl
  rw [e] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h
  · exact h
  · exact absurd h hne
  · exact absurd h hne

/-- **`ptMapHi` end to end at the rich post-`schedule` state** (module docstring). [P] the arch premises. -/
theorem rich_ptMapHi_wit (ar : machine.Arch Unit) (hA : P0.ArchTotal (w1Ar ar)) (hM : MaxSpi (w1Ar ar))
    (hPl : ArchPlat (w1Ar ar)) (hn : hPl.ipa.val = 40) (r now mt sl : U64) (uw : U64 → U64)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    ∃ (s3 : BS) (σ3 : Fl4SpecA64.State Unit) (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nL : Nat),
      JStage3A bst (fun _ _ => True)
        { richWZA KB IB 1 with
          S1 := insert (bwv UPn) (XSetsA.S1 (richWZA KB IB 1)),
          Lv := Function.update (XSetsA.Lv (richWZA KB IB 1)) (bwv UPn) nL }
        (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U Ac' w1Pp Tb' Lv' (IB : U64).val
        ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (Fl4ProofsA64.P3.Endp.w1SchedScCoreA IB) 1 (J5A bst)
        (J7A bst (J7R2A bst (w1Ar ar) hPl.ipa)) s3 () σ3 (richMA IB 1) := by
  have J := RP.rich_syscallA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) MsgHi ar hPl.ipa h1 hsl hr hI hn
  have ag := vsAg_s2 (c0 := MsgHi) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  obtain ⟨s3, hres⟩ := ptMapHiG ag
  have c := cteV layA layK lay1 (j := 53 + 1 + 3) (by norm_num)
  obtain ⟨x, iv, σ3, Ac', Tb', Lv', nL, -, -, -, -, J3, -⟩ := JSyscallA.ptMapHiA (hA := hA) (hM := hM) (hPl := hPl)
    (J := J) (hfm := rfl) (hnvm := hnvm2) (hTO := J.toJStage3A.tabS1) (hEO := J.toJStage3A.tabExt)
    (cte := w1RrSlotA (53 + 1 + 3)) (hab := absRr57) (hcap := by rw [c.2.1]; exact cap2_new (k := 3) (by norm_num))
    (UP := unmPt2) (hS2 := (upNotS2 lay1).1) (hY := (upNotS2 lay1).2) (length := 2#u64) (buf := 0#u64)
    (extra := extraV (rsV (53 + 1 + 1))) (x0 := rsV (53 + 1 + 1))
    (hx := extraR layA layK lay1 (richWS MsgHi 1 r now mt sl uw) (j := 53 + 1 + 1) (by norm_num)) (hlen := by decide) (p1 := bwv HWn)
    (asid1 := 3#u64) (mp1 := true) (h16 := by decide) (hx0c := cap2_new (k := 1) (by norm_num))
    (vaddr := VAhi) (h0 := by rw [RP.curW2]; exact arg2 0#u64) (hD := rfl)
    (hres := by rw [c.2.1]; exact hres)
    (hcov := by rw [c.2.1]; exact slotCov2 (by norm_num))
    (hext := fun x hx hne => by rw [extra1 _ x hx hne]; exact Or.inl (rsV_os (by norm_num)))
    (hSC := fun x hx hne => by rw [extra1 _ x hx hne]; exact slotCov2 (by norm_num))
  exact ⟨s3, σ3, Ac', Tb', Lv', nL, J3⟩

/-- **`ptMapS2` end to end at the rich post-`schedule` state** (module docstring). [P] the arch premises. -/
theorem rich_ptMapS2_wit (ar : machine.Arch Unit) (hA : P0.ArchTotal (w1Ar ar)) (hM : MaxSpi (w1Ar ar))
    (hPl : ArchPlat (w1Ar ar)) (hn : hPl.ipa.val = 40) (hIpa : S2IpaE (w1Ar ar) ())
    (hI40 : (w1Ar ar).s2_ipa_bits () = ok 40#u64) (r now mt sl : U64) (uw : U64 → U64)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    ∃ (s3 : BS) (a3 : Unit) (σ3 : Fl4SpecA64.State Unit) (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nS : Nat),
      JStage3A bst (fun _ _ => True)
        { richWZA KB IB 1 with
          T2 := insert (bwv UPn) (XSetsA.T2 (richWZA KB IB 1)),
          Sh2 := Function.update (XSetsA.Sh2 (richWZA KB IB 1)) (bwv UPn) nS }
        (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U Ac' w1Pp Tb' Lv' (IB : U64).val
        ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (Fl4ProofsA64.P3.Endp.w1SchedScCoreA IB) 1 (J5A bst)
        (J7A bst (J7R2A bst (w1Ar ar) hPl.ipa)) s3 a3 σ3 (richMA IB 1) := by
  have J := RP.rich_syscallA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) MsgS2 ar hPl.ipa h1 hsl hr hI hn
  have ag := vsAg_s2 (c0 := MsgS2) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  obtain ⟨s3, a3, hres⟩ := ptMapS2G ag (w1Ar ar) () hA hI40
  have c := cteV layA layK lay1 (j := 53 + 1 + 3) (by norm_num)
  have lim : Fl4SpecA64.s2IpaLimit.toNat < 2 ^ 47 := by
    unfold Fl4SpecA64.s2IpaLimit
    rw [hI]
    decide
  obtain ⟨x, iv, σ3, Ac', Tb', Lv', nS, -, -, -, -, J3, -⟩ := JSyscallA.ptMapS2A (hA := hA) (hM := hM) (hPl := hPl)
    (J := J) (hfm := rfl) (hnvm := hnvm2) (hTO := J.toJStage3A.tabS1) (hEO := J.toJStage3A.tabExt)
    (hIpa := hIpa) (hIpa47 := lim) (cte := w1RrSlotA (53 + 1 + 3)) (hab := absRr57)
    (hcap := by rw [c.2.1]; exact cap2_new (k := 3) (by norm_num))
    (UP := unmPt2) (hS2 := (upNotS2 lay1).1) (hY := (upNotS2 lay1).2) (length := 2#u64) (buf := 0#u64)
    (extra := extraV (rsV (53 + 1 + 0))) (x0 := rsV (53 + 1 + 0))
    (hx := extraR layA layK lay1 (richWS MsgS2 1 r now mt sl uw) (j := 53 + 1 + 0) (by norm_num)) (hlen := by decide) (vp := bwv S2n)
    (vasid := 2#u64) (vva := 0#u64) (ha16 := by decide) (hx0c := cap2_new (k := 0) (by norm_num))
    (vaddr := IPApt) (h0 := by rw [RP.curW2]; exact arg2 0#u64) (hD := rfl) (hrt := eptRootG ag)
    (hres := by rw [c.2.1]; exact hres)
    (hcov := by rw [c.2.1]; exact slotCov2 (by norm_num))
    (hext := fun x hx hne => by rw [extra1 _ x hx hne]; exact Or.inl (rsV_os (by norm_num)))
    (hSC := fun x hx hne => by rw [extra1 _ x hx hne]; exact slotCov2 (by norm_num))
  exact ⟨s3, a3, σ3, Ac', Tb', Lv', nS, J3⟩


end

end Fl4ProofsA64.P3.Wit
