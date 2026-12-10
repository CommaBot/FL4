/-
P3 (aarch64, E0.5 step E): **non-vacuity witness of `ARMPageDeriveSubframe`, part 1** — the decode site at `w1vR`
(`P3/A64WitVsPremA`): the `Large` frame cap of new slot 4 (`newC 4`, 2 MiB at `FRn`) in root CNode slot `57 + nc`, the extra
cap the root CNode cap (root slot 2), `node_depth = 0`, `first = 60 + nc` (empty slots), `offset = 0`, `count = 2`,
mask `3`, six message words (`X2..X4` registers, the root IPC buffer words 5 and 6 of `uw`).

* `wit_sub_empty`, `wit_sub_x0`, `wit_sub_win`: the cap readings (window slots `Null`, the root CNode cap in slot 2);
* `wit_sub_args`: message words 3 (`X5 = 0`), 4 (`count`), 5 (`mask`); `wit_sub_dest`: `subframe_dest` answers `Ok root`;
  `ee_run_ok` (general): `ensure_empty_run` answers `Ok` on a `Null` window;
* `wit_sub_dec`: `vspace::derive_subframe` runs through its whole decode (ex0, `len >= 6`, `large_ram_frame`, offset/count
  checks, `subframe_dest`, `ensure_empty_run`, mask, Restart) and reaches `insert_subframes` on the Restart state;
* `wit_sub_ins`: the pure inputs of `JStage3A.subframesA` (`hAs`, `hth`, `hr`, `hfpC`, `hfpAl`, `hvm`, `hoff`, `hfc`, `hoff4`,
  `hsrc`, `hall`, `hdo`). Not done here: `SubInv` (needs `SysL`/`SymL`/`BlkOK` at `w1vS`, not proved there) and the arm-level
  witness (waits for step D).

No named premise beyond `w1vR`'s layout (`BootLayA`, `BootKsA`, `BootLay1`). New module.
-/
import Fl4ProofsA64.P3.A64WitVsArmsA
import Fl4ProofsA64.P3.Stage3ArmSubframeA
import Fl4ProofsA64.P3.W1UserBytesA
import Fl4ProofsA64.P1.S1aSubRun
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- The window's first slot, `60 + nc`, as a word. -/
def firstS (nc : Nat) : U64 := ⟨BitVec.ofNat 64 (60 + nc)⟩

theorem firstS_val (h : nc ≤ 128) : (firstS nc).val = 60 + nc := by
  show (BitVec.ofNat 64 (60 + nc)).toNat = _
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

section sub
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
local notation "SR" => w1vR kb ib nc r now mt sl uw 0#u64 0#u64 (firstS nc)

/-- Root CNode slot `j ≥ 58 + nc` is `Null`. -/
theorem wit_sub_empty (P : BootLay1 kb ib nc) {j : Nat} (h1 : 58 + nc ≤ j) (h2 : j < 8192) :
    capA bst SR (rsV j) = .Null := by
  have h128 := P.w0.nc128
  rw [capR_keep P (rsV_os h2)]
  rcases capV_split P (rsV_os h2) with e | ⟨k, hk, hx, -, -⟩
  · rw [e, cap_root P h2 (by rw [rsV_val h2])]
    unfold capOf
    rw [slotC_hi (by omega), tailC_big (by omega)]
  · rw [rsV_val h2] at hx; omega

/-- The extra cap, root slot 2, is the root CNode cap. -/
theorem wit_sub_x0 (P : BootLay1 kb ib nc) :
    capA bst SR (rsV 2) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
  have h128 := P.w0.nc128
  rw [capR_keep P (rsV_os (by omega))]
  rcases capV_split P (rsV_os (j := 2) (by omega)) with e | ⟨k, hk, hx, -, -⟩
  · rw [e, cap_root P (i := 2) (by omega) (by rw [rsV_val (by omega)])]
    unfold capOf
    rw [slotC_lo (by omega)]
    rfl
  · rw [rsV_val (by omega)] at hx; omega

/-- The root IPC buffer's words are `uw` at the witness. -/
theorem wit_sub_ipb (P : BootLay1 kb ib nc) {k : U64} (hk : k.val < 128) :
    bL.mem SR (bufW (bwv IPb) k) = uw (bufW (bwv IPb) k) := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have hv := bufW_ipb hk
  rw [memR_keep (by omega) (by omega), memV_keep (by omega) (by omega) (by omega) (by omega)]
  exact (w1S_m (by show (bufW (bwv IPb) k).val % 8 = 0; rw [hv]; omega)).trans (w1M_ipbA P hk)

/-- Message words 3, 4, 5: `offset = 0` (register `X5`), `count` and `mask` (IPC buffer words 5 and 6). -/
theorem wit_sub_args (P : BootLay1 kb ib nc) :
    msg.syscall_arg bst SR (bwv RTn) (bwv IPb) 3#u64 = ok 0#u64 ∧
    msg.syscall_arg bst SR (bwv RTn) (bwv IPb) 4#u64 = ok (uw (bufW (bwv IPb) 5#u64)) ∧
    msg.syscall_arg bst SR (bwv RTn) (bwv IPb) 5#u64 = ok (uw (bufW (bwv IPb) 6#u64)) := by
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have hne : (bwv IPb : U64) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e; rw [vIP] at this; simp at this
  refine ⟨?_, ?_, ?_⟩
  · have hkb := P.kbR
    have h128 := P.w0.nc128
    unfold msg.syscall_arg
    rw [n, if_pos (by decide), show msg.msg_register 3#u64 = ok layout.reg.X5 by
      simp [msg.msg_register], bind_ok, tcb_reg_eqA]
    refine congrArg ok ?_
    have hx5 : (layout.reg.X5 : U64).val = 5 := by simp [layout.reg.X5]
    have a := regAv (k := layout.reg.X5) (by omega)
    rw [hx5] at a
    rw [memR_keep (by omega) (by omega),
      memV_keep (by omega) (by omega) (by omega) (by omega)]
    have x : (regWA (bwv RTn) layout.reg.X5).val = RTb + 296 := by
      omega
    exact ((w1S_m (a := regWA (bwv RTn) layout.reg.X5) (by show (regWA (bwv RTn) layout.reg.X5).val % 8 = 0; rw [x])).trans (w1M_rt P (by omega) x)).trans (by simp [rtW])
  · unfold msg.syscall_arg
    rw [n, if_neg (by decide), if_pos (by simpa using hne)]
    simp only [lift, bind_ok]
    rw [buf_get_eqA]
    refine congrArg ok ?_
    have e : core.num.U64.wrapping_add 4#u64 1#u64 = 5#u64 := by rfl
    rw [e]
    exact wit_sub_ipb P (k := 5#u64) (by simp)
  · unfold msg.syscall_arg
    rw [n, if_neg (by decide), if_pos (by simpa using hne)]
    simp only [lift, bind_ok]
    rw [buf_get_eqA]
    refine congrArg ok ?_
    have e : core.num.U64.wrapping_add 5#u64 1#u64 = 6#u64 := by rfl
    rw [e]
    exact wit_sub_ipb P (k := 6#u64) (by simp)

end sub

/-- `ensure_empty_slot` on a `Null` slot answers `Ok`. -/
theorem ee_slot_ok {s : BS} {y : U64} (h : capA bst s y = .Null) :
    cdt.ensure_empty_slot bst s y = ok (.Ok ()) := by
  unfold cdt.ensure_empty_slot
  rw [capA_eq, bind_ok, h, is_null_t, bind_ok]
  simp

/-- **`ensure_empty_run` answers `Ok` on a window of `Null` slots** (the converse of `ensure_empty_run.null`). -/
theorem ee_run_ok {s : BS} {dest first count : U64}
    (hall : ∀ j : U64, j.val < count.val → capA bst s (slotIdx dest (wa first j)) = .Null) :
    ∃ r, vspace.ensure_empty_run bst s dest first count = ok r ∧ r = .Ok () := by
  have : vspace.ensure_empty_run bst s dest first count ⦃ r => r = .Ok () ⦄ := by
    unfold vspace.ensure_empty_run vspace.ensure_empty_run_loop
    apply loop.spec_decr_nat (measure := fun x : U64 => count.val - x.val)
      (inv := fun x : U64 => x.val ≤ count.val)
    · intro i1 w1
      unfold vspace.ensure_empty_run_loop.body
      by_cases hlt : i1 < count
      · rw [if_pos hlt]
        have hlt' : i1.val < count.val := hlt
        simp only [lift, bind_ok]
        rw [Fl4ProofsA64.P1.W7.R.ST.obj.Slot.index_eq, bind_ok, ee_slot_ok (hall i1 hlt')]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨i2, hi2⟩
        have hi2' : i2.val = i1.val + 1 := by scalar_tac
        try rw [WP.spec_ok]
        exact ⟨by omega, by omega⟩
      · rw [if_neg hlt, WP.spec_ok]
    · exact Nat.zero_le _
  exact spec_existsU this

section dec
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
local notation "SR" => w1vR kb ib nc r now mt sl uw 0#u64 0#u64 (firstS nc)

/-- The extra-cap array of an arm: `vspace::extra` reads slot `j`. -/
theorem wit_extra {j : Nat} (hj : j < 8192) :
    vspace.extra (extraV (rsV j)) 0#usize = ok (some (rsV j)) := by
  have ne : rsV j ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e; rw [rsV_val hj] at this; simp at this
  have ix : Aeneas.Std.Array.index_usize (extraV (rsV j)) 0#usize = ok (rsV j) := by
    rfl
  unfold vspace.extra
  rw [if_neg (by decide), ix, bind_ok]
  simp [obj.Slot.is_null, ne]

/-- `subframe_dest` at depth `0` on the root CNode cap (slot 2): the root CNode, window `[60 + nc, 62 + nc)`. -/
theorem wit_sub_dest (P : BootLay1 kb ib nc) :
    vspace.subframe_dest bst SR (rsV 2) 0#u64 0#u64 (firstS nc) 2#u64 = ok (.Ok (bwv RRb)) := by
  have h128 := P.w0.nc128
  have hf := firstS_val h128
  unfold vspace.subframe_dest
  rw [capA_eq, bind_ok, wit_sub_x0 P, if_neg (by simp)]
  unfold vspace.cnode_of
  dsimp only
  have e0 : (13#u64 &&& 63#u64 : U64) = 13#u64 := by rfl
  have e1 : (1#u64 <<< 13#u64 : Result U64) = ok 8192#u64 := by rfl
  have w1 : core.num.U64.wrapping_sub 8192#u64 1#u64 = 8191#u64 := by rfl
  have c1 : ¬ (firstS nc > 8191#u64) := by
    intro h; simp only [gt_iff_lt, UScalar.lt_equiv] at h; simp at h; omega
  have c2 : ¬ ((2#u64 : U64) > core.num.U64.wrapping_sub 8192#u64 (firstS nc)) := by
    intro h; simp only [gt_iff_lt, UScalar.lt_equiv, core.num.U64.wrapping_sub_val_eq] at h
    simp [U64.size, U64.numBits, hf] at h; omega
  simp only [bind_ok, lift]
  show (do let node_size ← (1#u64 <<< (13#u64 &&& 63#u64) : Result U64)
           if firstS nc > core.num.U64.wrapping_sub node_size 1#u64 then
             error.range U64 0#u64 (core.num.U64.wrapping_sub node_size 1#u64)
           else if 2#u64 > core.num.U64.wrapping_sub node_size (firstS nc) then
             error.range U64 1#u64 (core.num.U64.wrapping_sub node_size (firstS nc))
           else ok (core.result.Result.Ok (bwv RRb))) = _
  simp only [e0, e1]
  show Std.bind (ok 8192#u64) _ = _
  simp only [bind_ok, w1, if_neg c1, if_neg c2]

/-- The window's slots are `Null`. -/
theorem wit_sub_win (P : BootLay1 kb ib nc) {j : U64} (hj : j.val < 2) :
    capA bst SR (slotIdx (bwv RRb) (wa (firstS nc) j)) = .Null := by
  have h128 := P.w0.nc128
  have hf := firstS_val h128
  have hw : (wa (firstS nc) j).val = 60 + nc + j.val := by
    rw [wa_val]; rw [hf]; exact Nat.mod_eq_of_lt (by omega)
  have vR : (bwv RRb : U64).val = RRb := bwv_val (by norm_num)
  have e : slotIdx (bwv RRb) (wa (firstS nc) j) = rsV (60 + nc + j.val) := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_valS (by rw [hw, vR]; omega), hw, vR, rsV_val (by omega)]
  rw [e]; exact wit_sub_empty P (by omega) (by omega)

/-- **`vspace::derive_subframe` runs through its decode at the witness**: ends at `insert_subframes` on the Restart state. -/
theorem wit_sub_dec (P : BootLay1 kb ib nc) (h5 : uw (bufW (bwv IPb) 5#u64) = 2#u64)
    (h6 : uw (bufW (bwv IPb) 6#u64) = 3#u64) :
    ∃ s1, sched.set_thread_state bst SR (bwv RTn) sched.TS_RESTART = ok s1 ∧
      vspace.derive_subframe bst SR 6#u64 (rsV (57 + nc)) (newC 4) (bwv IPb) (extraV (rsV 2)) =
        (do let s2 ← vspace.insert_subframes bst s1 (rsV (57 + nc)) (bwv RRb) (firstS nc)
              (wa (bwv FRn) 0#u64) 2#u64 3#u64
            ok (.Ok (), s2)) := by
  have h128 := P.w0.nc128
  obtain ⟨s1, hs1⟩ := sts_ok SR (bwv RTn) sched.TS_RESTART
  refine ⟨s1, hs1, ?_⟩
  obtain ⟨a0, a1, a2⟩ : msg.syscall_arg bst SR (bwv RTn) (bwv IPb) 0#u64 = ok 0#u64 ∧
      msg.syscall_arg bst SR (bwv RTn) (bwv IPb) 1#u64 = ok 0#u64 ∧
      msg.syscall_arg bst SR (bwv RTn) (bwv IPb) 2#u64 = ok (firstS nc) := argsR P (bwv IPb)
  obtain ⟨a3, a4, a5⟩ := wit_sub_args (uw := uw) (r := r) (now := now) (mt := mt) (sl := sl) P
  rw [h5] at a4; rw [h6] at a5
  have lrf : vspace.large_ram_frame (newC 4) = ok (some (bwv FRn, 3#u64)) := by
    simp [newC, vspace.large_ram_frame]
  unfold vspace.derive_subframe
  rw [curThreadR P, bind_ok, wit_extra (j := 2) (by omega), bind_ok]
  dsimp only
  rw [if_pos (by decide), lrf, bind_ok]
  dsimp only
  simp only [a0, a1, a2, a3, a4, a5, bind_ok]
  have sh21 : (1#u64 <<< 21#i32 : Result U64) = ok 2097152#u64 := by rfl
  have sub0 : (2097152#u64 - 0#u64 : Result U64) = ok 2097152#u64 := by rfl
  have sh12 : (2097152#u64 >>> 12#i32 : Result U64) = ok 512#u64 := by rfl
  simp only [sh21, sub0, sh12, bind_ok, lift]
  have c0 : ¬ ((0#u64 : U64) ≥ 2097152#u64) := by
    intro h; simp only [ge_iff_le, UScalar.le_equiv] at h; simp at h
  have c1 : (0#u64 &&& 4095#u64 != 0#u64) = false := by rfl
  have c2 : ¬ ((2#u64 : U64) < 1#u64) := by
    intro h; simp only [UScalar.lt_equiv] at h; simp at h
  have c3 : ¬ ((2#u64 : U64) > 512#u64) := by
    intro h; simp only [gt_iff_lt, UScalar.lt_equiv] at h; simp at h
  simp only [if_neg c0, c1, Bool.false_eq_true, ↓reduceIte, if_neg c2, if_neg c3, bind_ok, wit_sub_dest P]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨r1, hr1, rfl⟩ := ee_run_ok (s := SR) (dest := bwv RRb) (first := firstS nc) (count := 2#u64)
    (fun j hj => wit_sub_win P (by simpa using hj))
  rw [hr1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨rr, hrr, hvm⟩ : ∃ rr, capability.Rights.from_word 3#u64 = ok rr ∧
      capability.mask_vm_rights 3#u64 rr = ok 3#u64 := by
    refine ⟨⟨true, true, false, false⟩, ?_, ?_⟩
    · unfold capability.Rights.from_word
      simp only [lift, bind_ok]
      rfl
    simp [capability.mask_vm_rights, capability.VM_READ_ONLY, capability.VM_READ_WRITE]
  simp only [hrr, hs1, bind_ok]
  show (do let vm ← capability.mask_vm_rights 3#u64 rr
           let s2 ← vspace.insert_subframes bst s1 (rsV (57 + nc)) (bwv RRb) (firstS nc)
             (wa (bwv FRn) 0#u64) 2#u64 vm
           ok (core.result.Result.Ok (), s2)) = _
  rw [hvm]
  show Std.bind (ok 3#u64) _ = _
  rw [bind_ok]
  rfl

end dec

theorem frn_canon : CapRt.Canonical (bwv FRn) := by
  right
  intro j hj h
  have hv : (bwv FRn : U64).bv.toNat = FRn := vFR
  rw [BitVec.getElem_eq_testBit_toNat, hv]
  interval_cases j <;> decide

section ins
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
include hL hK P
local notation "SR" => w1vR kb ib nc r now mt sl uw 0#u64 0#u64 (firstS nc)

/-- **The pure inputs of `JStage3A.subframesA` at the witness**: the source slot `57 + nc` (the `Large` frame cap on `FRn`), the
destination root CNode (radix 13) with the window `[60 + nc, 62 + nc)` empty, `offset = 0`, `count = 2`, `vm = 3`. -/
theorem wit_sub_ins :
    AbsSlotA (w1vThA kb ib nc) (w1RrSlotA (57 + nc)) ∧
    w1vThA kb ib nc (bwv RRb) = some (.cnode 13) ∧ (1 ≤ 13 ∧ 13 ≤ 58) ∧
    CapRt.Canonical (bwv FRn) ∧ (bwv FRn).val % 2 ^ 21 = 0 ∧
    (1 ≤ (3#u64 : U64).val ∧ (3#u64 : U64).val ≤ 3) ∧
    (0#u64 : U64).val + (2#u64 : U64).val * 4096 ≤ 2 ^ 21 ∧
    (60 + nc) + (2#u64 : U64).val ≤ 2 ^ 13 ∧ (0#u64 : U64).val % 4096 = 0 ∧
    capAtA (bL.mem SR) (cslotAddrA (w1RrSlotA (57 + nc))) =
      .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 ∧
    (∀ j < (2#u64 : U64).val, capAtA (bL.mem SR) (cslotAddrA
      (specPtr (bwv RRb), Fl4SpecA64.natToCref 13 (60 + nc + j))) = .Null) ∧
    ¬ IrqNodeA (bL.ksb SR) (bwv RRb) := by
  have h128 := P.w0.nc128
  have hkb := P.kbR
  have vF : (bwv FRn : U64).val = FRn := vFR
  refine ⟨(cteV hL hK P (j := 57 + nc) (by omega)).1, w1vTh_old hL hK P w1ThA_rr, by omega, ?_, ?_,
    by simp, by simp, by simp; omega, by simp, ?_, ?_, ?_⟩
  · exact Or.inr (by decide)
  · rw [vF]; norm_num
  · rw [(cteV hL hK P (j := 57 + nc) (by omega)).2.1]
    rw [show 57 + nc = 53 + nc + 4 by omega]
    have h4 := capR_new (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (v0 := 0#u64) (v1 := 0#u64)
      (v2 := firstS nc) P (k := 4) (by omega)
    rw [show newC 4 = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 by simp [newC]] at h4
    exact h4
  · intro j hj
    have hj : j < 2 := by simpa using hj
    have e : (specPtr (bwv RRb), Fl4SpecA64.natToCref 13 (60 + nc + j)) = w1RrSlotA (60 + nc + j) := by
      unfold w1RrSlotA
      rw [natToCref_eqA _ _ (by norm_num), Nat.mod_eq_of_lt (by omega)]
    rw [e, cslotAddr_rrA hL hK P (by omega)]
    exact wit_sub_empty P (by omega) (by omega)
  · rintro ⟨i, hi, e⟩
    have vR : (bwv RRb : U64).val = RRb := bwv_val (by norm_num)
    have k : bL.ksb SR = kb := rfl
    rw [k] at e
    have h := congrArg UScalar.val e
    rw [irqSlot_val (by omega) hi, vR] at h
    omega

end ins

end

end Fl4ProofsA64.P3.Wit
