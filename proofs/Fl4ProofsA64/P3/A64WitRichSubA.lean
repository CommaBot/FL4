/-
P3 (aarch64, A64 P7, line `rich`, E7): **non-vacuity witness of `ARMPageDeriveSubframe` at the rich entry**
(`JSyscallA.frameDeriveSubA` instantiated at `rich_syscallA`).

The entry state is `richWS subMsg 1 …` (E10's `A64WitRichPostA`): the root thread, `TS_RUNNING`, with registers
`x2 = 0`, `x3 = 0`, `x4 = firstS 1`, `x5 = 0` (message words 0..3) and the user words (IPC buffer) `uw`, of which words
5 and 6 are the count and the mask. The source is root CNode slot `57 + 1` (`newC 4`, the `Large` frame cap on `FRn`),
the destination the root CNode, the window `[61, 63)`.

Part 1 (this file so far): the cap and message readings at the entry state, re-lifted from `A64WitSubA`'s `w1vR` ones.
No named premise beyond the platform `[P]` ones of `rich_syscallA`. New module.
-/
import Fl4ProofsA64.P3.A64WitRichPostA
import Fl4ProofsA64.P3.A64WitSubA
import Fl4ProofsA64.P3.Stage3T3ArmSubA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- **The message of the E7 witness**: `x0` the source cptr, `x2..x5` the message words 0..3 (`index = 0`, `x3 = 0`,
`first = 61`, `offset = 0`). -/
abbrev subMsg : WitMsg := ⟨58#u64, 0#u64, 0#u64, 0#u64, firstS 1, 0#u64, 0#u64⟩

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => richS KB IB 1 r now mt sl uw
local notation "S2" => richWS subMsg 1 r now mt sl uw
local notation "SW" => w1S KB IB 1 r now mt sl uw

/-- A root CNode slot word-pair reads the same after the witness's nine words. -/
theorem subS2_rr {j : Nat} (hj : j < 8192) : capA bst S2 (rsR j) = capA bst S1 (rsR j) := by
  have v := rsR_val hj
  rw [capA_w, capA_w]
  have h8 : (wa (rsR j) 8#u64).val = RRn + 32 * j + 8 := by rw [wa8 (by omega), v]
  show CapRt.decodeF (bL.mem S2 (rsR j)).bv (bL.mem S2 (wa (rsR j) 8#u64)).bv =
    CapRt.decodeF (bL.mem S1 (rsR j)).bv (bL.mem S1 (wa (rsR j) 8#u64)).bv
  rw [mem2 (b := rsR j) (by unfold WitW; omega), mem2 (b := wa (rsR j) 8#u64) (by unfold WitW; omega)]

/-- **A root slot off the new caps reads `w1`'s cap** (`capOf`). -/
theorem subS2_old {j : Nat} (hj : j < 8192) (h : j < 54 ∨ (61 ≤ j ∧ j < 63) ∨ 65 ≤ j) :
    capA bst S2 (rsR j) = capOf 1 j := by
  have v := rsR_val hj
  rw [subS2_rr hj]
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 (Or.inl (rsR_os hj)) with
    ⟨hx, e⟩ | ⟨k, hk, hv, -⟩ | ⟨hv, -⟩ | ⟨i, -, hv, -⟩ | ⟨hv, -⟩
  · rw [e]
    rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hx with
      e' | ⟨k, hk, hv, -, -⟩
    · rw [e']; exact cap_root lay1 hj v
    · rw [v] at hv; omega
  · rw [v] at hv; omega
  · rw [v] at hv; omega
  · rw [v] at hv; omega
  · rw [v] at hv; omega

theorem subS2_x0 : capA bst S2 (rsR 2) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
  rw [subS2_old (by omega) (by omega)]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

/-- The source slot: the `Large` frame cap on `FRn`. -/
theorem subS2_src :
    capA bst S2 (rsR (57 + 1)) = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 := by
  rw [subS2_rr (by omega)]
  have h4 := capR_newR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 (k := 4) (by omega)
  rw [show 53 + 1 + 4 = 57 + 1 from rfl] at h4
  rw [h4]
  simp [newC]

/-- The window's slots are `Null`. -/
theorem subS2_win {j : U64} (hj : j.val < 2) :
    capA bst S2 (slotIdx (bwv RRb) (wa (firstS 1) j)) = .Null := by
  have hf := firstS_val (nc := 1) (by omega)
  have hw : (wa (firstS 1) j).val = 61 + j.val := by
    rw [wa_val]; rw [hf]; exact Nat.mod_eq_of_lt (by omega)
  have vR : (bwv RRb : U64).val = RRb := bwv_val (by norm_num)
  have e : slotIdx (bwv RRb) (wa (firstS 1) j) = rsR (61 + j.val) := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_valS (by rw [hw, vR]; omega), hw, vR, rsR_val (by omega)]
  rw [e, subS2_old (by omega) (by omega)]
  unfold capOf
  rw [slotC_hi (by omega), tailC_big (by omega)]


/-! ## Part 2: the message words, `extra`, `subframe_dest`, and `derive_subframe`'s decode at `richWS` -/

/-- The IPC-buffer words of the root thread are `uw` at `richWS`. -/
theorem sub2_ipb {k : U64} (hk : k.val < 128) :
    bL.mem S2 (bufW (bwv IPb) k) = uw (bufW (bwv IPb) k) := by
  have hv := bufW_ipb hk
  have hkb := lay1.kbR
  have h128 := lay1.w0.nc128
  rw [mem2 (b := bufW (bwv IPb) k) (by unfold WitW; omega)]
  show richFM 1 (w1M KB IB 1 r now mt sl uw) _ = _
  rw [richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), w1vFM_out (by omega),
    w1vM_keep (by omega) (by omega) (by omega)]
  exact w1M_ipbA lay1 hk

theorem sub2_regAv {k : U64} (hk : k.val < 6) : (regWA (bwv RTb) k).val = RTb + 256 + 8 * k.val := by
  have a : (bwv RTb).val = RTb := bwv_val (by norm_num)
  unfold regWA
  have h1 : (wa (bwv RTb) layout.tcb.REGS).val = RTb + 256 := by
    have e : (layout.tcb.REGS : U64).val = 256 := by simp [layout.tcb.REGS]
    rw [wadd_val (by omega), a, e]
  have h2 : (core.num.U64.wrapping_mul k 8#u64).val = 8 * k.val := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  rw [wadd_val (by omega), h1, h2]

/-- A register message word at `richWS`. -/
theorem sub2_regarg (i k : U64) (e : msg.msg_register i = ok k) (hi : i < 4#u64) (buf v : U64)
    (hv : bL.mem S2 (regWA (bwv RTb) k) = v) :
    msg.syscall_arg bst S2 (bwv RTb) buf i = ok v := by
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  unfold msg.syscall_arg
  rw [n, if_pos hi, e, bind_ok, tcb_reg_eqA]
  exact congrArg ok hv

theorem sub2_x2 : bL.mem S2 (regWA (bwv RTb) layout.reg.X2) = subMsg.x2 := by
  have hx : (layout.reg.X2 : U64).val = 2 := by simp [layout.reg.X2]
  have h := sub2_regAv (k := layout.reg.X2) (by omega)
  rw [hx] at h
  show witM subMsg _ _ = _
  unfold witM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem sub2_x3 : bL.mem S2 (regWA (bwv RTb) layout.reg.X3) = subMsg.x3 := by
  have hx : (layout.reg.X3 : U64).val = 3 := by simp [layout.reg.X3]
  have h := sub2_regAv (k := layout.reg.X3) (by omega)
  rw [hx] at h
  show witM subMsg _ _ = _
  unfold witM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]

theorem sub2_x4 : bL.mem S2 (regWA (bwv RTb) layout.reg.X4) = subMsg.x4 := by
  have hx : (layout.reg.X4 : U64).val = 4 := by simp [layout.reg.X4]
  have h := sub2_regAv (k := layout.reg.X4) (by omega)
  rw [hx] at h
  show witM subMsg _ _ = _
  unfold witM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]

theorem sub2_x5 : bL.mem S2 (regWA (bwv RTb) layout.reg.X5) = subMsg.x5 := by
  have hx : (layout.reg.X5 : U64).val = 5 := by simp [layout.reg.X5]
  have h := sub2_regAv (k := layout.reg.X5) (by omega)
  rw [hx] at h
  show witM subMsg _ _ = _
  unfold witM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- **The six message words** at `richWS`: `index = 0`, `depth = 0`, `first = 61`, `offset = 0`, and the count and mask from the
IPC buffer (words 5 and 6). -/
theorem sub2_args (buf : U64) (hbuf : buf = bwv IPb) :
    msg.syscall_arg bst S2 (bwv RTb) buf 0#u64 = ok 0#u64 ∧
    msg.syscall_arg bst S2 (bwv RTb) buf 1#u64 = ok 0#u64 ∧
    msg.syscall_arg bst S2 (bwv RTb) buf 2#u64 = ok (firstS 1) ∧
    msg.syscall_arg bst S2 (bwv RTb) buf 3#u64 = ok 0#u64 ∧
    msg.syscall_arg bst S2 (bwv RTb) buf 4#u64 = ok (uw (bufW (bwv IPb) 5#u64)) ∧
    msg.syscall_arg bst S2 (bwv RTb) buf 5#u64 = ok (uw (bufW (bwv IPb) 6#u64)) := by
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have hne : (bwv IPb : U64) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e; rw [vIP] at this; simp at this
  subst hbuf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sub2_regarg 0#u64 layout.reg.X2 (by simp [msg.msg_register]) (by decide) _ _ sub2_x2
  · exact sub2_regarg 1#u64 layout.reg.X3 (by simp [msg.msg_register]) (by decide) _ _ sub2_x3
  · exact sub2_regarg 2#u64 layout.reg.X4 (by simp [msg.msg_register]) (by decide) _ _ sub2_x4
  · exact sub2_regarg 3#u64 layout.reg.X5 (by simp [msg.msg_register]) (by decide) _ _ sub2_x5
  · unfold msg.syscall_arg
    rw [n, if_neg (by decide), if_pos (by simpa using hne)]
    simp only [lift, bind_ok]
    rw [buf_get_eqA]
    refine congrArg ok ?_
    have e : core.num.U64.wrapping_add 4#u64 1#u64 = 5#u64 := by rfl
    rw [e]
    exact sub2_ipb (k := 5#u64) (by simp)
  · unfold msg.syscall_arg
    rw [n, if_neg (by decide), if_pos (by simpa using hne)]
    simp only [lift, bind_ok]
    rw [buf_get_eqA]
    refine congrArg ok ?_
    have e : core.num.U64.wrapping_add 5#u64 1#u64 = 6#u64 := by rfl
    rw [e]
    exact sub2_ipb (k := 6#u64) (by simp)

theorem sub2_cur : sched.cur_thread bst S2 = ok (bwv RTb) := by
  rw [cur_thread_ok, curW2]


/-- The extra-cap array of the arm: `vspace::extra` reads root slot `j`. -/
theorem sub2_extra {j : Nat} (hj : j < 8192) :
    vspace.extra (extraV (rsR j)) 0#usize = ok (some (rsR j)) := by
  have ne : rsR j ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e; rw [rsR_val hj] at this; simp at this
  have ix : Aeneas.Std.Array.index_usize (extraV (rsR j)) 0#usize = ok (rsR j) := by
    rfl
  unfold vspace.extra
  rw [if_neg (by decide), ix, bind_ok]
  simp [obj.Slot.is_null, ne]

/-- `subframe_dest` at depth `0` on the root CNode cap (slot 2): the root CNode, window `[61, 63)`. -/
theorem sub2_dest :
    vspace.subframe_dest bst S2 (rsR 2) 0#u64 0#u64 (firstS 1) 2#u64 = ok (.Ok (bwv RRb)) := by
  have hf := firstS_val (nc := 1) (by omega)
  unfold vspace.subframe_dest
  rw [capA_eq, bind_ok, subS2_x0, if_neg (by simp)]
  unfold vspace.cnode_of
  dsimp only
  have e0 : (13#u64 &&& 63#u64 : U64) = 13#u64 := by rfl
  have e1 : (1#u64 <<< 13#u64 : Result U64) = ok 8192#u64 := by rfl
  have w1 : core.num.U64.wrapping_sub 8192#u64 1#u64 = 8191#u64 := by rfl
  have c1 : ¬ (firstS 1 > 8191#u64) := by
    intro h; simp only [gt_iff_lt, UScalar.lt_equiv] at h; simp at h; omega
  have c2 : ¬ ((2#u64 : U64) > core.num.U64.wrapping_sub 8192#u64 (firstS 1)) := by
    intro h; simp only [gt_iff_lt, UScalar.lt_equiv, core.num.U64.wrapping_sub_val_eq] at h
    simp [U64.size, U64.numBits, hf] at h
  simp only [bind_ok, lift]
  show (do let node_size ← (1#u64 <<< (13#u64 &&& 63#u64) : Result U64)
           if firstS 1 > core.num.U64.wrapping_sub node_size 1#u64 then
             error.range U64 0#u64 (core.num.U64.wrapping_sub node_size 1#u64)
           else if 2#u64 > core.num.U64.wrapping_sub node_size (firstS 1) then
             error.range U64 1#u64 (core.num.U64.wrapping_sub node_size (firstS 1))
           else ok (core.result.Result.Ok (bwv RRb))) = _
  simp only [e0, e1]
  show Std.bind (ok 8192#u64) _ = _
  simp only [bind_ok, w1, if_neg c1, if_neg c2]

/-- **`vspace::derive_subframe` runs through its decode at `richWS`**: ends at `insert_subframes` on the Restart state. -/
theorem sub2_dec (h5 : uw (bufW (bwv IPb) 5#u64) = 2#u64) (h6 : uw (bufW (bwv IPb) 6#u64) = 3#u64) :
    ∃ s1, sched.set_thread_state bst S2 (bwv RTb) sched.TS_RESTART = ok s1 ∧
      vspace.derive_subframe bst S2 6#u64 (rsR (57 + 1)) (newC 4) (bwv IPb) (extraV (rsR 2)) =
        (do let s2 ← vspace.insert_subframes bst s1 (rsR (57 + 1)) (bwv RRb) (firstS 1)
              (wa (bwv FRn) 0#u64) 2#u64 3#u64
            ok (.Ok (), s2)) := by
  obtain ⟨s1, hs1⟩ := sts_ok S2 (bwv RTb) sched.TS_RESTART
  refine ⟨s1, hs1, ?_⟩
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := sub2_args (uw := uw) (r := r) (now := now) (mt := mt) (sl := sl) (bwv IPb) rfl
  rw [h5] at a4; rw [h6] at a5
  have lrf : vspace.large_ram_frame (newC 4) = ok (some (bwv FRn, 3#u64)) := by
    simp [newC, vspace.large_ram_frame]
  unfold vspace.derive_subframe
  rw [sub2_cur, bind_ok, sub2_extra (j := 2) (by omega), bind_ok]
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
  simp only [if_neg c0, c1, Bool.false_eq_true, ↓reduceIte, if_neg c2, if_neg c3, bind_ok, sub2_dest]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨r1, hr1, rfl⟩ := ee_run_ok (s := S2) (dest := bwv RRb) (first := firstS 1) (count := 2#u64)
    (fun j hj => subS2_win (by simpa using hj))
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
           let s2 ← vspace.insert_subframes bst s1 (rsR (57 + 1)) (bwv RRb) (firstS 1)
             (wa (bwv FRn) 0#u64) 2#u64 vm
           ok (core.result.Result.Ok (), s2)) = _
  rw [hvm]
  show Std.bind (ok 3#u64) _ = _
  rw [bind_ok]
  rfl


/-- The window's slots `61`, `62` are `Null` at `richWS`. -/
theorem sub2_emp {j : Nat} (hj : j < 8192) (h : 61 ≤ j ∧ j < 63) : capA bst S2 (rsR j) = .Null := by
  rw [subS2_old hj (Or.inr (Or.inl h))]
  unfold capOf
  rw [slotC_hi (by omega), tailC_big (by omega)]

/-- **The pure inputs of `JStage3A.subframesA` at `richWS`**: the source slot `57 + 1` (the `Large` frame cap on `FRn`), the
destination root CNode (radix 13) with the window `[61, 63)` empty, `offset = 0`, `count = 2`, `vm = 3`. -/
theorem sub2_ins :
    AbsSlotA (richThA KB IB 1) (w1RrSlotA (57 + 1)) ∧
    richThA KB IB 1 (bwv RRb) = some (.cnode 13) ∧ (1 ≤ 13 ∧ 13 ≤ 58) ∧
    CapRt.Canonical (bwv FRn) ∧ (bwv FRn).val % 2 ^ 21 = 0 ∧
    (1 ≤ (3#u64 : U64).val ∧ (3#u64 : U64).val ≤ 3) ∧
    (0#u64 : U64).val + (2#u64 : U64).val * 4096 ≤ 2 ^ 21 ∧
    (60 + 1) + (2#u64 : U64).val ≤ 2 ^ 13 ∧ (0#u64 : U64).val % 4096 = 0 ∧
    capAtA (bL.mem S2) (cslotAddrA (w1RrSlotA (57 + 1))) =
      .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 ∧
    (∀ j < (2#u64 : U64).val, capAtA (bL.mem S2) (cslotAddrA
      (specPtr (bwv RRb), Fl4SpecA64.natToCref 13 (60 + 1 + j))) = .Null) ∧
    ¬ IrqNodeA (bL.ksb S2) (bwv RRb) := by
  have vF : (bwv FRn : U64).val = FRn := vFR
  have hkb := lay1.kbR
  have h128 := lay1.w0.nc128
  have hrr := richTh_rr (kb := KB) (ib := IB) (nc := 1) layA layK lay1
  refine ⟨⟨bwv RRb, rfl, Or.inl (by rw [show (w1RrSlotA (57 + 1)).2.length = 13 from length_bitsOfA (57 + 1) 13]; exact hrr)⟩,
    hrr, by omega, frn_canon, ?_, by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
  · rw [vF]; norm_num
  · rw [cslotAddr_rrA layA layK lay1 (by omega)]
    exact subS2_src
  · intro j hj
    have hj : j < 2 := by simpa using hj
    have e : (specPtr (bwv RRb), Fl4SpecA64.natToCref 13 (60 + 1 + j)) = w1RrSlotA (60 + 1 + j) := by
      unfold w1RrSlotA
      rw [natToCref_eqA _ _ (by norm_num), Nat.mod_eq_of_lt (by omega)]
    rw [e, cslotAddr_rrA layA layK lay1 (by omega)]
    exact sub2_emp (by omega) (by omega)
  · rintro ⟨i, hi, e⟩
    have vR : (bwv RRb : U64).val = RRb := bwv_val (by norm_num)
    have k : bL.ksb S2 = KB := rfl
    rw [k] at e
    have h := congrArg UScalar.val e
    rw [irqSlot_val (by omega) hi, vR] at h
    have := lay1.kbR
    omega

end

end Fl4ProofsA64.P3.Wit.RP
