import Fl4ProofsA64.P3.S1aCfgTDisj
import Fl4ProofsA64.P1.BootMdb1

/-!
P3 (aarch64, W36 slot 2): **`MainDisj`, `Slots3` and the two successor equations on the boot witness `w1`** (the satisfiability witness of `S1aCfgTDisj`'s hypotheses).

`w1` is the state after `create_root_task`. The root thread is `RTb`, its SC `SCb`, the root CNode `RRb`; the new TCB `t` is any TCB address in or above the RAM untyped (`UTb ≤ t`; `ut_tcb` gives one, `bwv UTb`).
**`mainDisj_w1`**, **`slots3_w1`** (slots 2, 3 and any third slot of the root CNode).
**`w1_nx0`**: after the caller's `STATE` write, `NEXT` of root slot 2 is root TCB slot 0. **`w1_nx1`**: after the first insert, `NEXT` of root slot 3 is root TCB slot 1 (so `hn0`, `hn1` of `cfgDisj` hold).

Premises: `BootLay1 kb ib nc` [P] (satisfiable: `bootLay1C_ex`). Not covered: the state after mainline step 4. No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

local notation "wa" => core.num.U64.wrapping_add

theorem ut_tcb : TcbAddr (bwv UTb) := by
  have v : (bwv UTb).val = UTb := vUT
  exact { ne0 := by rw [v]; norm_num, align := by rw [v]; norm_num, fits := by rw [v]; norm_num }

theorem slots3_w1 {i : Nat} (hi : i < 8192) (h2 : i ≠ 2) (h3 : i ≠ 3) : Slots3 (bwv RRb) (rs 2) (rs 3) (rs i) := by
  have v : (bwv RRb).val = RRb := vRR
  have a := rs_val (i := 2) (by omega)
  have b := rs_val (i := 3) (by omega)
  have c := rs_val hi
  exact { ha := by omega, hb := by omega, hc := by omega, ab := by omega, ac := by omega, bc := by omega }

section w
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

theorem mainDisj_w1 {t : U64} (ht : TcbAddr t) (hlo : UTb ≤ t.val) :
    MainDisj bst S1 (bwv RTb) t (bwv SCb) (bwv RRb) := by
  have vr : (bwv RTb).val = RTb := vRT
  have vs : (bwv SCb).val = SCb := vSC
  have vc : (bwv RRb).val = RRb := vRR
  have hn : ∀ o : U64, o.val < 4288 → (bL.nodeAt S1 (bL.cpu S1) o).val < RRb := fun o ho => by
    have e : (bL.nodeAt S1 (bL.cpu S1) o).val = kb.val + 223488 + (0#u64 : U64).val * 4288 + o.val :=
      nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := 0#u64) (by simp) ho
    have := P.kbR
    simp at e; omega
  exact
    { tr := { ne0 := by rw [vr]; norm_num, align := by rw [vr]; norm_num, fits := by rw [vr]; norm_num }
      tt := ht
      trne := by rw [vr]; omega
      scT := Or.inl (by rw [vs]; omega)
      scR := Or.inr (by rw [vr, vs]; norm_num)
      cnT := Or.inl (by rw [vc]; omega)
      cnR := Or.inl (by rw [vc, vr]; norm_num)
      cnSc := Or.inl (by rw [vc, vs]; norm_num)
      scFit := by rw [vs]; norm_num
      cnFit := by rw [vc]; norm_num
      nT := fun o ho => Or.inl (by have := hn o ho; omega)
      nR := fun o ho => Or.inl (by have := hn o ho; rw [vr]; omega)
      nSc := fun o ho => Or.inl (by have := hn o ho; rw [vs]; omega)
      nCn := fun o ho => Or.inl (by have := hn o ho; rw [vc]; omega) }

theorem w1_nx0 (v : U64) : (nxA bst (bL.wr S1 (stA (bwv RTb)) v) (rs 2)).val = RTb := by
  have M := mainDisj_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ut_tcb (by rw [vUT])
  have vr : (bwv RTb).val = RTb := vRT
  have vs := vStA M.tr
  have h2 := rs_val (i := 2) (by omega)
  have e : (wa (rs 2) 24#u64).val = RRb + 88 := by rw [waL _ _ 24 (by simp) (by omega), h2]
  have aS : Aligned (stA (bwv RTb)) := by show _ % 8 = 0; omega
  have aR : Aligned (wa (rs 2) 24#u64) := by show _ % 8 = 0; omega
  have k : bL.mem (bL.wr S1 (stA (bwv RTb)) v) (wa (rs 2) 24#u64) = bL.mem S1 (wa (rs 2) 24#u64) :=
    bL.mem_wr_ne aS aR (by omega)
  have n : NxA bst S1 (rs 2) = ts 0#u64 := nx_2 P
  unfold NxA at n
  show (sxF _).val = _
  rw [k, n, ts_val (by simp)]; simp

theorem w1_nx1 {t : U64} (ht : TcbAddr t) (hlo : UTb ≤ t.val) (v w0 w1 : U64) :
    (nxA bst (insSl bst (bL.wr S1 (stA (bwv RTb)) v) (slotIdx t layout.tcb.SLOT_CTABLE) (rs 2) w0 w1) (rs 3)).val
      = RTb + 32 := by
  have M := mainDisj_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ht hlo
  have vr : (bwv RTb).val = RTb := vRT
  have vs := vStA M.tr
  have h2 := rs_val (i := 2) (by omega)
  have h3 := rs_val (i := 3) (by omega)
  have hn := w1_nx0 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P v
  have d1 := vD1 M
  have f := ht.fits
  have al := ht.align
  have e : (wa (rs 3) 24#u64).val = RRb + 120 := by rw [waL _ _ 24 (by simp) (by omega), h3]
  have aS : Aligned (stA (bwv RTb)) := by show _ % 8 = 0; omega
  have aR : Aligned (wa (rs 3) 24#u64) := by show _ % 8 = 0; omega
  have aD : Aligned (slotIdx t layout.tcb.SLOT_CTABLE) := by show _ % 8 = 0; omega
  have a2 : Aligned (rs 2) := by show _ % 8 = 0; omega
  have W := insW.writes (st := bst) (bL.wr S1 (stA (bwv RTb)) v) (w0 := w0) (w1 := w1) aD a2
    (nx := nxA bst (bL.wr S1 (stA (bwv RTb)) v) (rs 2)) (fun _ => by show _ % 8 = 0; omega)
  have k1 : bL.mem (insSl bst (bL.wr S1 (stA (bwv RTb)) v) (slotIdx t layout.tcb.SLOT_CTABLE) (rs 2) w0 w1) (wa (rs 3) 24#u64)
      = bL.mem (bL.wr S1 (stA (bwv RTb)) v) (wa (rs 3) 24#u64) :=
    W.mem_eq aR (fun h => by
      have := InsFoot.val h (by omega) (by omega) (by omega)
      omega)
  have k2 : bL.mem (bL.wr S1 (stA (bwv RTb)) v) (wa (rs 3) 24#u64) = bL.mem S1 (wa (rs 3) 24#u64) :=
    bL.mem_wr_ne aS aR (by omega)
  have n : NxA bst S1 (rs 3) = ts 1#u64 := nx_3 P
  unfold NxA at n
  show (sxF _).val = _
  rw [k1, k2, n, ts_val (by simp)]; simp

end w

end Fl4ProofsA64.P3
