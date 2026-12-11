import Fl4ProofsA64.P3.S1aMainBootFacts
import Fl4ProofsA64.P3.S1aMainIdl

/-!
P3 (aarch64, Wave 36 slot 5 for slots 2 and 4): **`IdlDisj` and `KsDisj` on the boot witness `w1`** (assembled from `S1aMainBootFacts`).

* **`idlDisj_w1`**: the idle thread `bL.idleW S1` is apart from the root thread `bwv RTb`, the new thread `t` (`UTb ≤ t`), an SC `sc` at or above the root CNode (`RRb ≤ sc`: the root SC `bwv SCb`, the RAM untyped `bwv UTb`), the root CNode `bwv RRb` and the node block.
* **`ksDisj_w1`**: a kernel-state word `k` (in `[kb, kb + 788736)`) is outside `[r, r+4096)`, `[t, t+4096)`, the idle thread's 4 KiB and the root CNode; **`ksDisj_domTime_w1`**, **`ksDisj_curDom_w1`**: its two instances, `DOMAIN_TIME` and `CUR_DOMAIN`.
Premises: `BootLay1 kb ib nc` [P], `TcbAddr t`, `UTb ≤ t`. No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

local notation "wa" => core.num.U64.wrapping_add

section w
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

theorem idlDisj_w1 {t sc : U64} (ht : TcbAddr t) (hlo : UTb ≤ t.val) (hsc : RRb ≤ sc.val) :
    IdlDisj bst S1 (bL.idleW S1) (bwv RTb) t sc (bwv RRb) := by
  have vr : (bwv RTb).val = RTb := vRT
  have vc : (bwv RRb).val = RRb := vRR
  have o := fun {x : U64} (hx : RRb ≤ x.val) => idl_off_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx
  exact
    { ti := idl_tcb_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
      ir := Or.inl (by have := o (x := bwv RTb) (by rw [vr]; norm_num); omega)
      it := Or.inl (by have := o (x := t) (by omega); omega)
      isc := Or.inr (o hsc)
      icn := Or.inr (o (x := bwv RRb) (by rw [vc]))
      nI := idl_node_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P }

theorem ksDisj_w1 {t k : U64} (hlo : UTb ≤ t.val) (h1 : kb.val ≤ k.val) (h2 : k.val < kb.val + 788736) :
    KsDisj k (bL.idleW S1) (bwv RTb) t (bwv RRb) := by
  have vr : (bwv RTb).val = RTb := vRT
  have vc : (bwv RRb).val = RRb := vRR
  have hR := P.kbR
  exact
    { kr := Or.inl (by rw [vr]; norm_num; omega)
      kt := Or.inl (by norm_num at hlo; omega)
      ki := idl_ks_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h1 h2
      kc := Or.inl (by rw [vc]; omega) }

theorem ksDisj_domTime_w1 {t : U64} (hlo : UTb ≤ t.val) :
    KsDisj (wa (bL.ksb S1) layout.ks.DOMAIN_TIME) (bL.idleW S1) (bwv RTb) t (bwv RRb) := by
  have kv : (bL.ksb S1).val = kb.val := rfl
  have e := waL (bL.ksb S1) layout.ks.DOMAIN_TIME 16 (by simp [layout.ks.DOMAIN_TIME]) (by have := P.w0.kbw; omega)
  exact ksDisj_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hlo (by omega) (by omega)

theorem ksDisj_curDom_w1 {t : U64} (hlo : UTb ≤ t.val) :
    KsDisj (wa (bL.ksb S1) layout.ks.CUR_DOMAIN) (bL.idleW S1) (bwv RTb) t (bwv RRb) := by
  have kv : (bL.ksb S1).val = kb.val := rfl
  have e := waL (bL.ksb S1) layout.ks.CUR_DOMAIN 8 (by simp [layout.ks.CUR_DOMAIN]) (by have := P.w0.kbw; omega)
  exact ksDisj_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hlo (by omega) (by omega)

end w

end Fl4ProofsA64.P3
