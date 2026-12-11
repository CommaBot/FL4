import Fl4ProofsA64.P3.S1aMainWit

/-!
P3 (aarch64, Wave 36 slot 5 for slots 2 and 4): **the boot facts main-line step 1's `Pre` needs and nobody gave, on the witness `w1`**.

* **`slots01_w1`**: root CNode slot 1 holds `Thread (bwv RTb)` (the root thread's TCB cap), slot 0 is `Null` (`capOf nc 1`, `capOf nc 0`).
* **`idleSc_w1`**: the core's `IDLE_SC` word is the idle SC (`ib + 4096`), which is not the root SC `bwv SCb`; **`idleScNew_w1`**: nor the new SC `bwv UTb`.
* **The idle thread `bL.idleW S1 = bwv ib`**: `idl_val_w1` (its address), `idl_tcb_w1` (`TcbAddr`), `idl_rr_w1` (its 4 KiB lies below the root CNode, hence below the root thread, SC, UT region: `idl_off_w1`, `idl_sc_w1`, `idl_ut_w1`),
  `idl_node_w1` (the per-core node area is off the idle thread's 4 KiB), `idl_ks_w1` (any kernel-state block word is off it: the `DOMAIN_TIME` / `CUR_DOMAIN` words).
These are the elementary inequalities of S2's `IdlDisj` / S4's `KsDisj` (assembled there).
Premises: `BootLay1 kb ib nc` [P] (satisfiable). No [S]/[J]/[W]/[V?]. New file only.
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

theorem slots01_w1 :
    capA bst S1 (wa (bwv RRb) (core.num.U64.wrapping_mul 1#u64 32#u64)) = .Thread (bwv RTb) ∧
    capA bst S1 (wa (bwv RRb) (core.num.U64.wrapping_mul 0#u64 32#u64)) = .Null := by
  have m1 : (core.num.U64.wrapping_mul 1#u64 32#u64).val = 32 := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]
  have m0 : (core.num.U64.wrapping_mul 0#u64 32#u64).val = 0 := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]
  have v : (bwv RRb).val = RRb := vRR
  constructor
  · have h := cap_root (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 1) (by omega)
      (x := wa (bwv RRb) (core.num.U64.wrapping_mul 1#u64 32#u64)) (by rw [waL _ _ 32 m1 (by rw [v]; norm_num), v])
    rw [h]; simp [capOf, slotC, fixC]
  · have h := cap_root (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 0) (by omega)
      (x := wa (bwv RRb) (core.num.U64.wrapping_mul 0#u64 32#u64)) (by rw [waL _ _ 0 m0 (by rw [v]; norm_num), v])
    rw [h]; simp [capOf, slotC, fixC]

theorem idle_w1 : bL.idleW S1 = bwv ib.val := by
  rw [idle1 P]
  show bL.mem (bootS kb ib nc r now mt) (bL.nodeAt (bootS kb ib nc r now mt) 0#u64 layout.node.IDLE_THREAD) = _
  rw [node_t P.w0 (zero_cs P.w0) (k := 8) (by simp [layout.node.IDLE_THREAD]) (Or.inr (Or.inl rfl))]
  simp

theorem idl_val_w1 : (bL.idleW S1).val = ib.val := by
  have h1 := P.w0.ibw; have h2 := P.w0.nc0
  rw [idle_w1 P, BootWit.wv (by omega)]

theorem idl_tcb_w1 : TcbAddr (bL.idleW S1) := by
  have v := idl_val_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have := P.w0.ibw; have := P.w0.nc0; have := P.w0.ib4k; have := P.w0.ib0
  exact { ne0 := by omega, align := by omega, fits := by omega }

theorem idl_rr_w1 : (bL.idleW S1).val + 4096 ≤ RRb := by
  have v := idl_val_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have := P.ibR; have := P.w0.nc0
  omega

/-- Anything at or above the root CNode (the root thread, SC, the RAM untyped region, `t`) is off the idle thread's 4 KiB. -/
theorem idl_off_w1 {x : U64} (hx : RRb ≤ x.val) : (bL.idleW S1).val + 4096 ≤ x.val := by
  have := idl_rr_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  omega

theorem idl_node_w1 : ∀ o : U64, o.val < 4288 →
    (bL.nodeAt S1 (bL.cpu S1) o).val < (bL.idleW S1).val ∨ (bL.idleW S1).val + 4096 ≤ (bL.nodeAt S1 (bL.cpu S1) o).val := by
  intro o ho
  have v := idl_val_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have e : (bL.nodeAt S1 (bL.cpu S1) o).val = kb.val + 223488 + (0#u64 : U64).val * 4288 + o.val :=
    nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := 0#u64) (by simp) ho
  have := P.w0.apart; have := P.w0.nc0; have := P.w0.kbw
  simp at e
  omega

/-- A word of the kernel-state block is off the idle thread's 4 KiB. -/
theorem idl_ks_w1 {k : U64} (h1 : kb.val ≤ k.val) (h2 : k.val < kb.val + 788736) :
    k.val < (bL.idleW S1).val ∨ (bL.idleW S1).val + 4096 ≤ k.val := by
  have v := idl_val_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have := P.w0.apart; have := P.w0.nc0
  omega

theorem idleSc_w1 : bL.mem S1 (bL.nodeA S1 layout.node.IDLE_SC) ≠ bwv SCb := by
  have hn := w1_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (c := 0#u64) (K := layout.node.IDLE_SC)
    (by have := P.w0.nc0; show 0 < nc; omega) (by simp [layout.node.IDLE_SC]) (by simp)
  have hs := node_s (r := r) (now := now) (mt := mt) P.w0 (c := 0#u64) (zero_cs P.w0) (K := layout.node.IDLE_SC) (k := 32)
    (by simp [layout.node.IDLE_SC]) (Or.inr rfl)
  show bL.mem S1 (bL.nodeAt S1 0#u64 layout.node.IDLE_SC) ≠ _
  rw [hn, hs]
  intro h
  have hv := congrArg UScalar.val h
  have h1 := P.w0.ibw; have h2 := P.w0.nc0; have h3 := P.ibR
  have h4 : ib.val + (0#u64 : U64).val * 8192 + 4096 < 2 ^ 64 := by simp; omega
  rw [BootWit.wv h4, vSC] at hv
  simp at hv
  omega

/-- The same word is not the new SC (at the bottom of the RAM untyped). -/
theorem idleScNew_w1 : bL.mem S1 (bL.nodeA S1 layout.node.IDLE_SC) ≠ bwv UTb := by
  have hn := w1_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (c := 0#u64) (K := layout.node.IDLE_SC)
    (by have := P.w0.nc0; show 0 < nc; omega) (by simp [layout.node.IDLE_SC]) (by simp)
  have hs := node_s (r := r) (now := now) (mt := mt) P.w0 (c := 0#u64) (zero_cs P.w0) (K := layout.node.IDLE_SC) (k := 32)
    (by simp [layout.node.IDLE_SC]) (Or.inr rfl)
  show bL.mem S1 (bL.nodeAt S1 0#u64 layout.node.IDLE_SC) ≠ _
  rw [hn, hs]
  intro h
  have hv := congrArg UScalar.val h
  have h1 := P.w0.ibw; have h2 := P.w0.nc0; have h3 := P.ibR
  have h4 : ib.val + (0#u64 : U64).val * 8192 + 4096 < 2 ^ 64 := by simp; omega
  rw [BootWit.wv h4, vUT] at hv
  simp at hv
  omega

end w

end Fl4ProofsA64.P3
