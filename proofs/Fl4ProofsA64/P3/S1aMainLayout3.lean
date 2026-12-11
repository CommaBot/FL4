import Fl4ProofsA64.P3.S1aMainOldBoot
import Fl4ProofsA64.P3.S1aMainW3Apart
import Fl4ProofsA64.P3.S1aMainBootFacts
import Fl4ProofsA64.P3.S1aMainWit
import Fl4ProofsA64.P3.S1aMainIdl
import Fl4ProofsA64.P3.A64WitW1A

/-!
P3 (aarch64, Wave 36 slot 5 for slot 4): **the layout facts of `main_inv_3` that mention the new TCB `t`** (`layout3_boot`).

For `t` 4096-aligned inside `[UTb + 128, UTb + 2^20)` and a state `y` with the boot `ksb` (`KB`) and `cpu` (`0`), at the main-line parameters `mainBootP t sl`: the six disjointness records
`MainDisj` (root SC, new SC), `IdlDisj` (root SC, new SC) and `KsDisj` (`DOMAIN_TIME`, `CUR_DOMAIN`). The node block's position depends on `ksb` and `cpu` only (`MainDisj.node_congr`, `IdlDisj.node_congr`).
`ksCD_idlR_w1`: the `CUR_DOMAIN` word is off the idle TCB and the root TCB (the `t`-free part of `KsDisj`, for `utRetype_tcbDomain`'s `hkT`).
Premises: hypotheses only (`t` aligned and in the free part of the root Untyped). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section g
variable {kb ib r now mt sl : U64} {uw : U64 → U64} (P : BootLay1 kb ib 1)
include r now mt sl uw P

local notation "S1b" => w1S kb ib 1 r now mt sl uw

theorem layout3_nodes {y : BS} (hk : bL.ksb y = kb) (hc : bL.cpu y = 0#u64) {o : U64} (ho : o.val < 4288) :
    (bL.nodeAt y (bL.cpu y) o).val < RRb := by
  have hk' : bL.ksb y = bL.ksb S1b := hk
  have hc' : bL.cpu y = bL.cpu S1b := hc
  have e : bL.nodeAt y (bL.cpu y) o = bL.nodeAt S1b (bL.cpu S1b) o := by
    rw [hc, nodeAt_of_ksb hk']
    rfl
  have v : (bL.nodeAt S1b (bL.cpu S1b) o).val = kb.val + 223488 + (0#u64 : U64).val * 4288 + o.val :=
    nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := 0#u64) (by simp) ho
  have := P.kbR
  rw [e]
  simp at v
  omega

theorem layout3_boot_g {t : U64} {y : BS} (ht4 : t.val % 4096 = 0) (hlo : UTb + 128 ≤ t.val)
    (hhi : t.val + 4096 ≤ UTb + 2 ^ 20) (hk : bL.ksb y = kb) (hc : bL.cpu y = 0#u64) :
    MainDisj bst y (bwv RTb) t (bwv SCb) (bwv RRb) ∧ MainDisj bst y (bwv RTb) t (bwv UTb) (bwv RRb) ∧
    IdlDisj bst y (bwv ib.val) (bwv RTb) t (bwv SCb) (bwv RRb) ∧ IdlDisj bst y (bwv ib.val) (bwv RTb) t (bwv UTb) (bwv RRb) ∧
    KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) (bwv ib.val) (bwv RTb) t (bwv RRb) ∧
    KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) (bwv ib.val) (bwv RTb) t (bwv RRb) := by
  have kbR := P.kbR
  have ibR := P.ibR
  have vr : (bwv RTb).val = RTb := vRT
  have vs : (bwv SCb).val = SCb := vSC
  have vc : (bwv RRb).val = RRb := vRR
  have vu : (bwv UTb).val = UTb := vUT
  have vi : (bwv ib.val).val = ib.val := bwv_val (by have := ib.hBounds; simpa [U64.size_def, U64.numBits] using this)
  have ht : TcbAddr t :=
    { ne0 := fun e => by rw [e] at hlo; simp at hlo
      align := by simpa using ht4
      fits := by omega }
  have hn := fun {o : U64} (ho : o.val < 4288) =>
    layout3_nodes (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hk hc ho
  have hk' : bL.ksb y = bL.ksb S1b := hk
  have hc' : bL.cpu y = bL.cpu S1b := hc
  have D1 : MainDisj bst y (bwv RTb) t (bwv SCb) (bwv RRb) :=
    (mainDisj_w1 P ht (by omega : UTb ≤ t.val) : MainDisj bst S1b (bwv RTb) t (bwv SCb) (bwv RRb)).node_congr hk' hc'
  have D2 : MainDisj bst y (bwv RTb) t (bwv UTb) (bwv RRb) :=
    { tr := D1.tr
      tt := ht
      trne := D1.trne
      scT := Or.inl (by rw [vu]; omega)
      scR := Or.inr (by rw [vr, vu]; norm_num)
      cnT := D1.cnT
      cnR := D1.cnR
      cnSc := Or.inl (by rw [vc, vu]; norm_num)
      scFit := by rw [vu]; norm_num
      cnFit := D1.cnFit
      nT := D1.nT
      nR := D1.nR
      nSc := fun o ho => Or.inl (by have := hn ho; rw [vu]; omega)
      nCn := D1.nCn }
  have hidl : TcbAddr (bwv ib.val) := by
    have h := idl_tcb_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
    rwa [idle_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P] at h
  have idlN : ∀ o : U64, o.val < 4288 →
      (bL.nodeAt y (bL.cpu y) o).val < (bwv ib.val).val ∨
        (bwv ib.val).val + 4096 ≤ (bL.nodeAt y (bL.cpu y) o).val := fun o ho => by
    have e : bL.nodeAt y (bL.cpu y) o = bL.nodeAt S1b (bL.cpu S1b) o := by
      rw [hc, nodeAt_of_ksb hk']
      rfl
    have h := idl_node_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P o ho
    rw [idle_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P] at h
    rw [e]
    exact h
  have I1 : IdlDisj bst y (bwv ib.val) (bwv RTb) t (bwv SCb) (bwv RRb) :=
    { ti := hidl
      ir := Or.inl (by rw [vi, vr]; omega)
      it := Or.inl (by rw [vi]; omega)
      isc := Or.inr (by rw [vi, vs]; omega)
      icn := Or.inr (by rw [vi, vc]; omega)
      nI := idlN }
  have I2 : IdlDisj bst y (bwv ib.val) (bwv RTb) t (bwv UTb) (bwv RRb) :=
    { I1 with isc := Or.inr (by rw [vi, vu]; omega) }
  have kwv : ∀ o : U64, o.val < 788736 - 16 → (wa (bL.ksb y) o).val = kb.val + o.val := fun o ho => by
    rw [hk, wa_valP]
    exact Nat.mod_eq_of_lt (by have := kb.hBounds; simp [U64.size_def, U64.numBits] at this ⊢; omega)
  have ks : ∀ o : U64, o.val ≤ 16 → 8 ≤ o.val →
      KsDisj (wa (bL.ksb y) o) (bwv ib.val) (bwv RTb) t (bwv RRb) := fun o h1 h2 => by
    have hv := kwv o (by omega)
    refine { kr := Or.inl (by rw [hv, vr]; omega), kt := Or.inl (by rw [hv]; omega),
             ki := ?_, kc := Or.inl (by rw [hv, vc]; omega) }
    have h := idl_ks_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
      (k := wa (bL.ksb y) o) (by rw [hv]; omega) (by rw [hv]; omega)
    rw [idle_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P] at h
    exact h
  have dt : (layout.ks.DOMAIN_TIME).val = 16 := by simp [layout.ks.DOMAIN_TIME]
  have cd : (layout.ks.CUR_DOMAIN).val = 8 := by simp [layout.ks.CUR_DOMAIN]
  exact ⟨D1, D2, I1, I2, ks _ (by omega) (by omega), ks _ (by omega) (by omega)⟩ -- audit:anon-ok

end g

/-- **The layout facts of `main_inv_3` that mention `t`** (module docstring). -/
theorem layout3_boot {t sl : U64} {y : BS} (ht4 : t.val % 4096 = 0) (hlo : UTb + 128 ≤ t.val)
    (hhi : t.val + 4096 ≤ UTb + 2 ^ 20) (hk : bL.ksb y = KB) (hc : bL.cpu y = 0#u64) :
    MainDisj bst y (mainBootP t sl).r (mainBootP t sl).t (mainBootP t sl).rsc (mainBootP t sl).cn ∧
    MainDisj bst y (mainBootP t sl).r (mainBootP t sl).t (mainBootP t sl).sc (mainBootP t sl).cn ∧
    IdlDisj bst y (mainBootP t sl).idl (mainBootP t sl).r (mainBootP t sl).t (mainBootP t sl).rsc (mainBootP t sl).cn ∧
    IdlDisj bst y (mainBootP t sl).idl (mainBootP t sl).r (mainBootP t sl).t (mainBootP t sl).sc (mainBootP t sl).cn ∧
    KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) (mainBootP t sl).idl (mainBootP t sl).r (mainBootP t sl).t (mainBootP t sl).cn ∧
    KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) (mainBootP t sl).idl (mainBootP t sl).r (mainBootP t sl).t (mainBootP t sl).cn :=
  layout3_boot_g (r := 0#u64) (now := 0#u64) (mt := 0#u64) (sl := sl) (uw := fun _ => 0#u64) lay1 ht4 hlo hhi hk hc

end

end Fl4ProofsA64.P3
