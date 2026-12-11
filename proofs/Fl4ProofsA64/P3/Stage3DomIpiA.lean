/-
P3 (aarch64, A64-P3 Stage 3, record edit #8b part B, items 5 and 6): the one-domain schedule words (`NdOKA`,
`P3/ScDomainA`) and this core's empty IPI pair (`SilentScheduleIpiA`, `P3/ScScheduleTimerA`) at the boot witnesses
`w0` / `w1`, and the frame of the IPI pair.  The record field `domOK` is added by record edit #8b-B1 (`JStage3A.domOK`); `ipiZero` is not added yet.

No premise.
-/
import Fl4ProofsA64.P3.ScScheduleTimerA
import Fl4ProofsA64.P3.JBootW1SA
import Fl4ProofsA64.P3.JBootW0A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
  Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section frame
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The IPI pair is framed by the two words. -/
theorem SilentScheduleIpiA.keep {s s' : S} (H : SilentScheduleIpiA (st := st) s)
    (lo : L.mem s' (L.nodeAt s' (L.cpu s') layout.node.IPI_PENDING) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING))
    (hi : L.mem s' (L.nodeAt s' (L.cpu s') layout.node.IPI_PENDING_HI) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI)) : SilentScheduleIpiA (st := st) s' :=
  ⟨lo.trans H.1, hi.trans H.2⟩

end frame

section boot
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

private theorem wa_kbA (hk : kb.val + 788736 ≤ 2 ^ 64) {o : U64} (ho : o.val < 788736) :
    (wa kb o).val = kb.val + o.val := by
  rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)

private theorem ksW_domA {o : Nat} (h1 : 24 ≤ o) (h2 : o < 224) (h3 : o ≠ 48) :
    ksW ib nc r now o = if o = 200 then 72057594037927935#u64 else 0#u64 := by
  unfold ksW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h3]

private theorem ksW1_lowA {o : Nat} (h : o < 224) : ksW1 ib nc r now o = ksW ib nc r now o := by
  unfold ksW1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private theorem ksW_nodesA (hn : nc < 2 ^ 64) : (ksW ib nc r now 0).val = nc := by
  unfold ksW
  rw [if_neg (by omega), if_pos rfl]
  exact bwv_val hn

private theorem ksW_krA {o : Nat} (h : o = 48) : ksW ib nc r now o = r := by
  subst h
  unfold ksW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- (record edit #8b-B, item 5; F1: `hn`, the boot's core count is the platform's; F4: `hr`, `KERNEL_ROOT = r` is the
spec's global user VSpace) **`NdOKA` at `w0`.** -/
theorem boot_ndOKA (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (hk : kb.val + 788736 ≤ 2 ^ 64) (ha : kb.val % 8 = 0) (hn : nc = fl4A64Platform.numNodes)
    (hn' : nc ≤ 128) :
    NdOKA (st := bst) (bootS kb ib nc r now mt) (bootSA kb ib nc now mt) := by
  have w0 : ((bL).mem (bootS kb ib nc r now mt) (wa ((bL).ksb (bootS kb ib nc r now mt)) 0#u64)).val =
      fl4A64Platform.numNodes := by
    have hal : Aligned (wa kb 0#u64) := by
      show (wa kb 0#u64).val % 8 = 0
      rw [wa_kbA hk (o := 0#u64) (by show (0 : Nat) < 788736; decide)]; show (kb.val + 0) % 8 = 0; omega
    show ((bootS kb ib nc r now mt).m (wa kb 0#u64)).val = _
    rw [bootS_m hal]
    show (bootM kb ib nc r now mt (wa kb 0#u64)).val = _
    rw [bootM_ks hk (o := 0) (by omega) (wa_kbA hk (o := 0#u64) (by show (0 : Nat) < 788736; decide)),
      ksW_nodesA (by omega)]
    exact hn
  have word (o : U64) (h1 : 24 ≤ o.val) (h2 : o.val < 224) (h3 : o.val ≠ 48) :
      (bL).mem (bootS kb ib nc r now mt) (wa ((bL).ksb (bootS kb ib nc r now mt)) o) =
        if o.val = 200 then 72057594037927935#u64 else 0#u64 := by
    have v := wa_kbA hk (o := o) (by omega)
    by_cases hal : Aligned (wa kb o)
    · show (bootS kb ib nc r now mt).m (wa kb o) = _
      rw [bootS_m hal]
      show bootM kb ib nc r now mt (wa kb o) = _
      rw [bootM_ks hk (o := o.val) (by omega) (wa_kbA hk (by omega)), ksW_domA h1 h2 h3]
    · show (bootS kb ib nc r now mt).m (wa kb o) = _
      have hn' : ¬ (wa kb o).val % 8 = 0 := hal
      rw [BS.m_un _ hal, if_neg (by omega)]
  have kword : (bL).mem (bootS kb ib nc r now mt) (wa ((bL).ksb (bootS kb ib nc r now mt)) 48#u64) = r := by
    have hal : Aligned (wa kb 48#u64) := by
      show (wa kb 48#u64).val % 8 = 0
      rw [wa_kbA hk (o := 48#u64) (by decide)]; show (kb.val + 48) % 8 = 0; omega
    show (bootS kb ib nc r now mt).m (wa kb 48#u64) = r
    rw [bootS_m hal]
    show bootM kb ib nc r now mt (wa kb 48#u64) = r
    rw [bootM_ks hk (o := (48#u64 : U64).val) (by decide) (wa_kbA hk (by decide)), ksW_krA (by decide)]
  refine NdOKA.of_bootWordsA (st := bst) rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ w0 ?_ ?_ ha (by show (0#u64 : U64).val < 128; decide)
  · exact (word 24#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (word 32#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (word 192#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (word 200#u64 (by simp) (by simp) (by simp)).trans (if_pos (by simp))
  · exact (word 208#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (word 216#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (congrArg specPtr kword).trans hr
  · show kb.val + ksSizeA ≤ 2 ^ 64
    unfold ksSizeA; omega

/-- (record edit #8b-B, item 5; F4: `hr`) **`NdOKA` at `w1`.** -/
theorem w1_ndOKA (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (P : BootLay1 kb ib nc) (ha : kb.val % 8 = 0) (hn : nc = fl4A64Platform.numNodes) :
    NdOKA (st := bst) (w1S kb ib nc r now mt sl uw) (w1SA kb ib nc now mt sl) := by
  have hk : kb.val + 788736 ≤ 2 ^ 64 := P.w0.kbw
  have w0 : ((bL).mem (w1S kb ib nc r now mt sl uw) (wa ((bL).ksb (w1S kb ib nc r now mt sl uw)) 0#u64)).val =
      fl4A64Platform.numNodes := by
    have hal : Aligned (wa kb 0#u64) := by
      show (wa kb 0#u64).val % 8 = 0
      rw [wa_kbA hk (o := 0#u64) (by show (0 : Nat) < 788736; decide)]; show (kb.val + 0) % 8 = 0; omega
    show ((w1S kb ib nc r now mt sl uw).m (wa kb 0#u64)).val = _
    rw [w1S_m hal]
    show (w1M kb ib nc r now mt sl uw (wa kb 0#u64)).val = _
    rw [w1M_ks P (o := 0) (by omega) (wa_kbA hk (o := 0#u64) (by show (0 : Nat) < 788736; decide)),
      ksW1_lowA (by omega), ksW_nodesA (by have := P.w0.nc128; omega)]
    exact hn
  have word (o : U64) (h1 : 24 ≤ o.val) (h2 : o.val < 224) (h3 : o.val ≠ 48) :
      (bL).mem (w1S kb ib nc r now mt sl uw) (wa ((bL).ksb (w1S kb ib nc r now mt sl uw)) o) =
        if o.val = 200 then 72057594037927935#u64 else 0#u64 := by
    have v := wa_kbA hk (o := o) (by omega)
    by_cases hal : Aligned (wa kb o)
    · show (w1S kb ib nc r now mt sl uw).m (wa kb o) = _
      rw [w1S_m hal]
      show w1M kb ib nc r now mt sl uw (wa kb o) = _
      rw [w1M_ks P (o := o.val) (by omega) (wa_kbA hk (by omega)), ksW1_lowA h2, ksW_domA h1 h2 h3]
    · show (w1S kb ib nc r now mt sl uw).m (wa kb o) = _
      have hn' : ¬ (wa kb o).val % 8 = 0 := hal
      rw [BS.m_un _ hal, if_neg (by omega)]
  have kword : (bL).mem (w1S kb ib nc r now mt sl uw) (wa ((bL).ksb (w1S kb ib nc r now mt sl uw)) 48#u64) = r := by
    have hal : Aligned (wa kb 48#u64) := by
      show (wa kb 48#u64).val % 8 = 0
      rw [wa_kbA hk (o := 48#u64) (by decide)]; show (kb.val + 48) % 8 = 0; omega
    show (w1S kb ib nc r now mt sl uw).m (wa kb 48#u64) = r
    rw [w1S_m hal]
    show w1M kb ib nc r now mt sl uw (wa kb 48#u64) = r
    rw [w1M_ks P (o := (48#u64 : U64).val) (by decide) (wa_kbA hk (by decide)), ksW1_lowA (by decide),
      ksW_krA (by decide)]
  refine NdOKA.of_bootWordsA (st := bst) rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ w0 ?_ ?_ ha (by show (0#u64 : U64).val < 128; decide)
  · exact (word 24#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (word 32#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (word 192#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (word 200#u64 (by simp) (by simp) (by simp)).trans (if_pos (by simp))
  · exact (word 208#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (word 216#u64 (by simp) (by simp) (by simp)).trans (if_neg (by simp))
  · exact (congrArg specPtr kword).trans hr
  · show kb.val + ksSizeA ≤ 2 ^ 64
    unfold ksSizeA; omega

private theorem ksW_ipiA {o : Nat} (hn : 0 < nc) (ho : o = 120 ∨ o = 128) :
    ksW ib nc r now (223488 + o) = 0#u64 := by
  unfold ksW
  rw [if_pos (by omega), show (223488 + o - 223488) / 4288 = 0 by omega,
    show (223488 + o - 223488) % 4288 = o by omega]
  unfold nodeW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- (record edit #8b-B, item 6) **The IPI pair is empty at `w0`.** -/
theorem boot_ipiZeroA (hk : kb.val + 788736 ≤ 2 ^ 64) (hn : 0 < nc) :
    SilentScheduleIpiA (st := bst) (bootS kb ib nc r now mt) := by
  have word (o : U64) (ho : o.val = 120 ∨ o.val = 128) :
      (bL).mem (bootS kb ib nc r now mt)
        ((bL).nodeAt (bootS kb ib nc r now mt) ((bL).cpu (bootS kb ib nc r now mt)) o) = 0#u64 := by
    have v : ((bL).nodeAt (bootS kb ib nc r now mt) ((bL).cpu (bootS kb ib nc r now mt)) o).val =
        kb.val + (223488 + o.val) := by
      rw [nodeAt_valSc (by show kb.val + ksSizeA ≤ 2 ^ 64; unfold ksSizeA; omega)
        (by show (0#u64 : U64).val < 128; decide) (by omega)]
      show kb.val + 223488 + (0#u64 : U64).val * 4288 + o.val = _
      simp; omega
    by_cases hal : Aligned ((bL).nodeAt (bootS kb ib nc r now mt) ((bL).cpu (bootS kb ib nc r now mt)) o)
    swap; exact BS.m_un _ hal
    show (bootS kb ib nc r now mt).m ((bL).nodeAt (bootS kb ib nc r now mt) ((bL).cpu (bootS kb ib nc r now mt)) o) = 0#u64
    rw [bootS_m hal]
    show bootM kb ib nc r now mt _ = 0#u64
    rw [bootM_ks hk (o := 223488 + o.val) (by omega) v, ksW_ipiA hn ho]
  exact ⟨word _ (Or.inl (by simp [layout.node.IPI_PENDING])), word _ (Or.inr (by simp [layout.node.IPI_PENDING_HI]))⟩

/-- (record edit #8b-B, item 6) **The IPI pair is empty at `w1`.** -/
theorem w1_ipiZeroA (P : BootLay1 kb ib nc) (hn : 0 < nc) :
    SilentScheduleIpiA (st := bst) (w1S kb ib nc r now mt sl uw) := by
  have hk : kb.val + 788736 ≤ 2 ^ 64 := P.w0.kbw
  have word (o : U64) (ho : o.val = 120 ∨ o.val = 128) :
      (bL).mem (w1S kb ib nc r now mt sl uw)
        ((bL).nodeAt (w1S kb ib nc r now mt sl uw) ((bL).cpu (w1S kb ib nc r now mt sl uw)) o) = 0#u64 := by
    have v : ((bL).nodeAt (w1S kb ib nc r now mt sl uw) ((bL).cpu (w1S kb ib nc r now mt sl uw)) o).val =
        kb.val + (223488 + o.val) := by
      rw [nodeAt_valSc (by show kb.val + ksSizeA ≤ 2 ^ 64; unfold ksSizeA; omega)
        (by show (0#u64 : U64).val < 128; decide) (by omega)]
      show kb.val + 223488 + (0#u64 : U64).val * 4288 + o.val = _
      simp; omega
    by_cases hal : Aligned ((bL).nodeAt (w1S kb ib nc r now mt sl uw) ((bL).cpu (w1S kb ib nc r now mt sl uw)) o)
    swap; exact BS.m_un _ hal
    show (w1S kb ib nc r now mt sl uw).m ((bL).nodeAt (w1S kb ib nc r now mt sl uw) ((bL).cpu (w1S kb ib nc r now mt sl uw)) o) = 0#u64
    rw [w1S_m hal]
    show w1M kb ib nc r now mt sl uw _ = 0#u64
    rw [w1M_ks P (o := 223488 + o.val) (by omega) v]
    unfold ksW1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), ksW_ipiA hn ho]
  exact ⟨word _ (Or.inl (by simp [layout.node.IPI_PENDING])), word _ (Or.inr (by simp [layout.node.IPI_PENDING_HI]))⟩

end boot

end

end Fl4ProofsA64.P3.Sched
