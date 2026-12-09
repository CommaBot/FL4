/-
P3 (aarch64, A64 P7, line `rich`, E1 part 5): **`tabS1` at `w1r`** (`TabOffA` for each Stage-1 table of `w1Tb`), the
rich analogue of `tabOff_w1A`: every footprint word of `richZA` (with `S1 := ∅`) is off the four tables' pages
(`W1OffA`: a `w1` word below / between / above them, or any word of the new blocks `≥ NB`), and no related object
is named `specPtr p`. Hypotheses: `BootLayA`, `BootKsA`, `BootLay1`, `W1W`. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG3A
import Fl4ProofsA64.P3.A64WitRichJaA
import Fl4ProofsA64.P3.TabOffW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g3b
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)

set_option hygiene false in
local notation "SR" => richS kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- An SC of `richH` is `w1`'s (copy of `A64WitRichJbA.richScs_cases`; that module clashes with G1cA on `rich_vs`). -/
theorem richScs_casesE {c : U64} (h : c ∈ (richH kb ib nc).scs) : c ∈ (w1H kb ib nc).scs := by
  obtain ⟨z, h⟩ := h
  unfold richH at h
  split_ifs at h with h1
  all_goals first | exact ⟨z, h⟩ | cases h

/-- Every word at or above the Stage-2 block is off the four tables. -/
theorem rich_farOff {w : U64} (h : S2n ≤ w.val) : W1OffA w := by
  unfold W1OffA; right; right; omega

/-- A word of `tv`'s TCB page. -/
theorem rich_tvOff {K : U64} (hK4 : K.val < 4096) : W1OffA (wa (bwv TVn) K) := by
  apply rich_farOff
  rw [waV_A (by rw [vTV]; omega), vTV]; omega

include P in
theorem rich_nodeOffA {c o : U64} (hc : c.val < nc) (ho : o.val < 4288) :
    W1OffA (bL.nodeAt (richS kb ib nc r now mt sl uw) c o) :=
  w1_nodeOffA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc ho

include P in
/-- A TCB word of `richH`. -/
theorem rich_tcbOff {t K : U64} (ht : t ∈ (richH kb ib nc).tcbs) (hK4 : K.val < 4096) : W1OffA (wa t K) := by
  rcases richTcbs_casesAp ht with e | ht'
  · apply rich_farOff
    rw [waV_A (by omega)]; omega
  · exact w1_tcbOffA P ht' hK4

set_option maxHeartbeats 2000000 in
include hL hK P in
/-- **`TabOffA` at `w1r`** (module docstring). -/
theorem rich_tabOff (hW : W1W kb ib nc r now mt sl uw) {p : U64} (hp : p ∈ w1Tb) :
    TabOffA (L := bL) (richZA kb ib nc) (richMA ib nc) SR p := by
  have h1 := P.kbR; have h2 := P.ibR; have hkw := P.w0.kbw; have h128 := P.w0.nc128
  have hks : bL.ksb SR = kb := rfl
  have hpv : p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := w1Tb_val hp
  have PL := rich_place hL hK P hW
  refine ⟨fun i hi hF => ?_, fun q hq e => ?_⟩
  · have hb := peAF_valA (p := p) (by rcases hpv with e | e | e | e <;> omega) hi
    generalize hbw : peAF p i = b at hF hb
    have key : ∀ w : U64, W1OffA w → w = b → False := by
      intro w hw e; subst e; unfold W1OffA at hw; rcases hpv with e | e | e | e <;> omega
    cases hF with
    | slot y w hy hw =>
      obtain ⟨q, k, j, hq, hs, hyv, htj⟩ := slotW_valA PL hy
      have hy32 : y.val + 32 ≤ VSb ∨ (VSb + 4096 ≤ y.val ∧ y.val + 32 ≤ L1b) ∨
          (L3b + 4096 ≤ y.val ∧ y.val + 32 < 2 ^ 64) := by
        rcases richTh_info hL hK P hq with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨hq', -⟩
        · rw [s] at hs; right; right; omega
        · rw [s] at hs; right; right; omega
        · rw [s] at hs; right; right; omega
        · rw [s] at hs; right; right; omega
        · rcases w1ThA_cases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hb0
          · rw [show (ObjKindA.cnode 13).size = 262144 from rfl] at hs
            rw [vRR] at hyv; left; omega
          · have := htj rfl
            rw [vRT] at hyv; right; left; omega
          · rw [show (ObjKindA.other 4096).size = 4096 from rfl] at hs
            unfold FrPg at hF; omega
          · have := (bootTh_ltA hL hK P hb0).1; left; omega
      have e8 : (8#u64 : U64).val = 8 := rfl
      have e16 : (16#u64 : U64).val = 16 := rfl
      have e24 : (24#u64 : U64).val = 24 := rfl
      refine key _ ?_ rfl
      unfold W1OffA
      rcases hw with rfl | rfl | rfl | rfl
      · omega
      all_goals rw [waV_A (by omega)]; omega
    | nslot w h =>
      cases h with
      | node c w hc hw =>
        have hc' : c.val < nc := hc
        rcases hw with rfl | rfl | rfl | rfl <;> exact key _ (rich_nodeOffA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc' (by simp [layout.node.CUR_THREAD,
          layout.node.IDLE_THREAD, layout.node.CUR_SC, layout.node.IDLE_SC])) rfl
      | cur w hw =>
        have hc' : (bL.cpu S1).val < nc := hL.nc0
        rcases hw with rfl | rfl <;> exact key _ (rich_nodeOffA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc' (by simp [layout.node.SCHED_ACTION,
          layout.node.CUR_TIME])) rfl
      | cur2 w hw =>
        have hc' : (bL.cpu S1).val < nc := hL.nc0
        rcases hw with rfl | rfl <;> exact key _ (rich_nodeOffA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc' (by simp [layout.node.CONSUMED,
          layout.node.REPROGRAM])) rfl
      | tcb t w ht hw =>
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact key _ (by rw [stA_eq]; exact rich_tcbOff P (by exact ht) (by simp)) rfl
        all_goals exact key _ (rich_tcbOff P (by exact ht) (by simp)) rfl
      | tcb2 t w ht hw => rcases hw with rfl | rfl <;> exact key _ (rich_tcbOff P (by exact ht) (by simp)) rfl
      | sc c hc => exact key _ (w1_scOffA hL P (richScs_casesE hc) (by simp)) rfl
      | sc2 c hc => exact key _ (w1_scOffA hL P (richScs_casesE hc) (by simp)) rfl
      | vcpu v w hv hw =>
        have e24 : (24#u64 : U64).val = 24 := rfl
        refine key _ (rich_farOff ?_) rfl
        rcases richV_cases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · rw [vVB]; omega
        · rw [waV_A (by rw [vVB]; omega), vVB]; omega
        · rw [vVR]; omega
        · rw [waV_A (by rw [vVR]; omega), vVR]; omega
      | irq j hj =>
        refine key _ ?_ rfl
        rw [hks]; unfold W1OffA; rw [irqWordA_val hK.fit hj]; left; omega
      | glob w hw =>
        refine key _ ?_ rfl
        have e8 : (8#u64 : U64).val = 8 := rfl
        have e16 : (16#u64 : U64).val = 16 := rfl
        rw [hks] at hw; unfold W1OffA
        rcases hw with rfl | rfl <;> rw [waV_A (by omega)] <;> omega
      | vs w hw =>
        cases hw with
        | asid hi hh =>
          refine key _ ?_ rfl
          unfold W1OffA; rw [hks, atAF_valA hkw hh]; left; omega
        | pool q lo hq hl =>
          have e : q.val = PLb := hq
          refine key _ ?_ rfl
          unfold W1OffA; rw [peAF_valA (by omega) hl]; right; left; omega
        | pt q j hq _ => exact absurd hq (Set.notMem_empty _)
        | high y j hy hj =>
          have hy' : y = bwv HWn := hy
          have e4096 : (4096#u64 : U64).val = 4096 := rfl
          refine key _ (rich_farOff ?_) rfl
          rw [hy', peAF_valA (by rw [waV_A (by rw [vHW]; omega), vHW]; omega) hj,
            waV_A (by rw [vHW]; omega), vHW]; omega
      | ext w hw =>
        have e4096 : (4096#u64 : U64).val = 4096 := rfl
        have e511 : (511#u64 : U64).val = 511 := rfl
        refine key _ (rich_farOff ?_) rfl
        cases hw with
        | s2lo r' i hr hi =>
          have hr' : r' = bwv S2n := hr
          subst hr'
          rw [peAF_valA (by rw [vS2]; omega) hi, vS2]; omega
        | s2hi r' i hr hi =>
          have hr' : r' = bwv S2n := hr
          subst hr'
          rw [peAF_valA (by rw [waV_A (by rw [vS2]; omega), vS2]; omega) hi,
            waV_A (by rw [vS2]; omega), vS2]; omega
        | s2pt t i ht hi =>
          have ht' : t = bwv T2n := ht
          subst ht'
          rw [peAF_valA (by rw [vT2]; omega) hi, vT2]; omega
        | wl0 y hy =>
          have hy' : y = bwv HWn := hy
          subst hy'
          rw [peAF_valA (by rw [vHW]; omega) (show (511#u64 : U64).val < 512 by decide), vHW]; omega
        | wlo y i hy hi =>
          have hy' : y = bwv HWn := hy
          subst hy'
          rw [peAF_valA (by rw [vHW]; omega) (by omega), vHW]; omega
  · have hpq : ∀ x : U64, specPtr x = specPtr p → x.val = p.val := fun x h => by rw [specPtr_inj h]
    rcases hq with ⟨q', hth, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨v, hv, e'⟩ | ⟨x, hx, e'⟩ | ⟨x, hx, e'⟩ |
      ⟨q', hq', rfl⟩ | ⟨q', hq', -⟩ | ⟨q', hq', e'⟩
    · have he := hpq q' e
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hth
      rcases richTh_info hL hK P hk with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨hk', -⟩
      · rcases hpv with h | h | h | h <;> omega
      · rcases hpv with h | h | h | h <;> omega
      · rcases hpv with h | h | h | h <;> omega
      · rcases hpv with h | h | h | h <;> omega
      · rcases w1ThA_cases hk' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hF, -⟩ | hb0
        · rw [vRR] at he; rcases hpv with h | h | h | h <;> omega
        · rw [vRT] at he; rcases hpv with h | h | h | h <;> omega
        · unfold FrPg at hF; rcases hpv with h | h | h | h <;> omega
        · have := (bootTh_ltA hL hK P hb0).1; rcases hpv with h | h | h | h <;> omega
    · have he := hpq t e
      rcases richTcbs_casesAp ht with e1 | ht'
      · rcases hpv with h | h | h | h <;> omega
      · rcases w1H_tcbs P ht' with ⟨c, hc, e''⟩ | e'' <;> rcases hpv with h | h | h | h <;> omega
    · unfold scRenA at e
      split_ifs at e
      · have := specPtr_eq_idleSc.1 e.symm; rcases hpv with h | h | h | h <;> omega
      · have he := hpq c e
        rcases w1H_scs P (richScs_casesE hc) with ⟨hb, -⟩ | ⟨e', -⟩
        · obtain ⟨c', hc', rfl⟩ := bootC_of (kb := kb) hL hb
          have := idleSA_val' hL hc'
          rcases hpv with h | h | h | h <;> omega
        · rcases hpv with h | h | h | h <;> omega
    · have he := hpq v (e'.trans e)
      rcases richV_cases hv with rfl | rfl
      · rw [vVB] at he; rcases hpv with h | h | h | h <;> omega
      · rw [vVR] at he; rcases hpv with h | h | h | h <;> omega
    · have he := hpq x (e'.trans e)
      have hx' : x = bwv S2n := hx
      subst hx'
      rw [vS2] at he; rcases hpv with h | h | h | h <;> omega
    · have he := hpq x (e'.trans e)
      have hx' : x = bwv HWn := hx
      subst hx'
      rw [vHW] at he; rcases hpv with h | h | h | h <;> omega
    · have he := hpq q' e
      have e'' : q'.val = PLb := hq'
      rcases hpv with h | h | h | h <;> omega
    · exact absurd hq' (Set.notMem_empty _)
    · have he := hpq q' (e'.trans e)
      have hq'' : q' = bwv T2n := hq'
      subst hq''
      rw [vT2] at he; rcases hpv with h | h | h | h <;> omega

end g3b
end
end Fl4ProofsA64.P3.Wit
