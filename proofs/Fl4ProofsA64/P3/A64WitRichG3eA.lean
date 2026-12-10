/-
P3 (aarch64, A64 P7, line `rich`, E1 part 8): **`unmPt` at `w1r`** (`UnmPtSpecA`): the only unmapped table cap of `richOS`
is `newC 3` (the page table at `UPn`); it is all-invalid, its spec object is an all-invalid `normalPT`, and it is off the
relation's footprint (`TabOffA`). Hypotheses: `BootLayA`, `BootKsA`, `BootLay1`, `W1W`. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG3dA
import Fl4ProofsA64.P3.A64WitRichG2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g3e
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)

set_option hygiene false in
local notation "SR" => richS kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw


/-- A word of the unmapped table's page is zero. -/
theorem rich_memUP (P : BootLay1 kb ib nc) {b : U64} (h1 : UPn ≤ b.val) (h2 : b.val < NEn) : bL.mem SR b = 0#u64 := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  rw [richMem]
  show richFM nc (w1M kb ib nc r now mt sl uw) b = 0#u64
  rw [richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), w1vFM_out (Or.inr (by omega))]
  exact w1vM_zero (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
include hL hK P in
/-- **`TabOffA` of the unmapped table at `w1r`.** -/
theorem rich_tabOffUP (hW : W1W kb ib nc r now mt sl uw) {p : U64} (hpv : p.val = UPn) :
    TabOffA (L := bL) (richZA kb ib nc) (richMA ib nc) SR p := by
  have h1 := P.kbR; have h2 := P.ibR; have hkw := P.w0.kbw; have h128 := P.w0.nc128
  have hks : bL.ksb SR = kb := rfl
  have PL := rich_place hL hK P hW
  refine ⟨fun i hi hF => ?_, fun q hq e => ?_⟩
  · have hb := peAF_valA (p := p) (by omega) hi
    generalize hbw : peAF p i = b at hF hb
    have key : ∀ w : U64, Off2 w → w = b → False := by
      intro w hw e; subst e; unfold Off2 at hw; omega
    have e8 : (8#u64 : U64).val = 8 := rfl
    have e16 : (16#u64 : U64).val = 16 := rfl
    have e24 : (24#u64 : U64).val = 24 := rfl
    have e4096 : (4096#u64 : U64).val = 4096 := rfl
    have e511 : (511#u64 : U64).val = 511 := rfl
    cases hF with
    | slot y w hy hw =>
      obtain ⟨q, k, j, hq, hs, hyv, htj⟩ := slotW_valA PL hy
      have hy32 : y.val + 32 ≤ S2n ∨ (NEn ≤ y.val ∧ y.val + 32 ≤ 2 ^ 64) := by
        rcases richTh_info hL hK P hq with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨hq', -⟩
        · rw [s] at hs; right; omega
        · rw [s] at hs; right; omega
        · rw [s] at hs; right; omega
        · rw [s] at hs; right; omega
        · rcases w1ThA_cases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hb0
          · rw [show (ObjKindA.cnode 13).size = 262144 from rfl] at hs
            rw [vRR] at hyv; left; omega
          · have := htj rfl
            rw [vRT] at hyv; left; omega
          · rw [show (ObjKindA.other 4096).size = 4096 from rfl] at hs
            unfold FrPg at hF; left; omega
          · have := (bootTh_ltA hL hK P hb0).1; left; omega
      refine key _ ?_ rfl
      unfold Off2
      rcases hw with rfl | rfl | rfl | rfl
      · omega
      all_goals rw [waV_A (by omega)]; omega
    | nslot w h =>
      cases h with
      | node c w hc hw =>
        have hc' : c.val < nc := hc
        rcases hw with rfl | rfl | rfl | rfl <;> exact key _ (rich_nodeLo (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc' (by simp [layout.node.CUR_THREAD,
          layout.node.IDLE_THREAD, layout.node.CUR_SC, layout.node.IDLE_SC])) rfl
      | cur w hw =>
        have hc' : (bL.cpu S1).val < nc := hL.nc0
        rcases hw with rfl | rfl <;> exact key _ (rich_nodeLo (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc' (by simp [layout.node.SCHED_ACTION,
          layout.node.CUR_TIME])) rfl
      | cur2 w hw =>
        have hc' : (bL.cpu S1).val < nc := hL.nc0
        rcases hw with rfl | rfl <;> exact key _ (rich_nodeLo (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc' (by simp [layout.node.CONSUMED,
          layout.node.REPROGRAM])) rfl
      | tcb t w ht hw =>
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact key _ (by rw [stA_eq]; exact rich_tcbLo P (by exact ht) (by simp)) rfl
        all_goals exact key _ (rich_tcbLo P (by exact ht) (by simp)) rfl
      | tcb2 t w ht hw => rcases hw with rfl | rfl <;> exact key _ (rich_tcbLo P (by exact ht) (by simp)) rfl
      | sc c hc => exact key _ (rich_scLo hL P (by exact hc) (by simp)) rfl
      | sc2 c hc => exact key _ (rich_scLo hL P (by exact hc) (by simp)) rfl
      | vcpu v w hv hw =>
        exfalso
        rcases richV_cases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · rw [vVB] at hb; omega
        · rw [waV_A (by rw [vVB]; omega), vVB] at hb; omega
        · rw [vVR] at hb; omega
        · rw [waV_A (by rw [vVR]; omega), vVR] at hb; omega
      | irq j hj =>
        refine key _ ?_ rfl
        rw [hks]; unfold Off2; rw [irqWordA_val hK.fit hj]; left; omega
      | glob w hw =>
        refine key _ ?_ rfl
        rw [hks] at hw; unfold Off2
        rcases hw with rfl | rfl <;> rw [waV_A (by omega)] <;> omega
      | vs w hw =>
        cases hw with
        | asid hi hh =>
          refine key _ ?_ rfl
          unfold Off2; rw [hks, atAF_valA hkw hh]; left; omega
        | pool q lo hq hl =>
          have e : q.val = PLb := hq
          refine key _ ?_ rfl
          unfold Off2; rw [peAF_valA (by omega) hl]; left; omega
        | pt q j hq _ => exact absurd hq (Set.notMem_empty _)
        | high y j hy hj =>
          have hy' : y = bwv HWn := hy
          rw [hy', peAF_valA (by rw [waV_A (by rw [vHW]; omega), vHW]; omega) hj,
            waV_A (by rw [vHW]; omega), vHW] at hb
          omega
      | ext w hw =>
        cases hw with
        | s2lo r' i' hr hi' =>
          have hr' : r' = bwv S2n := hr
          subst hr'
          rw [peAF_valA (by rw [vS2]; omega) hi', vS2] at hb; omega
        | s2hi r' i' hr hi' =>
          have hr' : r' = bwv S2n := hr
          subst hr'
          rw [peAF_valA (by rw [waV_A (by rw [vS2]; omega), vS2]; omega) hi',
            waV_A (by rw [vS2]; omega), vS2] at hb
          omega
        | s2pt t i' ht hi' =>
          have ht' : t = bwv T2n := ht
          subst ht'
          rw [peAF_valA (by rw [vT2]; omega) hi', vT2] at hb; omega
        | wl0 y hy =>
          have hy' : y = bwv HWn := hy
          subst hy'
          rw [peAF_valA (by rw [vHW]; omega) (show (511#u64 : U64).val < 512 by decide), vHW] at hb; omega
        | wlo y i' hy hi' =>
          have hy' : y = bwv HWn := hy
          subst hy'
          rw [peAF_valA (by rw [vHW]; omega) (by omega), vHW] at hb; omega
  · have hpq : ∀ x : U64, specPtr x = specPtr p → x.val = p.val := fun x h => by rw [specPtr_inj h]
    rcases hq with ⟨q', hth, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨v, hv, e'⟩ | ⟨x, hx, e'⟩ | ⟨x, hx, e'⟩ |
      ⟨q', hq', rfl⟩ | ⟨q', hq', -⟩ | ⟨q', hq', e'⟩
    · have he := hpq q' e
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hth
      rcases richTh_info hL hK P hk with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨hk', -⟩
      · omega
      · omega
      · omega
      · omega
      · rcases w1ThA_cases hk' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hF, -⟩ | hb0
        · rw [vRR] at he; omega
        · rw [vRT] at he; omega
        · unfold FrPg at hF; omega
        · have := (bootTh_ltA hL hK P hb0).1; omega
    · have he := hpq t e
      rcases richTcbs_casesAp ht with e1 | ht'
      · omega
      · rcases w1H_tcbs P ht' with ⟨c, hc, e''⟩ | e'' <;> omega
    · unfold scRenA at e
      split_ifs at e
      · have := specPtr_eq_idleSc.1 e.symm; omega
      · have he := hpq c e
        rcases w1H_scs P (richScs_casesE hc) with ⟨hb, -⟩ | ⟨e', -⟩
        · obtain ⟨c', hc', rfl⟩ := bootC_of (kb := kb) hL hb
          have := idleSA_val' hL hc'
          omega
        · omega
    · have he := hpq v (e'.trans e)
      rcases richV_cases hv with rfl | rfl
      · rw [vVB] at he; omega
      · rw [vVR] at he; omega
    · have he := hpq x (e'.trans e)
      have hx' : x = bwv S2n := hx
      subst hx'
      rw [vS2] at he; omega
    · have he := hpq x (e'.trans e)
      have hx' : x = bwv HWn := hx
      subst hx'
      rw [vHW] at he; omega
    · have he := hpq q' e
      have e'' : q'.val = PLb := hq'
      omega
    · exact absurd hq' (Set.notMem_empty _)
    · have he := hpq q' (e'.trans e)
      have hq'' : q' = bwv T2n := hq'
      subst hq''
      rw [vT2] at he; omega

/-- A word of the new block / below it has a cap that is `NoUnmCapA`, or the cap is `newC 3`. -/
theorem rcap_unm (P : BootLay1 kb ib nc) {u : U64} (hu : u ∈ richOS kb ib nc) :
    NoUnmCapA (capA bst SR u) ∨ capA bst SR u = newC 3 := by
  rcases rcap_cases P hu with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · left; rw [e]
    rcases w1_capS P hw with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨i, -, -, -, h⟩ <;> rw [h]
    · nounm
    · exact capOf_noUnmA _ _
    · exact capOf_noUnmA _ _
    · exact capOf_noUnmA _ _
    · nounm
    · nounm
  · by_cases h3 : k = 3
    · right; rw [e, h3]
    · left; rw [e]
      interval_cases k
      · show NoUnmCapA (.Ept (bwv S2n) 0#u64 true 2#u64 0#u64); nounm
      · show NoUnmCapA (.HighVSpace (bwv HWn) true 3#u64); nounm
      · show NoUnmCapA (.PageTable (bwv T2n) true 2#u64 0#u64); nounm
      · exact absurd rfl h3
      · show NoUnmCapA (.Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64); nounm
  · left; rw [e]; show NoUnmCapA (.Vcpu _); nounm
  · left; rw [e]; show NoUnmCapA (.Untyped _ _ _ _); nounm
  · left; rw [e]; nounm
  · left; rw [e]; show NoUnmCapA (.Thread _); nounm

include hL hK P in
/-- **`unmPt` at `w1r`.** -/
theorem rich_unmPt (hW : W1W kb ib nc r now mt sl uw) :
    UnmPtSpecA bst (richZA kb ib nc) (richMA ib nc) (richOS kb ib nc) SR (richSA kb ib nc now mt sl) := by
  have hkb := P.kbR
  have h3 : newC 3 = .PageTable (bwv UPn) false 0#u64 0#u64 := rfl
  have pv : ∀ i : U64, i.val < 512 → (peAF (bwv UPn) i).val = UPn + 8 * i.val := fun i hi => by
    rw [peAF_valA (by rw [vUP]; norm_num) hi, vUP]
  have UT : UnmTabA bst (richZA kb ib nc) (richMA ib nc) SR (richSA kb ib nc now mt sl) .normalPtT (bwv UPn) := by
    refine ⟨fun i hi => ?_, ?_, rich_tabOffUP hL hK P hW (vUP)⟩
    · have := pv i hi
      rw [rich_memUP P (by omega) (by omega)]
      exact dBitA_zero 0
    · refine ⟨w1vPtA, ?_, rfl, fun _ _ => rfl⟩
      show richKA kb ib nc now mt sl (specPtr (bwv UPn)) = _
      have ne : ∀ x : U64, x.val ≠ UPn → specPtr (bwv UPn) ≠ specPtr x := fun x hx h => hx (by
        have := congrArg UScalar.val (specPtr_inj h); rw [vUP] at this; omega)
      rw [richK_old (ne _ (by rw [vTV]; omega)) (ne _ (by rw [vVR]; omega)) (ne _ (by rw [vVB]; omega))
        (ne _ (by rw [vRT]; omega)) (ne _ (by rw [vRR]; omega)) (ne _ (by rw [vFR]; omega))]
      exact w1vK_up
  refine ⟨fun u hu p asid va hc => ?_, fun u hu p asid hc => ?_, fun u hu p asid va hc => ?_,
    fun u hu p asid hc => ?_⟩
  · rcases rcap_unm P hu with no | e
    · exact ((no.1 p asid va) hc).elim
    · rw [e, h3] at hc; cases hc; exact UT
  · rcases rcap_unm P hu with no | e
    · exact ((no.2.1 p asid) hc).elim
    · rw [e, h3] at hc; cases hc
  · rcases rcap_unm P hu with no | e
    · exact ((no.2.2.1 p asid va) hc).elim
    · rw [e, h3] at hc; cases hc
  · rcases rcap_unm P hu with no | e
    · exact ((no.2.2.2 p asid) hc).elim
    · rw [e, h3] at hc; cases hc

end g3e
end
end Fl4ProofsA64.P3.Wit
