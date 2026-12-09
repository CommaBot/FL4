/-
P3 (aarch64, A64 P7, line `rich`, E1 part 7): **`tabExt` at `w1r`** (`ExtTabOffA`): every footprint word of `extZA richZA`
(the slots / TCBs / SCs / nodes / VCPUs / IRQ / global / ASID / pool words) lies below the Stage-2 block or at/above its end
(`rich_extFoot`), hence off the four Stage-2 / window pages; and no related object is named `specPtr` of `S2n` / `HWn` /
`T2n`. Hypotheses: `BootLayA`, `BootKsA`, `BootLay1`, `W1W`. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG3bA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g3d
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)

set_option hygiene false in
local notation "SR" => richS kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- A word below the Stage-2 block, or at/above its end. -/
def Off2 (w : U64) : Prop := w.val < S2n ∨ NEn ≤ w.val

include P in
theorem rich_tcbLo {t K : U64} (ht : t ∈ (richH kb ib nc).tcbs) (hK4 : K.val < 4096) : Off2 (wa t K) := by
  have h2 := P.ibR
  unfold Off2
  rcases richTcbs_casesAp ht with e | ht'
  · rw [waV_A (by omega)]; omega
  · rcases w1H_tcbs P ht' with ⟨c, hc, e⟩ | e
    · rw [waV_A (by omega)]; omega
    · rw [waV_A (by omega)]; omega

include hL P in
theorem rich_scLo {c K : U64} (hc : c ∈ (richH kb ib nc).scs) (hK4 : K.val < 4096) : Off2 (wa c K) := by
  have h2 := P.ibR
  unfold Off2
  rcases w1H_scs P (richScs_casesE hc) with ⟨hb, -⟩ | ⟨e, -⟩
  · obtain ⟨c', hc', rfl⟩ := bootC_of (kb := kb) hL hb
    have := idleSA_val' hL hc'
    rw [waV_A (by omega)]; omega
  · rw [waV_A (by omega)]; omega

include P in
theorem rich_nodeLo {c o : U64} (hc : c.val < nc) (ho : o.val < 4288) :
    Off2 (bL.nodeAt SR c o) := by
  have h1 := P.kbR
  have h128 := P.w0.nc128
  have hv := nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := c) (o := o) (by omega) ho
  unfold Off2; left
  show (bL.nodeAt (bootS kb ib nc r now mt) c o).val < _
  rw [hv]; omega

set_option maxHeartbeats 2000000 in
include hL hK P in
/-- **Every footprint word of `extZA richZA` is off the Stage-2 block.** -/
theorem rich_extFoot (hW : W1W kb ib nc r now mt sl uw) {w : U64}
    (hF : FootA (L := bL) (extZA (richZA kb ib nc)) SR w) : Off2 w := by
  have h1 := P.kbR; have h2 := P.ibR; have hkw := P.w0.kbw; have h128 := P.w0.nc128
  have hks : bL.ksb SR = kb := rfl
  have PL := rich_place hL hK P hW
  have e8 : (8#u64 : U64).val = 8 := rfl
  have e16 : (16#u64 : U64).val = 16 := rfl
  have e24 : (24#u64 : U64).val = 24 := rfl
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
    unfold Off2
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    all_goals rw [waV_A (by omega)]; omega
  | nslot w h =>
    cases h with
    | node c w hc hw =>
      have hc' : c.val < nc := hc
      rcases hw with rfl | rfl | rfl | rfl <;> exact rich_nodeLo (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc' (by simp [layout.node.CUR_THREAD,
        layout.node.IDLE_THREAD, layout.node.CUR_SC, layout.node.IDLE_SC])
    | cur w hw =>
      have hc' : (bL.cpu S1).val < nc := hL.nc0
      rcases hw with rfl | rfl <;> exact rich_nodeLo (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc' (by simp [layout.node.SCHED_ACTION,
        layout.node.CUR_TIME])
    | cur2 w hw =>
      have hc' : (bL.cpu S1).val < nc := hL.nc0
      rcases hw with rfl | rfl <;> exact rich_nodeLo (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc' (by simp [layout.node.CONSUMED,
        layout.node.REPROGRAM])
    | tcb t w ht hw =>
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · rw [stA_eq]; exact rich_tcbLo P (by exact ht) (by simp)
      all_goals exact rich_tcbLo P (by exact ht) (by simp)
    | tcb2 t w ht hw => rcases hw with rfl | rfl <;> exact rich_tcbLo P (by exact ht) (by simp)
    | sc c hc => exact rich_scLo hL P (by exact hc) (by simp)
    | sc2 c hc => exact rich_scLo hL P (by exact hc) (by simp)
    | vcpu v w hv hw =>
      have e24 : (24#u64 : U64).val = 24 := rfl
      unfold Off2
      rcases richV_cases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · rw [vVB]; omega
      · rw [waV_A (by rw [vVB]; omega), vVB]; omega
      · rw [vVR]; omega
      · rw [waV_A (by rw [vVR]; omega), vVR]; omega
    | irq j hj =>
      rw [hks]; unfold Off2; rw [irqWordA_val hK.fit hj]; left; omega
    | glob w hw =>
      rw [hks] at hw; unfold Off2
      rcases hw with rfl | rfl <;> rw [waV_A (by omega)] <;> omega
    | vs w hw =>
      cases hw with
      | asid hi hh =>
        unfold Off2; rw [hks, atAF_valA hkw hh]; left; omega
      | pool q lo hq hl =>
        have e : q.val = PLb := hq
        unfold Off2; rw [peAF_valA (by omega) hl]; left; omega
      | pt q j hq _ => exact absurd hq (Set.notMem_empty _)
      | high y j hy hj => exact absurd hy (Set.notMem_empty _)
    | ext w hw =>
      cases hw with
      | s2lo r' i hr hi => exact absurd hr (Set.notMem_empty _)
      | s2hi r' i hr hi => exact absurd hr (Set.notMem_empty _)
      | s2pt t i ht hi => exact absurd ht (Set.notMem_empty _)
      | wl0 y hy => exact absurd hy (Set.notMem_empty _)
      | wlo y i hy hi => exact absurd hy (Set.notMem_empty _)

/-- The Stage-2 pages of `w1r` lie in `[S2n, NEn)`. -/
theorem rich_s2pg {q : U64} (hq : q ∈ S2PgE (richZA kb ib nc).X (richZA kb ib nc).T2 ∨
    ∃ y ∈ (richZA kb ib nc).Y, q = wa y 4096#u64) : S2n ≤ q.val ∧ q.val + 4096 ≤ NEn := by
  have e4096 : (4096#u64 : U64).val = 4096 := rfl
  rcases hq with (h | ⟨r', hr, h⟩) | ⟨y, hy, h⟩
  · have h' : q = bwv T2n := h
    rw [h', vT2]; omega
  · have hr' : r' = bwv S2n := hr
    subst hr'
    rcases h with h | h
    · rw [h, vS2]; omega
    · rw [h, waV_A (by rw [vS2]; omega), vS2]; omega
  · have hy' : y = bwv HWn := hy
    subst hy'
    rw [h, waV_A (by rw [vHW]; omega), vHW]; omega

set_option maxHeartbeats 2000000 in
include hL hK P in
/-- **`ExtTabOffA.mem` at `w1r`**. -/
theorem rich_extMem (hW : W1W kb ib nc r now mt sl uw) {q : U64}
    (hq : q ∈ S2PgE (richZA kb ib nc).X (richZA kb ib nc).T2 ∨ ∃ y ∈ (richZA kb ib nc).Y, q = wa y 4096#u64)
    {i : U64} (hi : i.val < 512) : ¬ FootA (L := bL) (extZA (richZA kb ib nc)) SR (peAF q i) := by
  intro hF
  have hq' := rich_s2pg hq
  have hb := peAF_valA (p := q) (by omega) hi
  have := rich_extFoot hL hK P hW hF
  unfold Off2 at this
  omega

set_option maxHeartbeats 2000000 in
include hL hK P in
/-- **`ExtTabOffA.obj` at `w1r`**: no related object is named `specPtr` of a word in `[S2n, NEn)`. -/
theorem rich_extObjA {p : U64} (hpv : S2n ≤ p.val ∧ p.val < NEn) {q : Fl4SpecA64.ObjRef}
    (hq : RelPA (extZA (richZA kb ib nc)) (richMA ib nc) q) (e : q = specPtr p) : False := by
  have h1 := P.kbR; have h2 := P.ibR; have hkw := P.w0.kbw; have h128 := P.w0.nc128
  have hpq : ∀ x : U64, specPtr x = specPtr p → x.val = p.val := fun x h => by rw [specPtr_inj h]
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
  · exact absurd hx (Set.notMem_empty _)
  · exact absurd hx (Set.notMem_empty _)
  · have he := hpq q' e
    have e'' : q'.val = PLb := hq'
    omega
  · exact absurd hq' (Set.notMem_empty _)
  · exact absurd hq' (Set.notMem_empty _)

include hL hK P in
/-- **`tabExt` at `w1r`**. -/
theorem rich_tabExt (hW : W1W kb ib nc r now mt sl uw) :
    ExtTabOffA (L := bL) (richZA kb ib nc) (richMA ib nc) SR := by
  refine ⟨fun q hq i hi => rich_extMem hL hK P hW hq hi, fun p hp hR => ?_⟩
  refine rich_extObjA hL hK P ?_ hR rfl
  rcases hp with h | h | h
  · have h' : p = bwv S2n := h
    rw [h', vS2]; omega
  · have h' : p = bwv HWn := h
    rw [h', vHW]; omega
  · have h' : p = bwv T2n := h
    rw [h', vT2]; omega

end g3d
end
end Fl4ProofsA64.P3.Wit
