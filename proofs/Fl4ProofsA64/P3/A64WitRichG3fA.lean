/-
P3 (aarch64, A64 P7, line `rich`, E1 part 9): **`bufOff` at `w1r`** (`BufOffA`): the root IPC buffer (`w1BfA`, in
`[IPb, IPb + 1024)`) is off every `richOS` slot, the Stage-1 footprint, every scheduler page and the VCPU pages, and is
pinned in the root TCB's `SLOT_BUFFER` frame. The `w1` caps are handled by `w1`'s own `bufOff` (`W1W`); the new caps
are far above `IPb`. Hypotheses: `BootLay1`, `W1W`. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG3eA
import Fl4ProofsA64.P3.A64WitRichG5A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g3f

/-- The page-table-like readings of a cap. -/
def PgCapA (c : capability.Cap) (p : U64) : Prop :=
  (∃ m a v, c = .PageTable p m a v) ∨ (∃ m a, c = .Pml4 p m a) ∨ (∃ a v, c = .Ept p 0#u64 false a v) ∨
    (∃ q a v, c = .Ept q 0#u64 false a v ∧ p = wa q 4096#u64) ∨
    ∃ y a, c = .HighVSpace y false a ∧ p = wa y 4096#u64

/-- A new cap's page-table-like reading lies in `[S2n, NEn)`. -/
theorem pgCapA_new {k : Nat} (hk : k < 5) {p : U64} (h : PgCapA (newC k) p) :
    S2n ≤ p.val ∧ p.val + 4096 ≤ NEn := by
  obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · have e : newC 0 = .Ept (bwv S2n) 0#u64 true 2#u64 0#u64 := rfl
    rw [e] at h
    rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨a, v, h⟩ | ⟨q, a, v, h, hp⟩ | ⟨y, a, h, hp⟩ <;> cases h
  · have e : newC 1 = .HighVSpace (bwv HWn) true 3#u64 := rfl
    rw [e] at h
    rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨a, v, h⟩ | ⟨q, a, v, h, hp⟩ | ⟨y, a, h, hp⟩ <;> cases h
  · have e : newC 2 = .PageTable (bwv T2n) true 2#u64 0#u64 := rfl
    rw [e] at h
    rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨a, v, h⟩ | ⟨q, a, v, h, hp⟩ | ⟨y, a, h, hp⟩ <;> cases h
    rw [vT2]; omega
  · have e : newC 3 = .PageTable (bwv UPn) false 0#u64 0#u64 := rfl
    rw [e] at h
    rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨a, v, h⟩ | ⟨q, a, v, h, hp⟩ | ⟨y, a, h, hp⟩ <;> cases h
    rw [vUP]; omega
  · have e : newC 4 = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 := rfl
    rw [e] at h
    rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨a, v, h⟩ | ⟨q, a, v, h, hp⟩ | ⟨y, a, h, hp⟩ <;> cases h

/-- A cap of the non-`w1` kinds that is not a new cap has no page-table-like reading. -/
theorem pgCapA_other {c : capability.Cap} {p : U64}
    (hc : (∃ k, k < 2 ∧ c = vcC k) ∨ c = devC ∨ c = .Null ∨ c = tvC) (h : PgCapA c p) : False := by
  have hh : ∀ c' : capability.Cap, (c' = vcC 0 ∨ c' = vcC 1 ∨ c' = devC ∨ c' = .Null ∨ c' = tvC) → PgCapA c' p → False := by
    intro c' hc' h
    rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨a, v, h⟩ | ⟨q, a, v, h, hp⟩ | ⟨y, a, h, hp⟩ <;>
      rcases hc' with e | e | e | e | e <;> rw [e] at h <;> first | cases h | (simp [vcC, devC, tvC] at h)
  rcases hc with ⟨k, hk, e⟩ | e | e | e
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact hh c (Or.inl e) h
    · exact hh c (Or.inr (Or.inl e)) h
  · exact hh c (Or.inr (Or.inr (Or.inl e))) h
  · exact hh c (Or.inr (Or.inr (Or.inr (Or.inl e)))) h
  · exact hh c (Or.inr (Or.inr (Or.inr (Or.inr e)))) h

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "SR" => richS kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- **`bufOff` at `w1r`.** -/
theorem rich_bufOff (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    BufOffA bst (richZA kb ib nc) (richOS kb ib nc) SR w1BfA := by
  have W := hW.bufOff
  have bv : ∀ b, BufW w1BfA b → IPb ≤ b.val ∧ b.val < IPb + 1024 := by
    rintro b ⟨bp, hbp, k, hk, rfl⟩
    obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
    dsimp only
    rw [bufW_ipb hk]; omega
  have kbR := P.kbR
  have ibR := P.ibR
  have hkw := P.w0.kbw
  have h128 := P.w0.nc128
  refine ⟨fun b hb => ?_, fun b hb h => ?_, fun b hb p hp o o1 o2 e => ?_, fun b hb v hv o o1 o2 e => ?_,
    fun bp hbp => ?_⟩
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨b1, b2⟩ := bv b hb
    rcases richOS_cases hy with hy | ⟨i, hi, e⟩
    · exact W.os b hb ⟨y, hy, h1, h2⟩
    · omega
  · obtain ⟨b1, b2⟩ := bv b hb
    change VsFootA (richZA kb ib nc).Pp (richZA kb ib nc).S1 (richZA kb ib nc).Y kb b at h
    have hY : ∀ y ∈ (richZA kb ib nc).Y, y = bwv HWn := fun y hy => hy
    cases h with
    | asid hi hh =>
      rw [atAF_valA hkw hh] at b1 b2; omega
    | pool p lo hp hl =>
      have e : p.val = PLb := hp
      rw [peAF_valA (by omega) hl] at b1 b2; omega
    | pt p i hp hi =>
      rcases w1Tb_val (rich_s1 hp) with e | e | e | e <;>
        rw [peAF_valA (by omega) hi] at b1 b2 <;> omega
    | high y i hy hi =>
      have hy' := hY y hy
      subst hy'
      have h1 : (wa (bwv HWn) 4096#u64).val = HWn + 4096 := by
        rw [waV (by rw [vHW]; omega), vHW]; omega
      have h2 := peAF_valA (p := wa (bwv HWn) 4096#u64) (by omega) hi
      omega
  · obtain ⟨b1, b2⟩ := bv b hb
    have fin : ∀ q : U64, S2n ≤ q.val → q.val + 4096 ≤ NEn → False := fun q h1 h2 => by
      have ev : (wa q o).val = q.val + o.val := waV (by omega)
      rw [e, ev] at b1 b2
      omega
    have pv : ∀ q : U64, (q.val = PLb ∨ q.val = VSb ∨ q.val = L1b ∨ q.val = L2b ∨ q.val = L3b) → False := fun q h => by
      have ev : (wa q o).val = q.val + o.val := waV (by omega)
      rw [e, ev] at b1 b2
      omega
    rcases hp with hp | hp | hp | hp | ⟨r', hr, hp⟩ | hp | ⟨y, hy, hp⟩ | ⟨u, hu, hc⟩
    · have e' : p.val = PLb := hp
      exact pv p (Or.inl e')
    · rcases w1Tb_val (rich_s1 hp) with e' | e' | e' | e'
      · exact pv p (Or.inr (Or.inl e'))
      · exact pv p (Or.inr (Or.inr (Or.inl e')))
      · exact pv p (Or.inr (Or.inr (Or.inr (Or.inl e'))))
      · exact pv p (Or.inr (Or.inr (Or.inr (Or.inr e'))))
    · have f := rich_s2pg (Or.inl (Or.inl hp))
      exact fin p f.1 f.2
    · have f := rich_s2pg (Or.inl (Or.inr ⟨p, hp, Or.inl rfl⟩))
      exact fin p f.1 f.2
    · have f := rich_s2pg (Or.inl (Or.inr ⟨r', hr, Or.inr hp⟩))
      exact fin p f.1 f.2
    · have e' : p = bwv HWn := hp
      subst e'
      rw [vHW] at b1 b2 e
      have ev : (wa (bwv HWn) o).val = HWn + o.val := by rw [waV (by rw [vHW]; omega), vHW]
      rw [e, ev] at b1 b2
      omega
    · have f := rich_s2pg (Or.inr ⟨y, hy, hp⟩)
      exact fin p f.1 f.2
    · rcases rcap_cases P hu with ⟨huw, ec⟩ | hn
      · have sp : SchedPageA bst (w1ZA kb ib nc) (w1OS kb ib nc) S1 p := by
          unfold SchedPageA
          right; right; right; right; right; right; right
          exact ⟨u, huw, by rw [← ec]; exact hc⟩
        exact W.page b hb p sp o o1 o2 e
      · have hc' : PgCapA (capA bst SR u) p := hc
        rcases hn with ⟨k, hk, ek⟩ | hn
        · rw [ek] at hc'
          have f := pgCapA_new hk hc'
          exact fin p f.1 f.2
        · exact pgCapA_other hn hc'
  · obtain ⟨b1, b2⟩ := bv b hb
    have hv' : v = bwv VBn ∨ v = bwv VRn := hv
    have hvv : v.val = VBn ∨ v.val = VRn := by
      rcases hv' with rfl | rfl
      · left; rw [vVB]
      · right; rw [vVR]
    have ev : (wa v o).val = v.val + o.val := waV (by rcases hvv with h | h <;> omega)
    rw [e, ev] at b1 b2
    rcases hvv with h | h <;> omega
  · obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
    have hsO1 : sbWordA (bwv RTb) ∈ w1OS kb ib nc := by
      refine Or.inl (Or.inr ⟨2#u64, by decide, ?_⟩)
      unfold sbWordA slotIdx layout.tcb.SLOT_BUFFER layout.cte.SIZE
      rfl
    have hsO : sbWordA (bwv RTb) ∈ richOS kb ib nc := Or.inl hsO1
    have hc1 : capA bst S1 (sbWordA (bwv RTb)) = rtCapA 2 := by
      rw [← bufSlot_eqA, ← capAtA_eq (st := bst)]
      exact rt_capA P (by decide)
    have e2 : rtCapA 2 = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) := by simp [rtCapA]
    have hc : capA bst SR (sbWordA (bwv RTb)) = rtCapA 2 := by
      have hx : (sbWordA (bwv RTb)).val = RTb + (2#u64 : U64).val * 32 := by
        have : sbWordA (bwv RTb) = slotIdx (bwv RTb) 2#u64 := by
          unfold sbWordA slotIdx layout.tcb.SLOT_BUFFER layout.cte.SIZE
          rfl
        rw [this, slotIdx_val (by rw [vRT']; norm_num) (by decide), vRT']
      have e2v : (2#u64 : U64).val = 2 := rfl
      rcases capR_split P hsO with ⟨hw, e⟩ | ⟨k, hk, ex, -⟩ | ⟨ex, -⟩ | ⟨i, hi, ex, -⟩ | ⟨ex, -⟩
      · rcases capV_split P hw with e' | ⟨k, hk, -, -, e'⟩
        · rw [e, e', hc1]
        · rw [hc1, e2] at e'
          cases e'
      · omega
      · omega
      · omega
      · omega
    refine ⟨by rw [vIP], bwv RTb, rich_rtT P, hsO, bwv IPb, .Small, 3#u64, false, false, 0#u64, bwv 0, 12#u64,
      hc.trans e2, by simp [capability.FrameSize.bits], fun k hk => ?_⟩
    have v := bufW_ipb hk
    have e12 : (12#u64 : U64).val = 12 := rfl
    refine ⟨?_, by rw [v, vIP]; omega, by rw [v, vIP, e12]; omega⟩
    unfold Aligned
    rw [v]
    have : IPb % 8 = 0 := by decide
    omega

end g3f
end
end Fl4ProofsA64.P3.Wit
