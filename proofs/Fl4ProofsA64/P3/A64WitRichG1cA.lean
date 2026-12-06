/-
P3 (aarch64, A64 P7, line `rich`, E1 part 3): **group 1, the slot apartness `ap`** (`SlotApA`) at `w1r`.

* `rich_far`: a word at or above the Stage-2 block `NB` that is below `tv` or at or above `vr` lies in no slot of
  `richOS` and no TCB of `richH` (every `w1` slot / TCB ends below the image page; `tv`'s slots and TCB are `[NX, NX + 0x1000)`);
* `rich_scApart`, `rich_irqSt`, `rich_vcAl`, `rich_vc`, `rich_vs`, `rich_ext`: the six fields;
* **`rich_slotApA`**: `SlotApA (richZA …) (richH …) (richOS …) kb`.

Hypotheses: `BootLay1`. Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG1bA
import Fl4ProofsA64.P3.JEntW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g1c
variable {kb ib : U64} {nc : Nat}

/-- A slot of `richOS` is a `w1` slot or one of `tv`'s seven. -/
theorem richOS_cases {x : U64} (hx : x ∈ richOS kb ib nc) :
    x ∈ w1OS kb ib nc ∨ ∃ i : U64, i.val < 7 ∧ x.val = TVn + i.val * 32 := by
  rcases hx with hx | ⟨i, hi, rfl⟩
  · exact Or.inl hx
  · exact Or.inr ⟨i, hi, by rw [slotIdx_val (by rw [vTV]; norm_num) hi, vTV]⟩

/-- Every `w1` slot ends inside the image page. -/
theorem w1OS_end (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ w1OS kb ib nc) : y.val + 32 ≤ IMb + 4096 := by
  obtain ⟨-, q, k, hq, -, h2, -, -⟩ := w1_slotPlaced P hy
  have := w1H_end P hq
  omega

/-- A TCB of `richH` is `tv` or a `w1` TCB. -/
theorem richTcbs_cases {t : U64} (ht : t ∈ (richH kb ib nc).tcbs) :
    t.val = TVn ∨ t ∈ (w1H kb ib nc).tcbs := by
  rcases richH_cases (show richH kb ib nc t = some .tcb from ht) with g | ⟨-, g⟩
  · rcases newH_cases g with ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl e
    all_goals cases h
  · exact Or.inr g

/-- Every TCB of `richH` lies at or below `tv`. -/
theorem richTcbs_le (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (richH kb ib nc).tcbs) : t.val ≤ TVn := by
  rcases richTcbs_cases ht with e | ht
  · omega
  · have := w1H_end P (show w1H kb ib nc t = some .tcb from ht)
    norm_num [HKind.bits] at this
    omega

/-- **A word in the new block off `tv`'s TCB** is in no slot and no TCB. -/
theorem rich_far (P : BootLay1 kb ib nc) {b : U64} (h1 : S2n ≤ b.val) (h2 : b.val < TVn ∨ VRn ≤ b.val) :
    ¬ InOS (richOS kb ib nc) b ∧ ∀ t ∈ (richH kb ib nc).tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
  refine ⟨?_, fun t ht => ?_⟩
  · rintro ⟨y, hy, g1, g2⟩
    rcases richOS_cases hy with hy | ⟨i, hi, e⟩
    · have := w1OS_end P hy; omega
    · omega
  · rcases richTcbs_cases ht with e | ht
    · omega
    · have := w1H_end P (show w1H kb ib nc t = some .tcb from ht)
      norm_num [HKind.bits] at this
      omega

/-- `ScApart`. -/
theorem rich_scApart (P : BootLay1 kb ib nc) :
    ScApart (richH kb ib nc).scs (richH kb ib nc).scBits (richOS kb ib nc) := by
  intro x hx c hc
  obtain ⟨z, hz⟩ := hc
  have e : (richH kb ib nc).scBits c = z := Heap.scBits_eq hz
  rw [e]
  rcases richH_cases hz with g | ⟨n, g⟩
  · rcases newH_cases g with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  · rcases richOS_cases hx with hx | ⟨i, hi, ex⟩
    · have e2 : (w1H kb ib nc).scBits c = z := Heap.scBits_eq g
      have := w1_scApart P x hx c ⟨z, g⟩
      rw [e2] at this
      exact this
    · have := w1H_end P g
      simp only [HKind.bits] at this
      right
      omega

/-- `IrqStApart`. -/
theorem rich_irqSt (P : BootLay1 kb ib nc) : IrqStApart (richOS kb ib nc) kb := by
  intro o ho1 ho2 y hy
  rcases richOS_cases hy with hy | ⟨i, hi, e⟩
  · exact w1_irqStApart P o ho1 ho2 y hy
  · have := P.kbR
    have hv : (wa kb o).val = (kb.val + o.val) % 2 ^ 64 := wa_valP kb o
    omega

/-- The VCPUs' addresses. -/
theorem richV_val {v : U64} (hv : v ∈ richV) : v.val = VBn ∨ v.val = VRn := by
  rcases (show v = bwv VBn ∨ v = bwv VRn from hv) with e | e
  · left; rw [e, vVB]
  · right; rw [e, vVR]

/-- `vcAl`. -/
theorem rich_vcAl : ∀ v ∈ richV, Aligned v := by
  intro v hv
  unfold Aligned
  rcases richV_val hv with e | e <;> rw [e] <;> norm_num

/-- `vc`. -/
theorem rich_vc (P : BootLay1 kb ib nc) : ∀ v ∈ richV, ∀ b, (b = v ∨ b = wa v 24#u64) →
    ¬ InOS (richOS kb ib nc) b ∧ ¬ W7.TLow (richH kb ib nc).tcbs b := by
  intro v hv b hb
  have h24 : (24#u64 : U64).val = 24 := rfl
  have hbv : b.val = v.val ∨ b.val = (v.val + 24) % 2 ^ 64 := by
    rcases hb with e | e
    · left; rw [e]
    · right; rw [e, wa_valP, h24]
  have hv' := richV_val hv
  refine ⟨(rich_far P (b := b) (by omega) (by omega)).1, ?_⟩
  rintro ⟨t, ht, K, hK, e⟩
  have hl := richTcbs_le P ht
  have hw : b.val = (t.val + K.val) % 2 ^ 64 := by rw [e, wa_valP]
  omega

/-- `vs`. -/
theorem rich_vs (P : BootLay1 kb ib nc) :
    ∀ b, VsFootA (richZA kb ib nc).Pp (richZA kb ib nc).S1 (richZA kb ib nc).Y kb b →
      ¬ InOS (richOS kb ib nc) b ∧ ∀ t ∈ (richH kb ib nc).tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
  intro b hb
  have hk := P.w0.kbw
  have h1 := P.kbR
  have h2 := P.ibR
  have hA := P.w0.apart
  by_cases hold : VsFootA w1Pp w1Tb ∅ kb b
  · have hlt : b.val < TVn := by
      cases hold with
      | asid hi hh => have := atAF_valA (kb := kb) hk hh; omega
      | pool p lo hp hl =>
        have e : p.val = PLb := hp
        have := peAF_valA (p := p) (by omega) hl; omega
      | pt p i hp hi =>
        have := peAF_valA (p := p) (by rcases w1Tb_val hp with e | e | e | e <;> omega) hi
        rcases w1Tb_val hp with e | e | e | e <;> omega
      | high y i hy hi => exact absurd hy (Set.notMem_empty _)
    obtain ⟨o1, o2⟩ := w1_vsApA P b hold
    refine ⟨?_, fun t ht => ?_⟩
    · rintro ⟨y, hy, g1, g2⟩
      rcases richOS_cases hy with hy | ⟨i, hi, e⟩
      · exact o1 ⟨y, hy, g1, g2⟩
      · omega
    · rcases richTcbs_cases ht with e | ht
      · omega
      · exact o2 t ht
  · have hv : S2n ≤ b.val ∧ b.val < TVn := by
      cases hb with
      | asid hi hh => exact absurd (VsFootA.asid hi hh) hold
      | pool p lo hp hl => exact absurd (VsFootA.pool p lo hp hl) hold
      | pt p i hp hi => exact absurd (VsFootA.pt p i hp hi) hold
      | high y i hy hi =>
        have e : y = bwv HWn := hy
        have w : (wa y 4096#u64).val = y.val + 4096 := by
          have h4 : (4096#u64 : U64).val = 4096 := rfl
          rw [wa_valP, h4, e, vHW]; omega
        have := peAF_valA (p := wa y 4096#u64) (by omega) hi
        rw [e, vHW] at w
        omega
    exact rich_far P hv.1 (Or.inl hv.2)

/-- `ext`. -/
theorem rich_ext (P : BootLay1 kb ib nc) :
    ∀ b, ExtFootE (richZA kb ib nc).X (richZA kb ib nc).Y (richZA kb ib nc).T2 b →
      ¬ InOS (richOS kb ib nc) b ∧ ∀ t ∈ (richH kb ib nc).tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
  intro b hb
  have h4 : (4096#u64 : U64).val = 4096 := rfl
  have hv : S2n ≤ b.val ∧ b.val < TVn := by
    cases hb with
    | s2lo r i hr hi =>
      have e : r = bwv S2n := hr
      rw [e] at *
      have := peAF_valA (p := bwv S2n) (by rw [vS2]; norm_num) hi
      rw [vS2] at this; omega
    | s2hi r i hr hi =>
      have e : r = bwv S2n := hr
      have w : (wa r 4096#u64).val = S2n + 4096 := by rw [wa_valP, h4, e, vS2]; omega
      have := peAF_valA (p := wa r 4096#u64) (by omega) hi
      omega
    | s2pt t i ht hi =>
      have e : t = bwv T2n := ht
      rw [e] at *
      have := peAF_valA (p := bwv T2n) (by rw [vT2]; norm_num) hi
      rw [vT2] at this; omega
    | wl0 y hy =>
      have e : y = bwv HWn := hy
      rw [e] at *
      have := peAF_valA (p := bwv HWn) (by rw [vHW]; norm_num) (lo := 511#u64) (by decide)
      rw [vHW] at this
      have h511 : (511#u64 : U64).val = 511 := rfl
      omega
    | wlo y i hy hi =>
      have e : y = bwv HWn := hy
      rw [e] at *
      have := peAF_valA (p := bwv HWn) (by rw [vHW]; norm_num) (lo := i) (by omega)
      rw [vHW] at this; omega
  exact rich_far P hv.1 (Or.inl hv.2)

/-- **`SlotApA` at `w1r`.** -/
theorem rich_slotApA (P : BootLay1 kb ib nc) : SlotApA (richZA kb ib nc) (richH kb ib nc) (richOS kb ib nc) kb where
  sca := rich_scApart P
  irqSt := rich_irqSt P
  vcAl := rich_vcAl
  vc := rich_vc P
  vs := rich_vs P
  ext := rich_ext P

end g1c

end

end Fl4ProofsA64.P3.Wit
