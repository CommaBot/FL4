/-
P3 (aarch64, A64 P7, line `rich`, E1 part 1): **the P1 heap of `w1r`**: `HeapOK (richH …)` and the heap-shaped fields of group 1.

`newH` is the heap of the eight new objects (`tv` `tcb`; `vr`, `vb` `other 12`; the 2 MiB frame `other 21`; the Stage-2 root and the
window `other 13`; the Stage-2 table and the unmapped table `other 12`); `richH` is `newH` over `w1H`. Proved: `richH_ok`
(`HeapOK`), `richH_end` (every object ends below `NX + 0x4000`), `richH_win` (`heapWin`), `richThA` facts (`thPos`).

Hypotheses: `BootLay1`. Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichRdA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

/-- **The eight new objects.** -/
def newH : Heap := fun q =>
  if q.val = TVn then some .tcb
  else if q.val = VRn ∨ q.val = VBn then some (.other 12)
  else if q.val = FRn then some (.other 21)
  else if q.val = S2n ∨ q.val = HWn then some (.other 13)
  else if q.val = T2n ∨ q.val = UPn then some (.other 12)
  else none

theorem richH_eq (kb ib : U64) (nc : Nat) (q : U64) :
    richH kb ib nc q = match newH q with | some k => some k | none => w1H kb ib nc q := by
  unfold richH newH
  by_cases h1 : q.val = TVn
  · simp [h1]
  by_cases h2 : q.val = VRn ∨ q.val = VBn
  · simp [h1, h2]
  by_cases h3 : q.val = FRn
  · simp [h1, h2, h3]
  by_cases h4 : q.val = S2n ∨ q.val = HWn
  · simp [h1, h2, h3, h4]
  by_cases h5 : q.val = T2n ∨ q.val = UPn
  · simp [h1, h2, h3, h4, h5]
  simp [h1, h2, h3, h4, h5]

/-- A new object: its position and kind. -/
theorem newH_cases {q : U64} {k : HKind} (h : newH q = some k) :
    (q.val = TVn ∧ k = .tcb) ∨ (q.val = VRn ∧ k = .other 12) ∨ (q.val = VBn ∧ k = .other 12) ∨
    (q.val = FRn ∧ k = .other 21) ∨ (q.val = S2n ∧ k = .other 13) ∨ (q.val = HWn ∧ k = .other 13) ∨
    (q.val = T2n ∧ k = .other 12) ∨ (q.val = UPn ∧ k = .other 12) := by
  unfold newH at h
  by_cases h1 : q.val = TVn
  · rw [if_pos h1] at h; cases h; exact Or.inl ⟨h1, rfl⟩
  rw [if_neg h1] at h
  by_cases h2 : q.val = VRn ∨ q.val = VBn
  · rw [if_pos h2] at h; cases h
    rcases h2 with h2 | h2
    · exact Or.inr (Or.inl ⟨h2, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
  rw [if_neg h2] at h
  by_cases h3 : q.val = FRn
  · rw [if_pos h3] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))
  rw [if_neg h3] at h
  by_cases h4 : q.val = S2n ∨ q.val = HWn
  · rw [if_pos h4] at h; cases h
    rcases h4 with h4 | h4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩)))))
  rw [if_neg h4] at h
  by_cases h5 : q.val = T2n ∨ q.val = UPn
  · rw [if_pos h5] at h; cases h
    rcases h5 with h5 | h5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, rfl⟩))))))
  rw [if_neg h5] at h; cases h

/-- Every object of `richH` is a new one or a `w1` one. -/
theorem richH_cases {kb ib : U64} {nc : Nat} {q : U64} {k : HKind} (h : richH kb ib nc q = some k) :
    newH q = some k ∨ (newH q = none ∧ w1H kb ib nc q = some k) := by
  rw [richH_eq] at h
  rcases hn : newH q with _ | k0
  · rw [hn] at h; exact Or.inr ⟨rfl, h⟩
  · rw [hn] at h; cases h; exact Or.inl rfl

theorem richH_new {kb ib : U64} {nc : Nat} {q : U64} {k : HKind} (h : newH q = some k) :
    richH kb ib nc q = some k := by rw [richH_eq, h]

theorem richH_old {kb ib : U64} {nc : Nat} {q : U64} (hn : newH q = none) :
    richH kb ib nc q = w1H kb ib nc q := by rw [richH_eq, hn]

section g1
variable {kb ib : U64} {nc : Nat}

/-- Every `w1` object ends below the image page's end. -/
theorem w1H_end (P : BootLay1 kb ib nc) {q : U64} {k : HKind} (h : w1H kb ib nc q = some k) :
    q.val + 2 ^ k.bits ≤ IMb + 4096 := by
  rcases w1H_pos P h with ⟨-, g⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · omega
  all_goals (simp only [HKind.bits, bw_two18, bw_two12, bw_two7]; omega)

/-- The new objects' sizes, as numbers. -/
theorem newH_size {q : U64} {k : HKind} (h : newH q = some k) :
    (q.val = TVn ∧ 2 ^ k.bits = 4096) ∨ (q.val = VRn ∧ 2 ^ k.bits = 4096) ∨ (q.val = VBn ∧ 2 ^ k.bits = 4096) ∨
    (q.val = FRn ∧ 2 ^ k.bits = 2097152) ∨ (q.val = S2n ∧ 2 ^ k.bits = 8192) ∨ (q.val = HWn ∧ 2 ^ k.bits = 8192) ∨
    (q.val = T2n ∧ 2 ^ k.bits = 4096) ∨ (q.val = UPn ∧ 2 ^ k.bits = 4096) := by
  rcases newH_cases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
    simp only [HKind.bits, e] <;> norm_num

/-- A new object lies at or above `NB = S2n`. -/
theorem newH_ge {q : U64} {k : HKind} (h : newH q = some k) : S2n ≤ q.val ∧ q.val + 2 ^ k.bits ≤ NXn := by
  have := newH_size h
  omega

/-- **`HeapOK` of `w1r`.** -/
theorem richH_ok (P : BootLay1 kb ib nc) : HeapOK (richH kb ib nc) := by
  have W := w1H_ok P
  have bits_lt : ∀ {q : U64} {k : HKind}, newH q = some k → k.bits < 64 := fun {q k} h => by
    rcases newH_cases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
      simp [HKind.bits]
  refine ⟨fun q k hq => ?_, fun q k hq => ?_, fun q k hq => ?_, fun q z hq => ?_,
    fun q k q' k' hq hq' hne => ?_⟩
  · rcases richH_cases hq with g | ⟨-, g⟩
    · have := newH_size g; rcases this with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ <;>
        (rw [s]; omega)
    · exact W.align q k g
  · rcases richH_cases hq with g | ⟨-, g⟩
    · have := newH_ge g; have := newH_size g; omega
    · exact W.fits q k g
  · rcases richH_cases hq with g | ⟨-, g⟩
    · exact bits_lt g
    · exact W.lt64 q k g
  · rcases richH_cases hq with g | ⟨-, g⟩
    · rcases newH_cases g with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> cases h
    · exact W.scmin q z g
  · rcases richH_cases hq with g | ⟨n, g⟩ <;> rcases richH_cases hq' with g' | ⟨n', g'⟩
    · have hv : q.val ≠ q'.val := fun e => hne (UScalar.eq_of_val_eq e)
      rcases newH_size g with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ <;>
        rcases newH_size g' with ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ <;>
        (rw [s, s']; omega)
    · have := newH_ge g; have := newH_size g; have := w1H_end P g'; omega
    · have := newH_ge g'; have := newH_size g'; have := w1H_end P g; omega
    · exact W.disj q k q' k' g g' hne


/-- A `w1` object is not a new one (the new block is above the image page). -/
theorem w1H_not_new (P : BootLay1 kb ib nc) {q : U64} {k : HKind} (h : w1H kb ib nc q = some k) :
    newH q = none := by
  rcases hn : newH q with _ | k'
  · rfl
  · exfalso
    have a := newH_ge hn
    have b := w1H_end P h
    have c := Nat.two_pow_pos k.bits
    omega

theorem richH_of_w1 (P : BootLay1 kb ib nc) {q : U64} {k : HKind} (h : w1H kb ib nc q = some k) :
    richH kb ib nc q = some k := by rw [richH_old (w1H_not_new P h)]; exact h

/-- `ptH`. -/
theorem rich_ptH (P : BootLay1 kb ib nc) : PtHA (richH kb ib nc) (w1Pp ∪ w1Tb) := fun p hp => by
  obtain ⟨q, z, hq, h1, h2⟩ := w1_ptHA (kb := kb) (ib := ib) (nc := nc) p hp
  exact ⟨q, z, richH_of_w1 P hq, h1, h2⟩

/-- `heapWin`. -/
theorem rich_heapWin (P : BootLay1 kb ib nc) (Q : BootCanon kb ib nc)
    (hk : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44) (hi : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44) :
    ∀ p k, richH kb ib nc p = some k →
      layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44 := by
  intro p k h
  have eB := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
  rcases richH_cases h with g | ⟨-, g⟩
  · have a := newH_ge g
    have b := newH_size g
    omega
  · exact w1_heapWinA P Q hk hi p k g

/-- `coresAll`. -/
theorem rich_coresAll (P : BootLay1 kb ib nc) (hnn : Fl4SpecA64.fl4A64Platform.numNodes ≤ nc) :
    ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ bootCs nc, c.val = k := fun k hk =>
  ⟨bwv k, cs_mem P.w0 (lt_of_lt_of_le hk hnn),
    bwv_val (lt_of_lt_of_le (lt_of_lt_of_le hk hnn) (le_trans P.w0.nc128 (by norm_num)))⟩

/-- `thPos`. -/
theorem rich_thPos {p : U64} {z : Nat} (h : richThA kb ib nc p = some (.other z)) : 0 < z := by
  unfold richThA at h
  split_ifs at h
  · cases h
  · cases h; decide
  · unfold w1vThA at h
    split_ifs at h
    · cases h; exact Nat.two_pow_pos 21
    · exact thPos_w1A h


/-- `ko`: the new objects lie above the kernel-state block. -/
theorem rich_ko (P : BootLay1 kb ib nc) : HeapKsOff (richH kb ib nc) kb := by
  have W := w1H_ksOff P
  have kR := P.kbR
  refine ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩
  · rcases richH_cases hq with g | ⟨-, g⟩
    · have a := newH_ge g
      exact Or.inr (by omega)
    · exact W.1 q k g hk
  · rcases richH_cases hq with g | ⟨-, g⟩
    · have a := newH_ge g
      exact Or.inr (Or.inl (by omega))
    · exact W.2 q z g

end g1

end

end Fl4ProofsA64.P3.Wit
