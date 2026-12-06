/-
P1 (aarch64, E0.4): **the arithmetic of `DeriveSubframe`'s window** (`vspace.derive_subframe`): the `i`-th subframe is at
`p + offset + i·4096` inside the 2 MiB frame `[p, p + 2^21)`, canonical when `p` is.

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aSubLoop
import Fl4ProofsA64.P1.MdbUtW
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

theorem wa_val_lt' {x y : U64} (h : x.val + y.val < 2 ^ 64) : (wa x y).val = x.val + y.val := by
  rw [wa_val]
  exact Nat.mod_eq_of_lt h

/-- The window arithmetic over plain numbers (`M` stands for `2^64`, so that `omega` never sees it). -/
theorem geo_nat (P off z i cnt M : Nat) (hfit : P + 2097152 ≤ M) (hoff4 : off % 4096 = 0)
    (hc : cnt * 4096 + off ≤ 2097152) (hi : i < cnt) (hz : z = i * 4096) :
    P + off < M ∧ P + off + z < M ∧ (off / 4096 + i) * 4096 + 4096 ≤ 2097152 ∧
      P + off + z = P + (off / 4096 + i) * 4096 ∧ P + off + z + 4096 ≤ P + 2097152 := by
  omega

theorem geo_lt (P off z i cnt M : Nat) (hfit : P + 2097152 ≤ M) (hc : cnt * 4096 + off ≤ 2097152) (hi : i < cnt)
    (hz : z = i * 4096) : P + off < M ∧ P + off + z < M := by
  omega

theorem canon_nat (P off z i cnt M T : Nat) (hal : P % 2097152 = 0) (hT : T % 2097152 = 0)
    (hc : cnt * 4096 + off ≤ 2097152) (hi : i < cnt) (hz : z = i * 4096) :
    (P < T → P + off + z < T) ∧ (M - T ≤ P → M - T ≤ P + off + z) := by
  omega

/-- The `i`-th subframe's pointer is the frame's plus `k·4096`, the subframe inside the frame. -/
theorem subGeo_ptr {p off z : U64} {i cnt : Nat} (hfit : p.val + 2 ^ 21 ≤ 2 ^ 64)
    (hoff4 : off.val % 4096 = 0) (hc : cnt * 4096 + off.val ≤ 2 ^ 21) (hi : i < cnt) (hz : z.val = i * 4096) :
    ∃ k, (wa (wa p off) z).val = p.val + k * 4096 ∧ k * 4096 + 4096 ≤ 2 ^ 21 := by
  have e21 : (2 : Nat) ^ 21 = 2097152 := by norm_num
  rw [e21] at hfit hc ⊢
  obtain ⟨b1, b2, b3, b4, -⟩ := geo_nat p.val off.val z.val i cnt (2 ^ 64) hfit hoff4 hc hi hz
  refine ⟨off.val / 4096 + i, ?_, b3⟩
  have hv1 : (wa p off).val = p.val + off.val := wa_val_lt' b1
  have hv2 : (wa (wa p off) z).val = (wa p off).val + z.val := wa_val_lt' (by rw [hv1]; exact b2)
  rw [hv2, hv1]
  exact b4

/-- The `i`-th subframe's pointer is canonical when the frame's is (the frame is 2 MiB-aligned and fits). -/
theorem subGeo_canon {p off z : U64} {i cnt : Nat} (hcan : CapRt.Canonical p) (hal : p.val % 2 ^ 21 = 0)
    (hfit : p.val + 2 ^ 21 ≤ 2 ^ 64) (hc : cnt * 4096 + off.val ≤ 2 ^ 21) (hi : i < cnt)
    (hz : z.val = i * 4096) : CapRt.Canonical (wa (wa p off) z) := by
  have e21 : (2 : Nat) ^ 21 = 2097152 := by norm_num
  rw [e21] at hfit hc hal
  have hT : (2 : Nat) ^ 47 % 2097152 = 0 := by norm_num
  obtain ⟨b1, b2⟩ := geo_lt p.val off.val z.val i cnt (2 ^ 64) hfit hc hi hz
  obtain ⟨c1, c2⟩ := canon_nat p.val off.val z.val i cnt (2 ^ 64) (2 ^ 47) hal hT hc hi hz
  have hv1 : (wa p off).val = p.val + off.val := wa_val_lt' b1
  have hv2 : (wa (wa p off) z).val = (wa p off).val + z.val := wa_val_lt' (by rw [hv1]; exact b2)
  have hv : (wa (wa p off) z).val = p.val + off.val + z.val := by rw [hv2, hv1]
  apply canon_of_lt
  rcases canon_lt hcan with h | h
  · left
    rw [hv]
    exact c1 h
  · right
    rw [hv]
    exact c2 h

end ST
end R
end W7

end

end Fl4ProofsA64.P1
