/-
P4 (DESIGN.md §9), S2b, AArch64: **the untyped decode's range cover** (l4v `range_cover` from
`decode_untyped_invocation`): when the decode accepts a window of `w ≥ 1` objects of `2^ob` bytes in the Untyped cap
`untypedCap _ p n _` with free index `fi`, then `ob ≤ n` and the objects `alignUp (p+fi) ob + k·2^ob` (`k < w`) lie in
`p .. p+2^n`. Premise: the cap's alignment (`2^n ∣ p`), `n < 64` and `fi ≤ 2^n` (`UtValid`; derived by `AcInvUtA.utValid_of_entry`).
-/
import Fl4Proofs.P4.AcUtReset1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

theorem and_lowmaskA (x : BitVec 64) (z : Nat) (hz : z < 64) :
    (x &&& (BitVec.ofNat 64 (2 ^ z) - 1)).toNat = x.toNat % 2 ^ z := by
  have hp : 2 ^ z < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hz
  have h1 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  have hm : (BitVec.ofNat 64 (2 ^ z) - 1 : BitVec 64).toNat = 2 ^ z - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
    show (2 ^ 64 - 1 + 2 ^ z) % 2 ^ 64 = 2 ^ z - 1
    omega
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem and_not_eq_subA (x m : BitVec 64) : x &&& ~~~m = x - (x &&& m) := by
  have h : (x &&& ~~~m) + (x &&& m) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi
      simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases x[i] <;> cases m[i] <;> rfl
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases x[i] <;> cases m[i] <;> rfl
  exact (BitVec.eq_sub_iff_add_eq).2 h


/-- The validity facts of an Untyped cap `untypedCap _ p n fi` (l4v `valid_cap`'s alignment, size and
free-index clauses; `SpecCapOkA` records only the no-wrap clause). -/
structure UtValid (p : ObjRef) (n fi : Nat) : Prop where
  ge3 : 3 ≤ n
  lt64 : n < 64
  aligned : p.toNat % 2 ^ n = 0
  fi_le : fi ≤ 2 ^ n

theorem UtValid.nowrap {p : ObjRef} {n fi : Nat} (h : UtValid p n fi) : p.toNat + 2 ^ n ≤ 2 ^ 64 := by
  have hp : p.toNat < 2 ^ 64 := p.isLt
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h.aligned
  have hd : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by have := h.lt64; omega)
  obtain ⟨M, hM⟩ := hd
  have h2 : 0 < 2 ^ n := Nat.two_pow_pos n
  have : q < M := by
    by_contra hc
    have : 2 ^ n * M ≤ 2 ^ n * q := Nat.mul_le_mul_left _ (by omega)
    omega
  have : 2 ^ n * (q + 1) ≤ 2 ^ n * M := Nat.mul_le_mul_left _ this
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem UtValid.geom {p : ObjRef} {n fi : Nat} (h : UtValid p n fi) : UtGeom p n := ⟨h.ge3, h.lt64, h.nowrap⟩

theorem alignUp_mod {x : Word} {ob : Nat} (hob : ob < 64) : (alignUp x ob).toNat % 2 ^ ob = 0 := by
  unfold alignUp
  rw [and_not_eq_subA]
  have hm := and_lowmaskA (x + BitVec.ofNat 64 (2 ^ ob) - 1) ob hob
  rw [BitVec.toNat_sub, hm]
  have hz := (x + BitVec.ofNat 64 (2 ^ ob) - 1).isLt
  generalize (x + BitVec.ofNat 64 (2 ^ ob) - 1).toNat = y at hz ⊢
  have hdm := Nat.div_add_mod y (2 ^ ob)
  have hlt := Nat.mod_le y (2 ^ ob)
  have hq : 2 ^ ob * (y / 2 ^ ob) % 2 ^ ob = 0 := Nat.mul_mod_right _ _
  have e : (2 ^ 64 - y % 2 ^ ob + y) % 2 ^ 64 = 2 ^ ob * (y / 2 ^ ob) := by
    generalize 2 ^ ob * (y / 2 ^ ob) = c at hdm ⊢
    generalize y % 2 ^ ob = m at hdm hlt ⊢
    omega
  rw [e]; exact hq

theorem alignUp_toNat {x : Word} {ob : Nat} (hob : ob < 64) (hno : x.toNat + 2 ^ ob - 1 < 2 ^ 64) :
    (alignUp x ob).toNat = (x.toNat + 2 ^ ob - 1) / 2 ^ ob * 2 ^ ob := by
  have hp : 2 ^ ob < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hob
  have h1 : 1 ≤ 2 ^ ob := Nat.one_le_two_pow
  unfold alignUp
  rw [and_not_eq_subA]
  have hy : (x + BitVec.ofNat 64 (2 ^ ob) - 1).toNat = x.toNat + 2 ^ ob - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
    have : (1 : BitVec 64).toNat = 1 := rfl
    rw [this]
    have hx := x.isLt
    omega
  have hm := and_lowmaskA (x + BitVec.ofNat 64 (2 ^ ob) - 1) ob hob
  rw [BitVec.toNat_sub, hm, hy]
  have hlt : (x.toNat + 2 ^ ob - 1) % 2 ^ ob ≤ x.toNat + 2 ^ ob - 1 := Nat.mod_le _ _
  have hz := (x + BitVec.ofNat 64 (2 ^ ob) - 1).isLt
  rw [hy] at hz
  have e : (2 ^ 64 - (x.toNat + 2 ^ ob - 1) % 2 ^ ob + (x.toNat + 2 ^ ob - 1)) % 2 ^ 64 =
      x.toNat + 2 ^ ob - 1 - (x.toNat + 2 ^ ob - 1) % 2 ^ ob := by
    have hmod := Nat.mod_lt (x.toNat + 2 ^ ob - 1) (show 0 < 2 ^ ob by omega)
    omega
  rw [e]
  have := Nat.div_add_mod (x.toNat + 2 ^ ob - 1) (2 ^ ob)
  have hc := Nat.mul_comm (2 ^ ob) ((x.toNat + 2 ^ ob - 1) / 2 ^ ob)
  omega

theorem align_core {P B fi w M : Nat} (hB : 0 < B) (hP : B ∣ P) (hM : B ∣ M) (hfi : fi ≤ M) (hw1 : 1 ≤ w)
    (hw : w * B ≤ M - fi) :
    P ≤ (P + fi + B - 1) / B * B ∧ (P + fi + B - 1) / B * B + w * B ≤ P + M := by
  obtain ⟨r, rfl⟩ := hP
  obtain ⟨m, rfl⟩ := hM
  have e : (B * r + fi + B - 1) / B = r + (fi + B - 1) / B := by
    have : B * r + fi + B - 1 = B * r + (fi + B - 1) := by omega
    rw [this, Nat.mul_add_div hB]
  rw [e]
  set c := (fi + B - 1) / B with hc
  have hcB : c * B ≤ fi + B - 1 := Nat.div_mul_le_self _ _
  have hcm : c + w ≤ m := by
    by_contra hcon
    have h1 : (m + 1) * B ≤ (c + w) * B := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h1
    have h2 : B * m = m * B := Nat.mul_comm _ _
    omega
  have h3 : (c + w) * B ≤ m * B := Nat.mul_le_mul_right _ hcm
  rw [Nat.add_mul] at h3
  simp only [Nat.add_mul]
  have h2 : B * m = m * B := Nat.mul_comm _ _
  have h4 : B * r = r * B := Nat.mul_comm _ _
  constructor <;> omega

/-- The range cover of an accepted retype window. -/
theorem utRange {p : Word} {n ob w fi : Nat} (hv : UtValid p n fi) (hw1 : 1 ≤ w)
    (hw : w ≤ (((1 : Word) <<< n - BitVec.ofNat 64 fi) >>> ob).toNat) :
    ob ≤ n ∧ p.toNat ≤ (alignUp (p + BitVec.ofNat 64 fi) ob).toNat ∧
      (alignUp (p + BitVec.ofNat 64 fi) ob).toNat + w * 2 ^ ob ≤ p.toNat + 2 ^ n := by
  have hn := hv.lt64
  have h2n : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
  have hfi := hv.fi_le
  have e1 : ((1 : Word) <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : (1 : Word).toNat = 1 := rfl
    rw [this, Nat.one_mul]
    exact Nat.mod_eq_of_lt h2n
  have e2 : (((1 : Word) <<< n) - BitVec.ofNat 64 fi).toNat = 2 ^ n - fi := by
    rw [BitVec.toNat_sub, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fi < 2 ^ 64)]
    omega
  have e3 : ((((1 : Word) <<< n) - BitVec.ofNat 64 fi) >>> ob).toNat = (2 ^ n - fi) / 2 ^ ob := by
    rw [BitVec.toNat_ushiftRight, e2, Nat.shiftRight_eq_div_pow]
  rw [e3] at hw
  have hB : 0 < 2 ^ ob := Nat.two_pow_pos ob
  have hwB : w * 2 ^ ob ≤ 2 ^ n - fi := (Nat.le_div_iff_mul_le hB).1 hw
  have hobn : ob ≤ n := by
    by_contra hc
    have : 2 ^ n < 2 ^ ob := Nat.pow_lt_pow_right (by decide) (by omega)
    have h1 : 2 ^ ob ≤ w * 2 ^ ob := Nat.le_mul_of_pos_left _ hw1
    omega
  have hobl : ob < 64 := by omega
  have hdvd : 2 ^ ob ∣ 2 ^ n := Nat.pow_dvd_pow 2 hobn
  have hpd : 2 ^ ob ∣ p.toNat := Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hv.aligned)
  have hnw := hv.nowrap
  have hone : 2 ^ ob ≤ w * 2 ^ ob := Nat.le_mul_of_pos_left _ hw1
  have hyt : (p + BitVec.ofNat 64 fi).toNat = p.toNat + fi := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fi < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hA := alignUp_toNat (x := p + BitVec.ofNat 64 fi) hobl (by rw [hyt]; omega)
  rw [hA, hyt]
  have := align_core hB hpd hdvd hfi hw1 hwB
  exact ⟨hobn, this.1, this.2⟩

end

end Fl4Proofs.P4
