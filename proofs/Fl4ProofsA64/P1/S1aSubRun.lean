/-
P1 (aarch64, E0.4): **the destination run of `DeriveSubframe`**: `vspace.ensure_empty_run` answering `Ok` empties the
window's slots, and the window's slots are pairwise distinct (the run lies inside one CNode object, which fits).

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aSubDest
import Fl4ProofsA64.P1.MdbIrqC
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

theorem obj.Slot.index_eq (dest i : U64) : obj.Slot.index dest i = ok (slotIdx dest i) := by
  unfold obj.Slot.index
  simp only [lift, bind_ok, cte_size]
  rfl

/-- A slot index's value (no wrap). -/
theorem slotIdx_valS {t i : U64} (h : t.val + 32 * i.val + 32 ≤ 2 ^ 64) :
    (slotIdx t i).val = t.val + 32 * i.val := by
  unfold slotIdx
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The loop of `ensure_empty_run` from `i`, with every slot below `i` null so far. -/
theorem vspace.ensure_empty_run_loop.null (s : S) (dest first count : U64) (i : U64) (hi : i.val ≤ count.val)
    (hprev : ∀ j : U64, j.val < i.val → capA st s (slotIdx dest (wa first j)) = .Null) :
    vspace.ensure_empty_run_loop st s dest first count i ⦃ r => r = .Ok () →
      ∀ j : U64, j.val < count.val → capA st s (slotIdx dest (wa first j)) = .Null ⦄ := by
  unfold vspace.ensure_empty_run_loop
  apply loop.spec_decr_nat (measure := fun x : U64 => count.val - x.val)
    (inv := fun x : U64 => x.val ≤ count.val ∧
      ∀ j : U64, j.val < x.val → capA st s (slotIdx dest (wa first j)) = .Null)
  · rintro i1 ⟨w1, w2⟩
    unfold vspace.ensure_empty_run_loop.body
    by_cases hlt : i1 < count
    · rw [if_pos hlt]
      have hlt' : i1.val < count.val := hlt
      simp only [lift, bind_ok]
      rw [obj.Slot.index_eq, bind_ok]
      refine WP.spec_bind (cdt.ensure_empty_slot.nullS s _) fun r hr => ?_
      cases r with
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨i2, hi2⟩
        have hi2' : i2.val = i1.val + 1 := by scalar_tac
        have hn := hr rfl
        try rw [WP.spec_ok]
        refine ⟨by omega, fun j hj => ?_, by omega⟩
        by_cases hk : j.val < i1.val
        · exact w2 j hk
        · have : j = i1 := UScalar.eq_of_val_eq (by omega)
          rw [this]; exact hn
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          bind_tc_ok, WP.spec_ok]
        intro e'; cases e'
    · rw [if_neg hlt, WP.spec_ok]
      intro _ j hj
      exact w2 j (by have : ¬ i1.val < count.val := hlt; omega)
  · exact ⟨hi, hprev⟩

/-- **`ensure_empty_run` answering `Ok` empties its window.** -/
theorem vspace.ensure_empty_run.null {s : S} {dest first count : U64}
    (h : vspace.ensure_empty_run st s dest first count = ok (.Ok ())) :
    ∀ j : U64, j.val < count.val → capA st s (slotIdx dest (wa first j)) = .Null := by
  have h1 := vspace.ensure_empty_run_loop.null (st := st) s dest first count 0#u64 (by simp)
    (fun j hj => absurd hj (by simp))
  unfold vspace.ensure_empty_run at h
  rw [h, WP.spec_ok] at h1
  exact h1 rfl

/-- **The window's slots are pairwise distinct** (the CNode object fits in the address space). -/
theorem vspace.subframe_dest.inj (hH : HeapOK H) {s : S}
    (B : SysL st H Cs OS ia ie s) {no cnt dest : U64}
    (hex : ∃ y ∈ OS, ∃ rd g b, capA st s y = .CNode dest rd g b ∧ no.val + cnt.val ≤ 2 ^ rd.val) :
    ∀ j l : U64, j.val < cnt.val → l.val < cnt.val →
      slotIdx dest (wa no j) = slotIdx dest (wa no l) → j = l := by
  obtain ⟨y, hy, rd, g, b, hc, hle⟩ := hex
  have hcn : CnOP H (.CNode dest rd g b) := by rw [← hc]; exact B.cn y hy
  have hp := hcn.1 dest rd g b rfl
  have hf := hH.fits dest _ hp
  have hl := hH.lt64 dest _ hp
  simp only [HKind.bits] at hf hl
  have hK : 2 ^ (rd.val + 5) = 2 ^ rd.val * 32 := by rw [pow_add]; norm_num
  have hr : rd.val < 64 := by omega
  have v : ∀ i : U64, i.val < cnt.val → (slotIdx dest (wa no i)).val = dest.val + 32 * (no.val + i.val) := by
    intro i hi
    have h63 : 2 ^ rd.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hw : (wa no i).val = no.val + i.val := by
      rw [wa_val]; exact Nat.mod_eq_of_lt (by omega)
    have := slotIdx_valS (t := dest) (i := wa no i) (by rw [hw]; omega)
    rw [this, hw]
  intro j l hj hl' he
  have e := congrArg UScalar.val he
  rw [v j hj, v l hl'] at e
  exact UScalar.eq_of_val_eq (by omega)

/-- `ensure_empty_run`, as a spec. -/
theorem vspace.ensure_empty_run.spec (s : S) (dest first count : U64) :
    vspace.ensure_empty_run st s dest first count ⦃ r => r = .Ok () →
      ∀ j : U64, j.val < count.val → capA st s (slotIdx dest (wa first j)) = .Null ⦄ := by
  unfold vspace.ensure_empty_run
  exact vspace.ensure_empty_run_loop.null s dest first count 0#u64 (by simp) (fun j hj => absurd hj (by simp))

/-- **`subframe_dest`'s `Ok dest`: its window's slots are `OS` slots of a held CNode, pairwise distinct.** -/
theorem vspace.subframe_dest.window {T Ω Sg Rp Nt : Set U64} (hH : HeapOK H) {s : S}
    (B : SysL st H Cs OS ia ie s) (hT : SlotTy st T Ω Sg H Rp Nt OS s) {x ni nd no cnt : U64} (hx : x ∈ OS) :
    vspace.subframe_dest st s x ni nd no cnt ⦃ r => ∀ d, r = .Ok d →
      (∀ j : U64, j.val < cnt.val → slotIdx d (wa no j) ∈ OS ∧ SlotCov st OS s (slotIdx d (wa no j))) ∧
      (∀ j l : U64, j.val < cnt.val → l.val < cnt.val → slotIdx d (wa no j) = slotIdx d (wa no l) → j = l) ⦄ :=
  WP.spec_mono (vspace.subframe_dest.cnode (ni := ni) (nd := nd) (no := no) (cnt := cnt) hT hx)
    fun _ h d hd => ⟨vspace.subframe_dest.slots hT (h d hd), vspace.subframe_dest.inj hH B (h d hd)⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
