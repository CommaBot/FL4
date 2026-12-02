/-
P1 (aarch64, gen 159): **PageTable Unmap (non-Stage-2)** (Architect ruling of 15:01Z, items 3–4) — what remains
after the gen-163 clean-up: the zero step shared with MdbEptUnmQ's `ptUnmapS_armQIAt`.

* **`ptw_of_range`**, **`UnmMid.zr`** (`zero(ptr, 4096)` of a table of `Pt`, not wrapping: `PtW Pt` words made `0`).

(gen 159) The `zero(ptr, 4096)` step needs `ptr.val + 4096 ≤ 2^64` (the store's `zero` is specified for
non-wrapping ranges only, `LawfulStore.mem_zr`); (gen 160, F3) `ArmDecHyps.ptCap` gives it.
(gen 163, Architect 17:28Z clean-up) **retired**: `vspace.unmap_page_table.zD` and
`syscall.decode_invocation.ptUnmap_armQIAt` (the Stage-1-only PageTable Unmap on MdbVsMapA's `NoS2At`; since gen 162
MdbArmQHD dispatches every pool tag by MdbEptUnmQ's `ptUnmapS_armQIAt`, which uses `vspace.unmap_page_table.zS`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbVsMapB
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {n : U64}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- An aligned word of `[p, p + 4096)`, `p` an aligned table of `Pt`, is a `PtW Pt` word. -/
theorem ptw_of_range {p b : U64} (hp : p ∈ Pt) (ha : Aligned p) (hb : Aligned b) (h1 : p.val ≤ b.val)
    (h2 : b.val < p.val + 4096) : PtW Pt b := by
  have hx : b.val ≤ 18446744073709551615 := by scalar_tac
  have ho : (core.num.U64.wrapping_sub b p).val = b.val - p.val := by
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  refine ⟨p, hp, core.num.U64.wrapping_sub b p, by rw [ho]; omega, by rw [ho]; unfold Aligned at ha hb; omega, ?_⟩
  apply UScalar.eq_of_val_eq
  rw [wadd_val (by rw [ho]; omega), ho]; omega

/-- **`zero(p, 4096)` of a table of `Pt` (not wrapping) keeps `UnmMid`** (module docstring). -/
theorem UnmMid.zr {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (M : UnmMid st H Cs OS Pt Ac s0 s)
    {p : U64} (hp : p ∈ Pt) (hw : p.val + 4096 ≤ 2 ^ 64) : UnmMid st H Cs OS Pt Ac s0 (L.zr s p 4096#u64) := by
  have hal : ∀ b, PtW Pt b → Aligned b := fun b hb => I.del.vr.al b (Or.inl hb)
  have e0 : p = wa p 0#u64 := UScalar.eq_of_val_eq (by rw [wadd_val (by simp; omega)]; simp)
  have ha : Aligned p := hal p ⟨p, hp, 0#u64, by simp, by simp, e0⟩
  have h4096 : (4096#u64).val % 8 = 0 := by simp
  have hw' : p.val + (4096#u64).val ≤ 2 ^ 64 := by simpa using hw
  have w0 := writesIn_zrV (st := st) (s := s) ha h4096 hw'
  have w : WritesIn st s (L.zr s p 4096#u64) (PtW Pt) :=
    ⟨w0.1, w0.2.1, fun b hb hn => w0.2.2 b hb fun h => hn (ptw_of_range hp ha hb h.1 (by simpa using h.2))⟩
  have hBw : ∀ b, PtW Pt b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb =>
    ⟨I.del.vr.om b (Or.inl hb), I.del.vr.sg b (Or.inl hb)⟩
  have k : OSKeep st OS s (L.zr s p 4096#u64) := OSKeep.of_in I.del.os w fun x hx b _ h1 h2 hF =>
    I.del.vr.os b (Or.inl hF) ⟨x, hx, h1, h2⟩
  have tz : TabKeepOrZero st s (L.zr s p 4096#u64) := by
    refine TabKeepOrZero.ofOld (L.ksb_zr _ _ _) fun j => ?_
    have hj : Aligned (wa (L.ksb s) (AtOff j)) := by
      rw [M.tz.1]; exact I.del.vr.al _ (Or.inr (asW_at _ j))
    rw [L.mem_zr _ _ _ _ ha h4096 hw' hj]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact ⟨(blk_of_capw M.blk w fun b hb => Or.inr (hBw b hb)).1,
    M.d.trans (DFB.ofBw (LvC.of_blk M.blk) w hBw), OSKeep.trans' M.k k, M.tz.trans tz, M.z.trans (PtZ.zr hal ha hw)⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
