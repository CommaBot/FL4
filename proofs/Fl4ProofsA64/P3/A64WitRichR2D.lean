/-
P3 (aarch64, A64 P7, line `rich`, R2 part 6): the typing, heap, placement and path fields of `rich_J7R2A`
(`VsTyR` / `S2TyR` / `TeH` / `place` / `paths`), over the shared sets of `A64WitRichR2Par`.
-/
import Fl4ProofsA64.P3.A64WitRichR2Par
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section r2d
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

theorem t2_ne_s2 : bwv T2n ≠ bwv S2n := fun e => by
  have := congrArg (fun x : U64 => x.val) e
  simp only [vS2, vT2] at this; omega

/-- `TeH` at `w1r` over `richTe`. -/
theorem rich_teH (n : U64) (hn : n.val ≤ 42) :
    TeH (KtH (richH kb ib nc) {bwv KTb}) richTe richRe richBits n := by
  obtain ⟨n2, -, n3, -⟩ := new_ne_kt
  have s3 : s2lv n = 3 := by unfold s2lv; simp [hn]
  rintro p (rfl | rfl)
  · refine ⟨?_, fun _ => ?_⟩
    · simp only [richBits, if_pos rfl]; exact rich_KtH_new n2 rich_S2
    · simp [richBits]
  · refine ⟨?_, fun h => ?_⟩
    · simp only [richBits, if_neg t2_ne_s2]; exact rich_KtH_new n3 rich_T2
    · simp [richRe, t2_ne_s2, s3] at h

end r2d

end

end Fl4ProofsA64.P3.Wit
