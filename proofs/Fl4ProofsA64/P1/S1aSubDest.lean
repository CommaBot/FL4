/-
P1 (aarch64, E0.4): **`vspace.subframe_dest`'s `Ok dest`** (the destination of `DeriveSubframe`'s `count` caps).

As for `untyped.retype_dest` (MdbCovU's `.cnode`): on `Ok dest`, `dest` is the pointer of a CNode cap held by an `OS`
slot whose node holds the window `[node_offset, node_offset + count)`. Hence every slot `dest + 32·(node_offset + j)`,
`j < count`, is an `OS` slot of a held CNode cap (`SlotCov`).

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aSubIns
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

theorem vcnode_of_some {c : capability.Cap} {d r : U64} (h : vspace.cnode_of c = ok (some (d, r))) :
    ∃ g b, c = .CNode d r g b := by
  cases c <;> simp [vspace.cnode_of] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl⟩

theorem vcnode_of_tot (c : capability.Cap) : ∃ o, vspace.cnode_of c = ok o := by
  cases c <;> exact ⟨_, rfl⟩

set_option hygiene false in
/-- `subframe_dest`'s common tail from the node cap `c` read from the `OS` slot `y` (`hc : capA st s y = c`). -/
local macro "sdtail" : tactic => `(tactic| (
  obtain ⟨o, ho⟩ := vcnode_of_tot c
  rw [ho, bind_ok]
  rcases o with _ | ⟨dest, radix⟩
  · simp only [vspace.failed_lookup, bind_ok, WP.spec_ok]; try (intro d h; cases h)
  obtain ⟨g, b, rfl⟩ := vcnode_of_some ho
  have hr64 : radix.val < 64 :=
    (RootOK.of_slot (c := .CNode dest radix g b) hT hy (by rw [capA_eq, hc])).2 dest radix g b rfl
  have h63 : 2 ^ radix.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  try dsimp only
  try simp only [lift, bind_ok]
  refine WP.spec_bind (shl1_val hr64) fun ns hns => ?_
  have hns1 : 1 ≤ ns.val := by rw [hns]; exact Nat.one_le_two_pow
  have hs1 : (core.num.U64.wrapping_sub ns 1#u64).val = ns.val - 1 := by
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  try simp only [lift, bind_ok]
  split
  · simp only [error.range, lift, bind_ok, WP.spec_ok]; try (intro d h; cases h)
  rename_i h1
  try simp only [lift, bind_ok]
  split
  · simp only [error.range, lift, bind_ok, WP.spec_ok]; try (intro d h; cases h)
  rename_i h4
  simp only [WP.spec_ok]
  intro d hdd
  cases hdd
  have h1' : no.val ≤ ns.val - 1 := by
    have := h1; simp only [gt_iff_lt, not_lt] at this
    have : no.val ≤ (core.num.U64.wrapping_sub ns 1#u64).val := this
    omega
  have hoff : (core.num.U64.wrapping_sub ns no).val = ns.val - no.val := by
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  have h4' : cnt.val ≤ ns.val - no.val := by
    have := h4; simp only [gt_iff_lt, not_lt] at this
    have : cnt.val ≤ (core.num.U64.wrapping_sub ns no).val := this
    omega
  exact ⟨_, hy, radix, g, b, hc, by omega⟩))

set_option maxHeartbeats 2000000 in
/-- **`subframe_dest`'s `Ok dest`: a held CNode cap of `dest` whose node holds the window** (module docstring). -/
theorem vspace.subframe_dest.cnode {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) {x ni nd no cnt : U64}
    (hx : x ∈ OS) :
    vspace.subframe_dest st s x ni nd no cnt ⦃ r => ∀ d, r = .Ok d →
      ∃ y ∈ OS, ∃ rd g b, capA st s y = .CNode d rd g b ∧ no.val + cnt.val ≤ 2 ^ rd.val ⦄ := by
  unfold vspace.subframe_dest
  rw [capA_eq, bind_ok]
  split
  · refine WP.spec_bind (lookup_tgt_in hT (capA st s x) (RootOK.of_slot hT hx (capA_eq s x)) ni nd)
      fun r hr => ?_
    rcases r with v | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [capA_eq, bind_ok]
      have hy : v ∈ OS := hr v rfl
      generalize hc : capA st s v = c
      sdtail
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      first
      | exact (WP.spec_ok _).2 fun nc h => (by cases h)
      | (simp only [WP.spec_ok]; intro nc h; cases h)
  · have hy : x ∈ OS := hx
    generalize hc : capA st s x = c
    sdtail

/-- **Every slot of `subframe_dest`'s window is an `OS` slot of a held CNode cap** (`SlotCov`). -/
theorem vspace.subframe_dest.slots {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) {no cnt dest : U64}
    (hex : ∃ y ∈ OS, ∃ rd g b, capA st s y = .CNode dest rd g b ∧ no.val + cnt.val ≤ 2 ^ rd.val) :
    ∀ j : U64, j.val < cnt.val → slotIdx dest (wa no j) ∈ OS ∧ SlotCov st OS s (slotIdx dest (wa no j)) := by
  obtain ⟨y, hy, rd, g, b, hc, hle⟩ := hex
  intro j hj
  have hR := RootOK.of_slot hT hy (by rw [capA_eq, hc])
  have hr : rd.val < 64 := hR.2 dest rd g b rfl
  have h63 : 2 ^ rd.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hi : (wa no j).val < 2 ^ (rd.val % 64) := by
    rw [wa_val, Nat.mod_eq_of_lt (show no.val + j.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt hr]; omega
  exact ⟨hR.1.1 dest rd g b rfl _ hi, ⟨y, hy, dest, rd, g, b, hc, _, hi, rfl⟩⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
