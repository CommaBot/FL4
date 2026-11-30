/-
P1 (aarch64, A64-S1A gen 22): **a64's granule-level Stage-2 typing `S2DecTy` from QueueS2Ty's object-level `S2Ty` +
`S2OK`** (Architect ruling 17:45Z, item 2) — **under two further facts, stop-first** (handoff gen 22, finding S2a).

`S2Ty st n Pp Hr Te Re bits s` types sized objects (`bits ∈ {12, 13}`, `S2OK`); a64's `S2DecTy st Pp Te' Re' n s`
(`ArmDecHyps.vs`'s Stage-2 half) types 4 KiB granules. The witness is `Te' = Gran Te bits` (QueueS2Ty: the
granules of the objects) and `Re' q` = `Re q` for `q ∈ Te`, else `Re (q − 4096)` (the upper granule of an 8 KiB
object). `S2Ty` + `S2OK` alone do **not** give `S2DecTy`:
* `S2DecTy.root` asks the upper granule `r + 4096` of every tag-1 root at depth `s2lv n − 1`, but `S2Ty.tag` only
  gives `s2rb n ≤ bits r`, i.e. `bits r = 12` is allowed for `n > 42`; then `r + 4096` is untyped memory, and a word
  there holding a table descriptor naming `r + 4096` itself makes every `S2DecTy` witness fail (`Re' t + 1 = Re' t`).
* two objects may overlap (`S2OK` has no disjointness): a 12-bit object at the upper granule of a 13-bit one gives
  that granule two depths.
Both facts hold on reachable states (a Stage-2 root is an 8 KiB `ArmStage2VSpace` object for every geometry,
objects.rs:42; Stage-2 objects are distinct heap objects). They are the explicit hypotheses **`hR`** (a top-level
object, `Re r + 1 = s2lv n`, has 13 bits) and **`hD`** (no object of `Te` starts at a 13-bit object's upper granule)
of **`S2DecTy.ofS2Ty`**; neither is wired into S1A's entry inputs (that needs a ruling: they would be new case facts
of S1A's `hvs` witness, or come from an exact heap form of `Te`).

Gen 23 (Architect 19:53Z, S2a decision rule): `hR` / `hD` do not follow from `HeapOK` / `H` alone — `Te` and `bits`
are ghost data with no link to the typed heap (no `HKind` names Stage-2 objects), so a further case fact would be
needed. As ruled, `S2DecTy` stays inside S1A's per-step input `hvs` beside `HiCap511`, and this lemma is kept for the
later `KTab` / `HiCap511` / `S1aVsUnm` closure pass, which discharges `hR` / `hD`.

Named premises: none. Case facts: none (`hR`, `hD` are hypotheses of the one lemma, reported, not wired).
-/
import Fl4ProofsA64.P1.MdbArmQH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

namespace W7
namespace R
namespace ST

theorem s2g_sub (p : U64) : ws (wa p 4096#u64) 4096#u64 = p := by
  have hp : p.val ≤ 18446744073709551615 := by scalar_tac
  have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by simp [U64.size_def, U64.numBits]
  have h4 : (4096#u64 : U64).val = 4096 := by simp
  apply UScalar.eq_of_val_eq
  simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_sub_val_eq, hs, h4]
  omega

theorem s2g_assoc (p o : U64) : wa (wa p 4096#u64) o = wa p (wa 4096#u64 o) := by
  have hp : p.val ≤ 18446744073709551615 := by scalar_tac
  have ho : o.val ≤ 18446744073709551615 := by scalar_tac
  have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by simp [U64.size_def, U64.numBits]
  have h4 : (4096#u64 : U64).val = 4096 := by simp
  apply UScalar.eq_of_val_eq
  simp only [core.num.U64.wrapping_add_val_eq, hs, h4]
  omega

/-- The granule depth: an object's own depth, or (upper granule of an 8 KiB object) the object's. -/
noncomputable def s2gRe (Te : Set U64) (Re : U64 → Nat) (q : U64) : Nat :=
  open Classical in if q ∈ Te then Re q else Re (ws q 4096#u64)

theorem s2gRe_in {Te : Set U64} {Re : U64 → Nat} {q : U64} (h : q ∈ Te) : s2gRe Te Re q = Re q := by
  unfold s2gRe; rw [if_pos h]

theorem s2gRe_up {Te : Set U64} {Re : U64 → Nat} {p : U64} (h : wa p 4096#u64 ∉ Te) :
    s2gRe Te Re (wa p 4096#u64) = Re p := by
  unfold s2gRe; rw [if_neg h, s2g_sub]

/-- **`S2DecTy` over the granules of `S2Ty`'s objects** (module docstring; `hR`, `hD` reported, stop-first). -/
theorem S2DecTy.ofS2Ty {n : U64} {Pp Hr Te : Set U64} {Re bits : U64 → Nat} {s : S}
    (h : S2Ty st n Pp Hr Te Re bits s) (hS : S2OK Te bits Hr)
    (hR : ∀ r ∈ Te, Re r + 1 = s2lv n → bits r = 13)
    (hD : ∀ p ∈ Te, bits p = 13 → wa p 4096#u64 ∉ Te) :
    S2DecTy st Pp (Gran Te bits) (s2gRe Te Re) n s := by
  refine ⟨fun p hp o ho h8 h1 => ?_, fun q hq hr o ho h8 h3 => ?_⟩
  · have hne : L.mem s (wa p o) ≠ 0#u64 := fun e => by rw [e] at h1; simp at h1
    rcases h.tag p hp o ho h8 hne with ⟨h0, -⟩ | ⟨h2, -⟩ | ⟨-, hr, hre, -⟩
    · rw [h0] at h1; simp at h1
    · rw [h2] at h1; simp at h1
    · have h13 := hR _ hr hre
      refine ⟨⟨_, hr, Or.inl rfl⟩, by rw [s2gRe_in hr]; exact hre, ⟨_, hr, Or.inr ⟨h13, rfl⟩⟩, ?_⟩
      rw [s2gRe_up (hD _ hr h13)]; exact hre
  · by_cases hqT : q ∈ Te
    · rw [s2gRe_in hqT] at hr ⊢
      have hb := pow_bits (hS.sz q hqT)
      obtain ⟨ht, hre⟩ := h.desc q hqT hr o (by omega) h8 h3
      exact ⟨⟨_, ht, Or.inl rfl⟩, by rw [s2gRe_in ht]; exact hre⟩
    · obtain ⟨p, hp, hq⟩ := hq
      rcases hq with rfl | ⟨h13, rfl⟩
      · exact absurd hp hqT
      rw [s2gRe_up hqT] at hr ⊢
      have hv : (wa 4096#u64 o).val = 4096 + o.val := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      rw [s2g_assoc] at h3 ⊢
      have h2p : (2 : Nat) ^ 13 = 8192 := by norm_num
      obtain ⟨ht, hre⟩ := h.desc p hp hr (wa 4096#u64 o) (by rw [hv, h13, h2p]; omega) (by rw [hv]; omega) h3
      exact ⟨⟨_, ht, Or.inl rfl⟩, by rw [s2gRe_in ht]; exact hre⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
