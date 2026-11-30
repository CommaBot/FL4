/-
P1 (aarch64, gen 143): **`TabKeep`, the shared table frame** (Architect 06:55Z / 07:13Z, item 1).

* **`TabKeep st s s'`**: the state block's base and every ASID-table entry word (`AtOff j`) are kept. Stated verbatim
  as A64-S1A gen 7 defines it in `S1aArmCol` (par/a64-s1a `0aacb76b8`), so that S1A imports this one definition and
  deletes its local copy (with its copy of `TabKeep.ofW`, now in MdbArmTab). It is the pair MdbArmTab's
  `PoolOff.ofTab` / `PoolNamed.ofTab` / `PoolIdx.ofTab` read.
* **`TabKeep.refl`**, **`TabKeep.trans`**.
* (gen 144, Architect 07:35Z item 1) **`TabKeepOrZero st s s'`**: the base kept and every ASID-table entry kept or
  zeroed (the deletion family's table frame: `delete_asid_pool` zeroes an entry), **`TabKeep.toDel`**,
  **`TabKeepOrZero.refl`** / **`.trans`**, and the monotonicity of every "each nonzero entry `e` has `Q e`" fact,
  once: **`TabKeepOrZero.nz`** (raw table words; S1A's `UbPoolT` is one) and **`TabKeepOrZero.at`** (the
  `vspace.asid_table` form: MdbPoolDelR's `PoolObj`).

The a64 wrappers export it: `ArmQI.ofWK` (MdbArmTab), `ArmQI.ofDFK` (MdbArmDf), `ArmQI.ofDFBK` (MdbArmDfB),
`ArmQI.ofDMK` (MdbArmDm) and their `…_armQIK` tops, and the CNode top `cnode_armQIK` (MdbCnArmQ).

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.QueueUnmD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable (st) in
/-- **The block base and every ASID-table entry kept** (module docstring). -/
def TabKeep (s s' : S) : Prop :=
  L.ksb s' = L.ksb s ∧ ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j))

theorem TabKeep.refl (s : S) : TabKeep st s s := ⟨rfl, fun _ => rfl⟩

theorem TabKeep.trans {s1 s2 s3 : S} (h1 : TabKeep st s1 s2) (h2 : TabKeep st s2 s3) : TabKeep st s1 s3 :=
  ⟨h2.1.trans h1.1, fun j => (h2.2 j).trans (h1.2 j)⟩

variable (st) in
/-- (gen 144) **The block base kept and every ASID-table entry kept or zeroed** (module docstring). -/
def TabKeepOrZero (s s' : S) : Prop :=
  L.ksb s' = L.ksb s ∧ ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) ∨
    L.mem s' (wa (L.ksb s') (AtOff j)) = 0#u64

theorem TabKeep.toDel {s s' : S} (h : TabKeep st s s') : TabKeepOrZero st s s' := ⟨h.1, fun j => Or.inl (h.2 j)⟩

theorem TabKeepOrZero.refl (s : S) : TabKeepOrZero st s s := ⟨rfl, fun _ => Or.inl rfl⟩

theorem TabKeepOrZero.trans {s1 s2 s3 : S} (h1 : TabKeepOrZero st s1 s2) (h2 : TabKeepOrZero st s2 s3) :
    TabKeepOrZero st s1 s3 := by
  refine ⟨h2.1.trans h1.1, fun j => ?_⟩
  rcases h2.2 j with e | e
  · rw [e]; exact h1.2 j
  · exact Or.inr e

/-- **The table words at the old base** (the `PoolIdx.of_frame` / `poolKeep_of` form). -/
theorem TabKeepOrZero.old {s s' : S} (h : TabKeepOrZero st s s') (j : U64) :
    L.mem s' (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) ∨
      L.mem s' (wa (L.ksb s) (AtOff j)) = 0#u64 := by
  have e := h.2 j
  rw [h.1] at e
  exact e

/-- **`TabKeepOrZero` from the old-base form** (the frame `set_asid_table.zeroF` / `delete_asid_pool.gone` post). -/
theorem TabKeepOrZero.ofOld {s s' : S} (hk : L.ksb s' = L.ksb s)
    (ht : ∀ j, L.mem s' (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) ∨
      L.mem s' (wa (L.ksb s) (AtOff j)) = 0#u64) : TabKeepOrZero st s s' :=
  ⟨hk, fun j => by rw [hk]; exact ht j⟩

/-- **Every "each nonzero entry `e` has `Q e`" fact is kept** (raw table words). -/
theorem TabKeepOrZero.nz {s s' : S} (h : TabKeepOrZero st s s') {Q : U64 → Prop}
    (hQ : ∀ j, L.mem s (wa (L.ksb s) (AtOff j)) ≠ 0#u64 → Q (L.mem s (wa (L.ksb s) (AtOff j)))) :
    ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) ≠ 0#u64 → Q (L.mem s' (wa (L.ksb s') (AtOff j))) := fun j hne => by
  rcases h.2 j with e | e
  · rw [e] at hne ⊢; exact hQ j hne
  · exact absurd e hne

/-- **Every "each nonzero entry `e` has `Q e`" fact is kept** (the `vspace.asid_table` form). -/
theorem TabKeepOrZero.at {s s' : S} (h : TabKeepOrZero st s s') {Q : U64 → Prop}
    (hQ : ∀ i, vspace.asid_table st s i ⦃ e => e ≠ 0#u64 → Q e ⦄) :
    ∀ i, vspace.asid_table st s' i ⦃ e => e ≠ 0#u64 → Q e ⦄ := fun i => by
  rw [vspace.asid_table.eq]
  refine (WP.spec_ok _).2 (h.nz (fun j hne => ?_) i)
  have h0 := hQ j
  rw [vspace.asid_table.eq] at h0
  exact (WP.spec_ok _).1 h0 hne

end ST
end R
end W7

end

end Fl4ProofsA64.P1
