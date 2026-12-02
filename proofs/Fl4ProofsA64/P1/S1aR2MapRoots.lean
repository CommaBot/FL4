/-
P1 (aarch64): exact ASID root Map walks.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Domains
import Fl4ProofsA64.P1.S1aR2Assign

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

section roots

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S}

/-- A concrete native ASID lookup seeds the exact user walk. -/
theorem vspace.find_asid.path (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (asid : U64) :
    vspace.find_asid st s asid ⦃ r => ∀ root, r = .Ok root →
      S1aPath st Pp n s 0#u64 asid 39 0 root ⦄ := by
  unfold vspace.find_asid
  refine WP.spec_bind (vspace.find_asid_raw.active h.core.stage1 asid) fun r active => ?_
  rcases r with raw | fault
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, vspace.ROOT_TAG, vspace.ROOT_S1]
    split
    · exact (WP.spec_ok _).2 fun _ eq => by cases eq
    · rename_i tag
      refine (WP.spec_ok _).2 fun root eq => ?_
      cases eq
      exact .native (active _ rfl) (by apply UScalar.eq_of_val_eq; simpa using tag)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact (WP.spec_ok _).2 fun _ eq => by cases eq

/-- A concrete Stage-2 ASID lookup seeds the walk at the selected top level. -/
theorem ept.find.path (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (asid : U64) :
    ept.find st s asid ⦃ r => ∀ root, r = .Ok root →
      S1aPath st Pp n s 1#u64 asid (s1aTopShift 1#u64 n) 0 root ⦄ := by
  unfold ept.find
  refine WP.spec_bind (vspace.find_asid_raw.active h.core.stage1 asid) fun r active => ?_
  rcases r with raw | fault
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, vspace.ROOT_TAG, vspace.ROOT_S2]
    split
    · exact (WP.spec_ok _).2 fun _ eq => by cases eq
    · rename_i tag
      refine (WP.spec_ok _).2 fun root eq => ?_
      cases eq
      exact .stage2 (active _ rfl) (by apply UScalar.eq_of_val_eq; simpa using tag)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact (WP.spec_ok _).2 fun _ eq => by cases eq

/-- The Stage-2 root check seeds the active walk at the configured top level. -/
theorem ept.root.path (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (c : capability.Cap) (arg : U64) :
    ept.root st s c arg ⦃ r => ∀ v, r = .Ok v →
      S1aPath st Pp n s 1#u64 v.2 (s1aTopShift 1#u64 n) 0 v.1 ⦄ := by
  unfold ept.root
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun v e => by cases e)
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun v e => by cases e)
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun v e => by cases e)
  refine WP.spec_bind (ept.find.path h _) fun r hr => ?_
  refine WP.spec_bind (root_map_ok (st := st) r) fun r1 hr1 => ?_
  rcases r1 with v | e
  · simp only [irq_branch_ok, bind_ok]
    split
    · simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun w e => by cases e
    · exact (WP.spec_ok _).2 fun w e => by cases e; exact hr v (hr1 v rfl)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 fun w e => by cases e

/-- A concrete HighVSpace lookup enters the private level-1 granule. -/
theorem vspace.find_high_asid.path (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (asid : U64) :
    vspace.find_high_asid st s asid ⦃ r => ∀ root, r = .Ok root →
      S1aPath st Pp n s 2#u64 asid 30 (2 ^ 64 - 2 ^ 39)
        (core.num.U64.wrapping_add root 4096#u64) ⦄ := by
  unfold vspace.find_high_asid
  refine WP.spec_bind (vspace.find_asid_raw.active h.core.stage1 asid) fun r result => ?_
  rcases r with raw | fault
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, vspace.ROOT_TAG, vspace.ROOT_HIGH]
    split
    · exact (WP.spec_ok _).2 fun _ eq => by cases eq
    · rename_i tagged
      have tag : raw &&& 3#u64 = 2#u64 := by
        apply UScalar.eq_of_val_eq
        simpa using tagged
      have entry := result raw rfl
      obtain ⟨x, hx, cap⟩ := h.core.root.backed asid raw entry
      rw [tag] at cap
      rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, found⟩
      · exact ((by decide : 2#u64 ≠ 0#u64) bad).elim
      · exact ((by decide : 2#u64 ≠ 1#u64) bad).elim
      · have live : raw &&& ~~~3#u64 ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, asid, found⟩
        refine (WP.spec_ok _).2 fun root eq => ?_
        cases eq
        rw [← h.highLink _ live]
        exact .high entry tag (h.highHeaders x hx _ true asid found)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact (WP.spec_ok _).2 fun _ eq => by cases eq

/-- The native root check returns the root and ASID of the active path. -/
theorem vspace.check_vspace.path (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (c : capability.Cap) (arg : U64) :
    vspace.check_vspace st s c arg ⦃ r => ∀ root asid, r = .Ok (root, asid) →
      c = .Pml4 root true asid ∧ S1aPath st Pp n s 0#u64 asid 39 0 root ⦄ := by
  unfold vspace.check_vspace
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun _ _ e => by cases e)
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun _ _ e => by cases e)
  rename_i mapped
  simp only [vspace.find_vspace_for_asid]
  refine WP.spec_bind (vspace.find_asid.path h _) fun r path => ?_
  rcases r with root | e
  · dsimp only
    split
    · simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun _ _ e => by cases e
    · rename_i same
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at same
      subst same
      exact (WP.spec_ok _).2 fun _ _ e => by cases e; exact ⟨by rw [mapped], path _ rfl⟩
  · exact (WP.spec_ok _).2 fun _ _ e => by cases e

/-- The HighVSpace root check returns a native high root and its private path. -/
theorem vspace.check_high_vspace.path (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (c : capability.Cap) (arg : U64) :
    vspace.check_high_vspace st s c arg ⦃ r => ∀ root asid, r = .Ok (root, asid) →
      c = .HighVSpace root true asid ∧ S1aPath st Pp n s 2#u64 asid 30 (2 ^ 64 - 2 ^ 39)
        (core.num.U64.wrapping_add root 4096#u64) ⦄ := by
  unfold vspace.check_high_vspace
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun _ _ e => by cases e)
  split
  all_goals try (simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun _ _ e => by cases e)
  rename_i mapped
  refine WP.spec_bind (vspace.find_high_asid.path h _) fun r path => ?_
  rcases r with root | e
  · dsimp only
    split
    · simp only [error.invalid_cap]; exact (WP.spec_ok _).2 fun _ _ e => by cases e
    · rename_i same
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at same
      subst same
      exact (WP.spec_ok _).2 fun _ _ e => by cases e; exact ⟨by rw [mapped], path _ rfl⟩
  · exact (WP.spec_ok _).2 fun _ _ e => by cases e

end roots

end Fl4ProofsA64.P1.W7.R.ST
