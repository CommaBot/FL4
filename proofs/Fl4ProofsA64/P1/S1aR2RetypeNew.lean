/-
P1 (aarch64): the VSpace shape of fresh capabilities and the grown heap at a Retype creation end.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2RetypeEnd

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 Pt Kt U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

section shape
variable {n : Nat} {base size : U64} {device : Bool}

/-- A fresh capability maps no table. -/
theorem newCapA_notMapV (bound : n < 15) (t : U64) : ¬ MapV (newCapA n base size device) t := by
  interval_cases n <;> simp [newCapA, MapV]

/-- A fresh capability is no mapped ASID root. -/
theorem newCapA_notMappedRoot (bound : n < 15) (root asid tag : U64) :
    ¬ MappedAsidRoot (newCapA n base size device) root asid tag := by
  interval_cases n <;> simp [newCapA, MappedAsidRoot]

/-- A fresh table capability is unmapped and keyed by its base. -/
theorem newCapA_tableKey (bound : n < 15) {k : Nat × U64} (h : s1aTableKey (newCapA n base size device) = some k) :
    (n = 8 ∨ n = 11 ∨ n = 13 ∨ n = 14) ∧ k.2 = base ∧ s1aTableRef (newCapA n base size device) = none := by
  interval_cases n <;> simp [newCapA, s1aTableKey, s1aTableRef] at h ⊢ <;> subst h <;> rfl

theorem newCapA_pml4 (bound : n < 15) {t asid : U64} {mapped : Bool}
    (h : newCapA n base size device = .Pml4 t mapped asid) : n = 8 ∧ t = base ∧ mapped = false := by
  interval_cases n <;> simp [newCapA] at h ⊢
  exact ⟨h.1.symm, h.2.1⟩

theorem newCapA_eptShape (bound : n < 15) {t level asid va : U64} {mapped : Bool}
    (h : newCapA n base size device = .Ept t level mapped asid va) :
    n = 13 ∧ t = base ∧ level = 0#u64 ∧ mapped = false := by
  interval_cases n <;> simp [newCapA] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1⟩

/-- A fresh capability names only its own table granules. -/
theorem newCapA_namesV (bound : n < 15) {t : U64} (h : NamesV (newCapA n base size device) t) :
    (n = 8 ∨ n = 11 ∨ n = 13 ∨ n = 14) ∧ (t = base ∨ (n = 14 ∧ t = wa base 4096#u64)) := by
  rcases h with ⟨m, a, v, e⟩ | ⟨m, a, e⟩ | ⟨m, a, e⟩ | ⟨R, m, a, e, granule⟩ | ⟨l, m, a, v, e⟩
  · obtain ⟨kind, same⟩ := newCapA_pt bound e
    exact ⟨by omega, Or.inl same⟩
  · obtain ⟨kind, same, _⟩ := newCapA_pml4 bound e
    exact ⟨by omega, Or.inl same⟩
  · obtain ⟨kind, same⟩ := newCapA_hv bound e
    exact ⟨by omega, Or.inl same⟩
  · obtain ⟨kind, same⟩ := newCapA_hv bound e
    exact ⟨by omega, Or.inr ⟨kind, same ▸ granule⟩⟩
  · obtain ⟨kind, same, _⟩ := newCapA_eptShape bound e
    exact ⟨by omega, Or.inl same⟩

theorem newCapA_unm (bound : n < 15) {t : U64} {width : Nat} (h : UnmCap (newCapA n base size device) t width) :
    t = base ∧ ((n = 11 ∧ width = 4096) ∨ (n = 13 ∧ width = 8192)) := by
  rcases h with ⟨wide, a, v, e⟩ | ⟨wide, a, v, e⟩
  · obtain ⟨kind, same⟩ := newCapA_pt bound e
    exact ⟨same, Or.inl ⟨kind, wide⟩⟩
  · obtain ⟨kind, same, _⟩ := newCapA_eptShape bound e
    exact ⟨same, Or.inr ⟨kind, wide⟩⟩

end shape

theorem RngKeyA.pml4 (t : U64) (mapped : Bool) (asid : U64) : RngKeyA (.Pml4 t mapped asid) := by
  have h := physA_eq (.Pml4 t mapped asid)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem ptrA_pml4 (t : U64) (mapped : Bool) (asid : U64) : ptrA (.Pml4 t mapped asid) = t := by
  have h := ptrA_eq (.Pml4 t mapped asid)
  simp only [capability.Cap.ptr] at h
  exact (okinj h).symm

namespace S1aRtIn

variable (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
include E

/-- The heap at the creation end is well formed. -/
theorem heapOK : HeapOK H' := by
  have old := E.creation.hp1
  have total := E.creation.A.aw.trans E.creation.A.pf
  have fresh : ∀ t k, H' t = some k → H1 t = some k ∨
      (dev = false ∧ ∃ j, j < win.val ∧ t = bjA aligned (zA nt.val us) j ∧ k.bits = (zA nt.val us).val ∧
        newKind nt.val us.val = some k) := by
    intro t k obj
    rcases E.creation.ex t k obj with kept | ⟨ram, j, hj, base, kind⟩
    · exact Or.inl kept
    · exact Or.inr ⟨ram, j, hj, base, newKind_bitsA kind E.creation.A.hn E.kept.us64, kind⟩
  have args {j : Nat} (hj : j < win.val) : ∃ reset, UtArgs st s extra slot p sb fi dev reset aligned nt us dest off win :=
    E.window.resolve_left (by omega)
  have align {j : Nat} (hj : j < win.val) :
      (bjA aligned (zA nt.val us) j).val % 2 ^ (zA nt.val us).val = 0 :=
    let ⟨_, h⟩ := args hj
    UtEnd.bjAligned E.pre E.place E.sys E.source E.creation h hj
  have small {j : Nat} (hj : j < win.val) : (zA nt.val us).val ≤ 47 := by
    obtain ⟨_, h⟩ := args hj
    have R := UtDecP.of_live E.pre E.sys.sys E.place E.source E.sys.ln E.sys.vr E.sys.ly
    exact (UtArgs.zalA R.ty R.ext R.cap R.utv h).2
  have fits {j : Nat} (hj : j < win.val) :
      (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤ 2 ^ 64 :=
    (bj_facts hj total).2.trans total
  have apart {t j : U64} {k : HKind} {i : Nat} (kept : H1 t = some k) (hi' : i < win.val) (ram : dev = false)
      (size : j = bjA aligned (zA nt.val us) i) :
      t.val + 2 ^ k.bits ≤ j.val ∨ j.val + 2 ^ (zA nt.val us).val ≤ t.val := by
    have outside := E.creation.hole t k kept
    obtain ⟨low, high⟩ := E.creation.whR ram
    obtain ⟨value, inside⟩ := bj_facts hi' total
    rw [size]
    omega
  refine ⟨fun t k obj => ?_, fun t k obj => ?_, fun t k obj => ?_, fun t z obj => ?_,
    fun t k u k' obj obj' different => ?_⟩
  · rcases fresh t k obj with kept | ⟨_, j, hj, rfl, bits, _⟩
    · exact old.align t k kept
    · rw [bits]; exact align hj
  · rcases fresh t k obj with kept | ⟨_, j, hj, rfl, bits, _⟩
    · exact old.fits t k kept
    · rw [bits]; exact fits hj
  · rcases fresh t k obj with kept | ⟨_, j, hj, rfl, bits, _⟩
    · exact old.lt64 t k kept
    · rw [bits]; exact lt_of_le_of_lt (small hj) (by decide)
  · rcases fresh t _ obj with kept | ⟨_, j, hj, _, _, kind⟩
    · exact old.scmin t z kept
    · obtain ⟨five, rfl⟩ := newKind_sc kind
      exact E.creation.A.sc five
  · rcases fresh t k obj with kept | ⟨ram, i, hi', base, bits, _⟩
    · rcases fresh u k' obj' with kept' | ⟨ram, j, hj, base, bits, _⟩
      · exact old.disj t k u k' kept kept' different
      · rw [bits]; exact apart kept hj ram base
    · rcases fresh u k' obj' with kept' | ⟨_, j, hj, base', bits', _⟩
      · rw [bits]; exact (apart kept' hi' ram base).symm
      · have ne : i ≠ j := fun eq => different (by rw [base, base', eq])
        rw [bits, bits', base, base', (bj_facts hi' total).1, (bj_facts hj total).1]
        rcases Nat.lt_or_gt_of_ne ne with lt | lt
        · have step := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt lt)
          rw [Nat.succ_mul] at step
          omega
        · have step := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt lt)
          rw [Nat.succ_mul] at step
          omega

end S1aRtIn

end Fl4ProofsA64.P1.W7.R.ST
