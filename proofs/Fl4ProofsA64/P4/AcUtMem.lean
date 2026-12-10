/-
P4 (DESIGN.md §9), S2b, AArch64: **write sets of `clearMemory` / `freeMemory`** (the memory half of l4v's
`Retype_AC` `clearMemory_respects` / `freeMemory_respects`).

A successful `storeWord p 0` changes only bytes `p .. p+7`; `clearMemory ptr len` and `freeMemory ptr bits` iterate it over
`uptoEnumStep ptr (ptr+8) (ptr+len-1)`, so every byte they change lies in `ptr .. ptr+len-1` provided `8 ∣ len`,
`8 ≤ len` and the range does not wrap (`ptr + len ≤ 2^64`). No other premises; the numeric side conditions are
`UtBitsOk` of the Untyped cap (a named premise of the reset layer).
-/
import Fl4ProofsA64.P4.AcUtMach

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- A machine-state change that leaves device, vcpu and fpu state alone (memory may change). -/
structure MemOnly (ms ms' : MachineState) : Prop where
  dev : ms'.deviceState = ms.deviceState
  vcpu : ms'.vcpuState = ms.vcpuState
  fpu : ms'.fpuState = ms.fpuState

theorem MemOnly.refl (ms : MachineState) : MemOnly ms ms := ⟨rfl, rfl, rfl⟩

theorem MemOnly.trans {m1 m2 m3 : MachineState} (h1 : MemOnly m1 m2) (h2 : MemOnly m2 m3) : MemOnly m1 m3 :=
  ⟨h2.dev.trans h1.dev, h2.vcpu.trans h1.vcpu, h2.fpu.trans h1.fpu⟩

theorem foldl_update_changed {ι α β : Type} [DecidableEq α] (key : ι → α) (val : ι → β) :
    ∀ (l : List ι) (m : α → β) (x : α),
      (l.foldl (fun m i => Function.update m (key i) (val i)) m) x ≠ m x → ∃ i ∈ l, x = key i
  | [], m, x, h => absurd rfl h
  | i :: l, m, x, h => by
    by_cases hx : x = key i
    · exact ⟨i, List.mem_cons_self .., hx⟩
    · have h' : (l.foldl (fun m i => Function.update m (key i) (val i)) (Function.update m (key i) (val i))) x ≠
          (Function.update m (key i) (val i)) x := by
        rw [Function.update_of_ne hx]; exact h
      obtain ⟨j, hj, e⟩ := foldl_update_changed key val l _ x h'
      exact ⟨j, List.mem_cons_of_mem _ hj, e⟩

theorem storeWord_spec {p w : Word} {ms ms' : MachineState} {a : Unit} (h : (a, ms') ∈ (storeWord p w ms).1) :
    p &&& mask 3 = 0 ∧ MemOnly ms ms' ∧
      ∀ x, ms'.underlyingMemory x ≠ ms.underlyingMemory x → ∃ i : Nat, i < 8 ∧ x = p + BitVec.ofNat 64 i := by
  unfold storeWord at h
  obtain ⟨y1, hy1, h1⟩ := nbind_mem h
  have hc : p &&& mask 3 = 0 := hy1.1
  have e1 : y1 = ((), ms) := hy1.2
  subst e1
  have e3 := (Prod.mk.inj (show (a, ms') = _ from h1)).2
  subst e3
  refine ⟨hc, ⟨rfl, rfl, rfl⟩, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := foldl_update_changed (fun i : Int => p + BitVec.ofInt 64 i)
    (fun i : Int => (wordRsplit w : List Word8).getD (7 - i.toNat) 0) (intUpto 0 7) ms.underlyingMemory x hx
  simp only [intUpto, List.mem_map, List.mem_range] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  refine ⟨k, by omega, ?_⟩
  rw [hxi]
  simp

theorem mapMx_storeWord : ∀ (l : List Word) {ms ms' : MachineState} {a : Unit},
    (a, ms') ∈ ((NonDet.mapMx (fun p => storeWord p 0) l : NonDet MachineState Unit) ms).1 →
    MemOnly ms ms' ∧ ∀ x, ms'.underlyingMemory x ≠ ms.underlyingMemory x →
      ∃ p ∈ l, ∃ i : Nat, i < 8 ∧ x = p + BitVec.ofNat 64 i
  | [], ms, ms', a, h => by
    have : (a, ms') = ((), ms) := h
    have e := (Prod.mk.inj this).2
    subst e
    exact ⟨MemOnly.refl _, fun x hx => absurd rfl hx⟩
  | p :: l, ms, ms', a, h => by
    obtain ⟨⟨u1, ms1⟩, hy1, h1⟩ := nbind_mem (m := storeWord p 0) (f := fun _ => NonDet.mapMx (fun p => storeWord p 0) l) h
    obtain ⟨-, k1, w1⟩ := storeWord_spec hy1
    obtain ⟨k2, w2⟩ := mapMx_storeWord l h1
    refine ⟨k1.trans k2, fun x hx => ?_⟩
    by_cases hx1 : ms1.underlyingMemory x = ms.underlyingMemory x
    · obtain ⟨q, hq, i, hi, e⟩ := w2 x (by rw [hx1]; exact hx)
      exact ⟨q, List.mem_cons_of_mem _ hq, i, hi, e⟩
    · obtain ⟨i, hi, e⟩ := w1 x hx1
      exact ⟨p, List.mem_cons_self .., i, hi, e⟩

end

end Fl4ProofsA64.P4
