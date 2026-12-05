/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **`vspace.decode` on an ASID pool cap**: an `Err` other than `Preempted` keeps the
store and the arch state.

The assign body (label guard, extra slot, then a 28-way match on the extra slot's cap whose `Pml4` and `HighVSpace` arms
hold the loops) is split into conditional lemmas: each takes the guard, the extra slot and the cap read as equations
(`hl`, `hx`, `hc`), so the match is a constructor match and the lemma is about one arm:
`asidPool_pml4`, `asidPool_high`, `asidPool_ept`, `asidPool_other` (the 26 `invalid_cap` arms); `errKA_asidPool` dispatches. No premise
beyond P0's `ArchTotal`. New module.
-/
import Fl4ProofsA64.P3.Stage3ErrKeepMacA
import Fl4ProofsA64.P3.Stage3SiteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : Fl4ProofsA64.P1.LawfulStore st]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem vspace.decode.asidPool_pml4 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (p v : Std.U64) (b : Bool)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok (capability.Cap.Pml4 p b v)) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  unfold vspace.decode
  simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
  errk_steps3
  all_goals (try errk_close3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem vspace.decode.asidPool_high (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (p v : Std.U64) (b : Bool)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok (capability.Cap.HighVSpace p b v)) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  unfold vspace.decode
  simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
  errk_steps3
  all_goals (try errk_close3)

/-- Proof-splitting tag of an ASID-pool assign's extra cap: groups 0–8 are the 24 `invalid_cap` arms, 9 the loop arms. -/
def aspGrp : capability.Cap → Nat
  | capability.Cap.Null .. => 0
  | capability.Cap.Untyped .. => 0
  | capability.Cap.Endpoint .. => 0
  | capability.Cap.Notification .. => 0
  | capability.Cap.Reply .. => 0
  | capability.Cap.CNode .. => 0
  | capability.Cap.Thread .. => 1
  | capability.Cap.IrqControl .. => 1
  | capability.Cap.IrqHandler .. => 1
  | capability.Cap.Zombie .. => 1
  | capability.Cap.Domain .. => 1
  | capability.Cap.SchedContext .. => 1
  | capability.Cap.SchedControl .. => 2
  | capability.Cap.Frame .. => 2
  | capability.Cap.PageTable .. => 2
  | capability.Cap.PageDirectory .. => 2
  | capability.Cap.Pdpt .. => 2
  | capability.Cap.Vcpu .. => 2
  | capability.Cap.Ept .. => 9
  | capability.Cap.AsidControl .. => 4
  | capability.Cap.AsidPool .. => 5
  | capability.Cap.IoPortControl .. => 6
  | capability.Cap.IoPort .. => 7
  | capability.Cap.TdxControl .. => 8
  | capability.Cap.Pml4 .. => 9
  | capability.Cap.HighVSpace .. => 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem vspace.decode.asidPool_ept (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (p i q r : Std.U64) (b : Bool)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok (capability.Cap.Ept p i b q r)) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  unfold vspace.decode
  simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
  split
  · errk_steps3
    all_goals (try errk_close3)
  · simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
    intros
    first | trivial | rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem vspace.decode.asidPool_other0 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (hg : aspGrp c = 0)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  cases c
  all_goals first | (simp [aspGrp] at hg; done) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
     intros
     first | trivial | rfl) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     errk_steps3
     all_goals (try errk_close3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem vspace.decode.asidPool_other1 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (hg : aspGrp c = 1)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  cases c
  all_goals first | (simp [aspGrp] at hg; done) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
     intros
     first | trivial | rfl) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     errk_steps3
     all_goals (try errk_close3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem vspace.decode.asidPool_other2 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (hg : aspGrp c = 2)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  cases c
  all_goals first | (simp [aspGrp] at hg; done) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
     intros
     first | trivial | rfl) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     errk_steps3
     all_goals (try errk_close3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem vspace.decode.asidPool_other3 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (hg : aspGrp c = 3)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  cases c
  all_goals first | (simp [aspGrp] at hg; done) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
     intros
     first | trivial | rfl) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     errk_steps3
     all_goals (try errk_close3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem vspace.decode.asidPool_other4 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (hg : aspGrp c = 4)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  cases c
  all_goals first | (simp [aspGrp] at hg; done) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
     intros
     first | trivial | rfl) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     errk_steps3
     all_goals (try errk_close3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem vspace.decode.asidPool_other5 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (hg : aspGrp c = 5)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  cases c
  all_goals first | (simp [aspGrp] at hg; done) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
     intros
     first | trivial | rfl) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     errk_steps3
     all_goals (try errk_close3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem vspace.decode.asidPool_other6 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (hg : aspGrp c = 6)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  cases c
  all_goals first | (simp [aspGrp] at hg; done) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
     intros
     first | trivial | rfl) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     errk_steps3
     all_goals (try errk_close3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem vspace.decode.asidPool_other7 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (hg : aspGrp c = 7)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  cases c
  all_goals first | (simp [aspGrp] at hg; done) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
     intros
     first | trivial | rfl) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     errk_steps3
     all_goals (try errk_close3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem vspace.decode.asidPool_other8 (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (hg : aspGrp c = 8)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  cases c
  all_goals first | (simp [aspGrp] at hg; done) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     simp only [error.invalid_cap, bind_ok, WP.spec_ok, ErrKeepA]
     intros
     first | trivial | rfl) |
    (unfold vspace.decode
     simp only [cur_thread_ok, bind_ok, hl, Bool.false_eq_true, ↓reduceIte, hx, hc]
     errk_steps3
     all_goals (try errk_close3))

theorem vspace.decode.asidPool_other (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) (x : obj.Slot)
    (c : capability.Cap) (h1 : ∀ p v b, c ≠ capability.Cap.Pml4 p b v)
    (h2 : ∀ p v b, c ≠ capability.Cap.HighVSpace p b v)
    (h3 : ∀ p i q r b, c ≠ capability.Cap.Ept p i b q r)
    (hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false)
    (hx : vspace.extra ex 0#usize = ok (some x))
    (hc : obj.Slot.cap st x s = ok c) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hlt : aspGrp c < 9 := by
    cases c
    all_goals first | exact absurd rfl (h1 _ _ _) | exact absurd rfl (h2 _ _ _) | exact absurd rfl (h3 _ _ _ _ _) | (simp [aspGrp])
  have : aspGrp c = 0 ∨ aspGrp c = 1 ∨ aspGrp c = 2 ∨ aspGrp c = 3 ∨ aspGrp c = 4 ∨ aspGrp c = 5 ∨ aspGrp c = 6 ∨
      aspGrp c = 7 ∨ aspGrp c = 8 := by omega
  rcases this with h | h | h | h | h | h | h | h | h
  · exact vspace.decode.asidPool_other0 hA s a lbl length slot ptr base call buf ex x c h hl hx hc
  · exact vspace.decode.asidPool_other1 hA s a lbl length slot ptr base call buf ex x c h hl hx hc
  · exact vspace.decode.asidPool_other2 hA s a lbl length slot ptr base call buf ex x c h hl hx hc
  · exact vspace.decode.asidPool_other3 hA s a lbl length slot ptr base call buf ex x c h hl hx hc
  · exact vspace.decode.asidPool_other4 hA s a lbl length slot ptr base call buf ex x c h hl hx hc
  · exact vspace.decode.asidPool_other5 hA s a lbl length slot ptr base call buf ex x c h hl hx hc
  · exact vspace.decode.asidPool_other6 hA s a lbl length slot ptr base call buf ex x c h hl hx hc
  · exact vspace.decode.asidPool_other7 hA s a lbl length slot ptr base call buf ex x c h hl hx hc
  · exact vspace.decode.asidPool_other8 hA s a lbl length slot ptr base call buf ex x c h hl hx hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem vspace.decode.errKA_asidPool (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  by_cases hl : (lbl != fl4_abi.label.ARMASIDPoolAssign) = true
  · unfold vspace.decode
    simp only [cur_thread_ok, bind_ok, hl, ↓reduceIte]
    errk_steps3
    all_goals (try errk_close3)
  have hl' : (lbl != fl4_abi.label.ARMASIDPoolAssign) = false := by simpa only [Bool.not_eq_true] using hl
  obtain ⟨o, ho⟩ : ∃ o, vspace.extra ex 0#usize = ok o := by
    have hsp := vspace.extra.p0 ex 0#usize
    revert hsp
    cases vspace.extra ex 0#usize <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]
  cases o with
  | none =>
    unfold vspace.decode
    simp only [cur_thread_ok, bind_ok, hl', Bool.false_eq_true, ↓reduceIte, ho]
    errk_steps3
    all_goals (try errk_close3)
  | some x =>
    have hc : obj.Slot.cap st x s = ok (capA st s x) := capA_eq s x
    generalize capA st s x = c at hc
    by_cases h1 : ∃ p v b, c = capability.Cap.Pml4 p b v
    · obtain ⟨p, v, b, rfl⟩ := h1
      exact vspace.decode.asidPool_pml4 hA s a lbl length slot ptr base call buf ex x p v b hl' ho hc
    by_cases h2 : ∃ p v b, c = capability.Cap.HighVSpace p b v
    · obtain ⟨p, v, b, rfl⟩ := h2
      exact vspace.decode.asidPool_high hA s a lbl length slot ptr base call buf ex x p v b hl' ho hc
    by_cases h3 : ∃ p i q r b, c = capability.Cap.Ept p i b q r
    · obtain ⟨p, i, q, r, b, rfl⟩ := h3
      exact vspace.decode.asidPool_ept hA s a lbl length slot ptr base call buf ex x p i q r b hl' ho hc
    exact vspace.decode.asidPool_other hA s a lbl length slot ptr base call buf ex x c
      (fun p v b e => h1 ⟨p, v, b, e⟩) (fun p v b e => h2 ⟨p, v, b, e⟩)
      (fun p i q r b e => h3 ⟨p, i, q, r, b, e⟩) hl' ho hc

end

end

end Fl4ProofsA64.P3
