/-
P4 (DESIGN.md §9), S4b, AArch64: **from the decode state `σ` to the perform state `σp`** (S3b's `Carry`: time accounting and the
`restart` write; `Carry.arch`: the ASID table is kept).

* `vsKeep_of_carry`: `Carry` is a `VsKeepA` step (VSpace objects and the ASID table are kept).
* `VsArchInvOk.carry`: the dispatcher's premises (`AcVsTop`) at `σ` give them at `σp` (`MapPre.of_keep`, `PoolPre.of_keep`,
  `CapPolicyOk.of_reply`, `Carry.caps`); MakePool also needs `σp.curDomain = σ.curDomain` (`hcd`).
No premises.
-/
import Fl4ProofsA64.P4.AcVsTop
import Fl4ProofsA64.P4.AcVsPool
import Fl4ProofsA64.P4.AcIpcCarry

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σp : State Unit}

theorem vsKeep_of_carry {t : ObjRef} (C : Carry t σ σp) : VsKeepA σ σp := by
  refine VsKeepA.of_diff (fun x => ?_) C.arch
  cases hx : σ.kheap x with
  | none =>
    left
    cases hx' : σp.kheap x with
    | none => rfl
    | some ko =>
      exfalso
      cases ko with
      | tcb t' =>
        obtain ⟨t0, h0, -⟩ := C.tcbB x t' hx'
        rw [hx] at h0; cases h0
      | schedContext s' n =>
        obtain ⟨s0, h0, -⟩ := C.scB x s' n hx'
        rw [hx] at h0; cases h0
      | _ =>
        have := (C.other x _ (fun _ e => by cases e) (fun _ _ e => by cases e)).1 hx'
        rw [hx] at this; cases this
  | some ko =>
    by_cases ht : ∃ t0, ko = .tcb t0
    · obtain ⟨t0, rfl⟩ := ht
      right
      obtain ⟨st, h1, -⟩ := C.tcbF x t0 hx
      exact ⟨_, _, rfl, h1, by simp [IsVsObj], by simp [IsVsObj]⟩
    by_cases hs : ∃ s0 n, ko = .schedContext s0 n
    · obtain ⟨s0, n, rfl⟩ := hs
      right
      obtain ⟨s', h1, -⟩ := C.scF x s0 n hx
      exact ⟨_, _, rfl, h1, by simp [IsVsObj], by simp [IsVsObj]⟩
    left
    have := (C.other x ko (fun t e => ht ⟨t, e⟩) (fun s n e => hs ⟨s, n, e⟩)).2 hx
    rw [hx]
    exact this

theorem CapPolicyOk.carry_arch {t : ObjRef} (C : Carry t σ σp) {x : ObjRef} {a : ArchCap}
    (h : CapPolicyOk aag σ x (.archObjectCap a)) : CapPolicyOk aag σp x (.archObjectCap a) :=
  h.of_reply (fun r rep hk =>
    (C.other r (.reply rep) (fun _ e => by cases e) (fun _ _ e => by cases e)).1 hk)

theorem MapInvOk.carry {t : ObjRef} (C : Carry t σ σp) {ctSlot : CslotPtr} {cap : ArchCap} {pte : PTE}
    {slot : ObjRef} {level : VmLevel} (h : MapInvOk aag σ ctSlot cap pte slot level) :
    MapInvOk aag σp ctSlot cap pte slot level :=
  ⟨h.1, h.2.1.carry_arch C, h.2.2.1, h.2.2.2.of_keep (vsKeep_of_carry C)⟩

theorem UnmapInvOk.carry {t : ObjRef} (C : Carry t σ σp) {ctSlot : CslotPtr} {cap : ArchCap}
    (h : UnmapInvOk aag σ ctSlot cap) : UnmapInvOk aag σp ctSlot cap :=
  ⟨h.1, by rw [C.caps]; exact h.2⟩

/-- **The dispatcher's premises carry from the decode state to the perform state.** -/
theorem VsArchInvOk.carry {t : ObjRef} (C : Carry t σ σp) (hcd : σp.curDomain = σ.curDomain) {inv : ArchInvocation}
    (h : VsArchInvOk aag σ inv) : VsArchInvOk aag σp inv := by
  cases inv with
  | invokePage i =>
    cases i with
    | pageMap cap ctSlot ent => obtain ⟨pte, slot, level⟩ := ent; exact MapInvOk.carry C h
    | pageUnmap cap ctSlot => exact UnmapInvOk.carry C h
    | pageGetAddr ptr => trivial
    | pageFlush .. => trivial
  | invokePageTable i =>
    cases i with
    | pageTableMap cap ctSlot pte slot level => exact MapInvOk.carry C h
    | pageTableUnmap cap ctSlot => exact ⟨UnmapInvOk.carry C h.1, h.2⟩
  | invokeASIDControl i =>
    cases i with
    | makePool frame slot parent base =>
      obtain ⟨hg, hreg, hpar, hsl, hdom, hpol, hrange⟩ := h
      exact ⟨hg, hreg, hpar, hsl, by rw [hcd]; exact hdom, hpol, hrange⟩
  | invokeASIDPool i =>
    cases i with
    | assign asid poolPtr ctSlot =>
      obtain ⟨acap, ho, hs, hpc, hpol, hm⟩ := h
      exact ⟨acap, ho, by rw [C.caps]; exact hs, hpc, hpol.carry_arch C, hm.of_keep (vsKeep_of_carry C)⟩
  | _ => trivial

end

end Fl4ProofsA64.P4
