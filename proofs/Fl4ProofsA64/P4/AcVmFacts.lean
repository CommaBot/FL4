/-
P4 (DESIGN.md §9), S4 (VmFacts line), AArch64: **`VmFacts`**, the heap facts of the VCPU finish that replace the former
global `Inv0` (`no thread runs a VCPU`, false in FL4: `runnable runningVM = true`). The four facts, each stable under the
writes of the signal / wake / activate stretch: every bound notification's thread points back (`BoundSym`), a thread's run
VCPU is a VCPU object, no frame cap wraps (`FrameNoWrapA`), and `numListRegs ≤ 2^64` (read-only constant). One preservation
rule for a one-object write (`VmFacts.of_update`, with `VmCompat`: a TCB keeps its bound notification and run VCPU, a
notification its bound thread, a VCPU stays a VCPU, any other object stays an "other"), one for `FrameC`, one for equal
heaps. No premises.
-/
import Fl4ProofsA64.P4.AcInvFrA
import Fl4ProofsA64.P4.AcFC

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

/-- Global bound-notification symmetry: a notification's bound thread's TCB points back at it. -/
def BoundSym (σ : State Z) : Prop :=
  ∀ n x t tc, σ.kheap n = some (.notification x) → x.ntfnBoundTcb = some t →
    σ.kheap t = some (.tcb tc) → tc.tcbBoundNotification = some n

/-- **The VCPU-finish heap facts.** -/
structure VmFacts (σ : State Z) : Prop where
  lr : σ.archState.armGicvcpuNumlistregs ≤ 2 ^ 64
  bound : BoundSym σ
  /-- the other direction (`VmBase.bound`): a TCB's bound notification names its thread back -/
  boundN : ∀ p t n y, σ.kheap p = some (.tcb t) → t.tcbBoundNotification = some n →
    σ.kheap n = some (.notification y) → y.ntfnBoundTcb ≠ none
  runVcpu : ∀ t tc vc, σ.kheap t = some (.tcb tc) → tc.tcbExt.tcbRunVcpu = some vc →
    ∃ v, σ.kheap vc = some (.archObj (.vcpu v))
  frame : FrameNoWrapA σ

/-- What a one-object write must keep of the object it replaces. -/
structure VmCompat (old new : KernelObject) : Prop where
  tcb : ∀ b, new = .tcb b → ∃ a, old = .tcb a ∧ b.tcbBoundNotification = a.tcbBoundNotification ∧
    b.tcbExt.tcbRunVcpu = a.tcbExt.tcbRunVcpu
  ntfn : ∀ b, new = .notification b → ∃ a, old = .notification a ∧ b.ntfnBoundTcb = a.ntfnBoundTcb
  vcpu : ∀ v, old = .archObj (.vcpu v) → ∃ v', new = .archObj (.vcpu v')
  holder : ∀ r cs, new = .cnode r cs → old = new

theorem VmCompat.ofTcb {a b : Tcb} (hb : b.tcbBoundNotification = a.tcbBoundNotification)
    (hr : b.tcbExt.tcbRunVcpu = a.tcbExt.tcbRunVcpu) : VmCompat (.tcb a) (.tcb b) where
  tcb c h := by cases h; exact ⟨a, rfl, hb, hr⟩
  ntfn c h := by cases h
  vcpu v h := by cases h
  holder r cs h := by cases h

theorem VmCompat.ofNtfn {a b : Notification} (hb : b.ntfnBoundTcb = a.ntfnBoundTcb) :
    VmCompat (.notification a) (.notification b) where
  tcb c h := by cases h
  ntfn c h := by cases h; exact ⟨a, rfl, hb⟩
  vcpu v h := by cases h
  holder r cs h := by cases h

/-- Both objects are neither TCB, notification nor VCPU (and a new CNode is the old one). -/
theorem VmCompat.ofOther {o n : KernelObject} (ht : ∀ a, o ≠ .tcb a) (hn : ∀ a, o ≠ .notification a)
    (hv : ∀ v, o ≠ .archObj (.vcpu v)) (ht' : ∀ a, n ≠ .tcb a) (hn' : ∀ a, n ≠ .notification a)
    (hc : ∀ r cs, n = .cnode r cs → o = n) : VmCompat o n where
  tcb b h := absurd h (ht' b)
  ntfn b h := absurd h (hn' b)
  vcpu v h := absurd h (hv v)
  holder := hc

theorem VmFacts.of_update {σ σ' : State Z} (h : VmFacts σ) {d : ObjRef} {old new : KernelObject}
    (hold : σ.kheap d = some old) (hk : σ'.kheap = Function.update σ.kheap d (some new))
    (hc : VmCompat old new) (hcap : capOf new = capOf old)
    (hl : σ'.archState.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs) : VmFacts σ' := by
  have backT : ∀ t tc', σ'.kheap t = some (.tcb tc') → ∃ tc, σ.kheap t = some (.tcb tc) ∧
      tc'.tcbBoundNotification = tc.tcbBoundNotification ∧ tc'.tcbExt.tcbRunVcpu = tc.tcbExt.tcbRunVcpu := by
    intro t tc' ht
    rw [hk] at ht
    by_cases hx : t = d
    · subst hx
      rw [Function.update_self] at ht
      obtain ⟨a, ha, h1, h2⟩ := hc.tcb tc' (Option.some.inj ht)
      exact ⟨a, by rw [hold, ha], h1, h2⟩
    · rw [Function.update_of_ne hx] at ht; exact ⟨tc', ht, rfl, rfl⟩
  have backN : ∀ n x', σ'.kheap n = some (.notification x') → ∃ x, σ.kheap n = some (.notification x) ∧
      x'.ntfnBoundTcb = x.ntfnBoundTcb := by
    intro n x' ht
    rw [hk] at ht
    by_cases hx : n = d
    · subst hx
      rw [Function.update_self] at ht
      obtain ⟨a, ha, h1⟩ := hc.ntfn x' (Option.some.inj ht)
      exact ⟨a, by rw [hold, ha], h1⟩
    · rw [Function.update_of_ne hx] at ht; exact ⟨x', ht, rfl⟩
  have fwdV : ∀ vc v, σ.kheap vc = some (.archObj (.vcpu v)) → ∃ v', σ'.kheap vc = some (.archObj (.vcpu v')) := by
    intro vc v hv
    rw [hk]
    by_cases hx : vc = d
    · subst hx
      obtain ⟨v', e⟩ := hc.vcpu v (Option.some.inj (hold.symm.trans hv))
      exact ⟨v', by rw [Function.update_self, e]⟩
    · exact ⟨v, by rw [Function.update_of_ne hx]; exact hv⟩
  have caps : ∀ sl, capsOfState σ' sl = capsOfState σ sl := by
    intro sl
    unfold capsOfState
    rw [hk]
    by_cases hx : sl.1 = d
    · rw [hx, Function.update_self, hold]; simp only [hcap]
    · rw [Function.update_of_ne hx]
  have holder : ∀ p, HolderOkA σ' p → HolderOkA σ p := by
    rintro p (⟨t, ht⟩ | ⟨r, cs, ht, hw⟩)
    · obtain ⟨tc, htc, -⟩ := backT p t ht; exact Or.inl ⟨tc, htc⟩
    · refine Or.inr ⟨r, cs, ?_, hw⟩
      rw [hk] at ht
      by_cases hx : p = d
      · subst hx
        rw [Function.update_self] at ht
        have e := hc.holder r cs (Option.some.inj ht)
        rw [hold, e, Option.some.inj ht]
      · rw [Function.update_of_ne hx] at ht; exact ht
  refine { lr := hl ▸ h.lr, bound := ?_, boundN := ?_, runVcpu := ?_, frame := ?_ }
  · intro n x t tc hn hb ht
    obtain ⟨x0, hn0, e⟩ := backN n x hn
    obtain ⟨tc0, ht0, e1, -⟩ := backT t tc ht
    rw [e1]; exact h.bound n x0 t tc0 hn0 (e ▸ hb) ht0
  · intro p t n y hp hb hn
    obtain ⟨y0, hn0, e⟩ := backN n y hn
    obtain ⟨t0, hp0, e1, -⟩ := backT p t hp
    rw [e]; exact h.boundN p t0 n y0 hp0 (e1 ▸ hb) hn0
  · intro t tc vc ht hr
    obtain ⟨tc0, ht0, -, e2⟩ := backT t tc ht
    obtain ⟨v, hv⟩ := h.runVcpu t tc0 vc ht0 (e2 ▸ hr)
    exact fwdV vc v hv
  · intro sl p R sz dev md hh hcp
    rw [caps] at hcp
    exact h.frame sl p R sz dev md (holder _ hh) hcp

end

end Fl4ProofsA64.P4
