/-
P3x (aarch64, a64p8 W4-p3x V1): **non-vacuity of `NoExtObjects ∧ NoExtCaps`** — it holds at `w1`'s abstract state
(`w1SA`, the root task's boot world; the rich world `w1r` is *not* extension-free: it holds two VCPU objects and a
`TS_RUNNING_VM` thread). `w1_NE`: every object of `w1SA`'s heap is extension-free (the root CNode's caps are
`absCapA` of caps that are neither Stage-2, HighVSpace, VCPU nor Stage-2-frame caps: `NoExtCapB`; the root TCB's
caps and links; the idle TCBs; the SCs; the page tables, ASID pool and frame), and no VCPU is current;
`w1_noExt` states it as `NoExtObjects ∧ NoExtCaps`. Premise: [P] `BootLayA ib nc` (the boot layout, as every `w1`
fact). New module.
-/
import Fl4ProofsA64.P3.JEntW1A
import Fl4ProofsA64.P3.ExtPresTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P3.Sched

noncomputable section

/-- A cap that `absCapA` maps to no extension cap. -/
abbrev NoExtCapB (c : capability.Cap) : Prop :=
  (∀ p l mp asid va, c ≠ .Ept p l mp asid va) ∧ (∀ p mp asid, c ≠ .HighVSpace p mp asid) ∧ (∀ p, c ≠ .Vcpu p) ∧
    ∀ p sz r dev m e asid va, c = .Frame p sz r dev m e asid va → e = false

macro "noextB" : tactic => `(tactic| (refine ⟨fun _ _ _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ h => ?_, fun _ _ _ _ _ _ _ _ h => ?_⟩ <;> (cases h <;> rfl)))

theorem capOf_noExtB (nc i : Nat) : NoExtCapB (capOf nc i) := by
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; interval_cases i <;> noextB
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; noextB
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> noextB
  · rw [tailC_big (by omega)]; noextB

theorem absCapA_noExt {c : capability.Cap} (h : NoExtCapB c) : ¬ Fl4SpecA64.IsExtCap (absCapA c) := by
  cases c with
  | Frame p sz r dev m e asid va =>
    have := h.2.2.2 p sz r dev m e asid va rfl
    subst this
    intro hh; exact hh
  | Ept p l mp asid va => exact absurd rfl (h.1 p l mp asid va)
  | HighVSpace p mp asid => exact absurd rfl (h.2.1 p mp asid)
  | Vcpu p => exact absurd rfl (h.2.2.1 p)
  | _ => intro hh; exact hh

theorem tcbMap_mem {x : Fl4SpecA64.Tcb} {i : Fl4SpecA64.CnodeIndex} {c : Fl4SpecA64.Cap}
    (h : Fl4SpecA64.tcbCnodeMap x i = some c) :
    c = x.tcbCtable ∨ c = x.tcbVtable ∨ c = x.tcbIpcframe ∨ c = x.tcbFaultHandler ∨ c = x.tcbTimeoutHandler ∨
      c = x.tcbExt.tcbStage2 ∨ c = x.tcbExt.tcbHighVSpace := by
  unfold Fl4SpecA64.tcbCnodeMap at h
  simp only [Function.update_apply] at h
  split_ifs at h <;> first | (cases h; simp) | cases h

/-- A TCB whose caps are not extension caps, without VCPU link, run link or `runningVM`, is extension-free. -/
theorem tcb_ok_of {x : Fl4SpecA64.Tcb} (h1 : ¬ Fl4SpecA64.IsExtCap x.tcbCtable) (h2 : ¬ Fl4SpecA64.IsExtCap x.tcbVtable)
    (h3 : ¬ Fl4SpecA64.IsExtCap x.tcbIpcframe) (h4 : ¬ Fl4SpecA64.IsExtCap x.tcbFaultHandler)
    (h5 : ¬ Fl4SpecA64.IsExtCap x.tcbTimeoutHandler) (h6 : ¬ Fl4SpecA64.IsExtCap x.tcbExt.tcbStage2)
    (h7 : ¬ Fl4SpecA64.IsExtCap x.tcbExt.tcbHighVSpace) (hv : x.tcbArch.tcbVcpu = none)
    (hr : x.tcbExt.tcbRunVcpu = none) (hs : x.tcbState ≠ .ext .runningVM) : ObjOk (.tcb x) := by
  refine ⟨fun c hc => ?_, fun o e => (by cases e), fun v e => (by cases e), fun t e => ?_⟩
  · obtain ⟨i, hi⟩ := hc
    rcases tcbMap_mem (show Fl4SpecA64.tcbCnodeMap x i = some c from hi) with e | e | e | e | e | e | e <;>
      (subst e; assumption)
  · have e' := Fl4SpecA64.KernelObject.tcb.inj e
    subst e'; exact ⟨hv, hr, hs⟩

set_option maxHeartbeats 1000000 in
theorem w1_NE {kb ib now mt sl : U64} {nc : Nat} (hL : BootLayA ib nc) : NE (w1SA kb ib nc now mt sl) := by
  refine ⟨fun p ko h => ?_, rfl⟩
  have hc := w1KA_cases hL (show w1KA kb ib nc now mt sl p = some ko from h)
  rcases hc with rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | ⟨_, hh⟩
  · refine ⟨fun c hc => ?_, fun o e => (by cases e), fun v e => (by cases e), fun t e => (by cases e)⟩
    obtain ⟨i, hi⟩ := hc
    have hi' : rootCsA nc i = some c := hi
    unfold rootCsA at hi'
    split at hi'
    · cases hi'; exact absCapA_noExt (capOf_noExtB nc _)
    · cases hi'
  · have h0 : NoExtCapB (rtCapA 0) := by unfold rtCapA; rw [if_pos rfl]; noextB
    have h1 : NoExtCapB (rtCapA 1) := by unfold rtCapA; rw [if_neg (by decide), if_pos rfl]; noextB
    have h2 : NoExtCapB (rtCapA 2) := by
      unfold rtCapA; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]; noextB
    exact tcb_ok_of (absCapA_noExt h0) (absCapA_noExt h1) (absCapA_noExt h2) (fun h => h) (fun h => h)
      (fun h => h) (fun h => h) rfl rfl (by intro h; cases h)
  · exact simple_ok (Or.inl ⟨_, _, rfl⟩)
  · exact archObj_ok (fun _ h => by cases h) (fun _ h => by cases h)
  · exact archObj_ok (fun _ h => by cases h) (fun _ h => by cases h)
  · exact archObj_ok (fun _ h => by cases h) (fun _ h => by cases h)
  · rcases hh with ⟨c, hc, -, sc, rfl⟩ | ⟨t, rfl⟩ | rfl
    · exact tcb_ok_of (fun h => h) (fun h => h) (fun h => h) (fun h => h) (fun h => h) (fun h => h)
        (fun h => h) rfl rfl (by intro h; cases h)
    · exact simple_ok (Or.inl ⟨_, _, rfl⟩)
    · refine ⟨fun c hc => ?_, fun o e => (by cases e), fun v e => (by cases e), fun t e => (by cases e)⟩
      obtain ⟨i, hi⟩ := hc
      have hi' : Fl4SpecA64.emptyCnode 0 i = some c := hi
      unfold Fl4SpecA64.emptyCnode at hi'
      split at hi'
      · cases hi'; exact fun h => h
      · cases hi'

/-- **`NoExtObjects ∧ NoExtCaps` is inhabited**: it holds at `w1`'s abstract state. -/
theorem w1_noExt {kb ib now mt sl : U64} {nc : Nat} (hL : BootLayA ib nc) :
    Fl4SpecA64.NoExtObjects (w1SA kb ib nc now mt sl) ∧ Fl4SpecA64.NoExtCaps (w1SA kb ib nc now mt sl) :=
  (NE_iff _).2 (w1_NE hL)

end

end Fl4ProofsA64.P3
