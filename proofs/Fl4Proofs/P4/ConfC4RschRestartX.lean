/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, `RschPre` through `restart`** (the fact X-C3 lacked for `copyRegisters` with
`resumeTarget`).

`possibleSwitchTo h` of a readable thread whose context is readable keeps `RschPre` (`xc4r_psw`: a new `switchThread` candidate is `h`,
or the action becomes `chooseNewThread`). `restart t` keeps `RschPre` (`xc4r_restart`): it does nothing for a runnable or idle thread,
else its writes keep every context pointer (`XtrsKeep`) and end in `possibleSwitchTo t`. Premises, all [S]: those of `restart_rr`
(`RestPreX`) and `RschPre` at entry. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvTcbSuspResX
import Fl4Proofs.P4.ConfInvTcbCopyX
import Fl4Proofs.P4.ConfSchedOpsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xc4r_psw {aag : PASX L} {ρ : State DetExt} {h : ObjRef} {xs : Tcb} (hp : aag.canRead h) (hk : ρ.kheap h = some (.tcb xs))
    (hsc : ∀ sc, xs.tcbSchedContext = some sc → aag.canRead sc) (rs : RschPre aag ρ) {r : Unit × State DetExt}
    (hr : r ∈ ((possibleSwitchTo h : SMonad DetExt Unit) ρ).1) : RschPre aag r.2 := by
  by_cases hc : xs.tcbSchedContext ≠ none ∧ h ∉ ρ.releaseQueue
  swap
  · rw [psw_noop hk hc hr]; exact rs
  have chosen : ∀ σ : State DetExt, σ.schedulerAction = .chooseNewThread → RschPre aag σ := fun σ e =>
    ⟨fun p e' => (by rw [e] at e'; cases e'), fun p y sc e' _ _ => (by rw [e] at e'; cases e')⟩
  rcases psw_cases hk hc.1 hc.2 hr with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, y, hy, e⟩
  · rw [e]; exact ⟨fun p e' => rs.sw p e', fun p y sc e' hy hs => rs.sc p y sc e' hy hs⟩
  · rw [e]
    refine ⟨fun p e' => ?_, fun p y sc e' hy hs => ?_⟩
    · have e'' : SchedulerAction.switchThread h = .switchThread p := e'
      injection e'' with e3; rw [← e3]; exact hp
    · have e'' : SchedulerAction.switchThread h = .switchThread p := e'
      injection e'' with e3; subst e3
      have hy' : ρ.kheap h = some (.tcb y) := hy
      obtain rfl : y = xs := KernelObject.tcb.inj (Option.some.inj (hy'.symm.trans hk))
      exact hsc sc hs
  · rw [e]
    refine chosen _ ?_
    rcases resched_out hy with e1 | ⟨q, z, -, -, -, e1⟩ <;> rw [e1] <;> rfl

/-- **`restart` keeps `RschPre`.** -/
theorem xc4r_restart {aag : PASX L} {t : ObjRef} (ht : aag.canRead t) {s : State DetExt} (rs0 : RschPre aag s) (h : RestPreX aag t s)
    {a : Unit × State DetExt} (ha : a ∈ ((restart t : SMonad DetExt Unit) s).1) : RschPre aag a.2 := by
  obtain ⟨x, hk, hb0⟩ := h
  unfold restart at ha
  rw [nd_bind_one (getThreadState_eq hk),
    nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext t s = ({(x.tcbSchedContext, s)}, False) from threadGet_eq _ hk)] at ha
  unfold NonDet.when at ha
  by_cases hc : ¬runnable x.tcbState ∧ ¬idle x.tcbState
  swap
  · rw [if_neg hc] at ha
    rw [Set.mem_singleton_iff.mp ha]
    exact rs0
  rw [if_pos hc] at ha
  obtain ⟨cx, rs, ok⟩ := hb0 hc
  obtain ⟨c, hcm, ha1⟩ := bind_mem ha
  have keep := xtrs_cancel_keep cx hk hcm
  obtain ⟨⟨z, kz, -⟩, -⟩ := xsp_survive cx hk hcm
  have zsc : z.tcbSchedContext = x.tcbSchedContext := by
    obtain ⟨z0, h0, e0⟩ := keep.tcb t z kz
    rw [hk] at h0
    rw [← e0, KernelObject.tcb.inj (Option.some.inj h0)]
  have post : ∀ p, x.tcbSchedContext = some p → XtrsScOk t p c.2 := fun p e => by
    obtain ⟨-, c0, n, hsc, hsp, hct, hne, hr1, hr2⟩ := ok p e
    obtain ⟨rs', hr⟩ := keep.sc p c0 n hsc
    exact ⟨_, n, hr, hsp, hct, hne, by rw [keep.time]; exact hr1, hr2⟩
  rw [xtrs_tail_run kz post] at ha1
  set z' : Tcb := { z with tcbState := ThreadState.restart } with hz'
  have kk : (xtrs_st c.2 t z).kheap t = some (.tcb z') := by
    rw [xtrs_st, stsAct_kheap]; exact Function.update_self ..
  have keepT : XtrsKeep s (xtrs_st c.2 t z) := by
    have w2 := keep.updTcb (z := z') kz rfl
    unfold xtrs_st stsAct
    split_ifs
    · exact { tcb := w2.tcb, sc := w2.sc, time := w2.time, act := Or.inr rfl }
    · exact w2
  have rsT : RschPre aag (xtrs_st c.2 t z) := xtc_rsch rs0 keepT.act keepT.tcb
  unfold testPossibleSwitchTo at ha1
  rw [nd_gets_bind] at ha1
  unfold NonDet.when at ha1
  by_cases hS : schedulable t (xtrs_st c.2 t z) = true
  · rw [if_pos hS] at ha1
    exact xc4r_psw ht kk (fun p e => (ok p (zsc.symm.trans e)).1) rsT ha1
  · rw [if_neg hS] at ha1
    rw [Set.mem_singleton_iff.mp ha1]
    exact rsT

end

end Fl4Proofs.P4
