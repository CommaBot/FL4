/-
P4 (DESIGN.md §9), confidentiality **C5 Slice B2, `handleYield` and `preemptionPath`** at `Z = DetExt`, on `ConfBudget`.

`handleYield` charges the rest of the head refill (`chargeBudget head.rAmount false`) and then writes `scConsumed` from the values read **before** the charge
(the spec's quirk, mirrored). `preemptionPath` is the preemption branch of the kernel entry: `checkBudget` (schedulable current thread), or `chargeBudget` /
a zero `consumedTime` (otherwise), then `maybeHandleInterrupt true`.

Premises are those of `ConfBudget` (single-state), plus, for `preemptionPath`, `MhiPre` [S] (the premises of `maybeHandleInterrupt_rr` after the prefix; per run, over its
outcomes). `ReadySuffPre` stays [S] until `ConfRelQueue` is merged.
-/
import Fl4ProofsA64.P4.ConfBudget

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **`handleYield` respects the equivalence.** `hy'` (single-state, over the head refill): the charge of `head.rAmount` leaves a ready, sufficient context. -/
theorem handleYield_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOk aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hY : ∀ hd, (hd, s) ∈ ((getRefillHead s.curSc : SMonad DetExt Refill) s).1 →
      ∀ u ∈ ((chargeMid hd.rAmount : SMonad DetExt Unit) s).1, ReadySuffPre u.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((handleYield : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((handleYield : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have hcs : s.curSc = t.curSc := hI.curSc (Or.inl hp)
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_eq_of_obs hI hA (Or.inl hp)
  unfold handleYield at hx hy
  refine Agree.rrb (P := RRP aag l) (Agree.gets hcs) ?_ x hx y hy
  intro a ha ha' x hx y hy
  obtain rfl : a = s.curSc := (Prod.mk.inj (show (a, s) = (s.curSc, s) from ha)).1
  refine Agree.rrb (P := RRP aag l) (Agree.getSchedContext hkp) ?_ x hx y hy
  intro sc hsc hsc' x hx y hy
  refine Agree.rrb (P := RRP aag l) (Agree.gets hI.consumedTime) ?_ x hx y hy
  intro cons hc hc' x hx y hy
  refine Agree.rrb (P := RRP aag l) (Agree.getsThe (f := readRefillHead s.curSc) (readRefillHead_congr hkp)) ?_ x hx y hy
  intro hd hh hh' x hx y hy
  obtain ⟨w, hw, hx2⟩ := bind_mem hx
  obtain ⟨w', hw', hy2⟩ := bind_mem hy
  obtain ⟨hI1, hA1⟩ := chargeBudget_rr aag l hI hA hd.rAmount false hp hct hSc hxt hctsc hsw hscr
    (fun u hu => ⟨fun h => absurd h (by simp), hY hd hh u hu⟩) hw hw'
  obtain ⟨c1, n1, hk1, ex⟩ := updateSchedContext_mem hx2
  obtain ⟨c2, n2, hk2, ey⟩ := updateSchedContext_mem hy2
  have hk := kheap_eq_of_obs hI1 hA1 (Or.inl hp)
  obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj (hk1.symm.trans (hk.trans hk2)))
  rw [ex, ey]
  exact ⟨hI1.write_same _ (fun _ h => KernelObject.noConfusion h), hA1.write_same _ (fun _ h => KernelObject.noConfusion h)⟩

end

end Fl4ProofsA64.P4
