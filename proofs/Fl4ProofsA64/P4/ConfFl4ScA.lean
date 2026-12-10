/-
P4 (DESIGN.md §9), AArch64 confidentiality **W11-S5, stage S2a (third part): `fl4ScAndTimer` in two runs** (prefix `cfc_`).
* `cfc_sw_sub`: from a state whose current scheduling context is a context object, every outcome of `fl4SwitchSchedContext` is an outcome
  of l4v's `switchSchedContext` (FL4 drops the read of the current context, and its `commit_time` is l4v's under `hlimit`, `hmin`), so
  `sw_rr` applies.
* `fl4SetNextInterrupt_mr`, `cfc_tail_self`: the reprogram tail changes only the machine state rest and the flag, which no equivalence compares
  (`MR`, as `setNextInterrupt_mr`; the deadline and the timer view are arguments of `setDeadline` only).
* `cfc_scAndTimer_rr`: `scAndTimer_rr` for `fl4ScAndTimer timer`, any `timer` view.
Named premises: [S] `hlimit`, `hmin` (the constants agree: `Ext/SchedBudget`), the current context of each run is a context object; those of
`scAndTimer_rr`. No [J]/[P]/[W]. New module.
-/
import Fl4ProofsA64.P4.ConfFl4SelB

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem cfc_sw_sub (hl : fl4MaxReleaseTime = MAX_RELEASE_TIME) (hm : fl4MinBudget = MIN_BUDGET) {σ : State DetExt}
    (hsx : ∃ sc n, σ.kheap σ.curSc = some (.schedContext sc n)) {x : Unit × State DetExt}
    (hx : x ∈ ((fl4SwitchSchedContext : SMonad DetExt Unit) σ).1) : x ∈ ((switchSchedContext : SMonad DetExt Unit) σ).1 := by
  obtain ⟨sc, n, hk⟩ := hsx
  unfold fl4SwitchSchedContext at hx
  rw [fl4CommitTime_eq_l4v hl hm] at hx
  unfold switchSchedContext
  obtain ⟨y0, hy0, h0⟩ := bind_mem hx
  have e0 : y0 = (σ, σ) := hy0
  subst e0
  dsimp only at h0
  obtain ⟨y1, hy1, h1⟩ := bind_mem h0
  obtain ⟨u, hu, hu2⟩ := bind_mem hy1
  refine ⟨(σ.curSc, σ), rfl, ?_⟩
  refine ⟨(σ.curThread, σ), rfl, ?_⟩
  refine ⟨u, hu, ?_⟩
  refine ⟨y1, hu2, ?_⟩
  have hs : y1.2 = σ := (Pres.assertOpt _ u.2 y1 hu2).trans (Pres.threadGet _ _ σ u hu)
  refine ⟨(sc, σ), by show (sc, σ) ∈ (getSchedContext σ.curSc y1.2).1; rw [hs, getSchedContext_eq' hk]; exact rfl, ?_⟩
  rw [hs] at h1
  exact h1

theorem MR.of_pres {α : Type} {m : SMonad DetExt α} (h : Pres m) : MR m := fun σ x hx => ⟨σ.machineState.machineStateRest, by rw [h σ x hx]⟩

theorem Pres.get' : Pres (NonDet.get : SMonad DetExt (State DetExt)) := fun σ x hx => by
  have e : x = (σ, σ) := hx
  rw [e]

theorem Pres.releaseDeadline (q : List ObjRef) : Pres (fl4ReleaseDeadline q : SMonad DetExt (Option Time)) := by
  unfold fl4ReleaseDeadline
  cases q.head? with
  | none => exact Pres.pure _
  | some t =>
    refine Pres.bind (Pres.bind (Pres.threadGet _ _) fun _ => Pres.assertOpt _) fun _ => Pres.bind (Pres.getsThe _) fun _ => Pres.pure _

theorem fl4SetNextInterrupt_mr (timer : State DetExt → Fl4TimerView) : MR (fl4SetNextInterrupt timer : SMonad DetExt Unit) := by
  unfold fl4SetNextInterrupt
  refine MR.bindP Pres.get' fun s => ?_
  refine MR.bindP (Pres.bind (Pres.threadGet _ _) fun _ => Pres.assertOpt _) fun sc => ?_
  refine MR.bindP (Pres.getsThe _) fun head => ?_
  refine MR.bindP (Pres.releaseDeadline _) fun release => ?_
  exact MR.ite (MR.of_pres (Pres.pure _)) (mr_setDeadline _)

/-- The end of `fl4ScAndTimer` changes only unobserved fields. -/
theorem cfc_tail_self (timer : State DetExt → Fl4TimerView) (aag : PASA L) (l : L) (ρ : State DetExt) {z : Unit × State DetExt}
    (hz : z ∈ (((NonDet.gets fun s : State DetExt => s.reprogramTimer) >>= fun reprogram =>
      NonDet.when reprogram (fl4SetNextInterrupt timer >>= fun _ => NonDet.modify fun s : State DetExt => { s with reprogramTimer := false }) :
      SMonad DetExt Unit) ρ).1) :
    SchedEq aag ρ z.2 ∧ AffectsEquiv aag l ρ z.2 ∧ z.2.curThread = ρ.curThread ∧ z.2.schedulerAction = ρ.schedulerAction := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hz
  have e1 : y1 = (ρ.reprogramTimer, ρ) := hy1
  rw [e1] at h1
  dsimp only at h1
  rcases when_memS h1 with ⟨hc, hb⟩ | ⟨hc, e⟩
  · obtain ⟨y2, hy2, h2⟩ := bind_mem hb
    obtain ⟨r, hr⟩ := fl4SetNextInterrupt_mr timer ρ y2 hy2
    have ez : z = ((), { y2.2 with reprogramTimer := false }) := h2
    rw [ez, hr]
    obtain ⟨a, b⟩ := self_updF aag l ρ false r
    exact ⟨a, b, rfl, rfl⟩
  · rw [e]
    exact ⟨SchedEq.refl _ _, AffectsEquiv.refl _ _ _, rfl, rfl⟩

/-- **`fl4ScAndTimer` in two runs** (premises as `scAndTimer_rr`, plus the [S] constants and the context objects). -/
theorem cfc_scAndTimer_rr (timer : State DetExt → Fl4TimerView) (hl : fl4MaxReleaseTime = MAX_RELEASE_TIME) (hm : fl4MinBudget = MIN_BUDGET)
    (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) {xs xt : Tcb} {scp scp' : ObjRef}
    (hks : s.kheap s.curThread = some (.tcb xs)) (hkt : t.kheap t.curThread = some (.tcb xt))
    (hps : xs.tcbSchedContext = some scp) (hpt : xt.tcbSchedContext = some scp')
    (hct : (s.curThread = t.curThread ∧ aag.canRead s.curThread ∧ aag.canRead scp) ∨
      (Silent aag l s.curThread ∧ Silent aag l t.curThread ∧ Silent aag l scp ∧ Silent aag l scp'))
    (hcl : (aag.canRead s.curSc ∧ s.curSc = t.curSc) ∨ (Silent aag l s.curSc ∧ Silent aag l t.curSc))
    (hflag : (s.reprogramTimer = true ∨ scp ≠ s.curSc) ↔ (t.reprogramTimer = true ∨ scp' ≠ t.curSc))
    (hsx : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)) (htx : ∃ sc n, t.kheap t.curSc = some (.schedContext sc n))
    {x y : Unit × State DetExt} (hx : x ∈ ((fl4ScAndTimer timer : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((fl4ScAndTimer timer : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.curThread = s.curThread ∧ y.2.curThread = t.curThread ∧
      x.2.schedulerAction = s.schedulerAction ∧ y.2.schedulerAction = t.schedulerAction := by
  unfold fl4ScAndTimer at hx hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨b, hb, g1⟩ := bind_mem hy
  obtain ⟨h5, h6, hc1, hc2, ha1, ha2⟩ := sw_rr aag l hS hA hks hkt hps hpt hct hcl hflag (cfc_sw_sub hl hm hsx ha) (cfc_sw_sub hl hm htx hb)
  obtain ⟨e1, f1, c1, s1⟩ := cfc_tail_self timer aag l a.2 h1
  obtain ⟨e2, f2, c2, s2⟩ := cfc_tail_self timer aag l b.2 g1
  exact ⟨(e1.symm.trans h5).trans e2, (f1.symm.trans h6).trans f2, by rw [c1, hc1], by rw [c2, hc2], by rw [s1, ha1], by rw [s2, ha2]⟩

end

end Fl4ProofsA64.P4
