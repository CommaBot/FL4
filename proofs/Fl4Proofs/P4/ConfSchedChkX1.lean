/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1: `rescheduleRequired` in lockstep, readable candidate**.
**[S] `SwOkX aag σ`**: a pending `switchThread p` targets a readable thread; `hsc`: that thread's context is readable
(single-state, from `PasRefined`). Port of the A64 `rescheduleRequired_rr` (`ConfInvSwOk`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedRelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **[S]**: a pending switch targets a readable thread. -/
def SwOkX (aag : PASX L) (σ : State DetExt) : Prop := ∀ p, σ.schedulerAction = .switchThread p → aag.canRead p

theorem optMap_congrX {α β γ : Type} {f f' : α → Option β} {g g' : β → Option γ} {x : α} (h : f x = f' x)
    (hg : ∀ y, f x = some y → g y = g' y) : optMap f g x = optMap f' g' x := by
  unfold optMap
  rw [← h]
  cases hf : f x with
  | none => rfl
  | some y => exact hg y hf

/-- A readable thread with a readable context is schedulable in both runs or in neither. -/
theorem schedulable_agreeX {aag : PASX L} {s t : State DetExt} (hI : ReadsEquivX aag s t) {p : ObjRef} (hp : aag.canRead p)
    (hsc : ∀ x sc, s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc) :
    schedulable p s = schedulable p t := by
  have hkh : ∀ q, aag.canRead q → s.kheap q = t.kheap q := fun q hq => (hI.states _ hq).kheap q rfl
  have hm : p ∈ s.releaseQueue ↔ p ∈ t.releaseQueue := by
    have key : ∀ m : List ObjRef, p ∈ m ↔ p ∈ m.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) :=
      fun m => ⟨fun h => List.mem_filter.mpr ⟨h, decide_eq_true hp⟩, fun h => (List.mem_filter.mp h).1⟩
    rw [key s.releaseQueue, key t.releaseQueue, hI.releaseQueue]
  have hst : optMapSome (tcbsOf s) Tcb.tcbState p = optMapSome (tcbsOf t) Tcb.tcbState p := by
    simp only [optMapSome, optMap, tcbsOfKh, hkh p hp]
  have h1 : optMap (tcbsOf s) Tcb.tcbSchedContext p = optMap (tcbsOf t) Tcb.tcbSchedContext p := by
    simp only [optMap, tcbsOfKh, hkh p hp]
  have h2 : optMap (optMap (tcbsOf s) Tcb.tcbSchedContext) (scsOf s) p
      = optMap (optMap (tcbsOf t) Tcb.tcbSchedContext) (scsOf t) p := by
    refine optMap_congrX h1 (fun sc h => ?_)
    have hr : aag.canRead sc := by
      cases hk : s.kheap p with
      | none => simp [optMap, tcbsOfKh, hk] at h
      | some ko =>
        cases ko with
        | tcb x => exact hsc x sc hk (by simpa [optMap, tcbsOfKh, Fl4Spec.tcbOf, hk] using h)
        | _ => simp [optMap, tcbsOfKh, Fl4Spec.tcbOf, hk] at h
    simp only [scsOfKh, optMap, hkh sc hr]
  unfold schedulable
  refine decide_eq_decide.mpr (and_congr ?_ (and_congr ?_ (not_congr hm)))
  · unfold optPred; rw [hst]
  · unfold optPred; rw [h2]

/-- A schedulable switch candidate is enqueued (`resched_out` alone does not exclude the arm without the enqueue). -/
theorem resched_enq {σ : State DetExt} {p : ObjRef} (hact : σ.schedulerAction = .switchThread p) (hs : schedulable p σ = true)
    {x : Unit × State DetExt} (hx : x ∈ ((rescheduleRequired : SMonad DetExt Unit) σ).1) :
    ∃ y, σ.kheap p = some (.tcb y) ∧ x.2 = schedUpd (rqMap σ y.tcbDomain y.tcbPriority (tcbSchedEnqueue p)) .chooseNewThread := by
  unfold rescheduleRequired at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.schedulerAction, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  rw [hact] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (schedulable p σ, σ) := hy2
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have ex : x = ((), schedUpd y3.2 .chooseNewThread) := h3
  rcases when_memS hy3 with ⟨-, h4⟩ | ⟨hc, -⟩
  · obtain ⟨a1, ha1, h5⟩ := bind_mem h4
    obtain ⟨xs, hks, ea1⟩ := threadGet_memZ ha1
    obtain ⟨a2, ha2, h6⟩ := bind_mem h5
    obtain ⟨-, hsc2⟩ := assertOpt_memZ ha2
    rw [ea1] at hsc2
    dsimp only at hsc2
    obtain ⟨a3, ha3, h7⟩ := bind_mem h6
    obtain ⟨-, hs3⟩ := getsThe_mem' ha3
    obtain ⟨a4, ha4, h8⟩ := bind_mem h7
    obtain ⟨-, hs4⟩ := getsThe_mem' ha4
    obtain ⟨a5, ha5, h9⟩ := bind_mem h8
    have e5 : a5 = ((), a4.2) := ha5.2
    have sa : a5.2 = σ := by rw [e5]; exact hs4.trans (hs3.trans hsc2)
    rw [sa, tcbSchedAction_eqZ _ hks] at h9
    exact ⟨xs, hks, by rw [ex, Set.mem_singleton_iff.mp h9]⟩
  · exact absurd hs hc

/-- **`rescheduleRequired` in lockstep**: both runs choose a new thread, after the same enqueue (or none). -/
theorem rescheduleRequired_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : SwOkX aag s)
    (hsc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    {x y : Unit × State DetExt} (hx : x ∈ ((rescheduleRequired : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((rescheduleRequired : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.kheap = s.kheap ∧ y.2.kheap = t.kheap ∧
      x.2.schedulerAction = .chooseNewThread ∧ y.2.schedulerAction = .chooseNewThread := by
  have done : ∀ s' t' : State DetExt, SchedEqX aag s' t' → AffectsEquivX aag l s' t' → s'.curThread = t'.curThread →
      s'.kheap = s.kheap → t'.kheap = t.kheap → x.2 = schedUpd s' .chooseNewThread → y.2 = schedUpd t' .chooseNewThread →
      ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.kheap = s.kheap ∧ y.2.kheap = t.kheap ∧
        x.2.schedulerAction = .chooseNewThread ∧ y.2.schedulerAction = .chooseNewThread := by
    intro s' t' hS hA' hct hk hk' ex ey
    rw [ex, ey]
    refine ⟨SchedEqX.reads ?_ hct rfl, ?_, hk, hk', rfl, rfl⟩
    · exact hS.actUpd .chooseNewThread .chooseNewThread s'.reprogramTimer t'.reprogramTimer
    · exact hA'.actUpd .chooseNewThread .chooseNewThread s'.reprogramTimer t'.reprogramTimer
  by_cases hsw : ∃ p, s.schedulerAction = .switchThread p ∧ schedulable p s = true
  · obtain ⟨p, hact, hsch⟩ := hsw
    have hp : aag.canRead p := hs p hact
    have hsch' : schedulable p t = true :=
      (schedulable_agreeX hI hp (fun xt sc hk hc => hsc p xt sc hact hk hc)).symm.trans hsch
    obtain ⟨xs, hks, ex⟩ := resched_enq hact hsch hx
    obtain ⟨xt, hkt, ey⟩ := resched_enq (hI.schedulerAction.symm.trans hact) hsch' hy
    have hkh : s.kheap p = t.kheap p := (hI.states _ hp).kheap p rfl
    rw [hks, hkt] at hkh
    cases KernelObject.tcb.inj (Option.some.inj hkh)
    obtain ⟨hS, hA'⟩ := rqMap_equiv hI.sched hA xs.tcbDomain xs.tcbPriority (tcbSchedEnqueue p)
    exact done _ _ hS hA' hI.curThread rfl rfl ex ey
  · have ex : x.2 = schedUpd s .chooseNewThread := by
      rcases resched_out hx with e | ⟨p, _, ha, hc, -, -⟩
      · exact e
      · exact absurd ⟨p, ha, hc⟩ hsw
    have ey : y.2 = schedUpd t .chooseNewThread := by
      rcases resched_out hy with e | ⟨p, _, ha, hc, -, -⟩
      · exact e
      · have ha' : s.schedulerAction = .switchThread p := hI.schedulerAction.trans ha
        have hp : aag.canRead p := hs p ha'
        exact absurd ⟨p, ha', (schedulable_agreeX hI hp (fun xt sc hk h => hsc p xt sc ha' hk h)).trans hc⟩ hsw
    exact done s t hI.sched hA hI.curThread rfl rfl ex ey

end

end Fl4Proofs.P4
