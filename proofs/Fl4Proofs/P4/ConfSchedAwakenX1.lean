/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1, `awaken` part 1**: removal from the release queue (`relDeq`) against the
equivalences, and `possibleSwitchTo` in lockstep for a readable target. Port of the A64 `ConfRelease` and
`possibleSwitchTo_rr` (`ConfInvSwOk`). **[S] `SwOkX`**. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedChkX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem filter_dequeue_commX (P : ObjRef → Prop) (t : ObjRef) (m : List ObjRef) :
    (tcbSchedDequeue t m).filter (fun x => decide (P x)) = tcbSchedDequeue t (m.filter (fun x => decide (P x))) := by
  unfold tcbSchedDequeue
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro x _
  simp [Bool.and_comm]

theorem filter_dequeue_outX {P : ObjRef → Prop} {t : ObjRef} (h : ¬ P t) (m : List ObjRef) :
    m.filter (fun x => decide (P x)) = (tcbSchedDequeue t m).filter (fun x => decide (P x)) := by
  unfold tcbSchedDequeue
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hx : P x
  · have e : t ≠ x := fun e => h (e ▸ hx)
    simp [hx, e]
  · simp [hx]

omit [HasIoAbs L] in
/-- A change of the release queue and the timer flag; the restriction of the queue to `P` is what must agree. -/
theorem StatesEquivForX.rqueue {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) {q q' : List ObjRef}
    (hq : q.filter (fun x => decide (P x)) = q'.filter (fun x => decide (P x))) (b b' : Bool) :
    StatesEquivForX P Q R S T { s with releaseQueue := q, reprogramTimer := b }
      { t with releaseQueue := q', reprogramTimer := b' } :=
  { kheap := h.kheap, machine := h.machine, cdt := h.cdt, cdtList := h.cdtList, isOriginal := h.isOriginal,
    irqStates := h.irqStates, irqNode := h.irqNode, x64Irq := h.x64Irq, irqMasks := h.irqMasks, ioPorts := h.ioPorts,
    readyQueues := h.readyQueues, asids := h.asids, fpu := h.fpu, releaseQueue := hq }

/-- The same thread leaves the release queue in both runs. -/
theorem SchedEqX.relDeq {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) (x : ObjRef) (b b' : Bool) :
    SchedEqX aag (Fl4Proofs.P4.relDeq s x b) (Fl4Proofs.P4.relDeq t x b') := fun c a =>
  { h c a with
    states := fun d hd => StatesEquivForX.rqueue ((h c a).states d hd)
      ((filter_dequeue_commX _ x _).trans ((congrArg (tcbSchedDequeue x) ((h c a).states d hd).releaseQueue).trans
        (filter_dequeue_commX _ x _).symm)) b b'
    releaseQueue := (filter_dequeue_commX _ x _).trans ((congrArg (tcbSchedDequeue x) (h c a).releaseQueue).trans
      (filter_dequeue_commX _ x _).symm) }

theorem AffectsEquivX.relDeq {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (x : ObjRef)
    (b b' : Bool) : AffectsEquivX aag l (Fl4Proofs.P4.relDeq s x b) (Fl4Proofs.P4.relDeq t x b') := fun hc =>
  StatesEquivForX.rqueue (h hc)
    ((filter_dequeue_commX _ x _).trans ((congrArg (tcbSchedDequeue x) (h hc).releaseQueue).trans
      (filter_dequeue_commX _ x _).symm)) b b'

/-- A silent thread leaving the release queue, in one run only, is invisible. -/
theorem relDeq_silent {aag : PASX L} {l : L} {σ : State DetExt} {x : ObjRef} (hs : SilentX aag l x) (b : Bool) :
    SchedEqX aag σ (relDeq σ x b) ∧ AffectsEquivX aag l σ (relDeq σ x b) := by
  refine ⟨fun c a => ?_, fun hc => ?_⟩
  · exact { ReadsEquivX.refl aag (setCAX σ c a) with
      states := fun d hd => StatesEquivForX.rqueue (StatesEquivForX.refl _ _ _ _ _ (setCAX σ c a))
        (filter_dequeue_outX (fun e => hs.1 (by rw [PAS.canRead, e]
                                                exact hd)) _) σ.reprogramTimer b
      releaseQueue := filter_dequeue_outX hs.1 _ }
  · exact StatesEquivForX.rqueue (StatesEquivForX.refl _ _ _ _ _ σ)
      (filter_dequeue_outX (fun h => hs.2 ⟨hc, h⟩) _) σ.reprogramTimer b

theorem releaseQueue_memX {aag : PASX L} {s t : State DetExt} (hI : ReadsEquivX aag s t) {p : ObjRef} (hp : aag.canRead p) :
    p ∈ s.releaseQueue ↔ p ∈ t.releaseQueue := by
  have key : ∀ m : List ObjRef, p ∈ m ↔ p ∈ m.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) :=
    fun m => ⟨fun h => List.mem_filter.mpr ⟨h, decide_eq_true hp⟩, fun h => (List.mem_filter.mp h).1⟩
  rw [key s.releaseQueue, key t.releaseQueue, hI.releaseQueue]

/-- A thread without a context, or still in the release queue, is not switched to. -/
theorem psw_noop {ρ : State DetExt} {h : ObjRef} {x : Tcb} (hk : ρ.kheap h = some (.tcb x))
    (hc : ¬ (x.tcbSchedContext ≠ none ∧ h ∉ ρ.releaseQueue)) {r : Unit × State DetExt}
    (hr : r ∈ ((possibleSwitchTo h : SMonad DetExt Unit) ρ).1) : r.2 = ρ := by
  unfold possibleSwitchTo at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  obtain ⟨xs, hk1, e1⟩ := threadGet_memZ hy1
  have ex : xs = x := by
    rw [hk] at hk1
    exact KernelObject.tcb.inj (Option.some.inj hk1.symm)
  rw [ex] at e1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (inReleaseQueue h ρ, ρ) := hy2
  rw [e2] at h2
  rcases when_memS h2 with ⟨hw, -⟩ | ⟨-, e3⟩
  · exact absurd ⟨hw.1, by simpa [inReleaseQueue] using hw.2⟩ hc
  · rw [e3]

/-- **`possibleSwitchTo` of a readable thread, in lockstep**; `SwOkX` is kept (a new candidate is the target). -/
theorem possibleSwitchTo_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : SwOkX aag s)
    (hsc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    {h : ObjRef} (hp : aag.canRead h) {xs : Tcb} (hks : s.kheap h = some (.tcb xs)) (hkt : t.kheap h = some (.tcb xs))
    {x y : Unit × State DetExt} (hx : x ∈ ((possibleSwitchTo h : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((possibleSwitchTo h : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ SwOkX aag x.2 ∧ SwOkX aag y.2 := by
  have ha : s.schedulerAction = t.schedulerAction := hI.schedulerAction
  have hd : s.curDomain = t.curDomain := hI.curDomain
  have ht : SwOkX aag t := fun q hq => hs q (ha.trans hq)
  have hm := releaseQueue_memX hI hp
  by_cases hc : xs.tcbSchedContext ≠ none ∧ h ∉ s.releaseQueue
  swap
  · rw [psw_noop hks hc hx, psw_noop hkt (fun c => hc ⟨c.1, fun m => c.2 (hm.1 m)⟩) hy]
    exact ⟨hI, hA, hs, ht⟩
  rcases psw_cases hks hc.1 hc.2 hx with ⟨c1, ex⟩ | ⟨c1, c2, ex⟩ | ⟨c1, c2, u, hu, ex⟩ <;>
    rcases psw_cases hkt hc.1 (fun m => hc.2 (hm.2 m)) hy with ⟨d1, ey⟩ | ⟨d1, d2, ey⟩ | ⟨d1, d2, v, hv, ey⟩
  all_goals try exact absurd (d1.trans hd.symm) c1
  all_goals try exact absurd (c1.trans hd) d1
  all_goals try exact absurd (ha.symm.trans c2) d2
  all_goals try exact absurd (ha.trans d2) c2
  · obtain ⟨hS, hA'⟩ := rqMap_equiv hI.sched hA xs.tcbDomain xs.tcbPriority (tcbSchedEnqueue h)
    rw [ex, ey]
    exact ⟨hS.reads hI.curThread ha, hA', fun q hq => hs q hq, fun q hq => ht q hq⟩
  · rw [ex, ey]
    have hS := SchedEqX.actUpd hI.sched (.switchThread h) (.switchThread h) s.reprogramTimer t.reprogramTimer
    have onlyT : ∀ q, SchedulerAction.switchThread h = .switchThread q → aag.canRead q := fun q hq => by
      injection hq with e
      rw [← e]
      exact hp
    exact ⟨hS.reads hI.curThread rfl, AffectsEquivX.actUpd hA _ _ _ _, onlyT, onlyT⟩
  · obtain ⟨hI1, hA1, -, -, a1, b1⟩ := rescheduleRequired_rrX aag l hI hA hs hsc hu hv
    obtain ⟨hS, hA'⟩ := rqMap_equiv hI1.sched hA1 xs.tcbDomain xs.tcbPriority (tcbSchedEnqueue h)
    rw [ex, ey]
    refine ⟨hS.reads hI1.curThread hI1.schedulerAction, hA', fun q hq => ?_, fun q hq => ?_⟩
    · have e : u.2.schedulerAction = .switchThread q := hq
      rw [a1] at e
      cases e
    · have e : v.2.schedulerAction = .switchThread q := hq
      rw [b1] at e
      cases e

end

end Fl4Proofs.P4
