/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1: what `awaken` and `checkDomainTime` write**.
`sfx_Fr σ σ'`: `σ'` is `σ` up to `releaseQueue`, `readyQueues`, `schedulerAction` and `reprogramTimer`, and the queue-domain
invariant `QDom` is carried. One run only. The single premise of `awaken` is `RqTcb` (one state: every queued thread has a
TCB with a context). Port of the A64 `ConfSchedFrameV`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedOpsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

def QDom (σ : State Z) : Prop := ∀ d p t, t ∈ σ.readyQueues d p → ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbDomain = d

def RqTcb (σ : State Z) : Prop := ∀ t ∈ σ.releaseQueue, ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext ≠ none

structure sfx_Fr (σ σ' : State Z) : Prop where
  eq : σ' = { σ with releaseQueue := σ'.releaseQueue, readyQueues := σ'.readyQueues, schedulerAction := σ'.schedulerAction,
                     reprogramTimer := σ'.reprogramTimer }
  qdom : QDom σ → QDom σ'

theorem sfx_Fr.refl (σ : State Z) : sfx_Fr σ σ := ⟨rfl, id⟩

theorem sfx_Fr.trans {a b c : State Z} (h1 : sfx_Fr a b) (h2 : sfx_Fr b c) : sfx_Fr a c :=
  ⟨h2.eq.trans (by rw [h1.eq]), fun h => h2.qdom (h1.qdom h)⟩

theorem sfx_sa (σ : State Z) (a : SchedulerAction) : sfx_Fr σ (schedUpd σ a) := ⟨rfl, id⟩

theorem sfx_rt (σ : State Z) (b : Bool) : sfx_Fr σ { σ with reprogramTimer := b } := ⟨rfl, id⟩

theorem sfx_relDeq (σ : State Z) (t : ObjRef) (b : Bool) : sfx_Fr σ (relDeq σ t b) := ⟨rfl, id⟩

/-- An enqueue of `t` into the queue of its own domain. -/
theorem sfx_rq {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (f : ReadyQueue → ReadyQueue) (hf : ∀ q z, z ∈ f q → z ∈ q ∨ z = t) : sfx_Fr σ (rqMap σ x.tcbDomain x.tcbPriority f) := by
  unfold rqMap
  rw [rqUpd_eq]
  refine ⟨rfl, fun h d p z hz => ?_⟩
  have hz2 : z ∈ (if d = x.tcbDomain ∧ p = x.tcbPriority then f (σ.readyQueues x.tcbDomain x.tcbPriority) else σ.readyQueues d p) := hz
  by_cases hc : d = x.tcbDomain ∧ p = x.tcbPriority
  · rw [if_pos hc] at hz2
    rcases hf _ _ hz2 with hzq | rfl
    · obtain ⟨y, hy, hdy⟩ := h x.tcbDomain x.tcbPriority z hzq
      exact ⟨y, hy, by rw [hdy, hc.1]⟩
    · exact ⟨x, hk, hc.1.symm⟩
  · rw [if_neg hc] at hz2
    exact h d p z hz2

theorem sfx_resched {σ : State Z} {x : Unit × State Z} (hx : x ∈ ((rescheduleRequired : SMonad Z Unit) σ).1) :
    sfx_Fr σ x.2 ∧ x.2.schedulerAction = .chooseNewThread ∧ x.2.releaseQueue = σ.releaseQueue := by
  rcases resched_out hx with e | ⟨p, y, -, -, hk, e⟩
  · rw [e]; exact ⟨sfx_sa _ _, rfl, rfl⟩
  · rw [e]; exact ⟨(sfx_rq hk _ (fun _ _ => enq_sub)).trans (sfx_sa _ _), rfl, rfl⟩

/-- One round of `awaken` keeps the four-field frame; the release queue only loses members. -/
theorem sfx_round {σ : State Z} (hI : RqTcb σ) {h : ObjRef} {q : List ObjRef} (hq : σ.releaseQueue = h :: q)
    {r : Unit × State Z} (hr : r ∈ ((tcbReleaseDequeue : SMonad Z Unit) σ).1) :
    sfx_Fr σ r.2 ∧ r.2.releaseQueue = tcbSchedDequeue h σ.releaseQueue := by
  obtain ⟨x, hk, hs⟩ := hI h (by rw [hq]; simp)
  obtain ⟨b, hb⟩ := round_cases hq hr
  have f0 := sfx_relDeq σ h b
  have hk' : (relDeq σ h b).kheap h = some (.tcb x) := hk
  have hnq : h ∉ (relDeq σ h b).releaseQueue := fun hm => by
    change h ∈ tcbSchedDequeue h σ.releaseQueue at hm
    exact absurd (List.mem_filter.mp hm).2 (by simp)
  rcases psw_cases hk' hs hnq hb with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, y, hy, e⟩
  · rw [e]; exact ⟨f0.trans (sfx_rq hk' _ (fun _ _ => enq_sub)), rfl⟩
  · rw [e]; exact ⟨f0.trans (sfx_sa _ _), rfl⟩
  · obtain ⟨f1, -, hrq⟩ := sfx_resched hy
    have hk2 : y.2.kheap h = some (.tcb x) := (congrArg (fun s => s.kheap h) f1.eq).trans hk'
    rw [e]; exact ⟨f0.trans (f1.trans (sfx_rq hk2 _ (fun _ _ => enq_sub))), hrq⟩

theorem cond_nil {σ : State Z} (hq : σ.releaseQueue = []) : ¬ (the (readReleaseQNonEmptyAndReady σ) = true) := by
  simp [readReleaseQNonEmptyAndReady, hq, Lookup.asks, Lookup.oreturn, ReaderT.bind, Option.bind, bind, pure,
    show the (some false) = false from rfl]

theorem sfx_awaken {σ : State Z} (hI : RqTcb σ) {x : Unit × State Z} (hx : x ∈ ((awaken : SMonad Z Unit) σ).1) :
    sfx_Fr σ x.2 ∧ RqTcb x.2 := by
  have key : ∀ (r : Unit) (u : State Z) (z : Unit × State Z),
      NonDet.WhileResults (fun _ s => the (readReleaseQNonEmptyAndReady s) = true) (fun _ => tcbReleaseDequeue) r u z →
      sfx_Fr σ u ∧ RqTcb u → sfx_Fr σ z.2 ∧ RqTcb z.2 := by
    intro r u z h
    induction h with
    | done _ => exact id
    | @step _ s _ s' _ hc hb _ ih =>
      intro hu
      refine ih ?_
      cases hq : s.releaseQueue with
      | nil => exact absurd hc (cond_nil hq)
      | cons h q =>
        obtain ⟨f, hrq⟩ := sfx_round hu.2 hq hb
        refine ⟨hu.1.trans f, fun t ht => ?_⟩
        rw [hrq] at ht
        obtain ⟨y, hy, hys⟩ := hu.2 t (List.mem_filter.mp ht).1
        exact ⟨y, (congrArg (fun w => w.kheap t) f.eq).trans hy, hys⟩
  unfold awaken at hx
  exact key () σ x hx ⟨sfx_Fr.refl _, hI⟩

/-- `checkDomainTime` keeps the frame; it keeps the action of an unexpired domain, and otherwise chooses a new thread. -/
theorem sfx_chk {σ : State Z} {x : Unit × State Z} (hx : x ∈ ((checkDomainTime : SMonad Z Unit) σ).1) :
    sfx_Fr σ x.2 ∧ ((isCurDomainExpired σ ≠ true ∧ x.2.schedulerAction = σ.schedulerAction) ∨
      (isCurDomainExpired σ = true ∧ x.2.schedulerAction = .chooseNewThread)) := by
  unfold checkDomainTime at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (isCurDomainExpired σ, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  rcases when_memS h1 with ⟨he, h2⟩ | ⟨hc, e⟩
  · obtain ⟨a1, ha1, h3⟩ := bind_mem h2
    have ea : a1 = ((), { σ with reprogramTimer := true }) := ha1
    rw [ea] at h3
    obtain ⟨f, hs, -⟩ := sfx_resched h3
    exact ⟨(sfx_rt σ true).trans f, Or.inr ⟨he, hs⟩⟩
  · rw [e]
    exact ⟨sfx_Fr.refl _, Or.inl ⟨hc, rfl⟩⟩

end

end Fl4Proofs.P4
