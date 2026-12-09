/-
P4 (DESIGN.md §9), confidentiality **C11-A2, P1: what `awaken` and `checkDomainTime` write**.
`sfv_Fr σ σ'`: `σ'` is `σ` up to `releaseQueue`, `readyQueues`, `schedulerAction` and `reprogramTimer`, and the queue-domain
invariant `QDom` is carried. One run only. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedSwV2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

structure sfv_Fr (σ σ' : State DetExt) : Prop where
  eq : σ' = { σ with releaseQueue := σ'.releaseQueue, readyQueues := σ'.readyQueues, schedulerAction := σ'.schedulerAction,
                     reprogramTimer := σ'.reprogramTimer }
  qdom : QDom σ → QDom σ'

theorem sfv_Fr.refl (σ : State DetExt) : sfv_Fr σ σ := ⟨rfl, id⟩

theorem sfv_Fr.trans {a b c : State DetExt} (h1 : sfv_Fr a b) (h2 : sfv_Fr b c) : sfv_Fr a c :=
  ⟨h2.eq.trans (by rw [h1.eq]), fun h => h2.qdom (h1.qdom h)⟩

theorem sfv_sa (σ : State DetExt) (a : SchedulerAction) : sfv_Fr σ { σ with schedulerAction := a } := ⟨rfl, id⟩

theorem sfv_rt (σ : State DetExt) (b : Bool) : sfv_Fr σ { σ with reprogramTimer := b } := ⟨rfl, id⟩

theorem sfv_relDeq (σ : State DetExt) (t : ObjRef) (b : Bool) : sfv_Fr σ (relDeq σ t b) := ⟨rfl, id⟩

/-- An enqueue of `t` into the queue of its own domain. -/
theorem sfv_rq {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (f : ReadyQueue → ReadyQueue) (hf : ∀ q z, z ∈ f q → z ∈ q ∨ z = t) : sfv_Fr σ (rqMap σ x.tcbDomain x.tcbPriority f) := by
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

theorem sfv_resched {σ : State DetExt} {x : Unit × State DetExt} (hx : x ∈ ((rescheduleRequired : SMonad DetExt Unit) σ).1) :
    sfv_Fr σ x.2 := by
  unfold rescheduleRequired at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.schedulerAction, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  have plain : x = ((), { σ with schedulerAction := .chooseNewThread }) → sfv_Fr σ x.2 := fun ex => ex ▸ sfv_sa σ _
  cases hact : σ.schedulerAction with
  | resumeCurThread => rw [hact] at h1; exact plain h1
  | chooseNewThread => rw [hact] at h1; exact plain h1
  | switchThread p =>
    rw [hact] at h1
    dsimp only at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (schedulable p σ, σ) := hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have ex : x = ((), { y3.2 with schedulerAction := .chooseNewThread }) := h3
    suffices h : sfv_Fr σ y3.2 by
      rw [ex]; exact h.trans (sfv_sa _ _)
    rcases when_memS hy3 with ⟨-, h4⟩ | ⟨-, e4⟩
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
      rw [sa, tcbSchedAction_eq _ hks] at h9
      rw [Set.mem_singleton_iff.mp h9]
      exact sfv_rq hks _ (fun _ _ => enq_sub)
    · rw [e4]; exact sfv_Fr.refl _

/-- One round of `awaken` keeps the four-field frame. -/
theorem sfv_round {aag : PASA L} {l : L} {σ : State DetExt} (hI : AwInv aag l σ) {h : ObjRef} {q : List ObjRef} (hq : σ.releaseQueue = h :: q)
    {r : Unit × State DetExt} (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) σ).1) : sfv_Fr σ r.2 := by
  obtain ⟨x, sc, c, n, hk, hs, -, -⟩ := hI.rqOk h (by rw [hq]; simp)
  obtain ⟨b, hb⟩ := round_cases hq hr
  have f0 := sfv_relDeq σ h b
  have hk' : (relDeq σ h b).kheap h = some (.tcb x) := hk
  have hnq : h ∉ (relDeq σ h b).releaseQueue := fun hm => by
    change h ∈ tcbSchedDequeue h σ.releaseQueue at hm
    exact absurd (List.mem_filter.mp hm).2 (by simp)
  rcases psw_cases hk' (by rw [hs]; simp) hnq hb with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, y, hy, e⟩
  · rw [e]; exact f0.trans (sfv_rq hk' _ (fun _ _ => enq_sub))
  · rw [e]; exact f0.trans (sfv_sa _ _)
  · have f1 := sfv_resched hy
    have hk2 : y.2.kheap h = some (.tcb x) := by rw [(resched_out hy).1]; exact hk'
    rw [e]; exact f0.trans (f1.trans (sfv_rq hk2 _ (fun _ _ => enq_sub)))

theorem sfv_awaken {aag : PASA L} {l : L} {σ : State DetExt} (hI : AwInv aag l σ) {x : Unit × State DetExt}
    (hx : x ∈ ((awaken : SMonad DetExt Unit) σ).1) : sfv_Fr σ x.2 := by
  have step : ∀ u : State DetExt, AwInv aag l u ∧ sfv_Fr σ u → the (readReleaseQNonEmptyAndReady u) = true →
      ∀ u' : Unit, ∀ v : State DetExt, (u', v) ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) u).1 → AwInv aag l v ∧ sfv_Fr σ v := by
    intro u hu hc u' v hb
    cases hq : u.releaseQueue with
    | nil => exact absurd hc (cond_nil hq)
    | cons h q => exact ⟨awInv_round hu.1 hq hb, hu.2.trans (sfv_round hu.1 hq hb)⟩
  unfold awaken at hx
  exact (whileRel (fun _ u => the (readReleaseQNonEmptyAndReady u) = true) (fun _ => tcbReleaseDequeue)
    (fun _ u _ v => (AwInv aag l u ∧ sfv_Fr σ u) ∧ (AwInv aag l v ∧ sfv_Fr σ v))
    (fun _ u _ _ h hc _ a b hb => ⟨step u h.1 hc a b hb, h.2⟩)
    (fun _ _ _ v h _ hc a b hb => ⟨h.1, step v h.2 hc a b hb⟩)
    (fun _ u _ _ h hc _ => Or.inl fun a b hb => ⟨step u h.1 hc a b hb, h.2⟩)
    hx hx ⟨⟨hI, sfv_Fr.refl _⟩, hI, sfv_Fr.refl _⟩).1.2

/-- `checkDomainTime` keeps the frame; it keeps the action of an unexpired domain, and otherwise chooses a new thread. -/
theorem sfv_chk {σ : State DetExt} {x : Unit × State DetExt} (hx : x ∈ ((checkDomainTime : SMonad DetExt Unit) σ).1) :
    sfv_Fr σ x.2 ∧ ((isCurDomainExpired σ ≠ true ∧ x.2.schedulerAction = σ.schedulerAction) ∨ (isCurDomainExpired σ = true ∧ x.2.schedulerAction = .chooseNewThread)) := by
  unfold checkDomainTime at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (isCurDomainExpired σ, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  rcases when_memS h1 with ⟨he, h2⟩ | ⟨hc, e⟩
  · obtain ⟨a1, ha1, h3⟩ := bind_mem h2
    have ea : a1 = ((), { σ with reprogramTimer := true }) := ha1
    rw [ea] at h3
    exact ⟨(sfv_rt σ true).trans (sfv_resched h3), Or.inr ⟨he, (resched_out h3).2.1⟩⟩
  · rw [e]
    exact ⟨sfv_Fr.refl _, Or.inl ⟨hc, rfl⟩⟩

end

end Fl4ProofsA64.P4
