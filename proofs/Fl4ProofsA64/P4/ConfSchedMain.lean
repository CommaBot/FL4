/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C3a2: the `schedule` arms** (`ConfSchedTop` has `chooseThread`, `scheduleChooseNewThread`).

`QDom` (every queued thread is a TCB of its queue's domain: l4v `valid_queues`) derives `PickDom` (`setMax_mem`), so `ChQ` (`ChIn` over `QDom`) survives a ready-queue change that adds or removes
only a thread of its own domain (`ChQ.rqMap`): that is what the `chooseNewThread` arm needs before it calls `scheduleChooseNewThread`.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- Every queued thread is a TCB of its queue's domain. -/
def QDom (σ : State DetExt) : Prop := ∀ d p t, t ∈ σ.readyQueues d p → ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbDomain = d

/-- `Max` of a non-empty set of priorities is in the set. -/
theorem setMax_mem (S : Set Priority) (h : S.Nonempty) : setMax S ∈ S := by
  haveI : Finite Priority := Finite.of_injective (fun v : Priority => (⟨v.toNat, v.isLt⟩ : Fin (2 ^ 8)))
    (fun a b hab => BitVec.eq_of_toNat_eq (by simpa using congrArg Fin.val hab))
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image S BitVec.toNat (Set.toFinite S) h
  have hu : ∃! x, x ∈ S ∧ ∀ y ∈ S, y ≤ x := by
    refine ⟨m, ⟨hm, fun y hy => (BitVec.le_def).2 (hmax y hy)⟩, fun z hz => ?_⟩
    exact BitVec.eq_of_toNat_eq (le_antisymm (hmax z hz.1) ((BitVec.le_def).1 (hz.2 m hm)))
  unfold setMax The
  rw [dif_pos hu]
  exact (Classical.choose_spec hu).1.1

theorem pickDom_of_qdom {σ : State DetExt} (h : QDom σ) (d : Domain) : PickDom σ d := by
  intro hne
  push_neg at hne
  obtain ⟨p0, hp0⟩ := hne
  have hm := setMax_mem {prio | σ.readyQueues d prio ≠ []} ⟨p0, hp0⟩
  have hne' : σ.readyQueues d (setMax {prio | σ.readyQueues d prio ≠ []}) ≠ [] := hm
  have hq : maxNonEmptyQueue (σ.readyQueues d) = σ.readyQueues d (setMax {prio | σ.readyQueues d prio ≠ []}) := rfl
  obtain ⟨hd, tl, e⟩ := List.exists_cons_of_ne_nil hne'
  rw [hq, e]
  exact h d _ hd (by rw [e]; simp)

/-- `ChIn` with the queue-domain invariant in place of the derived `PickDom`. -/
structure ChQ (aag : PASA L) (l : L) (σ : State DetExt) : Prop where
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  qdom : QDom σ
  sw : σ.archState.armCurrentVcpu = none ∧ ∀ a x, σ.kheap a = some (.tcb x) → x.tcbArch.tcbVcpu = none ∧ TcbFlag.fpuDisabled ∈ x.tcbFlags
  fpu : FpuDom σ
  idle : Silent aag l σ.idleThread

theorem ChQ.toChIn {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQ aag l σ) : ChIn aag l σ :=
  ⟨h.dom, pickDom_of_qdom h.qdom, h.sw, h.fpu, h.idle⟩

/-- A change of one ready queue that adds or removes only the thread `t` (a TCB of the queue's domain) keeps `ChQ`. -/
theorem ChQ.rqMap {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQ aag l σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (f : ReadyQueue → ReadyQueue) (hf : ∀ q z, z ∈ f q → z ∈ q ∨ z = t) : ChQ aag l (Fl4ProofsA64.P4.rqMap σ x.tcbDomain x.tcbPriority f) :=
  { h with
    qdom := fun d p z hz => by
      have hz2 : z ∈ (if d = x.tcbDomain ∧ p = x.tcbPriority then f (σ.readyQueues x.tcbDomain x.tcbPriority) else σ.readyQueues d p) := by
        unfold Fl4ProofsA64.P4.rqMap at hz
        rw [rqUpd_eq] at hz
        exact hz
      by_cases hc : d = x.tcbDomain ∧ p = x.tcbPriority
      · rw [if_pos hc] at hz2
        rcases hf _ _ hz2 with hzq | rfl
        · obtain ⟨y, hy, hdy⟩ := h.qdom x.tcbDomain x.tcbPriority z hzq
          exact ⟨y, hy, by rw [hdy, hc.1]⟩
        · exact ⟨x, hk, hc.1.symm⟩
      · rw [if_neg hc] at hz2
        exact h.qdom d p z hz2 }

end

end Fl4ProofsA64.P4
