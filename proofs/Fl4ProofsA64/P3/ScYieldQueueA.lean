/-
P3 (AArch64): the queue effects of YieldTo, with MCP and yield links
carried through dequeue, enqueue and reschedule.
-/
import Fl4ProofsA64.P3.ScYieldFrameA
import Fl4ProofsA64.P3.ScDeqA
import Fl4ProofsA64.P3.ScSwitchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem yieldAffKeepA {Z Z' : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRA st Z m κ s σ) (H' : SchedSRA st Z' m κ s' σ')
    {t : U64} (ht : t ∈ Z.T) (ht' : t ∈ Z'.T)
    (hon : L.mem s (affA t) = L.cpu s) : L.mem s' (affA t) = L.cpu s' := by
  rw [H.cpu_eq H', ← hon]
  exact UScalar.eq_of_val_eq (Option.some.inj ((H'.sch.aff t ht').symm.trans (H.sch.aff t ht)))

theorem yieldQueueFrameNA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRN st Z m κ s σ) (S0 : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (hk : σ'.kheap = σ.kheap) (W : WritesIn st s s' (MWrA (st := st) Z m σ s)) :
    StEqA Z.T (L.mem s') σ' ∧ McpRelA Z.T m (L.mem s') σ' ∧ YieldRelA Z.T Z.C m (L.mem s') σ' := by
  have W' : WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ ScConsumedRegsA (L.curW s) b) :=
    W.mono fun _ h => Or.inl h
  have keep {t k : U64} (ht : t ∈ Z.T) (h : k = 3328#u64 ∨ k = 3440#u64 ∨ k = 3472#u64) :=
    yieldWordKeepA H H.curT W' ht h
  refine ⟨S0.keep (fun t h => by rw [stA_eq]; exact keep h (Or.inl rfl))
      (fun t x h => ⟨x, hk ▸ h, rfl⟩), ?_⟩
  exact yieldFrameA M Y (fun t h => ⟨keep h (Or.inr (Or.inl rfl)), yieldFlagsKeepA H H.curT W' h⟩)
    (fun t h => keep h (Or.inr (Or.inr rfl)))
    (fun _ _ x h => ⟨x, hk.symm ▸ h, rfl, rfl, rfl⟩) (fun c hc => by
      obtain ⟨y, n, h, -⟩ := H.scr.sc c hc
      exact ⟨y, n, y, h, hk.symm ▸ h, rfl⟩)

theorem yieldQueueFrameA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRA st Z m κ s σ) (S0 : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (hk : σ'.kheap = σ.kheap) (W : WritesIn st s s' (MWrA (st := st) Z m σ s)) :
    StEqA Z.T (L.mem s') σ' ∧ McpRelA Z.T m (L.mem s') σ' ∧ YieldRelA Z.T Z.C m (L.mem s') σ' :=
  yieldQueueFrameNA H.toSchedSRN S0 M Y hk W

/-- The three relations after a ready-queue change or reschedule. -/
structure YieldQueueRelA (Z : XSetsA) (m : McState) (κ : U64 → U64) (s : S) (σ : State Unit) : Prop where
  sched : SchedSRA st Z m κ s σ
  states : StEqA Z.T (L.mem s) σ
  mcp : McpRelA Z.T m (L.mem s) σ
  links : YieldRelA Z.T Z.C m (L.mem s) σ

variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}

theorem yieldDequeueA (H : YieldQueueRelA (st := st) Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) :
    sched.dequeue st s t ⦃ s' => ∃ σ' Q',
      tcbSchedAction (Z := Unit) tcbSchedDequeue (specPtr t) σ = ({((), σ')}, False) ∧
      σ'.kheap = σ.kheap ∧ σ'.releaseQueue = σ.releaseQueue ∧
      YieldQueueRelA (st := st) {Z with Q := Q'} m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  refine WP.spec_mono (dequeue_refines_localA H.sched ht hon) ?_
  rintro s' ⟨σ', he, hk, hr, -, H', f⟩
  obtain ⟨S', M', Y'⟩ := yieldQueueFrameA H.sched H.states H.mcp H.links hk f.wr
  exact ⟨σ', _, he, hk, hr, ⟨H', S', M', Y'⟩, f⟩

theorem yieldEnqueueA (H : YieldQueueRelA (st := st) Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s)
    (hrun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → runnable x.tcbState = true)
    (hnr : specPtr t ∉ σ.releaseQueue) :
    sched.enqueue st s t ⦃ s' => ∃ σ' Q',
      tcbSchedAction (Z := Unit) tcbSchedEnqueue (specPtr t) σ = ({((), σ')}, False) ∧
      σ'.kheap = σ.kheap ∧ σ'.releaseQueue = σ.releaseQueue ∧
      YieldQueueRelA (st := st) {Z with Q := Q'} m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  refine WP.spec_mono (enqueue_refines_localA H.sched t ht hon
    (fun _ => (H.sched.relOn ht hon).2 hnr) hrun) ?_
  rintro s' ⟨σ', he, hk, hr, -, w, H'⟩
  have f := MFrA.of_sw (Z := Z) (m := m) hk (w.mono fun _ h => H.sched.toSchedSRN.enq_swr ht h)
  obtain ⟨S', M', Y'⟩ := yieldQueueFrameA H.sched H.states H.mcp H.links hk f.wr
  exact ⟨σ', _, he, hk, hr, ⟨H', S', M', Y'⟩, f⟩

theorem yieldRescheduleA (H : YieldQueueRelA (st := st) Z m κ s σ) :
    sched.reschedule_required st s ⦃ s' => ∃ σ' Q',
      rescheduleRequired (Z := Unit) σ = ({((), σ')}, False) ∧
      σ'.kheap = σ.kheap ∧ σ'.releaseQueue = σ.releaseQueue ∧
      YieldQueueRelA (st := st) {Z with Q := Q'} m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  refine WP.spec_mono (reschedule_required_refinesA H.sched H.states) ?_
  rintro s' ⟨σ', Q', he, hk, hr, w, H'⟩
  have f := MFrA.of_sw (Z := Z) (m := m) hk w
  obtain ⟨S', M', Y'⟩ := yieldQueueFrameA H.sched H.states H.mcp H.links hk f.wr
  exact ⟨σ', Q', he, hk, hr, ⟨H', S', M', Y'⟩, f⟩

end

section
local notation "wa" => core.num.U64.wrapping_add
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (record edit #8b-B1) A TCB's state, MCP and yield words are off the domain-schedule words. -/
theorem yieldTcbNotMWrDA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T)
    (hK : K = 3328#u64 ∨ K = 3440#u64 ∨ K = 3472#u64) :
    ¬ MWrDA (st := st) Z m σ s (wa t K) := by
  rintro (h | h)
  · exact yieldTcbNotMWrA H ht hK h
  · have hb : K.val < 4096 := by rcases hK with rfl | rfl | rfl <;> decide
    obtain ⟨hks, -⟩ := yieldTcbOffA H ht hb
    unfold DomW at h
    unfold ksSizeA at hks
    omega

/-- `yieldQueueFrameNA` across a write that may include the domain-schedule words. -/
theorem yieldQueueFrameNDA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRN st Z m κ s σ) (S0 : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (hk : σ'.kheap = σ.kheap) (W : WritesIn st s s' (MWrDA (st := st) Z m σ s)) :
    StEqA Z.T (L.mem s') σ' ∧ McpRelA Z.T m (L.mem s') σ' ∧ YieldRelA Z.T Z.C m (L.mem s') σ' := by
  have keep {t K : U64} (ht : t ∈ Z.T) (h : K = 3328#u64 ∨ K = 3440#u64 ∨ K = 3472#u64) :
      L.mem s' (wa t K) = L.mem s (wa t K) := by
    refine W.mem_eq (field_aligned (H.core.tcbs t ht) ?_ ?_) (yieldTcbNotMWrDA H ht h)
    · rcases h with rfl | rfl | rfl <;> decide
    · rcases h with rfl | rfl | rfl <;> decide
  refine ⟨S0.keep (fun t h => by rw [stA_eq]; exact keep h (Or.inl rfl))
      (fun t x h => ⟨x, hk ▸ h, rfl⟩), ?_⟩
  have keepF {t : U64} (ht : t ∈ Z.T) : L.mem s' (flagsA t) = L.mem s (flagsA t) := by
    refine W.mem_eq (field_aligned (H.core.tcbs t ht) (K := 3456#u64) (by decide) (by decide)) ?_
    rintro (h | h)
    · exact yieldFlagsNotMWrA H ht h
    · obtain ⟨hks, -⟩ := yieldTcbOffA H ht (K := 3456#u64) (by decide)
      change DomW _ (wa t 3456#u64) at h
      unfold DomW at h
      unfold ksSizeA at hks
      omega
  exact yieldFrameA M Y (fun t h => ⟨keep h (Or.inr (Or.inl rfl)), keepF h⟩)
    (fun t h => keep h (Or.inr (Or.inr rfl)))
    (fun _ _ x h => ⟨x, hk.symm ▸ h, rfl, rfl, rfl⟩) (fun c hc => by
      obtain ⟨y, n, h, -⟩ := H.scr.sc c hc
      exact ⟨y, n, y, h, hk.symm ▸ h, rfl⟩)

theorem yieldQueueFrameDA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRA st Z m κ s σ) (S0 : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (hk : σ'.kheap = σ.kheap) (W : WritesIn st s s' (MWrDA (st := st) Z m σ s)) :
    StEqA Z.T (L.mem s') σ' ∧ McpRelA Z.T m (L.mem s') σ' ∧ YieldRelA Z.T Z.C m (L.mem s') σ' :=
  yieldQueueFrameNDA H.toSchedSRN S0 M Y hk W

end

end

end Fl4ProofsA64.P3.Sched
