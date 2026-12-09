/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: the interrupt step** (A64 `ConfTime`, first part): `updateTimeStamp`, `handleInterrupt` on the
non-signal lines (above `maxIRQ`, timer, reserved, inactive) and `maybeHandleInterrupt` (spurious or delivered).

`getActiveIRQ`, `maskInterrupt` and `ackInterrupt` are definitions of the machine model: the answer depends on the masks and the IRQ counter only,
both compared by `ReadsEquivX`. Premises, single-state: [S] a delivered line in range is readable and is not an `irqSignal` line (`sendSignal` is
not covered here). No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfPreemptX2
import Fl4Proofs.P4.ConfIrqX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **`updateTimeStamp` respects the equivalence.** -/
theorem updateTimeStamp_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {x y : Unit × State DetExt} (hx : x ∈ ((updateTimeStamp : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((updateTimeStamp : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have e : tsArgs s = tsArgs t := by
    unfold tsArgs
    simp only [hI.timeState, hI.lastMachineTime, hI.curTime, hI.consumedTime, hI.domainTime]
  rw [uts_mem hx, uts_mem hy]
  exact ⟨hI.ts, hA.ts e⟩

/-- The reprogram flag is outside the equivalence. -/
theorem ReadsEquivX.rtSet {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) (b b' : Bool) :
    ReadsEquivX aag { s with reprogramTimer := b } { t with reprogramTimer := b' } :=
  { h with states := fun d hd => { h.states d hd with } }

theorem AffectsEquivX.rtSet {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (b b' : Bool) :
    AffectsEquivX aag l { s with reprogramTimer := b } { t with reprogramTimer := b' } := fun hc => { h hc with }

theorem ack_stateX {irq : Irq} {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((doMachineOp (ackInterrupt irq) : SMonad DetExt Unit) σ).1) : x.2 = σ := by
  obtain ⟨m, hm, e⟩ := xcb_mop_mem h
  have em : m = σ.machineState := (Prod.mk.inj hm).2
  rw [e, em]

theorem ackDeadline_stateX {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((doMachineOp ackDeadlineIRQ : SMonad DetExt Unit) σ).1) : x.2 = σ := ack_stateX (irq := deadlineIRQ) h

/-- The out-of-range line is masked and acknowledged. -/
theorem maskAck_stateX {irq : Irq} {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((doMachineOp (do maskInterrupt true irq; ackInterrupt irq) : SMonad DetExt Unit) σ).1) : x.2 = maskU σ irq true := by
  obtain ⟨m, hm, e⟩ := xcb_mop_mem h
  obtain ⟨w, hw, h2⟩ := hm
  have e1 : w = ((), { σ.machineState with irqMasks := Function.update σ.machineState.irqMasks irq true }) := hw
  have e2 : (x.1, m) = ((), w.2) := h2
  rw [e, (Prod.mk.inj e2).2, e1]
  rfl

/-- [S] What the delivered line has to satisfy: in range it is readable and not a signal line. -/
def IrqOkX (aag : PASX L) (s : State DetExt) (irq : Irq) : Prop :=
  irq ≤ maxIRQ → SubjectReads aag.policy aag.subject (aag.irqAbs irq) ∧ s.interruptStates irq ≠ .irqSignal

/-- **`handleInterrupt` respects the equivalence** on the non-signal lines. -/
theorem handleInterrupt_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (irq : Irq) (hok : IrqOkX aag s irq) {x y : Unit × State DetExt}
    (hx : x ∈ ((handleInterrupt irq : SMonad DetExt Unit) s).1) (hy : y ∈ ((handleInterrupt irq : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold handleInterrupt at hx hy
  by_cases hgt : irq > maxIRQ
  · simp only [hgt, ↓reduceIte] at hx hy
    rw [maskAck_stateX hx, maskAck_stateX hy]
    exact maskU_rr hI hA irq true
  · simp only [hgt, ↓reduceIte] at hx hy
    have hle : irq ≤ maxIRQ := by rw [BitVec.le_def]; rw [gt_iff_lt, BitVec.lt_def] at hgt; omega
    obtain ⟨hq, hns⟩ := hok hle
    have hst : s.interruptStates irq = t.interruptStates irq := (hI.states (aag.irqAbs irq) hq).irqStates irq rfl
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain ⟨b, hb, hy1⟩ := bind_mem hy
    have ea : a = (s.interruptStates irq, s) := ha
    have eb : b = (t.interruptStates irq, t) := hb
    subst ea eb
    dsimp only at hx1 hy1
    rw [← hst] at hy1
    cases hv : s.interruptStates irq <;> rw [hv] at hx1 hy1
    · obtain ⟨c, hc, _⟩ := bind_mem hx1
      exact absurd hc (by simp [NonDet.fail])
    · exact absurd hv hns
    · obtain ⟨u, hu, h1⟩ := bind_mem hx1
      obtain ⟨u', hu', h1'⟩ := bind_mem hy1
      obtain ⟨c, hc, h2⟩ := bind_mem h1
      obtain ⟨c', hc', h2'⟩ := bind_mem h1'
      have ec : c = ((), { u.2 with reprogramTimer := true }) := hc
      have ec' : c' = ((), { u'.2 with reprogramTimer := true }) := hc'
      rw [ec] at h2
      rw [ec'] at h2'
      rw [ack_stateX h2, ack_stateX h2', ackDeadline_stateX hu, ackDeadline_stateX hu']
      exact ⟨hI.rtSet true true, hA.rtSet true true⟩
    · obtain ⟨u, hu, h1⟩ := bind_mem hx1
      obtain ⟨u', hu', h1'⟩ := bind_mem hy1
      have eu : u = ((), s) := hu
      have eu' : u' = ((), t) := hu'
      rw [eu] at h1
      rw [eu'] at h1'
      rw [ack_stateX h1, ack_stateX h1']
      exact ⟨hI, hA⟩

/-- Outside kernel mode the machine gives the same answer: x86 has no kernel-only lines. -/
theorem gai_anyX {b : Bool} {ms ms' : MachineState} {r : Option Irq} (h : (r, ms') ∈ (getActiveIRQ b ms).1) :
    ms' = { ms with irqState := ms.irqState + 1 } ∧ r = gaiRes ms := by
  have e : getActiveIRQ b = getActiveIRQ true := by
    unfold getActiveIRQ
    simp [nonKernelIRQs]
  rw [e] at h
  exact gai_mem h

/-- **`maybeHandleInterrupt` respects the equivalence**: both runs get the same answer; `none` is the spurious case. -/
theorem maybeHandleInterrupt_rrX (aag : PASX L) (l : L) (b : Bool) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hok : ∀ irq, gaiRes s.machineState = some irq → IrqOkX aag s irq)
    {x y : Unit × State DetExt} (hx : x ∈ ((maybeHandleInterrupt b : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((maybeHandleInterrupt b : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold maybeHandleInterrupt at hx hy
  obtain ⟨⟨a1, a2⟩, ha, hx1⟩ := bind_mem hx
  obtain ⟨⟨b1, b2⟩, hb, hy1⟩ := bind_mem hy
  obtain ⟨ms4, hm4, hs4⟩ := xcb_mop_mem ha
  obtain ⟨mt4, hn4, ht4⟩ := xcb_mop_mem hb
  obtain ⟨hms4, hga⟩ := gai_anyX hm4
  obtain ⟨hmt4, hgb⟩ := gai_anyX hn4
  dsimp only at hs4 ht4 hga hgb hx1 hy1
  have hgab : gaiRes s.machineState = gaiRes t.machineState := by
    have m : s.machineState.irqMasks = t.machineState.irqMasks :=
      (hI.states _ SubjectReads.lrefl).irqMasks
    unfold gaiRes
    rw [m, hI.irqState]
  have e4 : a2 = irqSet s (s.machineState.irqState + 1) := by rw [hs4, hms4]; rfl
  have f4 : b2 = irqSet t (t.machineState.irqState + 1) := by rw [ht4, hmt4]; rfl
  have hI4 : ReadsEquivX aag a2 b2 := by rw [e4, f4]; exact hI.irqSet (by rw [hI.irqState])
  have hA4 : AffectsEquivX aag l a2 b2 := by rw [e4, f4]; exact hA.irqSet _ _
  rw [hga] at hx1
  rw [hgb, ← hgab] at hy1
  cases hv : gaiRes s.machineState with
  | none =>
    rw [hv] at hx1 hy1
    have ex : x = ((), a2) := hx1
    have ey : y = ((), b2) := hy1
    rw [ex, ey]; exact ⟨hI4, hA4⟩
  | some irq =>
    rw [hv] at hx1 hy1
    refine handleInterrupt_rrX aag l hI4 hA4 irq (fun hle => ?_) hx1 hy1
    rw [e4]
    exact hok irq hv hle

end

end Fl4Proofs.P4
