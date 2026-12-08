/-
P4 (DESIGN.md §9), confidentiality **C5 Slice B, time and budget at `Z = DetExt`**: `updateTimeStamp`, `checkBudget` and friends.
-/
import Fl4ProofsA64.P4.ConfInvSwOk
import Fl4ProofsA64.P4.ConfInvIrqInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- **`updateTimeStamp` respects the equivalence**: both runs compute the same clock arguments from `timeState`, `lastMachineTime`, `curTime`, `consumedTime`, `domainTime`. -/
theorem updateTimeStamp_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {x y : Unit × State DetExt} (hx : x ∈ ((updateTimeStamp : SMonad DetExt Unit) s).1) (hy : y ∈ ((updateTimeStamp : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have ex := uts_mem hx
  have ey := uts_mem hy
  have e : tsArgs s = tsArgs t := by
    unfold tsArgs
    simp only [hI.timeState, hI.lastMachineTime, hI.curTime, hI.consumedTime, hI.domainTime]
  rw [ex, ey]
  exact ⟨hI.ts, hA.ts e⟩

/-! ### The reprogram flag and sequencing helpers -/

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem rtSet (h : StatesEquivFor P Q R S s t) (b b' : Bool) :
    StatesEquivFor P Q R S { s with reprogramTimer := b } { t with reprogramTimer := b' } where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

/-- `reprogramTimer` is outside the equivalence (C0 ruling 1). -/
theorem ReadsEquiv.rtSet {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (b b' : Bool) :
    ReadsEquiv aag { s with reprogramTimer := b } { t with reprogramTimer := b' } :=
  { h with states := fun d hd => (h.states d hd).rtSet b b' }

theorem AffectsEquiv.rtSet {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (b b' : Bool) :
    AffectsEquiv aag l { s with reprogramTimer := b } { t with reprogramTimer := b' } := fun hc => StatesEquivFor.rtSet (h hc) b b'

/-- Both runs of `m` then `n` stay equivalent when each step does. -/
theorem seqRA (aag : PASA L) (l : L) {s t : State DetExt} {m n : SMonad DetExt Unit}
    (hm : ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    (hn : ∀ s' t' : State DetExt, ReadsEquiv aag s' t' → AffectsEquiv aag l s' t' →
      ∀ x ∈ (n s').1, ∀ y ∈ (n t').1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((m >>= fun _ => n) s).1) (hy : y ∈ ((m >>= fun _ => n) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨a, b⟩ := hm y1 hy1 z1 hz1
  exact hn _ _ a b x h1 y g1

/-- A machine operation that does not change the machine state respects the equivalence. -/
theorem doMachineOp_noop_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {mop : MachineMonad Unit} (hmop : ∀ (ms : MachineState) (z : Unit × MachineState), z ∈ (mop ms).1 → z.2 = ms)
    {x y : Unit × State DetExt} (hx : x ∈ ((doMachineOp mop : SMonad DetExt Unit) s).1) (hy : y ∈ ((doMachineOp mop : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  doMachineOp_irqMask_rr aag l hI hA (f := fun m => m) (fun ms z hz => hmop ms z hz) hx hy

theorem doMachineOp_mask_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (b : Bool) (irq : Irq) {x y : Unit × State DetExt} (hx : x ∈ ((doMachineOp (maskInterrupt b irq) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((doMachineOp (maskInterrupt b irq) : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  refine doMachineOp_irqMask_rr aag l hI hA (f := fun m => Function.update m irq b) ?_ hx hy
  intro ms z hz
  unfold maskInterrupt at hz
  exact (Prod.mk.inj (show z = _ from hz)).2

theorem doMachineOp_ack_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (irq : Irq) {x y : Unit × State DetExt} (hx : x ∈ ((doMachineOp (ackInterrupt irq) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((doMachineOp (ackInterrupt irq) : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  doMachineOp_noop_rr aag l hI hA (fun ms z hz => (Prod.mk.inj (show z = _ from hz)).2) hx hy

/-- The notification-signalling part of `handleInterrupt` on an `irqSignal` line: read the IRQ's handler cap and, if it is a
Notification cap with `AllowSend`, signal it. -/
def irqSigPart (irq : Irq) : SMonad DetExt Unit := do
  let slot ← getIrqSlot irq
  let cap ← getCap slot
  NonDet.when (isNtfnCap cap ∧ AllowSend ∈ capRights cap) <|
    sendSignal (objRefOf cap) (capEpBadge cap)

theorem when_memT {c : Prop} {d : Decidable c} {m : SMonad DetExt Unit} {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((@NonDet.when _ c d m : SMonad DetExt Unit) σ).1) : (c ∧ x ∈ (m σ).1) ∨ (¬c ∧ x = ((), σ)) := by
  unfold NonDet.when at h
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl ⟨hc, h⟩
  · rw [if_neg hc] at h; exact Or.inr ⟨hc, h⟩

theorem bind_mem' {α β : Type} {σ : State DetExt} {m : SMonad DetExt α} {f : α → SMonad DetExt β} {x : β × State DetExt}
    (h : ∃ y ∈ (m σ).1, x ∈ (f y.1 y.2).1) : x ∈ ((m >>= f) σ).1 := h

/-- **`handleInterrupt` respects the equivalence** for an observed IRQ line. Named premise `hsig` [P]: the signalling part
(`irqSigPart`) respects the equivalence (the Signal is on a Notification whose `Notify` authority the policy grants, by
`sendSignal_pending_reads_respects` / `sendSignal_wake_reads_respects`). `hres` [S]: the arch `handleReservedIrq` (vGIC maintenance / VPPI events, C6).
`.irqInactive` has no outcomes. -/
theorem handleInterrupt_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (irq : Irq) (hirq : irq > maxIRQ ∨ aag.canReadIrq irq)
    (hsig : ∀ s' t' : State DetExt, ReadsEquiv aag s' t' → AffectsEquiv aag l s' t' → s'.interruptStates irq = .irqSignal →
      ∀ x ∈ ((irqSigPart irq) s').1, ∀ y ∈ ((irqSigPart irq) t').1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    (hres : ∀ s' t' : State DetExt, ReadsEquiv aag s' t' → AffectsEquiv aag l s' t' →
      ∀ x ∈ ((handleReservedIrq irq : SMonad DetExt Unit) s').1, ∀ y ∈ ((handleReservedIrq irq : SMonad DetExt Unit) t').1,
        ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((handleInterrupt irq : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((handleInterrupt irq : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold handleInterrupt at hx hy
  by_cases hgt : irq > maxIRQ
  · simp only [hgt, ↓reduceIte] at hx hy
    refine doMachineOp_irqMask_rr aag l hI hA (f := fun m => Function.update m irq true) ?_ hx hy
    intro ms z hz
    obtain ⟨w, hw, h2⟩ := hz
    have e1 : w = ((), { ms with irqMasks := Function.update ms.irqMasks irq true }) := hw
    have e2 : z = ((), w.2) := h2
    rw [e2, e1]
  · simp only [hgt, ↓reduceIte] at hx hy
    have hq : aag.canReadIrq irq := hirq.resolve_left hgt
    have hst : s.interruptStates irq = t.interruptStates irq := (hI.states (aag.irqAbs irq) hq).irqStates irq rfl
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain ⟨b, hb, hy1⟩ := bind_mem hy
    have ea : a = (s.interruptStates irq, s) := ha
    have eb : b = (t.interruptStates irq, t) := hb
    subst ea eb
    dsimp only at hx1 hy1
    rw [← hst] at hy1
    cases hv : s.interruptStates irq <;> rw [hv] at hx1 hy1
    · -- irqInactive: no outcomes
      obtain ⟨c, hc, _⟩ := bind_mem hx1
      exact absurd hc (by simp [NonDet.fail])
    · -- irqSignal
      obtain ⟨p, hp, h1⟩ := bind_mem hx1
      obtain ⟨q, hq', h2⟩ := bind_mem h1
      obtain ⟨r, hr, h3⟩ := bind_mem h2
      obtain ⟨p', hp', h1'⟩ := bind_mem hy1
      obtain ⟨q', hq'', h2'⟩ := bind_mem h1'
      obtain ⟨r', hr', h3'⟩ := bind_mem h2'
      have hrs : r ∈ ((irqSigPart irq) s).1 := bind_mem' ⟨p, hp, bind_mem' ⟨q, hq', hr⟩⟩
      have hrt : r' ∈ ((irqSigPart irq) t).1 := bind_mem' ⟨p', hp', bind_mem' ⟨q', hq'', hr'⟩⟩
      obtain ⟨hI1, hA1⟩ := hsig s t hI hA hv r hrs r' hrt
      obtain ⟨u, hu, h4⟩ := bind_mem h3
      obtain ⟨u', hu', h4'⟩ := bind_mem h3'
      unfold archMaskIrqSignal at hu hu'
      have hI2A : ReadsEquiv aag u.2 u'.2 ∧ AffectsEquiv aag l u.2 u'.2 := by
        rcases when_memT hu with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memT hu' with ⟨hc', hm'⟩ | ⟨hc', e'⟩
        · exact doMachineOp_mask_rr aag l hI1 hA1 true irq hm hm'
        · exact absurd hc hc'
        · exact absurd hc' hc
        · rw [e, e']; exact ⟨hI1, hA1⟩
      exact doMachineOp_ack_rr aag l hI2A.1 hI2A.2 irq h4 h4'
    · -- irqTimer
      obtain ⟨u, hu, h1⟩ := bind_mem hx1
      obtain ⟨u', hu', h1'⟩ := bind_mem hy1
      obtain ⟨hI1, hA1⟩ := doMachineOp_noop_rr aag l hI hA (fun ms z hz => (Prod.mk.inj (show z = _ from hz)).2) hu hu'
      obtain ⟨c, hc, h2⟩ := bind_mem h1
      obtain ⟨c', hc', h2'⟩ := bind_mem h1'
      have ec : c = ((), { u.2 with reprogramTimer := true }) := hc
      have ec' : c' = ((), { u'.2 with reprogramTimer := true }) := hc'
      rw [ec] at h2
      rw [ec'] at h2'
      exact doMachineOp_ack_rr aag l (hI1.rtSet true true) (hA1.rtSet true true) irq h2 h2'
    · -- irqReserved
      obtain ⟨u, hu, h1⟩ := bind_mem hx1
      obtain ⟨u', hu', h1'⟩ := bind_mem hy1
      obtain ⟨hI2, hA2⟩ := hres s t hI hA u hu u' hu'
      exact doMachineOp_ack_rr aag l hI2 hA2 irq h1 h1'

end

end Fl4ProofsA64.P4
