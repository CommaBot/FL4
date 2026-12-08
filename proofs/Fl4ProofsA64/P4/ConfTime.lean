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

end

end Fl4ProofsA64.P4
