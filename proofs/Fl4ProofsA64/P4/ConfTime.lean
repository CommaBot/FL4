/-
P4 (DESIGN.md §9), confidentiality **C5 Slice B, time and budget at `Z = DetExt`**: `updateTimeStamp`, `checkBudget` and friends.
-/
import Fl4ProofsA64.P4.ConfInvSwOk
import Fl4ProofsA64.P4.ConfInvIrqInv
import Fl4ProofsA64.P4.ConfInvTop
import Fl4ProofsA64.P4.ConfInvCdtList
import Fl4ProofsA64.P4.ConfInvPreempt
import Fl4ProofsA64.P4.ConfSchedCtx
import Fl4ProofsA64.P4.ConfRelQueue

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

/-- **A Signal on a notification with `NtfnArmPre`** (pending, or waking a waiter without a scheduling context). -/
theorem sendSignal_ntfn_rr (aag : PASA L) (l : L) (n : ObjRef) (badge : Badge) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hs : NtfnArmPre aag n s) (ht : NtfnArmPre aag n t)
    {x y : Unit × State DetExt} (hx : x ∈ ((sendSignal n badge : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((sendSignal n badge : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨hn, hs⟩ := hs
  obtain ⟨_, ht⟩ := ht
  rcases hs with hs | ⟨au, ps, ws⟩ <;> rcases ht with ht | ⟨au', pt, wt⟩
  · exact (sendSignal_pending_reads_respects aag l n badge s t hI hA hs ht x hx y hy).2
  · exact (pending_not_wake hn hI hA hs wt).elim
  · exact (pending_not_wake hn hI.symm hA.symm ht ws).elim
  · exact (sendSignal_wake_reads_respects aag l n badge au s t hI hA ⟨ps, ws⟩ ⟨pt, wt⟩ x hx y hy).2

/-- **The precondition of the signalling part of `handleInterrupt`** (single-state): the IRQ's CNode is readable, and if its
handler cap is a Notification cap with `AllowSend`, the notification satisfies `NtfnArmPre`. (A null or other cap is a no-op.) -/
def IrqSigPre (aag : PASA L) (irq : Irq) (s : State DetExt) : Prop :=
  aag.canRead (s.interruptIrqNode irq) ∧
    ∀ c, capsOfState s (s.interruptIrqNode irq, []) = some c → isNtfnCap c = true ∧ AllowSend ∈ capRights c → NtfnArmPre aag (objRefOf c) s

/-- **The signalling part of `handleInterrupt` respects the equivalence** on an observed IRQ line. -/
theorem irqSigPart_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (irq : Irq) (hirq : aag.canReadIrq irq) (hps : IrqSigPre aag irq s) (hpt : IrqSigPre aag irq t)
    {x y : Unit × State DetExt} (hx : x ∈ ((irqSigPart irq) s).1) (hy : y ∈ ((irqSigPart irq) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold irqSigPart at hx hy
  obtain ⟨p, hp, h1⟩ := bind_mem hx
  obtain ⟨p', hp', h1'⟩ := bind_mem hy
  have ep : p = ((s.interruptIrqNode irq, []), s) := hp
  have ep' : p' = ((t.interruptIrqNode irq, []), t) := hp'
  subst ep ep'
  have hn := irqNode_agree hI hirq
  dsimp only at h1 h1'
  obtain ⟨q, hq, h2⟩ := bind_mem h1
  obtain ⟨q', hq', h2'⟩ := bind_mem h1'
  rw [← hn] at hq'
  obtain ⟨hqe, eq1, eq2⟩ := getCap_pair hI hA hps.1 hq hq'
  obtain ⟨hc1, -⟩ := getCap_memC hq
  have hc2 : capsOfState t (s.interruptIrqNode irq, []) = some q'.1 := (getCap_memC hq').1
  have hc2' : capsOfState t (t.interruptIrqNode irq, []) = some q'.1 := by rw [← hn]; exact hc2
  have hc2'' : capsOfState t (t.interruptIrqNode irq, []) = some q.1 := by rw [hqe]; exact hc2'
  rw [eq1] at h2
  rw [eq2] at h2'
  rw [← hqe] at h2'
  rcases when_memT h2 with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memT h2' with ⟨hc', hm'⟩ | ⟨hc', e'⟩
  · exact sendSignal_ntfn_rr aag l _ _ hI hA (hps.2 _ hc1 hc) (hpt.2 _ hc2'' hc') hm hm'
  · exact absurd hc hc'
  · exact absurd hc' hc
  · rw [e, e']; exact ⟨hI, hA⟩

/-- **`handleInterrupt` respects the equivalence** for an observed IRQ line (single-state premises only): `hirq` (the line is
observed or out of range), `hres` [S/C6] (the line is not `irqReserved`: the arch `handleReservedIrq` is vGIC / VPPI code), and
`IrqSigPre` on both states when the line is an `irqSignal` line. `.irqInactive` has no outcomes. -/
theorem handleInterrupt_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (irq : Irq) (hirq : irq > maxIRQ ∨ aag.canReadIrq irq) (hres : irq ≤ maxIRQ → s.interruptStates irq ≠ .irqReserved)
    (hps : irq ≤ maxIRQ → s.interruptStates irq = .irqSignal → IrqSigPre aag irq s)
    (hpt : irq ≤ maxIRQ → s.interruptStates irq = .irqSignal → IrqSigPre aag irq t)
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
    have hle : irq ≤ maxIRQ := by rw [BitVec.le_def]; rw [gt_iff_lt, BitVec.lt_def] at hgt; omega
    have hq : aag.canReadIrq irq := hirq.resolve_left hgt
    have hst : s.interruptStates irq = t.interruptStates irq := (hI.states (aag.irqAbs irq) hq).irqStates irq rfl
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain ⟨b, hb, hy1⟩ := bind_mem hy
    have ea : a = (s.interruptStates irq, s) := ha
    have eb : b = (t.interruptStates irq, t) := hb
    subst ea eb
    dsimp only at hx1 hy1
    rw [← hst] at hy1
    have hres' := hres hle
    have hps' := hps hle
    have hpt' := hpt hle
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
      obtain ⟨hI1, hA1⟩ := irqSigPart_rr aag l hI hA irq hq (hps' hv) (hpt' hv) hrs hrt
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
    · exact absurd hv hres'

/-- **`maybeHandleInterrupt true` respects the equivalence**: both runs ask the machine for the same active IRQ (the oracle at
`irqState + 1` and the masks are compared), then run `handleInterrupt` on it (`none`: `handleSpuriousIrq`, `return ()`). The
premises are `handleInterrupt_rr`'s, single-state, for the IRQ the machine will deliver (`gaiRes`); `IrqSigPre` is on the state
after the oracle step (`irqSet`, the machine's IRQ counter advanced). -/
theorem maybeHandleInterrupt_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hirq : ∀ irq, gaiRes s.machineState = some irq → irq > maxIRQ ∨ aag.canReadIrq irq)
    (hres : ∀ irq, gaiRes s.machineState = some irq → irq ≤ maxIRQ → s.interruptStates irq ≠ .irqReserved)
    (hps : ∀ irq, gaiRes s.machineState = some irq → irq ≤ maxIRQ → s.interruptStates irq = .irqSignal →
      IrqSigPre aag irq (irqSet s (s.machineState.irqState + 1)))
    (hpt : ∀ irq, gaiRes s.machineState = some irq → irq ≤ maxIRQ → s.interruptStates irq = .irqSignal →
      IrqSigPre aag irq (irqSet t (t.machineState.irqState + 1)))
    {x y : Unit × State DetExt} (hx : x ∈ ((maybeHandleInterrupt true : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((maybeHandleInterrupt true : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold maybeHandleInterrupt at hx hy
  obtain ⟨⟨a1, a2⟩, ha, hx1⟩ := bind_mem hx
  obtain ⟨⟨b1, b2⟩, hb, hy1⟩ := bind_mem hy
  obtain ⟨ms4, hs4, hm4⟩ := doMachineOp_mem ha
  obtain ⟨mt4, ht4, hn4⟩ := doMachineOp_mem hb
  obtain ⟨hms4, hga⟩ := gai_mem hm4
  obtain ⟨hmt4, hgb⟩ := gai_mem hn4
  dsimp only at hs4 ht4 hga hgb hx1 hy1
  have hgab : gaiRes s.machineState = gaiRes t.machineState := by
    unfold gaiRes
    rw [hI.irqMasks, hI.irqState]
  have hI4 : ReadsEquiv aag a2 b2 := by
    rw [hs4, ht4, hms4, hmt4]
    exact hI.irqSet (by rw [hI.irqState])
  have hA4 : AffectsEquiv aag l a2 b2 := by
    rw [hs4, ht4, hms4, hmt4]
    exact hA.irqSet _ _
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
    subst hs4 ht4 hms4 hmt4
    refine handleInterrupt_rr aag l hI4 hA4 irq ?_ ?_ ?_ ?_ hx1 hy1
    · exact hirq irq hv
    · intro hle; exact hres irq hv hle
    · intro hle hsg; exact hps irq hv hle hsg
    · intro hle hsg; exact hpt irq hv hle hsg

/-! ### Read-only prefixes: `Agree` -/

/-- Two runs of `m` return the same value and leave their states unchanged. -/
def Agree {α : Type} (s t : State DetExt) (m : SMonad DetExt α) : Prop :=
  ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ x.2 = s ∧ y.2 = t

theorem Agree.pure {α : Type} (s t : State DetExt) (a : α) : Agree s t (NonDet.pure a : SMonad DetExt α) := fun x hx y hy => by
  have e1 : x = (a, s) := hx
  have e2 : y = (a, t) := hy
  rw [e1, e2]; exact ⟨rfl, rfl, rfl⟩

theorem Agree.gets {α : Type} {s t : State DetExt} {f : State DetExt → α} (h : f s = f t) : Agree s t (NonDet.gets f : SMonad DetExt α) :=
  fun x hx y hy => by
    have e1 : x = (f s, s) := hx
    have e2 : y = (f t, t) := hy
    rw [e1, e2, h]; exact ⟨rfl, rfl, rfl⟩

theorem Agree.getsThe {α : Type} {s t : State DetExt} {f : State DetExt → Option α} (h : f s = f t) :
    Agree s t (NonDet.getsThe f : SMonad DetExt α) := fun x hx y hy => by
  obtain ⟨h1, h2⟩ := getsThe_mem' hx
  obtain ⟨h3, h4⟩ := getsThe_mem' hy
  rw [h] at h1
  exact ⟨Option.some.inj (h1.symm.trans h3), h2, h4⟩

theorem Agree.bind {α β : Type} {s t : State DetExt} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Agree s t m)
    (hf : ∀ a, Agree s t (f a)) : Agree s t (m >>= f) := fun x hx y hy => by
  obtain ⟨z, hz, hx2⟩ := bind_mem hx
  obtain ⟨z', hz', hy2⟩ := bind_mem hy
  obtain ⟨e1, e2, e3⟩ := hm z hz z' hz'
  rw [e2] at hx2
  rw [e3, ← e1] at hy2
  exact hf z.1 x hx2 y hy2

/-- Peel a read-only prefix: the rest only has to be shown for the (common) value. -/
theorem Agree.rrb {α β : Type} {s t : State DetExt} {m : SMonad DetExt α} {f : α → SMonad DetExt β}
    {P : β × State DetExt → β × State DetExt → Prop} (hm : Agree s t m)
    (hf : ∀ a, (a, s) ∈ (m s).1 → (a, t) ∈ (m t).1 → ∀ x ∈ (f a s).1, ∀ y ∈ (f a t).1, P x y) :
    ∀ x ∈ ((m >>= f) s).1, ∀ y ∈ ((m >>= f) t).1, P x y := fun x hx y hy => by
  obtain ⟨⟨a, zs⟩, hz, hx2⟩ := bind_mem hx
  obtain ⟨⟨a', zt⟩, hz', hy2⟩ := bind_mem hy
  obtain ⟨e1, e2, e3⟩ := hm _ hz _ hz'
  dsimp only at e1 e2 e3 hx2 hy2
  rw [e2] at hx2 hz
  rw [e3] at hy2 hz'
  rw [← e1] at hy2 hz'
  exact hf a hz hz' x hx2 y hy2

theorem Agree.getSchedContext {s t : State DetExt} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    Agree s t (getSchedContext p : SMonad DetExt SchedContext) := fun x hx y hy => by
  obtain ⟨n, hk, hs⟩ := getSchedContext_mem hx
  obtain ⟨m, hk', ht⟩ := getSchedContext_mem hy
  rw [h, hk'] at hk
  have := KernelObject.schedContext.inj (Option.some.inj hk)
  exact ⟨this.1.symm, hs, ht⟩

theorem Agree.threadGet {α : Type} {s t : State DetExt} {f : Tcb → α} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    Agree s t (threadGet f p : SMonad DetExt α) := fun x hx y hy => by
  obtain ⟨a, hk, e1⟩ := threadGet_memZ hx
  obtain ⟨b, hk', e2⟩ := threadGet_memZ hy
  rw [h, hk'] at hk
  have := KernelObject.tcb.inj (Option.some.inj hk)
  rw [e1, e2, ← this]; exact ⟨rfl, rfl, rfl⟩

theorem Agree.isRoundRobin {s t : State DetExt} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    Agree s t (isRoundRobin p : SMonad DetExt Bool) :=
  (Agree.getSchedContext h).bind fun _ => Agree.pure s t _

theorem isRoundRobin_mem {σ : State DetExt} {p : ObjRef} {a : Bool} (h : (a, σ) ∈ ((isRoundRobin p : SMonad DetExt Bool) σ).1) :
    ∃ sc n, σ.kheap p = some (.schedContext sc n) ∧ a = decide (sc.scPeriod = 0) := by
  unfold isRoundRobin at h
  obtain ⟨y, hy, h2⟩ := bind_mem h
  obtain ⟨n, hk, hs⟩ := getSchedContext_mem hy
  have e : (a, σ) = (decide (y.1.scPeriod = 0), y.2) := pure_mem h2
  exact ⟨y.1, n, hk, (Prod.mk.inj e).1⟩

theorem Agree.pureBind {α β : Type} {s t : State DetExt} {a : α} {f : α → SMonad DetExt β} (h : Agree s t (f a)) :
    Agree s t ((Pure.pure a : SMonad DetExt α) >>= f) := fun x hx y hy => by
  obtain ⟨z, hz, hx2⟩ := bind_mem hx
  obtain ⟨z', hz', hy2⟩ := bind_mem hy
  have e : z = (a, s) := pure_mem hz
  have e' : z' = (a, t) := pure_mem hz'
  rw [e] at hx2
  rw [e'] at hy2
  exact h x hx2 y hy2

theorem Agree.getCap {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {slot : CslotPtr}
    (hsl : aag.canRead slot.1) : Agree s t (getCap slot : SMonad DetExt Cap) := fun _ hx _ hy => getCap_pair hI hA hsl hx hy

theorem agree_isValidTimeoutHandler {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {ct : ObjRef} (hc : aag.canRead ct) : Agree s t (isValidTimeoutHandler ct : SMonad DetExt Bool) := by
  unfold isValidTimeoutHandler
  exact Agree.pureBind ((Agree.getCap hI hA (slot := getTcbTimeoutHandlerPtr ct) hc).bind fun _ => Agree.pure s t _)

/-- The validity test of `endTimeslice`: a thread in `runningVM` has none. -/
def etValid (ts : ThreadState) (ct : ObjRef) : SMonad DetExt Bool :=
  match ts with
  | .ext .runningVM => pure false
  | _ => isValidTimeoutHandler ct

theorem etValid_mem {ts : ThreadState} {ct : ObjRef} {σ : State DetExt} {a : Bool} (h : (a, σ) ∈ ((etValid ts ct) σ).1) :
    (ts = .ext .runningVM ∧ a = false) ∨ (ts ≠ .ext .runningVM ∧ ∃ c, capsOfState σ (getTcbTimeoutHandlerPtr ct) = some c ∧ a = isEpCap c) := by
  by_cases hts : ts = .ext .runningVM
  · subst hts
    have e : (a, σ) = (false, σ) := h
    exact Or.inl ⟨rfl, (Prod.mk.inj e).1⟩
  · right
    refine ⟨hts, ?_⟩
    have h' : (a, σ) ∈ ((isValidTimeoutHandler ct : SMonad DetExt Bool) σ).1 := by
      cases ts with
      | ext st => cases st; exact absurd rfl hts
      | _ => exact h
    unfold isValidTimeoutHandler at h'
    obtain ⟨y1, hy1, h1⟩ := bind_mem h'
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e1 : y1 = (getTcbTimeoutHandlerPtr ct, σ) := hy1
    subst e1
    obtain ⟨hc, hs2⟩ := getCap_memC hy2
    have e : (a, σ) = (isEpCap y2.1, y2.2) := pure_mem h2
    exact ⟨y2.1, hc, (Prod.mk.inj e).1⟩

/-- **`endTimeslice` without a timeout fault**: the line `NoTimeoutPre` is single-state (a round-robin context, a `runningVM` thread or a
non-endpoint timeout handler); `ReadySuffPre` is `PostponeOk` [S], removed by `ConfRelQueue`. -/
def NoTimeoutPre (canTimeout : Bool) (σ : State DetExt) : Prop :=
  canTimeout = true → ∀ sc n, σ.kheap σ.curSc = some (.schedContext sc n) → sc.scPeriod ≠ 0 →
    ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM →
      ∀ c, capsOfState σ (getTcbTimeoutHandlerPtr σ.curThread) = some c → isEpCap c = false

def ReadySuffPre (σ : State DetExt) : Prop :=
  (∀ r, (r, σ) ∈ ((getScRefillReady σ.curSc : SMonad DetExt Bool) σ).1 → r = true) ∧
  (∀ r, (r, σ) ∈ ((getScRefillSufficient σ.curSc 0 : SMonad DetExt Bool) σ).1 → r = true)

theorem readRefillHead_congr {s t : State DetExt} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    readRefillHead (Z := DetExt) p s = readRefillHead (Z := DetExt) p t := by
  unfold readRefillHead readSchedContext readObject
  cases hk : t.kheap p with
  | none => simp [Bind.bind, ReaderT.bind, Option.bind, h, hk]
  | some ko =>
    cases ko with
    | schedContext sc n =>
      by_cases hr : sc.scRefills = [] <;>
        simp [Bind.bind, ReaderT.bind, Option.bind, h, hk, hr, Lookup.oreturn, Lookup.ofail, Lookup.oassert]
    | _ => simp [Bind.bind, ReaderT.bind, Option.bind, h, hk, Lookup.oreturn, Lookup.ofail]

theorem Agree.getScRefillReady {s t : State DetExt} {p : ObjRef} (h : s.kheap p = t.kheap p) (hc : s.curTime = t.curTime) :
    Agree s t (getScRefillReady p : SMonad DetExt Bool) :=
  Agree.getsThe (by
    unfold readScRefillReady
    simp [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_congr h, Lookup.asks, hc, Lookup.oreturn])

theorem Agree.getScRefillSufficient {s t : State DetExt} {p : ObjRef} (u : Ticks) (h : s.kheap p = t.kheap p) :
    Agree s t (getScRefillSufficient p u : SMonad DetExt Bool) :=
  Agree.getsThe (by
    unfold readScRefillSufficient
    simp [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_congr h, Lookup.oreturn])

/-- The conclusion of every `*_rr` theorem. -/
def RRP (aag : PASA L) (l : L) (x y : Unit × State DetExt) : Prop :=
  ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- `RRP` with the frame of the two runs (kheap and scheduler action unchanged). -/
def RRF (aag : PASA L) (l : L) (s t : State DetExt) (x y : Unit × State DetExt) : Prop :=
  ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.kheap = s.kheap ∧ x.2.schedulerAction = s.schedulerAction ∧
    y.2.kheap = t.kheap ∧ y.2.schedulerAction = t.schedulerAction

theorem agree_etValid {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {ct : ObjRef}
    (hc : aag.canRead ct) (ts : ThreadState) : Agree s t (etValid ts ct) := by
  by_cases h : ts = .ext .runningVM
  · subst h; exact Agree.pure s t false
  · cases ts <;> first
      | exact agree_isValidTimeoutHandler hI hA hc
      | (rename_i st; cases st; exact absurd rfl h)

theorem agree_getScObjRef {s t : State DetExt} {f : SchedContext → Option ObjRef} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    Agree s t (getScObjRef f p : SMonad DetExt (Option ObjRef)) := by
  unfold getScObjRef
  exact (Agree.getSchedContext h).bind fun _ => Agree.pure s t _

theorem agree_assertOpt {α : Type} {s t : State DetExt} (o : Option α) : Agree s t (NonDet.assertOpt o : SMonad DetExt α) := by
  cases o with
  | none => exact fun x hx => absurd (show x ∈ (∅ : Set (α × State DetExt)) from hx) (Set.notMem_empty _)
  | some a => exact Agree.pure s t a

/-- The premises of `postpone`/`tcbReleaseEnqueue_rr` for one run: the context's bound thread is readable, the release queue is sorted, and a readable
thread reads a readable context. -/
def PostponePre (aag : PASA L) (l : L) (σ : State DetExt) : Prop :=
  (∀ sc n tp, σ.kheap σ.curSc = some (.schedContext sc n) → sc.scTcb = some tp → aag.canRead tp) ∧ RelSorted σ ∧ SchedRead aag l σ

/-- The release-queue premises only look at the heap and the release queue. -/
theorem relPre_congr (aag : PASA L) (l : L) {σ τ : State DetExt} (hk : σ.kheap = τ.kheap) (hq : σ.releaseQueue = τ.releaseQueue)
    (h : RelSorted σ ∧ SchedRead aag l σ) : RelSorted τ ∧ SchedRead aag l τ := by
  have ea : ∀ a, readTcbReadyTime (Z := DetExt) a σ = readTcbReadyTime (Z := DetExt) a τ :=
    fun a => rtOf_congr (congrFun hk a) (fun sc _ => congrFun hk sc)
  have hT : ∀ y, threadRead Tcb.tcbSchedContext y σ = threadRead Tcb.tcbSchedContext y τ := fun y => by
    unfold threadRead Lookup.oliftM
    show (getTcb y σ).bind (fun a => some a.tcbSchedContext) = (getTcb y τ).bind (fun a => some a.tcbSchedContext)
    rw [show getTcb (Z := DetExt) y σ = getTcb y τ by simp [getTcb, readObject, congrFun hk y]]
  refine ⟨?_, fun y sc hy => h.2 y sc (by rw [hT y]; exact hy)⟩
  unfold RelSorted
  rw [← hq]
  exact h.1.imp fun {a b} hab => by rw [← ea a, ← ea b]; exact hab

/-- **`postpone` of a readable scheduling context** respects the equivalence (dequeue from the ready queue, insert into the release queue, set the timer flag);
the heap and scheduler action are unchanged. -/
theorem postpone_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef}
    (hp : aag.canRead p) (hbt : ∀ sc n tp, s.kheap p = some (.schedContext sc n) → sc.scTcb = some tp → aag.canRead tp)
    (hrs : RelSorted s ∧ SchedRead aag l s) (hrt : RelSorted t ∧ SchedRead aag l t) {x y : Unit × State DetExt}
    (hx : x ∈ ((postpone p : SMonad DetExt Unit) s).1) (hy : y ∈ ((postpone p : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.kheap = s.kheap ∧ x.2.schedulerAction = s.schedulerAction ∧
      y.2.kheap = t.kheap ∧ y.2.schedulerAction = t.schedulerAction := by
  have hkp : s.kheap p = t.kheap p := kheap_eq_of_obs hI hA (Or.inl hp)
  unfold postpone at hx hy
  refine Agree.rrb (P := RRF aag l s t) (agree_getScObjRef hkp) ?_ x hx y hy
  intro o ho ho' x hx y hy
  refine Agree.rrb (P := RRF aag l s t) (agree_assertOpt o) ?_ x hx y hy
  intro tp htp htp' x hx y hy
  have hot : o = some tp := (assertOpt_memZ htp).1
  obtain ⟨sc, n, hk, he⟩ := getScObjRef_memC ho
  have hcan : aag.canRead tp := hbt sc n tp hk (by have := (Prod.mk.inj he).1; rw [hot] at this; exact this.symm)
  obtain ⟨u, hu, hx2⟩ := bind_mem hx
  obtain ⟨u', hu', hy2⟩ := bind_mem hy
  have hxt : ∃ xs, s.kheap tp = some (.tcb xs) := by
    by_contra hne
    push_neg at hne
    obtain ⟨⟨a, b⟩, hz, -⟩ := bind_mem (m := threadGet Tcb.tcbDomain tp) (by unfold tcbSchedAction at hu; exact hu)
    obtain ⟨xt, hk', -⟩ := threadGet_memZ hz
    exact hne xt hk'
  obtain ⟨xs, hkt⟩ := hxt
  have hkt' : t.kheap tp = some (.tcb xs) := by rw [← kheap_eq_of_obs hI hA (Or.inl hcan)]; exact hkt
  rw [tcbSchedAction_eq _ hkt] at hu
  rw [tcbSchedAction_eq _ hkt'] at hu'
  have eu := Set.mem_singleton_iff.mp hu
  have eu' := Set.mem_singleton_iff.mp hu'
  rw [eu] at hx2
  rw [eu'] at hy2
  obtain ⟨hI2, hA2⟩ := rqMap_equiv hI hA xs.tcbDomain xs.tcbPriority (tcbSchedDequeue tp)
  obtain ⟨v, hv, hx3⟩ := bind_mem hx2
  obtain ⟨v', hv', hy3⟩ := bind_mem hy2
  obtain ⟨-, hI3, hA3⟩ := tcbReleaseEnqueue_rr aag l tp _ _ hI2 hA2 (relPre_congr aag l (σ := s) rfl rfl hrs) (relPre_congr aag l (σ := t) rfl rfl hrt) v hv v' hv'
  obtain ⟨-, b, hvb⟩ := tcbReleaseEnqueue_run tp _ v.1 v.2 hv
  obtain ⟨-, b', hvb'⟩ := tcbReleaseEnqueue_run tp _ v'.1 v'.2 hv'
  have ex : x = ((), { v.2 with reprogramTimer := true }) := hx3
  have ey : y = ((), { v'.2 with reprogramTimer := true }) := hy3
  rw [ex, ey]
  refine ⟨hI3.rtSet true true, hA3.rtSet true true, ?_, ?_, ?_, ?_⟩
  · show v.2.kheap = s.kheap; rw [hvb]; rfl
  · show v.2.schedulerAction = s.schedulerAction; rw [hvb]; rfl
  · show v'.2.kheap = t.kheap; rw [hvb']; rfl
  · show v'.2.schedulerAction = t.schedulerAction; rw [hvb']; rfl

/-- What `endTimeslice` does after the timeout-fault test. -/
def etRest (canTimeout rr : Bool) (scPtr ct : ObjRef) (valid : Bool) : SMonad DetExt Unit :=
  if canTimeout = true ∧ ¬rr = true ∧ valid = true then do
    let sc ← getSchedContext scPtr
    handleTimeout ct (.timeout sc.scBadge)
  else do
    let ready ← getScRefillReady scPtr
    let sufficient ← getScRefillSufficient scPtr 0
    if ready = true ∧ sufficient = true then tcbSchedAction tcbSchedAppend ct else postpone scPtr

/-- The else branch of `endTimeslice` with the thread appended (ready and sufficient). -/
theorem etRest_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (canTimeout rr valid : Bool)
    (hnc : ¬ (canTimeout = true ∧ ¬rr = true ∧ valid = true)) (hrs : ReadySuffPre s)
    {x y : Unit × State DetExt} (hx : x ∈ ((etRest canTimeout rr s.curSc s.curThread valid : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((etRest canTimeout rr s.curSc s.curThread valid : SMonad DetExt Unit) t).1) :
    RRF aag l s t x y := by
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_eq_of_obs hI hA (Or.inl hp)
  have hkc : s.kheap s.curThread = t.kheap s.curThread := kheap_eq_of_obs hI hA (Or.inl hct)
  unfold etRest at hx hy
  rw [if_neg hnc] at hx hy
  refine Agree.rrb (P := RRF aag l s t) (Agree.getScRefillReady hkp hI.curTime) ?_ x hx y hy
  intro ready hr1 hr1' x hx y hy
  refine Agree.rrb (P := RRF aag l s t) (Agree.getScRefillSufficient 0 hkp) ?_ x hx y hy
  intro suff hs1 hs1' x hx y hy
  have hready : ready = true := hrs.1 ready hr1
  have hsuff : suff = true := hrs.2 suff hs1
  rw [if_pos (by simp [hready, hsuff])] at hx hy
  have hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt) := by
    by_contra hne
    push_neg at hne
    obtain ⟨⟨a, b⟩, hz, -⟩ := bind_mem (m := threadGet Tcb.tcbDomain s.curThread) (by unfold tcbSchedAction at hx; exact hx)
    obtain ⟨xt, hk, -⟩ := threadGet_memZ hz
    exact hne xt hk
  obtain ⟨xt, hkt⟩ := hxt
  have hkt' : t.kheap s.curThread = some (.tcb xt) := by rw [← hkc]; exact hkt
  rw [tcbSchedAction_eq _ hkt] at hx
  rw [tcbSchedAction_eq _ hkt'] at hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact ⟨(rqMap_equiv hI hA _ _ _).1, (rqMap_equiv hI hA _ _ _).2, rfl, rfl, rfl, rfl⟩

/-- **`endTimeslice` (no timeout fault, ready and sufficient: the thread is appended)** respects the equivalence. -/
theorem endTimeslice_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (canTimeout : Bool) (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hnto : NoTimeoutPre canTimeout s)
    (hrs : ReadySuffPre s) {x y : Unit × State DetExt} (hx : x ∈ ((endTimeslice canTimeout : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((endTimeslice canTimeout : SMonad DetExt Unit) t).1) : RRF aag l s t x y := by
  unfold endTimeslice at hx hy
  have hcs : s.curSc = t.curSc := hI.curSc (Or.inl hp)
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_eq_of_obs hI hA (Or.inl hp)
  have hkc : s.kheap s.curThread = t.kheap s.curThread := kheap_eq_of_obs hI hA (Or.inl hct)
  refine Agree.rrb (P := RRF aag l s t) (Agree.gets hcs) ?_ x hx y hy
  intro a ha ha' x hx y hy
  obtain rfl : a = s.curSc := (Prod.mk.inj (show (a, s) = (s.curSc, s) from ha)).1
  refine Agree.rrb (P := RRF aag l s t) (Agree.isRoundRobin hkp) ?_ x hx y hy
  intro rr hr hr' x hx y hy
  obtain ⟨sc, n, hksc, hrr⟩ := isRoundRobin_mem hr
  refine Agree.rrb (P := RRF aag l s t) (Agree.gets hI.curThread) ?_ x hx y hy
  intro ct hc hc' x hx y hy
  obtain rfl : ct = s.curThread := (Prod.mk.inj (show (ct, s) = (s.curThread, s) from hc)).1
  refine Agree.rrb (P := RRF aag l s t) (Agree.threadGet (f := Tcb.tcbState) hkc) ?_ x hx y hy
  intro ts hts hts' x hx y hy
  obtain ⟨xt, hkt, ets⟩ := threadGet_memZ hts
  have ets' : ts = xt.tcbState := (Prod.mk.inj ets).1
  have hx' : x ∈ (((etValid ts s.curThread) >>= etRest canTimeout rr s.curSc s.curThread) s).1 := by
    cases ts <;> first | exact hx | (rename_i st; cases st; exact hx)
  have hy' : y ∈ (((etValid ts s.curThread) >>= etRest canTimeout rr s.curSc s.curThread) t).1 := by
    cases ts <;> first | exact hy | (rename_i st; cases st; exact hy)
  refine Agree.rrb (P := RRF aag l s t) (agree_etValid hI hA hct ts) ?_ x hx' y hy'
  intro valid hv hv' x hx y hy
  refine etRest_rr aag l hI hA hp hct canTimeout rr valid ?_ hrs hx hy
  rintro ⟨hcan, hnrr, hval⟩
  have hper : sc.scPeriod ≠ 0 := by intro h0; apply hnrr; rw [hrr]; simp [h0]
  rcases etValid_mem hv with ⟨h1, h2⟩ | ⟨h1, c, hc, h2⟩
  · rw [h2] at hval; exact absurd hval (by simp)
  · have := hnto hcan sc n hksc hper xt hkt (by rw [← ets']; exact h1) c hc
    rw [h2, this] at hval; exact absurd hval (by simp)

end

end Fl4ProofsA64.P4
