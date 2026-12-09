/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c: the domain switch of `scheduleChooseNewThread`** (`archPrepareNextDomain` and
`nextDomain` in two runs, in the `SchedEqX` form: the current thread and the scheduler action may differ), and `ChInX` surviving
them. `nextDomain` writes the schedule key's next entry (`ReadsEquivX.domSched` makes it equal in both runs).
Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfSchedPickX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### `nextDomain` -/

def ndIdxX (k : List (Domain × DomainDuration) × Nat × Nat) : Nat :=
  if the k.1[k.2.1 + 1]? = domainEndMarker then k.2.2 else k.2.1 + 1

/-- The domain schedule step of `nextDomain` (its first `modify`), written through the key. -/
def ndFX (s : State DetExt) : State DetExt :=
  { s with domainIndex := ndIdxX (DomKeyX s),
           curDomain := (the (DomKeyX s).1[ndIdxX (DomKeyX s)]?).1,
           domainTime := ucast 64 (the (DomKeyX s).1[ndIdxX (DomKeyX s)]?).2,
           reprogramTimer := true }

def wuResetX (s : State DetExt) : State DetExt := { s with exst := { s.exst with workUnitsCompletedInternal := 0 } }

def dsetX (s : State DetExt) (i : Nat) (c : Domain) (tm : Word) (w : Word) : State DetExt :=
  { s with domainIndex := i, curDomain := c, domainTime := tm, reprogramTimer := true,
           exst := { s.exst with workUnitsCompletedInternal := w } }

theorem doExtendedOp_modify_memX {σ : State DetExt} {g : DetState → DetState} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (NonDet.modify g) : SMonad DetExt Unit) σ).1) : x = ((), { σ with exst := (g σ).exst }) := by
  unfold doExtendedOp at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have e : y = (σ, σ) := hy
  subst e
  obtain ⟨⟨⟨a, es⟩, s2⟩, hz, h2⟩ := bind_mem h1
  obtain ⟨hz1, hz2⟩ := hz
  have hz1' : (a, es) ∈ ((NonDet.modify g : NonDet DetState Unit) σ).1 := by
    simpa only [NonDet.mkEf, StateExt.wrapExtOp] using hz1
  have hes : es = g σ := (Prod.mk.inj (Set.mem_singleton_iff.mp hz1')).2
  have hs2 : s2 = σ := hz2
  subst hs2 hes
  exact h2

theorem nextDomain_evalX {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((nextDomain : SMonad DetExt Unit) σ).1) :
    x = ((), wuResetX (ndFX σ)) := by
  unfold nextDomain at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = ((), ndFX σ) := hy1
  subst e1
  exact doExtendedOp_modify_memX h1

theorem StatesEquivForX.domSetX {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (i i' : Nat) (c c' : Domain) (tm tm' w w' : Word) :
    StatesEquivForX P Q R S T (dsetX s i c tm w) (dsetX t i' c' tm' w') :=
  { kheap := h.kheap, machine := h.machine, cdt := h.cdt, cdtList := h.cdtList, isOriginal := h.isOriginal,
    irqStates := h.irqStates, irqNode := h.irqNode, x64Irq := h.x64Irq, irqMasks := h.irqMasks, ioPorts := h.ioPorts,
    readyQueues := h.readyQueues, asids := h.asids, fpu := h.fpu, releaseQueue := h.releaseQueue }

theorem ReadsEquivX.domSetX {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) (i : Nat) (c : Domain) (tm w : Word)
    (hk : (s.domainList, i, s.domainStartIndex) = (t.domainList, i, t.domainStartIndex)) :
    ReadsEquivX aag (dsetX s i c tm w) (dsetX t i c tm w) :=
  { h with
    states := fun d hd => StatesEquivForX.domSetX (h.states d hd) i i c c tm tm w w
    curDomain := rfl
    domainTime := rfl
    domSched := hk
    workUnits := rfl }

theorem AffectsEquivX.domSetX {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (i i' : Nat) (c c' : Domain)
    (tm tm' w w' : Word) : AffectsEquivX aag l (dsetX s i c tm w) (dsetX t i' c' tm' w') :=
  fun hc => StatesEquivForX.domSetX (h hc) i i' c c' tm tm' w w'

theorem ReadsEquivX.nd2 {aag : PASX L} {s t : State DetExt} (hI : ReadsEquivX aag s t) :
    ReadsEquivX aag (wuResetX (ndFX s)) (wuResetX (ndFX t)) := by
  have hk := hI.domSched
  show ReadsEquivX aag (dsetX s _ _ _ 0) (dsetX t _ _ _ 0)
  rw [← hk]
  exact hI.domSetX _ _ _ _ (by have := hk; unfold DomKeyX at this; simp only [Prod.mk.injEq] at this; exact Prod.ext this.1 (Prod.ext rfl this.2.2))

theorem SchedEqX.nd2 {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) :
    SchedEqX aag (wuResetX (ndFX s)) (wuResetX (ndFX t)) := fun c a => (h c a).nd2

theorem AffectsEquivX.nd2 {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) :
    AffectsEquivX aag l (wuResetX (ndFX s)) (wuResetX (ndFX t)) := h.domSetX _ _ _ _ _ _ _ _

end

end Fl4Proofs.P4
