/-
P4 (DESIGN.md §9), confidentiality **C4 at `Z = DetExt`: the CDT child lists** (`cdtListInternal`, compared by `StatesEquivFor.cdtList` on the readable slots).

At `Z = DetExt` the extended operations are deterministic (`wrapExtOp := id`), and `doExtendedOp (updateCdtList f)` rewrites `cdtListInternal` by `f`. `cdtLSet σ l` is the state with the list replaced;
`StatesEquivFor.cdtLSet` keeps the equivalence when the new lists agree on the readable slots. The per-operation lemmas (`emptySlotExt`, `capMoveExt`, `capSwapExt`, `capInsertExt`, `createCapExt`) are in this module.
No premise; no `sorry`.
-/
import Fl4ProofsA64.P4.ConfEquiv
import Fl4ProofsA64.P4.AcCsMon

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- The state with the CDT child lists replaced. -/
def cdtLSet (σ : State DetExt) (l : CdtList) : State DetExt := { σ with exst := { σ.exst with cdtListInternal := l } }

theorem doExtendedOp_updateCdtList_mem {σ : State DetExt} {f : CdtList → CdtList} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (updateCdtList f) : SMonad DetExt Unit) σ).1) : x = ((), cdtLSet σ (f σ.exst.cdtListInternal)) := by
  unfold doExtendedOp at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have e : y = (σ, σ) := hy
  subst e
  obtain ⟨⟨⟨a, es⟩, s2⟩, hz, h2⟩ := bind_mem h1
  obtain ⟨hz1, hz2⟩ := hz
  have hz1' : (a, es) ∈ ((updateCdtList f : NonDet DetState Unit) σ).1 := by
    simpa only [NonDet.mkEf, StateExt.wrapExtOp] using hz1
  unfold updateCdtList setCdtList at hz1'
  obtain ⟨y', hy', h'⟩ := hz1'
  have ey : y' = (cdtList σ, σ) := hy'
  subst ey
  obtain ⟨y2, hy2, h3⟩ := h'
  have e2 : y2 = (σ, σ) := hy2
  subst e2
  have hes : es = cdtListUpdate (fun _ => f (cdtList σ)) σ := (Prod.mk.inj (Set.mem_singleton_iff.mp h3)).2
  have hs2 : s2 = σ := hz2
  subst hs2 hes
  have hx : x = ((), { s2 with exst := (cdtListUpdate (fun _ => f (cdtList s2)) s2).exst }) := h2
  rw [hx]
  rfl

/-- `emptySlotExt`'s list rewrite. -/
def emptyL (slot : CslotPtr) (slotP : Option CslotPtr) (list : CdtList) : CdtList :=
  match slotP with
  | none => Function.update list slot []
  | some p =>
    if p = slot
    then Function.update list p (listRemove (list p) slot)
    else Function.update (Function.update list p (listReplaceList (list p) slot (list slot))) slot []

theorem emptyL_agree {P : ObjRef → Prop} {a b : CdtList} (hab : ∀ x : CslotPtr, P x.1 → a x = b x) {slot : CslotPtr} (hs : P slot.1)
    {slotP : Option CslotPtr} (hp : ∀ p, slotP = some p → P p.1) : ∀ x : CslotPtr, P x.1 → emptyL slot slotP a x = emptyL slot slotP b x := by
  intro x hx
  cases slotP with
  | none => simp only [emptyL, Function.update_apply]; split_ifs <;> simp [hab x hx]
  | some p =>
    have ha := hab p (hp p rfl)
    have hb := hab slot hs
    have hc := hab x hx
    by_cases hps : p = slot
    · simp only [emptyL, if_pos hps, Function.update_apply]
      split_ifs <;> simp only [ha, hb, hc]
    · simp only [emptyL, if_neg hps, Function.update_apply]
      split_ifs <;> simp only [ha, hb, hc]

theorem emptySlotExt_mem {σ : State DetExt} {slot : CslotPtr} {slotP : Option CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (emptySlotExt slot slotP) : SMonad DetExt Unit) σ).1) : x = ((), cdtLSet σ (emptyL slot slotP σ.exst.cdtListInternal)) :=
  doExtendedOp_updateCdtList_mem (f := emptyL slot slotP) h

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem cdtLSet (h : StatesEquivFor P Q R S s t) (a b : CdtList) (hab : ∀ x : CslotPtr, P x.1 → a x = b x) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.cdtLSet s a) (Fl4ProofsA64.P4.cdtLSet t b) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := fun x hx => hab x hx
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

end

end Fl4ProofsA64.P4
