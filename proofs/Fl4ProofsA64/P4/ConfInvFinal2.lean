/-
P4 (DESIGN.md §9), confidentiality **C4, `emptySlot`** (l4v `empty_slot_reads_respects`), the last step of `cap_delete_one` and of `rec_del`'s `finalise_slot`.

`emptySlot slot cleanup` reads the slot's cap; for a non-null cap it rewires the CDT (children of `slot` now hang from `slot`'s parent, `slot` loses its parent), clears the
original flag, empties the slot, and runs `post_cap_deletion cleanup`. For an observed slot the new CDT / flag at an observed slot depend only on that slot's and `slot`'s old
values (`StatesEquivFor.cdtEmpty`), and the written object is the same (`setCap_rr`). `postCapDeletion` does nothing unless `cleanup` is an IRQ handler cap (its frame lemma
belongs to the IRQ arm of `finaliseCap`): `emptySlot_rr` assumes `cleanup` is not one.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvFinal1
import Fl4ProofsA64.P4.ConfInvExtCdt

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

def emptyCdt (cdt : CslotPtr → Option CslotPtr) (slot : CslotPtr) : CslotPtr → Option CslotPtr :=
  Function.update (fun p => if cdt p = some slot then cdt slot else cdt p) slot none

/-- The state after the CDT rewrite, the child-list rewrite (`emptySlotExt`) and the flag clear of `emptySlot`. -/
def emS (σ : State DetExt) (slot : CslotPtr) : State DetExt :=
  { cdtLSet σ (emptyL slot (σ.cdt slot) σ.exst.cdtListInternal) with
    cdt := emptyCdt σ.cdt slot, isOriginalCap := Function.update σ.isOriginalCap slot false }

theorem emptyL_ne {slot x : CslotPtr} {slotP : Option CslotPtr} (l : CdtList) (hx : x ≠ slot) (hp : slotP ≠ some x) :
    emptyL slot slotP l x = l x := by
  cases slotP with
  | none => simp [emptyL, Function.update_of_ne hx]
  | some p =>
    have hpx : p ≠ x := fun e => hp (by rw [e])
    by_cases hps : p = slot
    · simp [emptyL, hps, Function.update_of_ne hx]
    · simp [emptyL, hps, Function.update_of_ne hx, Function.update_of_ne (Ne.symm hpx)]

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

/-- `emptySlot`'s rewrite keeps two states equivalent when either the slot and its parent are readable, or neither the slot nor any
of its neighbours is. -/
theorem emS (h : StatesEquivFor P Q R S s t) {slot : CslotPtr}
    (hP : (P slot.1 ∧ (∀ p, s.cdt slot = some p → P p.1) ∧ (∀ p, t.cdt slot = some p → P p.1)) ∨
      (¬ P slot.1 ∧ ∀ x : CslotPtr, P x.1 → s.cdt x ≠ some slot ∧ t.cdt x ≠ some slot ∧ s.cdt slot ≠ some x ∧ t.cdt slot ≠ some x)) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.emS s slot) (Fl4ProofsA64.P4.emS t slot) where
  kheap := h.kheap
  machine := h.machine
  cdt := fun x hx => by
    show emptyCdt s.cdt slot x = emptyCdt t.cdt slot x
    by_cases hxs : x = slot
    · subst hxs; simp [emptyCdt, Function.update_self]
    · have e1 := h.cdt x hx
      rcases hP with ⟨hp, _⟩ | ⟨_, hp⟩
      · have e2 := h.cdt slot hp
        simp [emptyCdt, Function.update_of_ne hxs, e1, e2]
      · obtain ⟨n1, n2, _⟩ := hp x hx
        simp [emptyCdt, Function.update_of_ne hxs, e1, n1, n2]
  cdtList := fun x hx => by
    show emptyL slot (s.cdt slot) s.exst.cdtListInternal x = emptyL slot (t.cdt slot) t.exst.cdtListInternal x
    rcases hP with ⟨hp, hs, ht⟩ | ⟨hp, hn⟩
    · have e2 : s.cdt slot = t.cdt slot := h.cdt slot hp
      have hl : ∀ y : CslotPtr, P y.1 → s.exst.cdtListInternal y = t.exst.cdtListInternal y := fun y hy => h.cdtList y hy
      rw [← e2]
      exact emptyL_agree hl hp hs x hx
    · have hxs : x ≠ slot := fun e => hp (e ▸ hx)
      obtain ⟨_, _, n3, n4⟩ := hn x hx
      rw [emptyL_ne _ hxs n3, emptyL_ne _ hxs n4]
      exact h.cdtList x hx
  isOriginal := fun x hx => by
    show Function.update s.isOriginalCap slot false x = Function.update t.isOriginalCap slot false x
    by_cases hxs : x = slot
    · subst hxs; simp [Function.update_self]
    · simp [Function.update_of_ne hxs, h.isOriginal x hx]
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

/-- A CDT child of `slot` lies in `slot`'s label (`cdt_same_label`, from `PasRefined` and `PolicyWfNI`). -/
def CdtSame (aag : PASA L) (σ : State DetExt) (slot : CslotPtr) : Prop := ∀ x, σ.cdt x = some slot → aag.objAbs x.1 = aag.objAbs slot.1

/-- `slot`'s CDT parent lies in `slot`'s label (`cdt_same_label`). -/
def CdtParentSame (aag : PASA L) (σ : State DetExt) (slot : CslotPtr) : Prop := ∀ p, σ.cdt slot = some p → aag.objAbs p.1 = aag.objAbs slot.1

/-- The label-level condition of `StatesEquivFor.emS`, for a label predicate `P ∘ objAbs`. -/
theorem emS_cond {aag : PASA L} {Pl : L → Prop} {s t : State DetExt} {slot : CslotPtr}
    (hs : CdtSame aag s slot) (ht : CdtSame aag t slot) (hps : CdtParentSame aag s slot) (hpt : CdtParentSame aag t slot) :
    (Pl (aag.objAbs slot.1) ∧ (∀ p, s.cdt slot = some p → Pl (aag.objAbs p.1)) ∧ (∀ p, t.cdt slot = some p → Pl (aag.objAbs p.1))) ∨
    (¬ Pl (aag.objAbs slot.1) ∧ ∀ x : CslotPtr, Pl (aag.objAbs x.1) → s.cdt x ≠ some slot ∧ t.cdt x ≠ some slot ∧ s.cdt slot ≠ some x ∧ t.cdt slot ≠ some x) := by
  by_cases hp : Pl (aag.objAbs slot.1)
  · exact Or.inl ⟨hp, fun p e => by rw [hps p e]; exact hp, fun p e => by rw [hpt p e]; exact hp⟩
  · refine Or.inr ⟨hp, fun x hx => ⟨fun e => hp (by rw [← hs x e]; exact hx), fun e => hp (by rw [← ht x e]; exact hx),
      fun e => hp (by rw [← hps x e]; exact hx), fun e => hp (by rw [← hpt x e]; exact hx)⟩⟩

theorem ReadsEquiv.emS {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) {slot : CslotPtr}
    (hs : CdtSame aag s slot) (ht : CdtSame aag t slot) (hps : CdtParentSame aag s slot) (hpt : CdtParentSame aag t slot) :
    ReadsEquiv aag (emS s slot) (emS t slot) :=
  { h with states := fun d hd => StatesEquivFor.emS (h.states d hd) (emS_cond (Pl := fun l => l = d) hs ht hps hpt) }

theorem AffectsEquiv.emS {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) {slot : CslotPtr}
    (hs : CdtSame aag s slot) (ht : CdtSame aag t slot) (hps : CdtParentSame aag s slot) (hpt : CdtParentSame aag t slot) :
    AffectsEquiv aag l (emS s slot) (emS t slot) :=
  fun hc => StatesEquivFor.emS (h hc) (emS_cond (Pl := fun d => SubjectReads aag.policy l d) hs ht hps hpt)

theorem postCapDeletion_none {c : Cap} (h : ∀ irq, c ≠ .irqHandlerCap irq) (σ : State DetExt) :
    postCapDeletion c σ = ({((), σ)}, False) := by
  cases c <;> first | exact absurd rfl (h _) | rfl

/-- **One run of `emptySlot`**: it reads the cap, and either does nothing (null cap) or ends in the closed form followed by the post-deletion step of the cleanup cap. -/
theorem emptySlot_decomp {σ : State DetExt} {slot : CslotPtr} {cl : Cap} {x : Unit × State DetExt}
    (h : x ∈ ((emptySlot slot cl : SMonad DetExt Unit) σ).1) :
    ∃ cap, capsOfState σ slot = some cap ∧
      ((cap = .nullCap ∧ x = ((), σ)) ∨ (cap ≠ .nullCap ∧ ∃ s2, ((), s2) ∈ ((setCap .nullCap slot : SMonad DetExt Unit) (emS σ slot)).1 ∧
        x ∈ ((postCapDeletion cl : SMonad DetExt Unit) s2).1)) := by
  unfold emptySlot at h
  obtain ⟨⟨cap, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hsc, e1⟩ := getCap_memC hy1
  simp only at hsc e1
  obtain rfl : σ = s1 := e1.symm
  refine ⟨cap, hsc, ?_⟩
  by_cases hn : cap = .nullCap
  · left
    refine ⟨hn, ?_⟩
    simp only [hn, if_true] at h1
    exact pure_mem h1
  · right
    refine ⟨hn, ?_⟩
    simp only [hn, if_false] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 := (show y2 = (σ.cdt slot, σ) from hy2)
    subst e2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have e3 := (show y3 = (σ.cdt, σ) from hy3)
    subst e3
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    have e4 := pure_mem hy4
    subst e4
    obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
    have e5 := setCdt_mem hy5
    obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
    have e6' := emptySlotExt_mem hy6
    obtain ⟨⟨u7, s7⟩, hy7, h7⟩ := bind_mem h6
    have e7 := setOriginal_mem hy7
    obtain ⟨⟨u8, s8⟩, hy8, h8⟩ := bind_mem h7
    have hs5 := (Prod.mk.inj e5).2
    have hs6 : s6 = _ := (Prod.mk.inj e6').2
    have hs7 := (Prod.mk.inj e7).2
    have hstate : s7 = emS σ slot := by
      rw [hs7, hs6, hs5]
      rfl
    refine ⟨s8, ?_, ?_⟩
    · have : u8 = () := rfl
      subst this
      rw [← hstate]; exact hy8
    · exact h8

/-- **`emptySlot` at an observed slot**: the two runs end in equivalent states. -/
theorem emptySlot_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {slot : CslotPtr}
    {cl : Cap} (hsl : aag.canRead slot.1) (hcl : ∀ irq, cl ≠ .irqHandlerCap irq) (hcs : CdtSame aag s slot) (hct : CdtSame aag t slot)
    (hps : CdtParentSame aag s slot) (hpt : CdtParentSame aag t slot)
    {x y : Unit × State DetExt} (hx : x ∈ ((emptySlot slot cl : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((emptySlot slot cl : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨cap, hc, hx'⟩ := emptySlot_decomp hx
  obtain ⟨cap', hc', hy'⟩ := emptySlot_decomp hy
  have hkh : s.kheap slot.1 = t.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl hsl)
  have hcaps : capsOfState s slot = capsOfState t slot := by unfold capsOfState; rw [hkh]
  obtain rfl : cap = cap' := by
    rw [hcaps] at hc
    exact Option.some.inj (hc.symm.trans hc')
  obtain ⟨p, c⟩ := slot
  have hpd : ∀ (u : State DetExt) (z : Unit × State DetExt), z ∈ ((postCapDeletion cl : SMonad DetExt Unit) u).1 → z = ((), u) := fun u z hz => by
    have := postCapDeletion_none hcl u
    rw [this] at hz
    exact Set.mem_singleton_iff.mp hz
  rcases hx' with ⟨hn, rfl⟩ | ⟨hn, s2, h2, hz⟩ <;> rcases hy' with ⟨hn', rfl⟩ | ⟨hn', t2, h2', hz'⟩
  · exact ⟨hI, hA⟩
  · exact absurd hn hn'
  · exact absurd hn' hn
  · rw [hpd s2 x hz, hpd t2 y hz']
    exact setCap_rr aag l (hI.emS hcs hct hps hpt) (hA.emS hcs hct hps hpt) hsl h2 h2'

end

end Fl4ProofsA64.P4
