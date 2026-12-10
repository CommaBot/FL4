/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `emptySlot`** (l4v `empty_slot_reads_respects`; port of the A64 `ConfInvFinal2`), the last
step of `cap_delete_one` and of `rec_del`'s `finalise_slot`.

`emptySlot slot cleanup` reads the slot's cap; for a non-null cap it rewires the CDT (children of `slot` hang from its parent), clears the
original flag, empties the slot and runs `postCapDeletion cleanup`. With every CDT edge inside one label (`CdtLab`), the new CDT, child
lists and flag at an observed slot depend only on observed values. `emptySlot_pair` stops before `postCapDeletion`, so each cleanup cap can
be handled by its owner; `emptySlot_rr` closes the null cleanup. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsMoveX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The child lists `emptySlotExt` leaves. -/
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

theorem emptyL_ne {slot x : CslotPtr} {slotP : Option CslotPtr} (l : CdtList) (hx : x ≠ slot) (hp : slotP ≠ some x) :
    emptyL slot slotP l x = l x := by
  cases slotP with
  | none => simp [emptyL, Function.update_of_ne hx]
  | some p =>
    have hpx : p ≠ x := fun e => hp (by rw [e])
    by_cases hps : p = slot
    · subst hps; simp [emptyL, Function.update_of_ne hx]
    · simp [emptyL, hps, Function.update_of_ne hx, Function.update_of_ne (Ne.symm hpx)]

theorem emptySlotExt_mem {σ : State DetExt} {slot : CslotPtr} {slotP : Option CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (emptySlotExt slot slotP) : SMonad DetExt Unit) σ).1) :
    x = ((), cdtLSet σ (emptyL slot slotP σ.exst.cdtListInternal)) :=
  doExtendedOp_updateCdtList_mem (f := emptyL slot slotP) h

def emptyCdt (cdt : Cdt) (slot : CslotPtr) : Cdt :=
  Function.update (fun p => if cdt p = some slot then cdt slot else cdt p) slot none

/-- The state after `emptySlot`'s CDT rewrite, child-list rewrite and flag clear. -/
def emS (σ : State DetExt) (slot : CslotPtr) : State DetExt :=
  origUpd (cdtLSet (cdtSetF σ (emptyCdt σ.cdt slot)) (emptyL slot (σ.cdt slot) σ.exst.cdtListInternal)) slot false

/-- Two runs agree on `emS` at the observed slots, when "observed" depends on the label only. -/
theorem emS_agree {aag : PASX L} {Pl : L → Prop} {P : ObjRef → Prop} (hP : ∀ o, P o ↔ Pl (aag.objAbs o))
    {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop} {s t : State DetExt}
    (h : StatesEquivForX P Q R S T s t) {slot : CslotPtr} (hs : CdtLab aag s) (ht : CdtLab aag t) :
    (∀ x : CslotPtr, P x.1 → emptyCdt s.cdt slot x = emptyCdt t.cdt slot x) ∧
    (∀ x : CslotPtr, P x.1 → emptyL slot (s.cdt slot) s.exst.cdtListInternal x = emptyL slot (t.cdt slot) t.exst.cdtListInternal x) := by
  have lab : ∀ {σ : State DetExt}, CdtLab aag σ → ∀ a b : CslotPtr, σ.cdt a = some b → (P a.1 ↔ P b.1) := fun hσ a b e => by
    rw [hP, hP, hσ a b e]
  by_cases hp : P slot.1
  · have e : s.cdt slot = t.cdt slot := h.cdt slot hp
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxs : x = slot
      · subst hxs; simp [emptyCdt]
      · simp [emptyCdt, Function.update_of_ne hxs, h.cdt x hx, e]
    · rw [← e]
      exact emptyL_agree (fun y hy => h.cdtList y hy) hp (fun p hc => (lab hs slot p hc).1 hp) x hx
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have n1 : s.cdt x ≠ some slot := fun e => hp ((lab hs x slot e).1 hx)
      have n2 : t.cdt x ≠ some slot := fun e => hp ((lab ht x slot e).1 hx)
      have hxs : x ≠ slot := fun e => hp (e ▸ hx)
      simp only [emptyCdt, Function.update_of_ne hxs, if_neg n1, if_neg n2]
      exact h.cdt x hx
    · have hxs : x ≠ slot := fun e => hp (e ▸ hx)
      rw [emptyL_ne _ hxs (fun e => hp ((lab hs slot x e).2 hx)), emptyL_ne _ hxs (fun e => hp ((lab ht slot x e).2 hx))]
      exact h.cdtList x hx

theorem emS_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {slot : CslotPtr} (hs : CdtLab aag s) (ht : CdtLab aag t) :
    ReadsEquivX aag (emS s slot) (emS t slot) ∧ AffectsEquivX aag l (emS s slot) (emS t slot) := by
  have kR : ∀ x : CslotPtr, aag.canRead x.1 → _ := fun x hx =>
    emS_agree (aag := aag) (slot := slot) (Pl := fun d => d = aag.objAbs x.1) (fun _ => Iff.rfl) (hI.states (aag.objAbs x.1) hx) hs ht
  have kA : ∀ x : CslotPtr, aag.canAffect l x.1 → _ := fun x hx =>
    emS_agree (aag := aag) (slot := slot) (Pl := fun d => SubjectReads aag.policy l d) (fun _ => Iff.rfl) (hA hx.1) hs ht
  exact ⟨xcs_reads_orig (xcs_reads_cdtL (xcs_reads_cdtF hI fun x hx => (kR x hx).1 x rfl) fun x hx => (kR x hx).2 x rfl) fun _ => rfl,
    xcs_affects_orig (xcs_affects_cdtL (xcs_affects_cdtF hA fun x hx => (kA x hx).1 x hx.2) fun x hx => (kA x hx).2 x hx.2) fun _ => rfl⟩

/-- **One run of `emptySlot`**: nothing (null cap), or the closed form `emS`, `setCap` and the post-deletion step of the cleanup cap. -/
theorem emptySlot_decomp {σ : State DetExt} {slot : CslotPtr} {cl : Cap} {x : Unit × State DetExt}
    (h : x ∈ ((emptySlot slot cl : SMonad DetExt Unit) σ).1) :
    ∃ cap, capsOfState σ slot = some cap ∧
      ((cap = .nullCap ∧ x = ((), σ)) ∨ (cap ≠ .nullCap ∧ ∃ s2, ((), s2) ∈ ((setCap .nullCap slot : SMonad DetExt Unit) (emS σ slot)).1 ∧
        x ∈ ((postCapDeletion cl : SMonad DetExt Unit) s2).1)) := by
  unfold emptySlot at h
  obtain ⟨⟨cap, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hsc, e1⟩ := getCap_memC hy1
  simp only at hsc e1
  have e1' := e1.symm
  subst e1'
  refine ⟨cap, hsc, ?_⟩
  by_cases hn : cap = .nullCap
  · simp only [hn, if_true] at h1
    exact Or.inl ⟨hn, pure_mem h1⟩
  · simp only [hn, if_false] at h1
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
    have hs5 := (Prod.mk.inj (setCdt_mem hy5)).2
    subst hs5
    obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
    have hs6 := (Prod.mk.inj (emptySlotExt_mem hy6)).2
    subst hs6
    obtain ⟨⟨u7, s7⟩, hy7, h7⟩ := bind_mem h6
    have hs7 := (Prod.mk.inj (setOriginal_mem hy7)).2
    subst hs7
    obtain ⟨⟨u8, s8⟩, hy8, h8⟩ := bind_mem h7
    cases u8
    exact Or.inr ⟨hn, s8, hy8, h8⟩

/-- **Two runs of `emptySlot` at an observed slot, up to the post-deletion step**: both do nothing, or both reach `postCapDeletion cl` in equivalent states. -/
theorem emptySlot_pair {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {slot : CslotPtr} {cl : Cap} (hsl : aag.canRead slot.1) (hs : CdtLab aag s) (ht : CdtLab aag t) {x y : Unit × State DetExt}
    (hx : x ∈ ((emptySlot slot cl : SMonad DetExt Unit) s).1) (hy : y ∈ ((emptySlot slot cl : SMonad DetExt Unit) t).1) :
    (x = ((), s) ∧ y = ((), t)) ∨ ∃ s2 t2, x ∈ ((postCapDeletion cl : SMonad DetExt Unit) s2).1 ∧
      y ∈ ((postCapDeletion cl : SMonad DetExt Unit) t2).1 ∧ ReadsEquivX aag s2 t2 ∧ AffectsEquivX aag l s2 t2 ∧
      s2.cdt = (emS s slot).cdt ∧ t2.cdt = (emS t slot).cdt := by
  obtain ⟨cap, hc, hx'⟩ := emptySlot_decomp hx
  obtain ⟨cap', hc', hy'⟩ := emptySlot_decomp hy
  have hkh : s.kheap slot.1 = t.kheap slot.1 := xcl_kheap hI hA (Or.inl hsl)
  have hcaps : capsOfState s slot = capsOfState t slot := by unfold capsOfState; rw [hkh]
  have ecap : cap = cap' := by
    rw [hcaps] at hc
    exact Option.some.inj (hc.symm.trans hc')
  rcases hx' with ⟨hn, ex⟩ | ⟨hn, s2, h2, hz⟩ <;> rcases hy' with ⟨hn', ey⟩ | ⟨hn', t2, h2', hz'⟩
  · exact Or.inl ⟨ex, ey⟩
  · exact absurd (ecap ▸ hn) hn'
  · exact absurd (ecap.symm ▸ hn') hn
  · obtain ⟨hI1, hA1⟩ := emS_rr hI hA (slot := slot) hs ht
    obtain ⟨hI2, hA2⟩ := xci_setCap hI1 hA1 hsl h2 h2'
    exact Or.inr ⟨s2, t2, hz, hz', hI2, hA2, setCap_cdt' h2, setCap_cdt' h2'⟩

theorem postCapDeletion_null (σ : State DetExt) : (postCapDeletion .nullCap : SMonad DetExt Unit) σ = ({((), σ)}, False) := rfl

/-- **`emptySlot` with no cleanup cap, at an observed slot** (the `cap_delete_one` case). -/
theorem emptySlot_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {slot : CslotPtr} (hsl : aag.canRead slot.1) (hs : CdtLab aag s) (ht : CdtLab aag t) {x y : Unit × State DetExt}
    (hx : x ∈ ((emptySlot slot .nullCap : SMonad DetExt Unit) s).1) (hy : y ∈ ((emptySlot slot .nullCap : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  rcases emptySlot_pair hI hA hsl hs ht hx hy with ⟨ex, ey⟩ | ⟨s2, t2, hz, hz', hI2, hA2, -⟩
  · rw [ex, ey]; exact ⟨hI, hA⟩
  · rw [postCapDeletion_null] at hz hz'
    rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff.mp hz']
    exact ⟨hI2, hA2⟩

/-- `emptySlot`'s CDT rewrite keeps every edge inside one label. -/
theorem CdtLab.emS {aag : PASX L} {σ : State DetExt} (h : CdtLab aag σ) (slot : CslotPtr) : CdtLab aag (emS σ slot) := by
  intro a b hab
  have hab' : emptyCdt σ.cdt slot a = some b := hab
  unfold emptyCdt at hab'
  by_cases ha : a = slot
  · rw [ha, Function.update_self] at hab'; cases hab'
  · rw [Function.update_of_ne ha] at hab'
    by_cases hc : σ.cdt a = some slot
    · rw [if_pos hc] at hab'
      exact (h slot b hab').trans (h a slot hc)
    · rw [if_neg hc] at hab'
      exact h a b hab'

end

end Fl4Proofs.P4
