/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, CDT, original-flag and CDT child-list write frames** (l4v `equiv_for (P ∘ fst)` on
`cdt`, `cdt_list`, `is_original_cap`). One lemma per write covers both cases: the two runs write equal values at an observed slot, or
any two at an unobserved one. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfEquivRelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The state with the CDT parent of `slot` set to `v`. -/
def cdtUpd (s : State DetExt) (slot : CslotPtr) (v : Option CslotPtr) : State DetExt :=
  { s with cdt := Function.update s.cdt slot v }
/-- The state with the original-cap flag of `slot` set to `b`. -/
def origUpd (s : State DetExt) (slot : CslotPtr) (b : Bool) : State DetExt :=
  { s with isOriginalCap := Function.update s.isOriginalCap slot b }
/-- The state with the CDT child lists replaced. -/
def cdtLSet (σ : State DetExt) (l : CdtList) : State DetExt := { σ with exst := { σ.exst with cdtListInternal := l } }

section States
variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop} {s t : State DetExt}

theorem xcs_states_cdt (h : StatesEquivForX P Q R S T s t) {slot : CslotPtr} {v v' : Option CslotPtr} (hv : P slot.1 → v = v') :
    StatesEquivForX P Q R S T (cdtUpd s slot v) (cdtUpd t slot v') :=
  { h with
    cdt := fun x hx => by
      by_cases e : x = slot
      · subst e; simp [cdtUpd, hv hx]
      · simp [cdtUpd, Function.update_of_ne e, h.cdt x hx] }

theorem xcs_states_orig (h : StatesEquivForX P Q R S T s t) {slot : CslotPtr} {b b' : Bool} (hv : P slot.1 → b = b') :
    StatesEquivForX P Q R S T (origUpd s slot b) (origUpd t slot b') :=
  { h with
    isOriginal := fun x hx => by
      by_cases e : x = slot
      · subst e; simp [origUpd, hv hx]
      · simp [origUpd, Function.update_of_ne e, h.isOriginal x hx] }

theorem xcs_states_cdtL (h : StatesEquivForX P Q R S T s t) {a b : CdtList} (hab : ∀ x : CslotPtr, P x.1 → a x = b x) :
    StatesEquivForX P Q R S T (cdtLSet s a) (cdtLSet t b) :=
  { h with cdtList := fun x hx => hab x hx }

end States

variable {L : Type} [HasIoAbs L] {aag : PASX L} {l : L} {s t : State DetExt}

theorem xcs_canRead {slot : CslotPtr} {d : L} (hd : SubjectReads aag.policy aag.subject d) (e : aag.objAbs slot.1 = d) :
    aag.canRead slot.1 := by
  show SubjectReads aag.policy aag.subject (aag.objAbs slot.1)
  rw [e]; exact hd

theorem xcs_reads_cdt (h : ReadsEquivX aag s t) {slot : CslotPtr} {v v' : Option CslotPtr} (hv : aag.canRead slot.1 → v = v') :
    ReadsEquivX aag (cdtUpd s slot v) (cdtUpd t slot v') :=
  { h with states := fun d hd => xcs_states_cdt (h.states d hd) fun e => hv (xcs_canRead hd e) }

theorem xcs_affects_cdt (h : AffectsEquivX aag l s t) {slot : CslotPtr} {v v' : Option CslotPtr}
    (hv : aag.canAffect l slot.1 → v = v') : AffectsEquivX aag l (cdtUpd s slot v) (cdtUpd t slot v') :=
  fun hc => xcs_states_cdt (h hc) fun e => hv ⟨hc, e⟩

theorem xcs_reads_orig (h : ReadsEquivX aag s t) {slot : CslotPtr} {b b' : Bool} (hv : aag.canRead slot.1 → b = b') :
    ReadsEquivX aag (origUpd s slot b) (origUpd t slot b') :=
  { h with states := fun d hd => xcs_states_orig (h.states d hd) fun e => hv (xcs_canRead hd e) }

theorem xcs_affects_orig (h : AffectsEquivX aag l s t) {slot : CslotPtr} {b b' : Bool} (hv : aag.canAffect l slot.1 → b = b') :
    AffectsEquivX aag l (origUpd s slot b) (origUpd t slot b') :=
  fun hc => xcs_states_orig (h hc) fun e => hv ⟨hc, e⟩

/-- New child lists that agree on every readable and every affectable slot. -/
theorem xcs_reads_cdtL (h : ReadsEquivX aag s t) {a b : CdtList} (hab : ∀ x : CslotPtr, aag.canRead x.1 → a x = b x) :
    ReadsEquivX aag (cdtLSet s a) (cdtLSet t b) :=
  { h with states := fun d hd => xcs_states_cdtL (h.states d hd) fun x e => hab x (xcs_canRead hd e) }

theorem xcs_affects_cdtL (h : AffectsEquivX aag l s t) {a b : CdtList} (hab : ∀ x : CslotPtr, aag.canAffect l x.1 → a x = b x) :
    AffectsEquivX aag l (cdtLSet s a) (cdtLSet t b) :=
  fun hc => xcs_states_cdtL (h hc) fun x e => hab x ⟨hc, e⟩

end

end Fl4Proofs.P4
