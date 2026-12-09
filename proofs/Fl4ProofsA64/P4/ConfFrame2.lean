/-
P4 (DESIGN.md §9), confidentiality **C3, frame lemma: two different unobserved objects** (a wake-up writes the notification and
the thread: in two runs that differ in an unobserved notification the head of its queue, hence the written thread, differs).

`write_unobs2`: the runs write non-architecture objects at **different** pointers `p`, `p'`, both unobserved. The pre-write
objects at `p`, `p'` are non-architecture too (a `set_object` asserts the type), so the ASID-pool view is unchanged.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfFrame

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L Z : Type} [ExtView Z]

theorem asidPoolOf_none_of_nonArch {σ : State Z} {p : ObjRef} {o : KernelObject} (h : σ.kheap p = some o) (hno : NonArch o) :
    asidPoolOf σ p = none := by
  unfold asidPoolOf
  rw [h]
  cases o with
  | archObj a => exact absurd rfl (hno a)
  | _ => rfl

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Z}

theorem write_unobs2 (h : StatesEquivFor P Q R S s t) {p p' : ObjRef} (hp : ¬ P p) (hp' : ¬ P p') {ko ko' : KernelObject}
    (hko : NonArch ko) (hko' : NonArch ko') (hs : ∃ o, s.kheap p = some o ∧ NonArch o)
    (ht : ∃ o, t.kheap p' = some o ∧ NonArch o) : StatesEquivFor P Q R S (updK s p ko) (updK t p' ko') where
  kheap := fun x hx => by
    have e : x ≠ p := fun e => hp (e ▸ hx)
    have e' : x ≠ p' := fun e => hp' (e ▸ hx)
    simp [updK, Function.update_of_ne e, Function.update_of_ne e', h.kheap x hx]
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := fun a ha hr => by
    obtain ⟨h1, h2⟩ := h.asids a ha hr
    refine ⟨h1, fun q hq => ?_⟩
    obtain ⟨h3, h4⟩ := h2 q hq
    obtain ⟨o, ho, hno⟩ := hs
    obtain ⟨o', ho', hno'⟩ := ht
    have hsp : asidPoolOf s p = none := asidPoolOf_none_of_nonArch ho hno
    have htp : asidPoolOf t p' = none := asidPoolOf_none_of_nonArch ho' hno'
    by_cases e : q = p <;> by_cases e' : q = p'
    · subst e; subst e'
      rw [asidPoolOf_updK_self hko, asidPoolOf_updK_self hko']
      exact ⟨Iff.rfl, fun x y hx _ => by simp at hx⟩
    · subst e
      rw [asidPoolOf_updK_self hko, asidPoolOf_updK_ne e']
      have : asidPoolOf t q = none := by
        cases hh : asidPoolOf t q with
        | none => rfl
        | some z => exact absurd (h3.2 ⟨z, hh⟩) (by simp [hsp])
      rw [this]
      exact ⟨Iff.rfl, fun x y hx _ => by simp at hx⟩
    · subst e'
      rw [asidPoolOf_updK_ne e, asidPoolOf_updK_self hko']
      have : asidPoolOf s q = none := by
        cases hh : asidPoolOf s q with
        | none => rfl
        | some z => exact absurd (h3.1 ⟨z, hh⟩) (by simp [htp])
      rw [this]
      exact ⟨Iff.rfl, fun x y hx _ => by simp at hx⟩
    · rw [asidPoolOf_updK_ne e, asidPoolOf_updK_ne e']; exact ⟨h3, h4⟩
  hyp := fun x hx => by
    obtain ⟨a, b, c⟩ := h.hyp x hx
    have e : x ≠ p := fun e => hp (e ▸ hx)
    have e' : x ≠ p' := fun e => hp' (e ▸ hx)
    exact ⟨a, b, by rw [hwVcpuOf_updK_ne e, hwVcpuOf_updK_ne e']; exact c⟩
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.write_unobs2 {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) {p p' : ObjRef} {ko ko' : KernelObject}
    (hko : NonArch ko) (hko' : NonArch ko') (hs : ∃ o, s.kheap p = some o ∧ NonArch o)
    (ht : ∃ o, t.kheap p' = some o ∧ NonArch o) (hp : ¬ aag.canRead p) (hp' : ¬ aag.canRead p') :
    ReadsEquiv aag (updK s p ko) (updK t p' ko') := by
  refine { h with states := ?_ }
  intro d hd
  refine StatesEquivFor.write_unobs2 (h.states d hd) ?_ ?_ hko hko' hs ht
  · intro e
    apply hp
    show SubjectReads aag.policy aag.subject (aag.objAbs p)
    have e' : aag.objAbs p = d := e
    rw [e']; exact hd
  · intro e
    apply hp'
    show SubjectReads aag.policy aag.subject (aag.objAbs p')
    have e' : aag.objAbs p' = d := e
    rw [e']; exact hd

theorem AffectsEquiv.write_unobs2 {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) {p p' : ObjRef}
    {ko ko' : KernelObject} (hko : NonArch ko) (hko' : NonArch ko') (hs : ∃ o, s.kheap p = some o ∧ NonArch o)
    (ht : ∃ o, t.kheap p' = some o ∧ NonArch o) (hp : ¬ aag.canAffect l p) (hp' : ¬ aag.canAffect l p') :
    AffectsEquiv aag l (updK s p ko) (updK t p' ko') :=
  fun hc => StatesEquivFor.write_unobs2 (h hc) (fun e => hp ⟨hc, e⟩) (fun e => hp' ⟨hc, e⟩) hko hko' hs ht

end

end Fl4ProofsA64.P4
