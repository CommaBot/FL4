/-
P4 (DESIGN.md §9), confidentiality **C2, frame lemmas**: what a write to one object does to `StatesEquivFor` / `ReadsEquiv` /
`AffectsEquiv` (l4v `proof/infoflow`: `equiv_valid` of `set_object`, `modify_ev`, `states_equiv_for_kheap_update`-style lemmas).

* `write_same`: both runs write the *same* object at `p`: every equivalence is kept, whatever the label of `p`.
* `write_unobs`: the runs write *different* objects at `p`, and `p` is **not observed** (its label is not in the equivalence's
  set, so no clause reads it): the equivalence is kept. Used when two runs differ in an object the subject cannot read.
* `kheap_eq_of_obs`: an observed object (readable by the subject, or readable by the observer `l` when the subject can affect `l`)
  is equal in the two runs.

The written object is a **non-architecture object** (`NonArch`: notification, endpoint, TCB, CNode, SC, Reply): the ASID-pool and
VCPU views of the equivalence (`EquivAsid`, `EquivHyp`) read architecture objects, and a write that is not one leaves them as
they were. (Architecture-object writes are the C6 stage.)

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfEquiv
import Fl4ProofsA64.P3.NtfnSpecA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L Z : Type} [ExtView Z]

/-- The object is not an architecture object. -/
def NonArch (ko : KernelObject) : Prop := ∀ a, ko ≠ .archObj a

theorem NonArch.notification (n : Notification) : NonArch (.notification n) := fun _ h => KernelObject.noConfusion h
theorem NonArch.endpoint (e : Endpoint) : NonArch (.endpoint e) := fun _ h => KernelObject.noConfusion h
theorem NonArch.tcb (t : Tcb) : NonArch (.tcb t) := fun _ h => KernelObject.noConfusion h

theorem vcpuAt_updK_ne {σ : State Z} {p x : ObjRef} {ko : KernelObject} (h : x ≠ p) : vcpuAt (updK σ p ko) x = vcpuAt σ x := by
  simp [vcpuAt, updK, Function.update_of_ne h]

theorem vcpuAt_updK_self {σ : State Z} {p : ObjRef} {ko : KernelObject} (h : NonArch ko) : vcpuAt (updK σ p ko) p = none := by
  cases ko <;> simp [vcpuAt, updK] <;> exact absurd rfl (h _)

theorem asidPoolOf_updK_ne {σ : State Z} {p x : ObjRef} {ko : KernelObject} (h : x ≠ p) :
    asidPoolOf (updK σ p ko) x = asidPoolOf σ x := by
  simp [asidPoolOf, updK, Function.update_of_ne h]

theorem asidPoolOf_updK_self {σ : State Z} {p : ObjRef} {ko : KernelObject} (h : NonArch ko) :
    asidPoolOf (updK σ p ko) p = none := by
  cases ko <;> simp [asidPoolOf, updK] <;> exact absurd rfl (h _)

theorem hwVcpuOf_updK_ne {σ : State Z} {p x : ObjRef} {ko : KernelObject} (h : x ≠ p) :
    hwVcpuOf (updK σ p ko) x = hwVcpuOf σ x := by
  unfold hwVcpuOf; rw [vcpuAt_updK_ne h]; rfl

theorem hwVcpuOf_updK_self {σ : State Z} {p : ObjRef} {ko : KernelObject} (h : NonArch ko) :
    hwVcpuOf (updK σ p ko) p = none := by
  unfold hwVcpuOf; rw [vcpuAt_updK_self h]; rfl

/-! ### `StatesEquivFor` -/

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Z}

/-- Both runs write the same non-architecture object at `p`. -/
theorem write_same (h : StatesEquivFor P Q R S s t) (p : ObjRef) {ko : KernelObject} (hko : NonArch ko) :
    StatesEquivFor P Q R S (updK s p ko) (updK t p ko) where
  kheap := fun x hx => by
    by_cases e : x = p
    · subst e; simp [updK]
    · simp [updK, Function.update_of_ne e, h.kheap x hx]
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
    by_cases e : q = p
    · subst e
      rw [asidPoolOf_updK_self hko, asidPoolOf_updK_self hko]
      exact ⟨Iff.rfl, fun x y hx _ => by simp at hx⟩
    · rw [asidPoolOf_updK_ne e, asidPoolOf_updK_ne e]; exact ⟨h3, h4⟩
  hyp := fun x hx => by
    obtain ⟨a, b, c⟩ := h.hyp x hx
    refine ⟨a, b, ?_⟩
    by_cases e : x = p
    · subst e; rw [hwVcpuOf_updK_self hko, hwVcpuOf_updK_self hko]
    · rw [hwVcpuOf_updK_ne e, hwVcpuOf_updK_ne e]; exact c
  fpu := h.fpu
  releaseQueue := h.releaseQueue

/-- The runs write (possibly different) non-architecture objects at `p`, which the equivalence does not observe. -/
theorem write_unobs (h : StatesEquivFor P Q R S s t) {p : ObjRef} (hp : ¬ P p) {ko ko' : KernelObject}
    (hko : NonArch ko) (hko' : NonArch ko') : StatesEquivFor P Q R S (updK s p ko) (updK t p ko') where
  kheap := fun x hx => by
    have e : x ≠ p := fun e => hp (e ▸ hx)
    simp [updK, Function.update_of_ne e, h.kheap x hx]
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
    by_cases e : q = p
    · subst e
      rw [asidPoolOf_updK_self hko, asidPoolOf_updK_self hko']
      exact ⟨Iff.rfl, fun x y hx _ => by simp at hx⟩
    · rw [asidPoolOf_updK_ne e, asidPoolOf_updK_ne e]; exact ⟨h3, h4⟩
  hyp := fun x hx => by
    obtain ⟨a, b, c⟩ := h.hyp x hx
    have e : x ≠ p := fun e => hp (e ▸ hx)
    exact ⟨a, b, by rw [hwVcpuOf_updK_ne e, hwVcpuOf_updK_ne e]; exact c⟩
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

/-! ### `ReadsEquiv`, `AffectsEquiv` -/

theorem ReadsEquiv.write_same {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (p : ObjRef) {ko : KernelObject}
    (hko : NonArch ko) : ReadsEquiv aag (updK s p ko) (updK t p ko) :=
  { h with states := fun d hd => StatesEquivFor.write_same (h.states d hd) p hko }

/-- Different non-architecture objects at an unreadable `p`. -/
theorem ReadsEquiv.write_unobs {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) {p : ObjRef} {ko ko' : KernelObject}
    (hko : NonArch ko) (hko' : NonArch ko') (hp : ¬ aag.canRead p) : ReadsEquiv aag (updK s p ko) (updK t p ko') :=
  { h with states := fun d hd => StatesEquivFor.write_unobs (h.states d hd) (fun e => hp (by
      have e' : aag.objAbs p = d := e
      show SubjectReads aag.policy aag.subject (aag.objAbs p)
      rw [e']; exact hd)) hko hko' }

theorem AffectsEquiv.write_same {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (p : ObjRef)
    {ko : KernelObject} (hko : NonArch ko) : AffectsEquiv aag l (updK s p ko) (updK t p ko) :=
  fun hc => StatesEquivFor.write_same (h hc) p hko

/-- Different non-architecture objects at a `p` that is neither readable by `l` nor affectable. -/
theorem AffectsEquiv.write_unobs {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) {p : ObjRef}
    {ko ko' : KernelObject} (hko : NonArch ko) (hko' : NonArch ko') (hp : ¬ aag.canAffect l p) :
    AffectsEquiv aag l (updK s p ko) (updK t p ko') :=
  fun hc => StatesEquivFor.write_unobs (h hc) (fun e => hp ⟨hc, e⟩) hko hko'

/-! ### Observed objects are equal -/

/-- An object the subject reads, or that the observer `l` reads while the subject can affect `l`, is equal in the two runs. -/
theorem kheap_eq_of_obs {aag : PASA L} {l : L} {s t : State Z} (hr : ReadsEquiv aag s t) (ha : AffectsEquiv aag l s t)
    {p : ObjRef} (hp : aag.canRead p ∨ aag.canAffect l p) : s.kheap p = t.kheap p := by
  rcases hp with hp | ⟨hc, hp⟩
  · exact (hr.states _ hp).kheap p rfl
  · exact (ha hc).kheap p hp

end

end Fl4ProofsA64.P4
