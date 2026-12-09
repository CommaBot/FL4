/-
P4 (DESIGN.md §9), S2a, AArch64: **the CSpace walk stays inside the subject's objects** (l4v
`lookup_slot_for_thread_authorised`, `resolve_address_bits_authorised`, `lookup_slot_for_cnode_op_authorised`).

* a toolbox for the exception monad `NonDetE` (`bindE_mem`, `liftE_mem`, `returnOk_mem`, `throw_mem`);
* `PasRefined.cap_ref_owned`: a CNode / thread / Untyped cap held in a slot of an object of the subject's label names
  objects of the subject's label (the `control` edge and `PolicyWf`'s first clause);
* `resolveAddressBits'_owned`: every slot a walk from a CNode cap of the subject's label returns lies in an object of the
  subject's label, and the walk leaves the state alone.

No premises.
-/
import Fl4ProofsA64.P4.AcCsDerive

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ## The exception monad -/

theorem returnOkE_mem {ε α : Type} {σ : State Z} {a : α} {y : Except ε α × State Z}
    (h : y ∈ ((NonDetE.returnOk a : NonDetE (State Z) ε α) σ).1) : y = (Except.ok a, σ) := h

theorem throwE_mem {ε α : Type} {σ : State Z} {e : ε} {y : Except ε α × State Z}
    (h : y ∈ ((NonDetE.throwError e : NonDetE (State Z) ε α) σ).1) : y = (Except.error e, σ) := h

theorem liftE_mem {ε α : Type} {σ : State Z} {m : SMonad Z α} {y : Except ε α × State Z}
    (h : y ∈ ((NonDetE.liftE m : NonDetE (State Z) ε α) σ).1) : ∃ a s', (a, s') ∈ (m σ).1 ∧ y = (Except.ok a, s') := by
  obtain ⟨⟨a, s'⟩, ha, hy⟩ := bind_mem h
  exact ⟨a, s', ha, hy⟩

theorem bindE_mem {ε α β : Type} {σ : State Z} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β}
    {y : Except ε β × State Z} (h : y ∈ ((m >>= f : NonDetE (State Z) ε β) σ).1) :
    (∃ a s', (Except.ok a, s') ∈ (m σ).1 ∧ y ∈ ((f a) s').1) ∨
    ∃ e s', (Except.error e, s') ∈ (m σ).1 ∧ y = (Except.error e, s') := by
  obtain ⟨⟨r, s'⟩, hr, hy⟩ := bind_mem h
  cases r with
  | error e => exact Or.inr ⟨e, s', hr, hy⟩
  | ok a => exact Or.inl ⟨a, s', hr, hy⟩

/-! ## Caps held by the subject name the subject's objects -/

/-- A cap that confers `control` and is held in a slot of an object of the subject's label names only objects of the
subject's label. -/
theorem PasRefined.cap_ref_owned {σ : State Z} (hp : PasRefined aag σ) {ptr : CslotPtr} {c : Cap}
    (hown : aag.objAbs ptr.1 = aag.subject) (hc : capsOfState σ ptr = some c) (ha : Auth.control ∈ capAuthConferred c)
    {o : ObjRef} (ho : o ∈ objRefsAc c) : aag.objAbs o = aag.subject := by
  have := hp.objs _ _ _ (.caps ptr c o .control hc ho ha)
  rw [hown] at this
  exact (hp.wf.1 _ this).symm

theorem PasRefined.cnodeCap_owned {σ : State Z} (hp : PasRefined aag σ) {ptr : CslotPtr} {o : ObjRef} {r : Nat}
    {g : List Bool} (hown : aag.objAbs ptr.1 = aag.subject) (hc : capsOfState σ ptr = some (.cnodeCap o r g)) :
    aag.objAbs o = aag.subject :=
  hp.cap_ref_owned hown hc (by simp [capAuthConferred]) (o := o) (by simp [objRefsAc, objRefs])

/-! ## The walk -/

theorem whenE_throw_ok {ε : Type} {P : Prop} [Decidable P] {σ : State Z} {e : ε} {a : Unit} {s' : State Z}
    (h : (Except.ok a, s') ∈ ((NonDetE.whenE P (NonDetE.throwError e) : NonDetE (State Z) ε Unit) σ).1) :
    ¬ P ∧ s' = σ := by
  unfold NonDetE.whenE at h
  by_cases hP : P
  · rw [if_pos hP] at h
    have := throwE_mem h
    simp at this
  · rw [if_neg hP] at h
    have := returnOkE_mem h
    simp at this
    exact ⟨hP, this⟩

theorem resolveAddressBits'_owned {σ : State Z} (hp : PasRefined aag σ) :
    ∀ (n : Nat) (cap : Cap) (ref : CapRef), ref.length ≤ n →
    (∃ o r g, cap = .cnodeCap o r g ∧ aag.objAbs o = aag.subject) →
    ∀ y ∈ ((resolveAddressBits' (cap, ref) : LFMonad Z (CslotPtr × CapRef)) σ).1, ∀ slot rem,
      y.1 = Except.ok (slot, rem) → y.2 = σ ∧ aag.objAbs slot.1 = aag.subject := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro cap ref hn ⟨o, r, g, hc, ho⟩ y hy slot rem hok
    subst hc
    unfold resolveAddressBits' at hy
    simp only at hy
    by_cases h0 : r + g.length = 0
    · rw [dif_pos h0] at hy
      obtain ⟨a, s', ha, _⟩ := liftE_mem hy
      simp [NonDet.fail] at ha
    · rw [dif_neg h0] at hy
      rcases bindE_mem hy with ⟨a1, s1, h1, hy1⟩ | ⟨e, s', _, hy'⟩
      · obtain ⟨-, e1⟩ := whenE_throw_ok h1
        subst e1
        rcases bindE_mem hy1 with ⟨a2, s2, h2, hy2⟩ | ⟨e, s', _, hy'⟩
        · obtain ⟨-, e2⟩ := whenE_throw_ok h2
          subst e2
          rcases bindE_mem hy2 with ⟨a3, s3, h3, hy3⟩ | ⟨e, s', _, hy'⟩
          · have e3 := returnOkE_mem h3
            simp at e3
            obtain ⟨-, e3⟩ := e3
            subst e3
            by_cases hr : ref.drop (r + g.length) = []
            · simp only [hr] at hy3
              simp only [dif_pos] at hy3
              have := returnOkE_mem hy3
              subst this
              simp at hok
              obtain ⟨rfl, rfl⟩ := hok
              exact ⟨rfl, ho⟩
            · simp only [dif_neg hr] at hy3
              rcases bindE_mem hy3 with ⟨nc, s4, h4, hy4⟩ | ⟨e, s', _, hy'⟩
              · obtain ⟨a5, s5, h5, e5⟩ := liftE_mem h4
                obtain ⟨hcaps, e6⟩ := getCap_memC h5
                simp only at hcaps e6
                have e7 : (Except.ok nc, s4) = (Except.ok a5, s5) := e5
                simp at e7
                obtain ⟨rfl, rfl⟩ := e7
                subst e6
                by_cases hcn : isCnodeCap nc = true
                · rw [if_pos hcn] at hy4
                  cases nc <;> simp [isCnodeCap] at hcn
                  rename_i o' r' g'
                  have ho' := hp.cnodeCap_owned ho hcaps
                  have hlen : (ref.drop (r + g.length)).length < n := by
                    simp only [List.length_drop]
                    have : ref.drop (r + g.length) ≠ [] := hr
                    have h1 : 0 < (ref.drop (r + g.length)).length := List.length_pos_iff.mpr this
                    simp only [List.length_drop] at h1
                    omega
                  exact ih _ hlen _ _ le_rfl ⟨o', r', g', rfl, ho'⟩ y hy4 slot rem hok
                · rw [if_neg hcn] at hy4
                  have := returnOkE_mem hy4
                  subst this
                  simp at hok
                  obtain ⟨rfl, rfl⟩ := hok
                  exact ⟨rfl, ho⟩
              · subst hy'
                simp at hok
          · subst hy'; simp at hok
        · subst hy'; simp at hok
      · subst hy'; simp at hok

end

end Fl4ProofsA64.P4
