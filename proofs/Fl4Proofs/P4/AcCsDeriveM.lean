/-
P4 (DESIGN.md §9), S2a, AArch64: **`deriveCap` only removes authority** (monadic: `ensureNoChildren`, `archDeriveCap`).
No premises.
-/
import Fl4Proofs.P4.AcCsDecode

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- An unmapped copy of a frame cap confers what the frame cap does, and no ASID. -/
theorem authDerived_frame_unmapped {c : Cap} {p : ObjRef} {R : CapRights} {sz : VMPageSize} {d : Bool} {m : VMMapType}
    (hrefs : ∀ o, o ∈ objRefsAc (.archObjectCap (.pageCap d p R m sz none)) → o ∈ objRefsAc c)
    (hauth : ∀ a, a ∈ capAuthConferred (.archObjectCap (.pageCap d p R m sz none)) → a ∈ capAuthConferred c) :
    AuthDerived (.archObjectCap (.pageCap d p R m sz none)) c :=
  AuthDerived.of_parts hrefs hauth (fun o h => by simp [untypedRange] at h) (fun r r' h => by cases h)
    (fun a asid h ha => by cases h; simp [acapAsid] at ha) (fun i h => by simp [capIrqsControlled] at h)

theorem deriveCap_derived {σ : State Z} {slot : CslotPtr} {cap c' : Cap} {s' : State Z}
    (h : (Except.ok c', s') ∈ ((deriveCap slot cap : SEMonad Z Cap) σ).1) : AuthDerived c' cap ∧ s' = σ := by
  have ret : ∀ {d : Cap}, (Except.ok c', s') ∈ ((NonDetE.returnOk d : SEMonad Z Cap) σ).1 → c' = d ∧ s' = σ := by
    intro d hd
    have := returnOkE_mem hd
    simp at this
    exact this
  unfold deriveCap at h
  cases cap with
  | archObjectCap a =>
    simp only at h
    unfold archDeriveCap at h
    cases a with
    | eptCap p l md =>
      cases md with
      | none => have := throwE_mem h; simp at this
      | some m => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.refl _, rfl⟩
    | pageTableCap p md =>
      cases md with
      | none => have := throwE_mem h; simp at this
      | some m => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.refl _, rfl⟩
    | pageDirectoryCap p md =>
      cases md with
      | none => have := throwE_mem h; simp at this
      | some m => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.refl _, rfl⟩
    | pdPointerTableCap p md =>
      cases md with
      | none => have := throwE_mem h; simp at this
      | some m => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.refl _, rfl⟩
    | pml4Cap p md =>
      cases md with
      | none => have := throwE_mem h; simp at this
      | some m => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.refl _, rfl⟩
    | pageCap d p R mt sz md =>
      obtain ⟨rfl, rfl⟩ := ret h
      exact ⟨authDerived_frame_unmapped (fun _ h => h) (fun _ h => h), rfl⟩
    | ioPortControlCap => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.null _, rfl⟩
    | _ => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.refl _, rfl⟩
  | untypedCap d p b f =>
    simp only at h
    unfold ensureNoChildren at h
    rcases bindE_mem h with ⟨a1, s1, h1, h2⟩ | ⟨e, s1, _, h2⟩
    · rcases bindE_mem h1 with ⟨a2, s2, h2', h3⟩ | ⟨e, s2, _, h3⟩
      · obtain ⟨a3, s3, h3', e3⟩ := liftE_mem h2'
        have e4 : (a3, s3) = (σ.cdt, σ) := h3'
        have e5 : (Except.ok a2, s2) = (Except.ok a3, s3) := e3
        simp at e4 e5
        obtain ⟨rfl, rfl⟩ := e4
        obtain ⟨rfl, rfl⟩ := e5
        obtain ⟨-, e6⟩ := whenE_throw_ok h3
        subst e6
        obtain ⟨rfl, rfl⟩ := ret h2
        exact ⟨AuthDerived.refl _, rfl⟩
      · simp at h3
    · simp at h2
  | zombie p b n => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.null _, rfl⟩
  | irqControlCap => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.null _, rfl⟩
  | _ => obtain ⟨rfl, rfl⟩ := ret h; exact ⟨AuthDerived.refl _, rfl⟩

end

end Fl4Proofs.P4
