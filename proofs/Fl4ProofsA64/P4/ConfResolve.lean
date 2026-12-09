/-
P4 (DESIGN.md §9), confidentiality **C3i, the CSpace walk** (l4v `resolve_address_bits_reads_respects`).

`resolveAddressBits' (cap, ref)` from a CNode cap of the subject's label behaves identically (`NdSimE`) in two related states: the walk
reads the slot contents of CNodes, each one the subject's own (`PasRefined.cnodeCap_owned`, the same ownership induction as
`resolveAddressBits'_owned`), an owned object is readable, so `ReadsEquiv`/`AffectsEquiv` make the object equal in both states and the
slot read (`getCap`) agrees. Induction on the length of the address, as the spec's own termination argument.

Hypotheses: `PasRefined aag s` (one of the two states), the starting cap's object is the subject's. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfLkpBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- An object of the subject's label is readable. -/
theorem canRead_of_owned {aag : PASA L} {o : ObjRef} (ho : aag.objAbs o = aag.subject) : aag.canRead o := by
  show SubjectReads aag.policy aag.subject (aag.objAbs o)
  rw [ho]; exact SubjectReads.lrefl

theorem resolve_sim (aag : PASA L) (l : L) {s s' : State Z} (hp : PasRefined aag s) (hI : ReadsEquiv aag s s')
    (hA : AffectsEquiv aag l s s') :
    ∀ (n : Nat) (cap : Cap) (ref : CapRef), ref.length ≤ n → (∃ o r g, cap = .cnodeCap o r g ∧ aag.objAbs o = aag.subject) →
      NdSimE (resolveAddressBits' (cap, ref) : LFMonad Z (CslotPtr × CapRef)) s s' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro cap ref hn ⟨o, r, g, hc, ho⟩
    subst hc
    unfold resolveAddressBits'
    dsimp only
    by_cases h0 : r + g.length = 0
    · rw [dif_pos h0]; exact NdSimE.liftE (NdSim.fail s s')
    · rw [dif_neg h0]
      refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s s')) (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s s')) (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun offset _ => ?_)
      refine NdSimE.dite (fun _ => NdSimE.returnOk _ s s') (fun hr => ?_)
      have hk : s.kheap o = s'.kheap o := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned ho))
      refine NdSimE.bind (NdSimE.liftE (NdSim.ofGetCap (o, offset) hk)) (fun nc hnc => ?_)
      obtain ⟨a5, s5, h5, e5⟩ := liftE_mem (σ := s) hnc
      obtain ⟨hcaps, e6⟩ := getCap_memC h5
      have e7 : (Except.ok nc, s) = (Except.ok a5, s5) := e5
      simp at e7
      obtain ⟨rfl, rfl⟩ := e7
      refine NdSimE.ite (fun hcn => ?_) (fun _ => NdSimE.returnOk _ s s')
      cases nc <;> simp [isCnodeCap] at hcn
      rename_i o' r' g'
      have ho' := hp.cnodeCap_owned ho hcaps
      have hlen : (ref.drop (r + g.length)).length < n := by
        simp only [List.length_drop]
        have : ref.drop (r + g.length) ≠ [] := hr
        have h1 : 0 < (ref.drop (r + g.length)).length := List.length_pos_iff.mpr this
        simp only [List.length_drop] at h1
        omega
      exact ih _ hlen _ _ le_rfl ⟨o', r', g', rfl, ho'⟩

end

end Fl4ProofsA64.P4
