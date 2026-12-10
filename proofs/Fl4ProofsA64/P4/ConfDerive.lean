/-
P4 (DESIGN.md §9), confidentiality **C3x-B, `deriveCap`** (l4v `derive_cap_rev`).

`deriveCap slot cap` is a function of `cap`, except for an Untyped cap, whose copy needs `slot` to have no CDT child (`ensureNoChildren`).
The CDT is compared only on the readable slots, but the children of a slot of the subject's label are the subject's own: a CDT edge is a
`control` edge (`StateObjsToPolicy.cdt`), and the subject has `control` only over itself (`PolicyWf`). So under `PasRefined` in both runs
the "has a child" test is the same: `deriveCap_sim` (`NdSimE`).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfCapInsert
import Fl4ProofsA64.P4.ConfInvGenLemmas

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {Z : Type} [StateExt Z] [ExtView Z]

/-- A computation with one outcome that keeps the state, and a result equal in two states, is `NdSim`. -/
theorem NdSim.of_det {S α : Type} {m : NonDet S α} {r : S → α} (hm : ∀ σ, m σ = ({(r σ, σ)}, False)) {s t : S} (h : r s = r t) :
    NdSim m s t := by
  have hp := NdSim.pure (r s) s t
  unfold NdSim NdDet at hp ⊢
  rw [hm s, hm t, ← h]
  simpa [NonDet.pure] using hp

theorem archDeriveCap_sim {s t : State Z} (c : ArchCap) : NdSimE (archDeriveCap c : SEMonad Z Cap) s t := by
  unfold archDeriveCap
  split
  all_goals first
    | exact NdSimE.returnOk _ s t
    | exact NdSimE.throwError _ s t
    | (rename_i e
       cases e <;> simp only [ExtArchCap.deriveWith] <;>
         first | exact NdSimE.returnOk _ s t | exact NdSimE.throwError _ s t |
           (split <;> first | exact NdSimE.returnOk _ s t | exact NdSimE.throwError _ s t))

/-- A child of a slot of the subject's label is the subject's. -/
theorem cdt_child_owned {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {slot c : CslotPtr}
    (h : σ.cdt c = some slot) (hs : aag.objAbs slot.1 = aag.subject) : aag.objAbs c.1 = aag.subject := by
  have := hp.objs _ _ _ (StateObjsToPolicy.cdt slot c h)
  rw [hs] at this
  exact (hp.wf.1 _ this).symm

theorem ensureNoChildren_sim (aag : PASA L) (l : L) {s t : State Z} (hps : PasRefined aag s) (hpt : PasRefined aag t)
    (hI : ReadsEquiv aag s t) {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject) :
    NdSimE (ensureNoChildren (Z := Z) slot : SEMonad Z Unit) s t := by
  have hrun : ∀ σ : State Z, ExceptT.run (ensureNoChildren (Z := Z) slot) σ =
      ({(if (∃ c, σ.cdt c = some slot) then (Except.error SyscallError.revokeFirst : Except SyscallError Unit) else Except.ok (), σ)}, False) := by
    intro σ
    unfold ensureNoChildren
    rw [Fl4ProofsA64.P3.Endp.runE_liftE_bindAD (show (NonDet.gets fun s : State Z => s.cdt) σ = ({(σ.cdt, σ)}, False) from rfl)]
    unfold NonDetE.whenE
    by_cases hP : ∃ c, σ.cdt c = some slot
    · rw [if_pos hP, if_pos hP]; rfl
    · rw [if_neg hP, if_neg hP]; rfl
  refine NdSim.of_det (r := fun σ => if (∃ c, σ.cdt c = some slot) then (Except.error SyscallError.revokeFirst : Except SyscallError Unit) else Except.ok ()) hrun ?_
  have hiff : (∃ c, s.cdt c = some slot) ↔ (∃ c, t.cdt c = some slot) := by
    have hrd : aag.canRead slot.1 := canRead_of_owned hown
    constructor
    · rintro ⟨c, hc⟩
      have hco := cdt_child_owned hps hc hown
      have := (hI.states _ (canRead_of_owned hco)).cdt c rfl
      have h2 : s.cdt c = t.cdt c := this
      exact ⟨c, by rw [← h2]; exact hc⟩
    · rintro ⟨c, hc⟩
      have hco := cdt_child_owned hpt hc hown
      have := (hI.states _ (canRead_of_owned hco)).cdt c rfl
      have h2 : s.cdt c = t.cdt c := this
      exact ⟨c, by rw [h2]; exact hc⟩
  simp only [hiff]

theorem deriveCap_sim (aag : PASA L) (l : L) {s t : State Z} (hps : PasRefined aag s) (hpt : PasRefined aag t)
    (hI : ReadsEquiv aag s t) {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject) (cap : Cap) :
    NdSimE (deriveCap slot cap : SEMonad Z Cap) s t := by
  unfold deriveCap
  cases cap <;> first
    | exact archDeriveCap_sim _
    | exact NdSimE.bind (ensureNoChildren_sim aag l hps hpt hI hown) (fun _ _ => NdSimE.returnOk _ s t)
    | exact NdSimE.returnOk _ s t

/-- A user frame stays one when `setCap` rewrites a CNode or TCB. -/
theorem setCap_inUserFrame {σ : State Unit} {c : Cap} {p : ObjRef} {cref : CnodeIndex} {x : Unit × State Unit}
    (h : x ∈ ((setCap c (p, cref) : SMonad Unit Unit) σ).1) {a : Word} (ha : inUserFrame a σ) : inUserFrame a x.2 := by
  obtain ⟨ko, ko', hk, hup, ex⟩ := setCap_mem h
  rw [ex]
  refine Fl4ProofsA64.P3.Endp.inUserFrame_updK hk (fun sz hd => ?_) a ha
  subst hd
  cases ko' <;> simp only [CapSlotUpd] at hup

theorem setUntypedCapAsFull_inUserFrame {σ : State Unit} {srcCap newCap : Cap} {p : ObjRef} {cref : CnodeIndex} {x : Unit × State Unit}
    (h : x ∈ ((setUntypedCapAsFull srcCap newCap (p, cref) : SMonad Unit Unit) σ).1) {a : Word} (ha : inUserFrame a σ) :
    inUserFrame a x.2 := by
  unfold setUntypedCapAsFull at h
  split at h
  · exact setCap_inUserFrame h ha
  · rw [(Prod.mk.inj (pure_mem h)).2]; exact ha

theorem capInsert_inUserFrame {σ : State Unit} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State Unit}
    (h : x ∈ ((capInsert newCap src dest : SMonad Unit Unit) σ).1) {a : Word} (ha : inUserFrame a σ) : inUserFrame a x.2 := by
  obtain ⟨p, cref⟩ := src
  obtain ⟨dp, dcref⟩ := dest
  obtain ⟨srcCap, s5, s6, sp, dO, hsc, hdc, h5, h6, hdo, hsp, ex⟩ := capInsert_decomp h
  have h5' := setUntypedCapAsFull_inUserFrame h5 ha
  have h6' := setCap_inUserFrame h6 h5'
  rw [ex]
  exact h6'

end

end Fl4ProofsA64.P4
