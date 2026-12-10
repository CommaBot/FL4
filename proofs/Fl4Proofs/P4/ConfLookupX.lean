/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0b, CSpace lookups** (l4v `resolve_address_bits_reads_respects`,
`lookup_slot_for_thread_reads_respects`, `lookup_cap_reads_respects`, `lookup_cap_and_slot_reads_respects`,
`lookup_slot_for_cnode_op_reads_respects`).

`NdSimE`: for a thread of the subject's label the lookup behaves identically in two related states: every object it reads is the
subject's (`PasRefined.cnodeCap_owned`, `lookupSlotForThread_owned`), hence readable and equal. `lookupCap_rr` is the `ERun` form.
Hypotheses: `PasRefined` of one state, the equivalences, the ownership facts. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfLkpBaseX
import Fl4Proofs.P4.AcLookupS3b
import Fl4Proofs.P4.AcCsDecodeInv

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

section
variable {S ε ε' α : Type}

theorem NdSimE.handleE {m : NonDetE S ε α} {h : ε → NonDetE S ε' α} {s s' : S} (hm : NdSimE m s s')
    (hh : ∀ e, (Except.error e, s) ∈ (ExceptT.run m s).1 → NdSimE (h e) s s') : NdSimE (NonDetE.handleE m h) s s' := by
  show NdSim (NonDet.bind (ExceptT.run m) fun
    | .ok a => NonDet.pure (.ok a)
    | .error e => ExceptT.run (h e)) s s'
  refine NdSim.bind hm (fun r hr => ?_)
  cases r with
  | ok a => exact NdSim.pure _ s s'
  | error e => exact hh e hr

theorem NdSim.catch {m : NonDetE S ε α} {h : ε → NonDet S α} {s s' : S} (hm : NdSimE m s s')
    (hh : ∀ e, (Except.error e, s) ∈ (ExceptT.run m s).1 → NdSim (h e) s s') : NdSim (NonDetE.catch m h) s s' := by
  refine NdSim.bind hm (fun r hr => ?_)
  cases r with
  | ok a => exact NdSim.pure _ s s'
  | error e => exact hh e hr

end

variable {L : Type} [HasIoAbs L]

theorem xcl_kheap {aag : PASX L} {l : L} {s t : State DetExt} (hr : ReadsEquivX aag s t) (ha : AffectsEquivX aag l s t)
    {p : ObjRef} (hp : aag.canRead p ∨ aag.canAffect l p) : s.kheap p = t.kheap p := by
  rcases hp with hp | ⟨hc, hp⟩
  · exact (hr.states _ hp).kheap p rfl
  · exact (ha hc).kheap p hp

/-- An object of the subject's label is readable. -/
theorem canRead_of_owned {aag : PASX L} {o : ObjRef} (ho : aag.objAbs o = aag.subject) : aag.canRead o := by
  show SubjectReads aag.policy aag.subject (aag.objAbs o)
  rw [ho]; exact SubjectReads.lrefl

theorem resolve_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') :
    ∀ (n : Nat) (cap : Cap) (ref : CapRef), ref.length ≤ n → (∃ o r g, cap = .cnodeCap o r g ∧ aag.objAbs o = aag.subject) →
      NdSimE (resolveAddressBits' (cap, ref) : LFMonad DetExt (CslotPtr × CapRef)) s s' := by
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
      have hk : s.kheap o = s'.kheap o := xcl_kheap hI hA (Or.inl (canRead_of_owned ho))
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

theorem resolve_nonCnode {c : Cap} {ref : CapRef} (h : ∀ o r g, c ≠ .cnodeCap o r g) :
    (resolveAddressBits' (c, ref) : LFMonad DetExt (CslotPtr × CapRef)) = NonDetE.throwError .invalidRoot := by
  unfold resolveAddressBits'
  cases c <;> first | rfl | exact absurd rfl (h _ _ _)

theorem lookupSlotForThread_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') {thread : ObjRef} (hown : aag.objAbs thread = aag.subject) (cref : CapRef) :
    NdSimE (lookupSlotForThread thread cref : LFMonad DetExt (CslotPtr × CapRef)) s s' := by
  unfold lookupSlotForThread
  have hk : s.kheap thread = s'.kheap thread := xcl_kheap hI hA (Or.inl (canRead_of_owned hown))
  have hg : getTcb thread s = getTcb thread s' := by
    unfold getTcb readObject; rw [hk]
  refine NdSimE.bind (NdSimE.liftE (NdSim.getsThe (f := getTcb thread) hg)) (fun tcb htcb => ?_)
  obtain ⟨a, s2, ha, e2⟩ := liftE_mem (σ := s) htcb
  obtain ⟨hx, es⟩ := getsThe_mem' ha
  have e3 : (Except.ok tcb, s) = (Except.ok a, s2) := e2
  simp at e3
  obtain ⟨rfl, rfl⟩ := e3
  have hk' := getTcb_some hx
  have hcaps : capsOfState s (thread, tcbCnodeIndex 0) = some tcb.tcbCtable := by
    simp [capsOfState, hk', capOf, tcbCnodeMap_ctableB]
  unfold resolveAddressBits
  by_cases hcn : ∃ o r g, tcb.tcbCtable = .cnodeCap o r g
  · obtain ⟨o, r, g, hct⟩ := hcn
    rw [hct] at hcaps ⊢
    have ho := hp.cnodeCap_owned (ptr := (thread, tcbCnodeIndex 0)) hown hcaps
    exact resolve_sim aag l hp hI hA _ _ _ le_rfl ⟨o, r, g, rfl, ho⟩
  · rw [resolve_nonCnode (fun o r g h => hcn ⟨o, r, g, h⟩)]
    exact NdSimE.throwError _ s s'

theorem lookupCap_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') {thread : ObjRef} (hown : aag.objAbs thread = aag.subject) (ref : CapRef) :
    NdSimE (lookupCap thread ref : LFMonad DetExt Cap) s s' := by
  unfold lookupCap
  refine NdSimE.bind (lookupSlotForThread_sim aag l hp hI hA hown ref) (fun p hp' => ?_)
  obtain ⟨slot, rem⟩ := p
  have hown' := (lookupSlotForThread_owned hp hown (show (Except.ok (slot, rem), s) ∈ ((lookupSlotForThread thread ref : LFMonad DetExt _) s).1 from hp')).2
  have hk : s.kheap slot.1 = s'.kheap slot.1 := xcl_kheap hI hA (Or.inl (canRead_of_owned hown'))
  exact NdSimE.liftE (NdSim.ofGetCap slot hk)

theorem lookupCapAndSlot_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') {thread : ObjRef} (hown : aag.objAbs thread = aag.subject) (ref : CapRef) :
    NdSimE (lookupCapAndSlot thread ref : LFMonad DetExt (Cap × CslotPtr)) s s' := by
  unfold lookupCapAndSlot
  refine NdSimE.bind (lookupSlotForThread_sim aag l hp hI hA hown ref) (fun p hp' => ?_)
  obtain ⟨slot, rem⟩ := p
  have hown' := (lookupSlotForThread_owned hp hown (show (Except.ok (slot, rem), s) ∈ ((lookupSlotForThread thread ref : LFMonad DetExt _) s).1 from hp')).2
  have hk : s.kheap slot.1 = s'.kheap slot.1 := xcl_kheap hI hA (Or.inl (canRead_of_owned hown'))
  exact NdSimE.bind (NdSimE.liftE (NdSim.ofGetCap slot hk)) (fun _ _ => NdSimE.returnOk _ s s')

theorem lookupSlotForCnodeOp_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') (isSource : Bool) {croot : Cap} (hc : ∀ o r g, croot = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (ptr : CapRef) (depth : Nat) :
    NdSimE (lookupSlotForCnodeOp isSource croot ptr depth : SEMonad DetExt CslotPtr) s s' := by
  unfold lookupSlotForCnodeOp
  refine NdSimE.ite (fun hcn => ?_) (fun _ => NdSimE.throwError _ s s')
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s s')) (fun _ _ => ?_)
  unfold lookupErrorOnFailure
  refine NdSimE.handleE ?_ (fun e _ => NdSimE.throwError _ s s')
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun ptrbits _ => ?_)
  cases croot with
  | cnodeCap o r g =>
    refine NdSimE.bind (resolve_sim aag l hp hI hA ptrbits.length _ ptrbits le_rfl ⟨o, r, g, rfl, hc o r g rfl⟩) (fun p _ => ?_)
    obtain ⟨slot, rem⟩ := p
    cases rem <;> first | exact NdSimE.returnOk _ s s' | exact NdSimE.throwError _ s s'
  | _ => simp [isCnodeCap] at hcn

theorem lookupCap_rr (aag : PASX L) (l : L) {s t : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {thread : ObjRef} (hown : aag.objAbs thread = aag.subject) (ref : CapRef) :
    ERun aag l (lookupCap thread ref : LFMonad DetExt Cap) s t := by
  intro x hx y hy
  obtain ⟨e, e1, e2⟩ := ndsim_unique (lookupCap_sim aag l hp hI hA hown ref) hx hy
  rw [e1, e2]
  exact ⟨e, hI, hA⟩

end

end Fl4Proofs.P4
