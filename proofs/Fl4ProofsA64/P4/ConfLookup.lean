/-
P4 (DESIGN.md §9), confidentiality **C3i, the lookups built on the walk** (l4v `lookup_slot_for_thread_reads_respects`,
`lookup_cap_reads_respects`, `lookup_cap_and_slot_reads_respects`, `lookup_slot_for_cnode_op_reads_respects`).

`NdSimE`: the lookup behaves identically in two related states, for a **thread of the subject's label** (`aag.objAbs thread = aag.subject`):
its TCB (hence its CSpace root cap) is equal, the root cap names a subject CNode (`PasRefined.cnodeCap_owned`), the walk is `resolve_sim`,
and the slot it returns is a subject object (`lookupSlotForThread_owned`, the integrity lemma), so reading it agrees. For
`lookupSlotForCnodeOp` the root cap `croot` must name a subject CNode when it is a CNode cap (`hc`, as in
`lookupSlotForCnodeOp_owned'`).

Also here: `NdSimE.handleE` and `NdSim.catch` (the error handlers of `lookupErrorOnFailure`, `unifyFailure`, `emptyOnFailure`).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfResolve
import Fl4ProofsA64.P4.AcLookupS3b
import Fl4ProofsA64.P4.AcCsDecodeInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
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

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

theorem resolve_nonCnode {c : Cap} {ref : CapRef} (h : ∀ o r g, c ≠ .cnodeCap o r g) :
    (resolveAddressBits' (c, ref) : LFMonad Z (CslotPtr × CapRef)) = NonDetE.throwError .invalidRoot := by
  unfold resolveAddressBits'
  cases c <;> first | rfl | exact absurd rfl (h _ _ _)

theorem lookupSlotForThread_sim (aag : PASA L) (l : L) {s s' : State Z} (hp : PasRefined aag s) (hI : ReadsEquiv aag s s')
    (hA : AffectsEquiv aag l s s') {thread : ObjRef} (hown : aag.objAbs thread = aag.subject) (cref : CapRef) :
    NdSimE (lookupSlotForThread thread cref : LFMonad Z (CslotPtr × CapRef)) s s' := by
  unfold lookupSlotForThread
  have hk : s.kheap thread = s'.kheap thread := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown))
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

theorem lookupCap_sim (aag : PASA L) (l : L) {s s' : State Z} (hp : PasRefined aag s) (hI : ReadsEquiv aag s s')
    (hA : AffectsEquiv aag l s s') {thread : ObjRef} (hown : aag.objAbs thread = aag.subject) (ref : CapRef) :
    NdSimE (lookupCap thread ref : LFMonad Z Cap) s s' := by
  unfold lookupCap
  refine NdSimE.bind (lookupSlotForThread_sim aag l hp hI hA hown ref) (fun p hp' => ?_)
  obtain ⟨slot, rem⟩ := p
  have hown' := (lookupSlotForThread_owned hp hown (show (Except.ok (slot, rem), s) ∈ ((lookupSlotForThread thread ref : LFMonad Z _) s).1 from hp')).2
  have hk : s.kheap slot.1 = s'.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown'))
  exact NdSimE.liftE (NdSim.ofGetCap slot hk)

theorem lookupCapAndSlot_sim (aag : PASA L) (l : L) {s s' : State Z} (hp : PasRefined aag s) (hI : ReadsEquiv aag s s')
    (hA : AffectsEquiv aag l s s') {thread : ObjRef} (hown : aag.objAbs thread = aag.subject) (ref : CapRef) :
    NdSimE (lookupCapAndSlot thread ref : LFMonad Z (Cap × CslotPtr)) s s' := by
  unfold lookupCapAndSlot
  refine NdSimE.bind (lookupSlotForThread_sim aag l hp hI hA hown ref) (fun p hp' => ?_)
  obtain ⟨slot, rem⟩ := p
  have hown' := (lookupSlotForThread_owned hp hown (show (Except.ok (slot, rem), s) ∈ ((lookupSlotForThread thread ref : LFMonad Z _) s).1 from hp')).2
  have hk : s.kheap slot.1 = s'.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown'))
  exact NdSimE.bind (NdSimE.liftE (NdSim.ofGetCap slot hk)) (fun _ _ => NdSimE.returnOk _ s s')

theorem lookupSlotForCnodeOp_sim (aag : PASA L) (l : L) {s s' : State Z} (hp : PasRefined aag s) (hI : ReadsEquiv aag s s')
    (hA : AffectsEquiv aag l s s') (isSource : Bool) {croot : Cap} (hc : ∀ o r g, croot = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (ptr : CapRef) (depth : Nat) :
    NdSimE (lookupSlotForCnodeOp isSource croot ptr depth : SEMonad Z CslotPtr) s s' := by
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

end

end Fl4ProofsA64.P4
