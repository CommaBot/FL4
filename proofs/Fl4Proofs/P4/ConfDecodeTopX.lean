/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, the dispatch** (l4v `decode_invocation_reads_respects`): `decodeInvocation`
behaves identically in two related states for a cap held in a slot of the subject and extra caps read from the subject's slots
(`decodeInvocation_sim`, and `decodeInvocation_rr` in two-run form).

All arms are covered, the arch arm included (`archDecodeInvocation_sim`). `DecTop` holds the premises, each guarded by the cap it is for:
`held`, `exs`, `cur` (derivable from `PasRefined` and the lookup); [S] `bound` (SchedContext cap, **`yieldTo` only**: the thread bound to the
context is readable — the seL4-MCS one-bit priority channel); [S] `fin` (`FinalAgree`: a thread cap, or the unmap invocation of a PT / PD / PDPT cap); arch cap: `RootAlignedA`,
`VsAligned`, and [S] the user PML4 index of a mapped frame cap. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeArchX3
import Fl4Proofs.P4.ConfDecodeIrqDomX
import Fl4Proofs.P4.ConfDecodeTcbX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The premises of the dispatch (module docstring). -/
structure DecTop (aag : PASX L) (s s' : State DetExt) (label : Data) (slot : CslotPtr) (cap : Cap)
    (excaps : List (Cap × CslotPtr)) : Prop where
  held : aag.objAbs slot.1 = aag.subject ∧ capsOfState s slot = some cap
  exs : HeldEx aag s excaps
  cur : aag.canRead s.curThread
  bound : ∀ sc scp, cap = .schedContextCap sc scp → genInvocationType label = .schedContextYieldTo → ScBound aag s sc
  fin : (∀ t, cap = .threadCap t → FinalAgree aag s s') ∧ (∀ a, cap = .archObjectCap a → UnmapDecode label a → FinalAgree aag s s')
  vs : ∀ a, cap = .archObjectCap a → RootAlignedA s ∧ VsAligned s ∧
    ∀ asid v, pageMapped a = some (asid, v) → UserPml4 (ucast 9 (getPml4Index v))

/-- **`decode_invocation_reads_respects`**. -/
theorem decodeInvocation_sim (aag : PASX L) {l : L} {s s' : State DetExt} (hp : PasRefined aag s) (hp' : PasRefined aag s')
    (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (firstPhase : Bool) (label : Data) (args : List Data)
    (capIndex : CapRef) (slot : CslotPtr) (cap : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef)
    (hr : DecTop aag s s' label slot cap excaps) :
    NdSimE (decodeInvocation firstPhase label args capIndex slot cap excaps buffer : SEMonad DetExt Invocation) s s' := by
  have hex' : ∀ c ∈ excaps.map Prod.fst, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState s ptr = some c := by
    intro c hc
    obtain ⟨ec, hec, rfl⟩ := List.mem_map.1 hc
    exact ⟨ec.2, hr.exs ec hec⟩
  have hroot : ∀ c ∈ excaps.map Prod.fst, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro c hc o r g hcg
    obtain ⟨ptr, hown, hcs⟩ := hex' c hc
    subst hcg
    exact hp.cnodeCap_owned hown hcs
  unfold decodeInvocation NonDetE.liftME
  cases cap with
  | endpointCap ptr badge rights => exact NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.throwError _ s s')
  | notificationCap ptr badge rights => exact NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.throwError _ s s')
  | replyCap r rr => exact NdSimE.returnOk _ s s'
  | irqControlCap =>
    exact NdSimE.bind (decodeIrqControlInvocation_sim aag l hp hI hA (irqControl_read hp hr.held.1 hr.held.2) label args slot hroot)
      (fun _ _ => NdSimE.returnOk _ s s')
  | irqHandlerCap irq =>
    exact NdSimE.bind (decodeIrqHandlerInvocation_sim label irq excaps) (fun _ _ => NdSimE.returnOk _ s s')
  | threadCap t =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    refine NdSimE.bind ?_ (fun _ _ => NdSimE.returnOk _ s s')
    exact decodeTcbInvocation_sim hp hp' hI hA
      { exs := hr.exs, tgt := heldThread_read hp hr.held.1 hr.held.2, cur := hr.cur, fin := hr.fin.1 t rfl } label args slot
  | domainCap =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    exact NdSimE.bind (decodeDomainInvocation_sim (congrArg Prod.fst hI.domSched) (congrArg (fun k => k.2.2) hI.domSched)
      label args excaps) (fun _ _ => NdSimE.returnOk _ s s')
  | schedContextCap sc scp =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    refine NdSimE.bind (decodeSchedContextInvocation_sim aag l hI hA (excaps := excaps.map Prod.fst)
      ⟨heldSc_read hp hr.held.1 hr.held.2, ?_, hr.cur⟩ label (hr.bound sc scp rfl)) (fun _ _ => NdSimE.returnOk _ s s')
    intro c hc
    obtain ⟨ptr, hown, hcs⟩ := hex' c hc
    exact ⟨fun t h => by subst h; exact heldThread_read hp hown hcs, fun n b r h => by subst h; exact heldNtfn_read hp hown hcs⟩
  | schedControlCap =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    exact NdSimE.bind (decodeSchedControlInvocationFlags_sim label args _) (fun _ _ => NdSimE.returnOk _ s s')
  | cnodeCap o r g =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    exact NdSimE.bind (decodeCnodeInvocation_sim aag l hp hp' hI hA label args
      (fun o' r' g' h => by cases h; exact hp.cnodeCap_owned hr.held.1 hr.held.2) hex') (fun _ _ => NdSimE.returnOk _ s s')
  | untypedCap dev p sz fi =>
    exact NdSimE.bind (decodeUntypedInvocation_sim aag l hp hp' hI hA label args hr.held.1 hex') (fun _ _ => NdSimE.returnOk _ s s')
  | archObjectCap a =>
    obtain ⟨hra, hal, hvu⟩ := hr.vs a rfl
    exact NdSimE.bind (archDecodeInvocation_sim aag hp hp' hra hal hI hA label args capIndex a (hr.fin.2 a rfl) hr.exs
      hr.held.1 hr.held.2 hvu) (fun _ _ => NdSimE.returnOk _ s s')
  | _ => exact NdSimE.throwError _ s s'

/-- Two-run form: the same decoded invocation or error, and the states stay related. -/
theorem decodeInvocation_rr (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hp' : PasRefined aag s')
    (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (firstPhase : Bool) (label : Data) (args : List Data)
    (capIndex : CapRef) (slot : CslotPtr) (cap : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef)
    (hr : DecTop aag s s' label slot cap excaps) :
    ERun aag l (decodeInvocation firstPhase label args capIndex slot cap excaps buffer : SEMonad DetExt Invocation) s s' := by
  intro x hx y hy
  obtain ⟨e, e1, e2⟩ := ndsim_unique
    (decodeInvocation_sim aag hp hp' hI hA firstPhase label args capIndex slot cap excaps buffer hr) hx hy
  rw [e1, e2]
  exact ⟨e, hI, hA⟩

end

end Fl4Proofs.P4
