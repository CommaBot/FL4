/-
P4 (DESIGN.md §9), confidentiality **C4 decode, the dispatch** (l4v `decode_invocation_reads_respects`): `decodeInvocation firstPhase label args capIndex slot cap excaps buffer`
behaves identically in two `ReadsEquiv`-related states (`NdSimE`), for a cap held in a slot of the subject and extra caps read from the subject's slots.

The thirteen arms: endpoint / notification / reply: no reads; IRQ control / handler, domain, scheduling context and control, CNode, untyped, TCB: the decoders of
`ConfDecodeIrqDom`, `ConfDecodeSc`, `ConfDecodeCNode`, `ConfDecodeUntyped`, `ConfDecodeTcb`, their premises built from the held caps here (`heldThread_read`, `heldSc_read`,
`heldNtfn_read`, `cnodeCap_owned`). The arch arm (`archDecodeInvocation`: frames, page tables, ASID, VCPU, SGI) is **C6**: it is the named hypothesis **`harch`** [S] (the arch
decoders respect reads), closed by C6.

Premises of the top, each **guarded by the cap constructor it is for** (so the theorem applies to an endpoint or TCB cap without the arch or domain premises): `cur` (the current thread is readable: it is the invoker), `hdl` / `hst` ([S], domain cap: the domain schedule is not in `ReadsEquiv`; **removed when C5 adds `domainList` / `domainStartIndex` to `ReadsEquiv` as shared fields**), the IRQ states (derived: `irqControl_read`, holding the IRQ control cap gives `control` over every IRQ label, which `PolicyWf` clause 1 puts in the subject's label), `bound` ([P], `ScDecRd.bound`: the thread bound to a readable scheduling context is readable: not in the policy), `fin` ([S], thread cap, `FinalAgree`:
finality of a readable-slot cap, for `setSpace` / `configure`), `harch` ([S], arch cap, C6). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfDecodeTcb
import Fl4ProofsA64.P4.ConfDecodeIrqDom
import Fl4ProofsA64.P4.ConfDecodeCNode
import Fl4ProofsA64.P4.ConfDecodeUntyped

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {Z : Type} [StateExt Z] [ExtView Z]

/-- The premises of the dispatch (module docstring). -/
structure DecTop (aag : PASA L) (s s' : State Z) (slot : CslotPtr) (cap : Cap) (excaps : List (Cap × CslotPtr)) : Prop where
  held : aag.objAbs slot.1 = aag.subject ∧ capsOfState s slot = some cap
  exs : ∀ ec ∈ excaps, aag.objAbs ec.2.1 = aag.subject ∧ capsOfState s ec.2 = some ec.1
  cur : aag.canRead s.curThread
  hdl : cap = .domainCap → s.domainList = s'.domainList
  hst : cap = .domainCap → s.domainStartIndex = s'.domainStartIndex
  bound : ∀ sc scp sc' n t, cap = .schedContextCap sc scp → s.kheap sc = some (.schedContext sc' n) → sc'.scTcb = some t → aag.canRead t
  fin : ∀ t, cap = .threadCap t → FinalAgree aag s s'

theorem decodeInvocation_sim (aag : PASA L) (l : L) {s s' : State Z} (hp : PasRefined aag s) (hp' : PasRefined aag s')
    (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (firstPhase : Bool) (label : Data) (args : List Data) (capIndex : CapRef)
    (slot : CslotPtr) (cap : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (hr : DecTop aag s s' slot cap excaps)
    (harch : ∀ a, cap = .archObjectCap a → NdSimE (archDecodeInvocation label args capIndex slot a excaps : SEMonad Z ArchInvocation) s s') :
    NdSimE (decodeInvocation firstPhase label args capIndex slot cap excaps buffer : SEMonad Z Invocation) s s' := by
  have hex' : ∀ c ∈ excaps.map Prod.fst, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState s ptr = some c := by
    intro c hc
    obtain ⟨ec, hec, rfl⟩ := List.mem_map.1 hc
    exact ⟨ec.2, hr.exs ec hec⟩
  have hroot : ∀ c ∈ excaps.map Prod.fst, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro c hc o r g hcg
    obtain ⟨ptr, hown, hcs⟩ := hex' c hc
    subst hcg
    exact hp.cnodeCap_owned hown hcs
  unfold decodeInvocation
  cases cap
  case endpointCap ptr badge rights =>
    exact NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.throwError _ s s')
  case notificationCap ptr badge rights =>
    exact NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.throwError _ s s')
  case replyCap r rr => exact NdSimE.returnOk _ s s'
  case irqControlCap =>
    exact NdSimE.bind (decodeIrqControlInvocation_sim aag l hp hI hA (irqControl_read hp hr.held.1 hr.held.2) label args slot hroot) (fun _ _ => NdSimE.returnOk _ s s')
  case irqHandlerCap irq =>
    exact NdSimE.bind (decodeIrqHandlerInvocation_sim label irq excaps) (fun _ _ => NdSimE.returnOk _ s s')
  case threadCap t =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    refine NdSimE.bind ?_ (fun _ _ => NdSimE.returnOk _ s s')
    exact decodeTcbInvocation_sim hp hp' hI hA
      { exs := hr.exs, tgt := heldThread_read hp hr.held.1 hr.held.2, cur := hr.cur, fin := hr.fin t rfl } label args slot
  case domainCap =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    exact NdSimE.bind (decodeDomainInvocation_sim (hr.hdl rfl) (hr.hst rfl) label args excaps) (fun _ _ => NdSimE.returnOk _ s s')
  case schedContextCap sc scp =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    refine NdSimE.bind (decodeSchedContextInvocation_sim aag l hI hA
      (excaps := excaps.map Prod.fst) ⟨heldSc_read hp hr.held.1 hr.held.2, ?_, fun sc' n t h1 h2 => hr.bound sc scp sc' n t rfl h1 h2, hr.cur⟩ label) (fun _ _ => NdSimE.returnOk _ s s')
    intro c hc
    obtain ⟨ptr, hown, hcs⟩ := hex' c hc
    exact ⟨fun t h => by subst h; exact heldThread_read hp hown hcs, fun n b r h => by subst h; exact heldNtfn_read hp hown hcs⟩
  case schedControlCap =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    exact NdSimE.bind (decodeSchedControlInvocationFlags_sim label args _) (fun _ _ => NdSimE.returnOk _ s s')
  case cnodeCap o r g =>
    refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun _ => ?_)
    exact NdSimE.bind (decodeCnodeInvocation_sim aag l hp hp' hI hA label args
      (fun o' r' g' h => by cases h; exact hp.cnodeCap_owned hr.held.1 hr.held.2) hex') (fun _ _ => NdSimE.returnOk _ s s')
  case untypedCap dev p sz fi =>
    exact NdSimE.bind (decodeUntypedInvocation_sim aag l hp hp' hI hA label args hr.held.1 hex') (fun _ _ => NdSimE.returnOk _ s s')
  case archObjectCap a =>
    exact NdSimE.bind (harch a rfl) (fun _ _ => NdSimE.returnOk _ s s')
  all_goals exact NdSimE.throwError _ s s'

end

end Fl4ProofsA64.P4
