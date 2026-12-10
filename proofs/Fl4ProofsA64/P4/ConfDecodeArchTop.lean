/-
P4 (DESIGN.md §9), confidentiality **C8-A3, stage S3b: the remaining arch decoders and the dispatcher** (l4v
`arch_decode_invocation_reads_respects`), and the top decoder without the `[S] harch` premise.

These decoders only read the message, the capabilities and, for `vcpuInjectIRQ`, the number of GIC list registers (`EquivHyp` on any
readable object). `decodeInvocation_sim_arch` keeps two premises of the arch arm: `RootAlignedA`, and for a normal page-table capability
[S] `FinalAgree`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDecodeArch2
import Fl4ProofsA64.P4.ConfDecodeTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {s t : State DetExt}

macro "nd_pure" : tactic => `(tactic| repeat' first
  | exact NdSimE.returnOk _ _ _
  | exact NdSimE.throwError _ _ _
  | exact NdSimE.liftE (NdSim.fail _ _)
  | exact NdSimE.liftE (NdSim.assert _ _ _)
  | refine NdSimE.whenE (fun _ => ?_)
  | refine NdSimE.unlessE (fun _ => ?_)
  | refine NdSimE.ite (fun _ => ?_) (fun _ => ?_)
  | refine NdSimE.bind ?_ (fun _ _ => ?_)
  | split)

/-- **The VCPU decoder**: `o` is any object the subject reads (it carries the list-register count). -/
theorem decodeVcpuInvocation_sim (hI : ReadsEquiv aag s t) {o : ObjRef} (ho : aag.objAbs o = aag.subject) (label : Word)
    (args : List Word) (cap : ArchCap) (extras : List (Cap × CslotPtr)) :
    NdSimE (decodeVcpuInvocation label args cap extras : SEMonad DetExt ArchInvocation) s t := by
  have hn : s.archState.armGicvcpuNumlistregs = t.archState.armGicvcpuNumlistregs :=
    ((hI.states _ (canRead_of_owned ho)).hyp o rfl).1
  unfold decodeVcpuInvocation decodeVcpuSetTcb decodeVcpuReadRegister decodeVcpuWriteRegister decodeVcpuInjectIrq decodeVcpuAckVppi
    archCheckIrq rangeCheck
  repeat' first
    | exact NdSimE.returnOk _ _ _
    | exact NdSimE.throwError _ _ _
    | exact NdSimE.liftE (NdSim.gets hn)
    | refine NdSimE.whenE (fun _ => ?_)
    | refine NdSimE.unlessE (fun _ => ?_)
    | refine NdSimE.ite (fun _ => ?_) (fun _ => ?_)
    | refine NdSimE.bind ?_ (fun _ _ => ?_)
    | split

theorem decodeSgiSignalInvocation_sim (cap : ArchCap) :
    NdSimE (decodeSgiSignalInvocation cap : SEMonad DetExt ArchInvocation) s t := by
  unfold decodeSgiSignalInvocation
  nd_pure

theorem decodeSmcInvocation_sim (label : Data) (args : List Data) (cap : ArchCap) :
    NdSimE (decodeSmcInvocation label args cap : SEMonad DetExt ArchInvocation) s t := by
  unfold decodeSmcInvocation NonDetE.assertE
  nd_pure

/-- With no extra capability the frame decoder's map is truncated. -/
theorem decodeFrameInvocation_nil (hI : ReadsEquiv aag s t) (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    (hf : ∀ p R sz dev asid v, cap = .frameCap p R sz dev (some (asid, v)) → UnmapOk aag asid s) :
    NdSimE (decodeFrameInvocation label args cte cap [] : SEMonad DetExt ArchInvocation) s t := by
  unfold decodeFrameInvocation
  refine NdSimE.ite (fun _ => ?_) (fun _ => ?_)
  · unfold decodeFrInvMap
    cases cap <;> try exact NdSimE.liftE (NdSim.fail s t)
    dsimp only
    rw [if_neg (by simp)]
    exact NdSimE.throwError _ s t
  refine NdSimE.ite (fun _ => NdSimE.returnOk _ s t) (fun _ => ?_)
  refine NdSimE.ite (fun _ => NdSimE.returnOk _ s t) (fun _ => ?_)
  exact NdSimE.ite (fun _ => decodeFrInvFlush_sim hI label args cte cap [] hf) (fun _ => NdSimE.throwError _ s t)

theorem decodePageTableInvocation_nil (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    (hfin : isFinalCap' (.archObjectCap cap) s ↔ isFinalCap' (.archObjectCap cap) t) :
    NdSimE (decodePageTableInvocation label args cte cap [] : SEMonad DetExt ArchInvocation) s t := by
  unfold decodePageTableInvocation
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t))
  · unfold decodePtInvMap
    cases cap <;> try exact NdSimE.liftE (NdSim.fail s t)
    dsimp only
    rw [if_neg (by simp)]
    exact NdSimE.throwError _ s t
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets (f := fun σ : State DetExt => decide (isFinalCap' (.archObjectCap cap) σ))
    (by simp only [hfin]))) (fun _ _ => ?_)
  exact NdSimE.bind (NdSimE.unlessE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => NdSimE.returnOk _ s t)

/-- **The arch decoder.** Premises: the invoked and extra capabilities are held in the subject's slots, `PasRefined` of both states,
`RootAlignedA`, and, for a normal page-table capability only, [S] `FinalAgree`. -/
theorem archDecodeInvocation_sim (l : L) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hps : PasRefined aag s)
    (hpt : PasRefined aag t) (hroot : RootAlignedA s) (label : Data) (args : List Data) (capIndex : CapRef) (slot : CslotPtr)
    (a : ArchCap) (excaps : List (Cap × CslotPtr))
    (held : aag.objAbs slot.1 = aag.subject ∧ capsOfState s slot = some (.archObjectCap a))
    (exs : ∀ ec ∈ excaps, aag.objAbs ec.2.1 = aag.subject ∧ capsOfState s ec.2 = some ec.1)
    (hfin : (∃ p md, a = .pageTableCap p .normalPtT md) → FinalAgree aag s t) :
    NdSimE (archDecodeInvocation label args capIndex slot a excaps : SEMonad DetExt ArchInvocation) s t := by
  have ok : ∀ (sl : CslotPtr) (c : ArchCap) (asid : Asid), aag.objAbs sl.1 = aag.subject → capsOfState s sl = some (.archObjectCap c) →
      asid ∈ acapAsid c → UnmapOk aag asid s := fun _ _ _ h1 h2 h3 => ⟨cap_asid_owned hps h2 h1 h3, hps, hroot⟩
  have ex0 : excaps ≠ [] → ∀ pt asid md, (the excaps[0]?).1 = .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, md))) →
      UnmapOk aag asid s := fun ne pt asid md e => by
    obtain ⟨h1, h2⟩ := exs _ (the_getElem_mem excaps 0 (List.length_pos_iff.2 ne))
    rw [e] at h2
    exact ok _ _ _ h1 h2 ⟨md, rfl⟩
  unfold archDecodeInvocation
  cases a with
  | pageTableCap p pt md =>
    cases pt with
    | vsRootPtT =>
      exact decodeVspaceInvocation_sim hI label args slot _ excaps (fun _ asid v e => ok _ _ _ held.1 held.2 (by rw [e]; exact ⟨v, rfl⟩))
    | normalPtT =>
      have f := hfin ⟨_, _, rfl⟩ slot _ (canRead_of_owned held.1) held.2
      by_cases ne : excaps = []
      · subst ne; exact decodePageTableInvocation_nil label args slot _ f
      · exact decodePageTableInvocation_sim hI label args slot _ excaps (ex0 ne) f
  | frameCap p R sz dev md =>
    have hf : ∀ p' R' sz' dev' asid v, ArchCap.frameCap p R sz dev md = .frameCap p' R' sz' dev' (some (asid, v)) → UnmapOk aag asid s :=
      fun _ _ _ _ asid v e => ok _ _ _ held.1 held.2 (by rw [e]; exact ⟨v, rfl⟩)
    by_cases ne : excaps = []
    · subst ne; exact decodeFrameInvocation_nil hI label args slot _ hf
    · exact decodeFrameInvocation_sim hI label args slot _ excaps (ex0 ne) hf
  | asidControlCap => exact decodeAsidControlInvocation_sim l hI hA hps hpt label args slot _ excaps ⟨slot, held.1, held.2⟩ exs
  | asidPoolCap p base => exact decodeAsidPoolInvocation_sim hI hps label args slot p base excaps held.1 held.2
  | vcpuCap v => exact decodeVcpuInvocation_sim hI held.1 label args _ excaps
  | sgiSignalCap i tg => exact decodeSgiSignalInvocation_sim _
  | smcCap b => exact decodeSmcInvocation_sim label args _
  | ext e => exact NdSimE.liftE (NdSim.fail s t)

/-- **The top decoder without `harch`** (`ConfDecodeTop.decodeInvocation_sim` with the arch arm discharged). -/
theorem decodeInvocation_sim_arch (aag : PASA L) (l : L) {s t : State DetExt} (hp : PasRefined aag s) (hp' : PasRefined aag t)
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (firstPhase : Bool) (label : Data) (args : List Data) (capIndex : CapRef)
    (slot : CslotPtr) (cap : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (hr : DecTop aag s t slot cap excaps)
    (hroot : RootAlignedA s) (hfin : (∃ p md, cap = .archObjectCap (.pageTableCap p .normalPtT md)) → FinalAgree aag s t) :
    NdSimE (decodeInvocation firstPhase label args capIndex slot cap excaps buffer : SEMonad DetExt Invocation) s t :=
  decodeInvocation_sim aag l hp hp' hI hA firstPhase label args capIndex slot cap excaps buffer hr (fun a e =>
    archDecodeInvocation_sim l hI hA hp hp' hroot label args capIndex slot a excaps ⟨hr.held.1, e ▸ hr.held.2⟩ hr.exs
      (fun ⟨p, md, ea⟩ => hfin ⟨p, md, by rw [e, ea]⟩))

end

end Fl4ProofsA64.P4
