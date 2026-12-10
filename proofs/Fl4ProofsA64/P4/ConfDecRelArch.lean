/-
P4 (DESIGN.md §9), confidentiality **C9: `DecRel` without the `[S] harch` premise.**

`decRel_of_arch` builds both fields of `DecRel` (`ConfHandleInv`): the arch clause is `archDecodeInvocation_sim`
(`ConfDecodeArchTop`). What is left of the arch side is `ArchRd`: `RootAlignedA` of the first state, and **[S] `FinalAgree`**
for a held thread cap (as before) and for a held normal page-table cap. `invPreQ_of_arch` feeds the send arms of
`syscallEvent_rr8` / `callKernel_rr8` (through `SysPreQ`); `handleInvocation_rr8_arch` is `rr8` without `DecRel`.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDecodeArchTop
import Fl4ProofsA64.P4.ConfHandleInvC8

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {s t : State DetExt}

/-- What the decode phase needs of the pair beyond the equivalence. -/
structure ArchRd (aag : PASA L) (s t : State DetExt) : Prop where
  root : RootAlignedA s
  fin : ∀ (sl : CslotPtr) (th : ObjRef), capsOfState s sl = some (.threadCap th) → FinalAgree aag s t
  pt : ∀ (sl : CslotPtr) p md, capsOfState s sl = some (.archObjectCap (.pageTableCap p .normalPtT md)) → FinalAgree aag s t

theorem decRel_of_arch (l : L) {thread : ObjRef} (cptr : CapRef) (hp : PasRefined aag s) (hp' : PasRefined aag t)
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hown : aag.objAbs thread = aag.subject) (R : ArchRd aag s t) :
    DecRel aag thread cptr s t where
  fin := R.fin
  arch slot cap hl label args ci a ex hcap hex := by
    obtain ⟨-, h1, h2, -⟩ := lookupCapAndSlot_owned hp hown hl
    subst hcap
    exact archDecodeInvocation_sim l hI hA hp hp' R.root label args ci slot a ex ⟨h1, h2⟩ hex
      (fun ⟨p, md, e⟩ => R.pt slot p md (e ▸ h2))

/-- `DecRel` from the two states' `handleInvocation` preconditions. -/
theorem decRel_of_hiTop (l : L) {K : State DetExt → Prop} {Pre Pre' : Invocation → State DetExt → Prop}
    {b c d f : Bool} {cptr : CapRef} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (R : ArchRd aag s t)
    (hs : HiTopP aag K Pre b c d f cptr s) (ht : HiTopP aag K Pre' b c d f cptr t) : DecRel aag s.curThread cptr s t := by
  obtain ⟨_, hs⟩ := hs
  obtain ⟨_, ht⟩ := ht
  exact decRel_of_arch l cptr hs.di.refined ht.di.refined hI hA hs.di.own R

/-- **The precondition of a `getCapReg; handleInvocation` arm** without a `DecRel` obligation. -/
theorem invPreQ_of_arch (l : L) {K : State DetExt → Prop} {P : Bool → Bool → Bool → Invocation → State DetExt → Prop}
    {calling blocking canDonate firstPhase : Bool} {reg : Register} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (R : ArchRd aag s t) (hT : TopInv aag s)
    (hQ : ∀ cptr, (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) s).1 →
      HiTopP aag K (P blocking calling canDonate) blocking calling canDonate firstPhase cptr s ∧
      HiTopP aag K (P blocking calling canDonate) blocking calling canDonate firstPhase cptr t) :
    InvPreQ aag (fun c b d f cptr σ => HiTopP aag K (P b c d) b c d f cptr σ) calling blocking canDonate firstPhase reg s t :=
  ⟨hT, fun cptr h => ⟨(hQ cptr h).1, (hQ cptr h).2, decRel_of_hiTop l hI hA R (hQ cptr h).1 (hQ cptr h).2⟩⟩

/-- **`handleInvocation_rr8` without `DecRel`.** -/
theorem handleInvocation_rr8_arch (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K)
    (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {W : Invocation → State DetExt → Prop} (hW : Hw8 aag l smcR W)
    (calling blocking canDonate firstPhase : Bool) (cptr : CapRef) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (R : ArchRd aag s t) (hs : Q8 aag l K smcR W calling blocking canDonate firstPhase cptr s)
    (ht : Q8 aag l K smcR W calling blocking canDonate firstPhase cptr t) :
    ERun aag l (handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s t :=
  handleInvocation_rr8 aag l ctx c hcb3 hKe smcR hW calling blocking canDonate firstPhase cptr s t hI hA
    (decRel_of_hiTop l hI hA R hs ht) hs ht

end

end Fl4ProofsA64.P4
