/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 1d**: `handleInvocation_rr4` is `handleInvocation_rrP` at `Pre := TopPre4` (no copied proof), covering the badged-send cancel; `topPre4_cancelBadged` builds
that arm's precondition from the CNode decode. Premises: `hKe` [P] of `performInvocation_rr4`, and `hW` for the arms outside `TopCov4`.
-/
import Fl4ProofsA64.P4.ConfHandleInv
import Fl4ProofsA64.P4.ConfInvTopFull4

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

variable {L : Type}

/-- **The badged-send cancel's `TopPre4` from the decode** (`decodeCnodeDest`'s cancel case, on `State DetExt`). -/
theorem topPre4_cancelBadged (aag : PASA L) {K : State DetExt → Prop} {W : Invocation → State DetExt → Prop} {block call canDonate : Bool} {σ : State DetExt}
    (hp : PasRefined aag σ) (hK : K σ) {label : Data} {args : List Data} {cap : Cap} {excaps : List Cap}
    (hcap : ∀ o r g, cap = .cnodeCap o r g → aag.objAbs o = aag.subject) {r : ObjRef} {b : Badge} {g : CapRights} {s' : State DetExt}
    (h : (Except.ok (.cancelBadgedSendsCall (.endpointCap r b g)), s') ∈ ((decodeCnodeInvocation label args cap excaps : SEMonad DetExt CnodeInvocation) σ).1) :
    TopPre4 aag K W block call canDonate (.invokeCNode (.cancelBadgedSendsCall (.endpointCap r b g))) σ := by
  unfold decodeCnodeInvocation at h
  obtain ⟨-, h⟩ := bindE_unless h
  obtain ⟨-, h⟩ := bindE_when h
  have h := bindE_ret h
  have h := bindE_ret h
  have h := bindE_ret h
  obtain ⟨dest, hdest, h⟩ := bindE_lookup hp hcap h
  split_ifs at h with hbig hrev hdel hcan hrot
  · repeat (obtain ⟨_, _, -, h⟩ := bindE_ok h)
    have e := (returnOkE_ok h).1
    split at e <;> cases e
  · cases (returnOkE_ok h).1
  · cases (returnOkE_ok h).1
  · obtain ⟨c, hc, h⟩ := bindE_getCap h
    obtain ⟨-, h⟩ := bindE_unless h
    cases (returnOkE_ok h).1
    exact ⟨dest, hdest, hc, hK⟩
  · repeat (obtain ⟨_, _, -, h⟩ := bindE_ok h)
    cases (returnOkE_ok h).1
  · cases (Prod.mk.inj (throwE_mem h)).1

/-- **`handleInvocation` respects the equivalence, with the badged-send cancel arm** (`handleInvocation_rrP` at `TopPre4`). -/
theorem handleInvocation_rr4 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (W : Invocation → State DetExt → Prop) (blocking calling canDonate firstPhase : Bool) (cptr : CapRef)
    (hW : ∀ inv, ¬ TopCov4 aag inv → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hR : DecRel aag s.curThread cptr s t)
    (hs : HiTopP aag K (TopPre4 aag K W blocking calling canDonate) blocking calling canDonate firstPhase cptr s)
    (ht : HiTopP aag K (TopPre4 aag K W blocking calling canDonate) blocking calling canDonate firstPhase cptr t) :
    ∀ x ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s).1,
      ∀ y ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  handleInvocation_rrP aag l K _ blocking calling canDonate firstPhase cptr (performInvocation_rr4 aag l ctx c hKe W blocking calling canDonate hW) hI hA hR hs ht

end Fl4ProofsA64.P4
