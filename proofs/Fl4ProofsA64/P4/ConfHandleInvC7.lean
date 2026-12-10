/-
P4 (DESIGN.md §9), confidentiality **C7 integration: `handleInvocation` with the C7 arms** (`handleInvocation_rr6` at `W := Wc7 aag W`, so through `handleInvocation_rrP`; no copied proof).

`c7Pre aag inv` is `some P` for the arms covered here, `P` the arm's own single-state precondition: the architecture IRQ control, `invokeDomainSet`, the five `invokeSchedContext` arms, `invokeSchedControl`, and page map / page unmap /
page-table map / page-table unmap / ASID control / ASID pool. To add an arm, add one line to `c7Pre` and one case to `perf_c7`. Not here: the other architecture invocations (`hW`).
-/
import Fl4ProofsA64.P4.ConfInvArchIrq
import Fl4ProofsA64.P4.ConfInvDomSet
import Fl4ProofsA64.P4.ConfInvUntypedArch
import Fl4ProofsA64.P4.ConfInvSc
import Fl4ProofsA64.P4.ConfInvScUnbind
import Fl4ProofsA64.P4.ConfInvScYield2
import Fl4ProofsA64.P4.ConfArchAsidPool
import Fl4ProofsA64.P4.ConfArchAsidCtl
import Fl4ProofsA64.P4.ConfArchUnmap
import Fl4ProofsA64.P4.ConfArchUnmapPtInv
import Fl4ProofsA64.P4.ConfInvScCtl2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- The precondition of the five `invokeSchedContext` arms. -/
def ScAllPre (aag : PASA L) : SchedContextInvocation → State DetExt → Prop
  | .invokeSchedContextUnbind sc => fun s => aag.canRead sc ∧ UnbPre aag sc s
  | .invokeSchedContextYieldTo sc => fun s => aag.canRead sc ∧ YtAll aag sc s
  | iv => ScInvPre aag iv

/-- The C7 arms, each with its precondition. -/
def c7Pre (aag : PASA L) (l : L) : Invocation → Option (State DetExt → Prop)
  | .invokeIRQControl (.archIRQControl i) => some (ArchIrqPre aag i)
  | .invokeDomain (.invokeDomainSet p _) => some (DomSetPre aag p)
  | .invokeSchedContext iv => some (ScAllPre aag iv)
  | .invokeSchedControl (.invokeSchedControlConfigureFlags p b per mr _ _) => some fun s => aag.canRead p ∧ CfgPre aag p s ∧
      ∀ sc n, s.kheap p = some (.schedContext sc n) → ∀ z ∈ ((do cfgPre p sc; cfgRefill p sc b per mr : SMonad DetExt Unit) s).1, TailPre aag l p sc z.2
  | .invokeArchObject (.invokePageTable (.pageTableUnmap cap ct)) => some fun s => aag.canRead ct.1 ∧
      ∀ a v, cap.acapMapData = some (a, v) → UnmapOk aag a s ∧ aag.canRead cap.acapObj ∧ isAligned cap.acapObj (ptBits cap.acapPtType)
  | .invokeArchObject (.invokePage (.pageMap _ ct (_, slot, level))) => some fun _ => aag.canRead ct.1 ∧ aag.canRead (tableBase (levelType level) slot)
  | .invokeArchObject (.invokePage (.pageUnmap cap ct)) => some fun s => aag.canRead ct.1 ∧ ∀ a v, cap.acapMapData = some (a, v) → UnmapOk aag a s
  | .invokeArchObject (.invokePageTable (.pageTableMap _ ct _ slot level)) => some fun _ => aag.canRead ct.1 ∧ aag.canRead (tableBase (levelType level) slot)
  | .invokeArchObject (.invokeASIDControl (.makePool frame slot parent _)) =>
      some fun s => aag.canRead parent.1 ∧ aag.canRead slot.1 ∧ aag.canRead frame ∧ aag.objAbs parent.1 = aag.objAbs slot.1 ∧ CdtLab aag s
  | .invokeArchObject (.invokeASIDPool (.assign _ pool ct)) => some fun _ => aag.canRead ct.1 ∧ aag.canRead pool
  | _ => none

theorem sc_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (iv : SchedContextInvocation)
    (hs : ScAllPre aag iv s) (ht : ScAllPre aag iv t) {x y : List Data × State DetExt} (hx : x ∈ ((invokeSchedContext iv : SMonad DetExt (List Data)) s).1)
    (hy : y ∈ ((invokeSchedContext iv : SMonad DetExt (List Data)) t).1) : x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  cases iv with
  | invokeSchedContextUnbind sc => exact invokeSchedContextUnbind_rr aag l hI hA hs.1 hs.2 ht.2 hx hy
  | invokeSchedContextYieldTo sc => exact invokeSchedContextYieldTo_full_rr aag l hI hA hs.1 hs.2 ht.2 hx hy
  | invokeSchedContextConsumed sc => exact invokeSchedContext_rr3 aag l hI hA (.invokeSchedContextConsumed sc) hs ht hx hy
  | invokeSchedContextBind sc cap => exact invokeSchedContext_rr3 aag l hI hA (.invokeSchedContextBind sc cap) (by cases cap <;> exact hs) (by cases cap <;> exact ht) hx hy
  | invokeSchedContextUnbindObject sc cap => exact invokeSchedContext_rr3 aag l hI hA (.invokeSchedContextUnbindObject sc cap) (by cases cap <;> exact hs) (by cases cap <;> exact ht) hx hy

/-- **Every C7 arm of `performInvocation`.** -/
theorem perf_c7 (aag : PASA L) (l : L) (hwf : PolicyWfNI aag) (block call canDonate : Bool) {inv : Invocation} {P : State DetExt → Prop} (h : c7Pre aag l inv = some P) :
    PerfArm aag l P (performInvocation block call canDonate inv) := by
  unfold c7Pre at h
  split at h <;> first | (cases h; done) | (obtain rfl := Option.some.inj h)
  · exact perf_archIrqControl aag l hwf block call canDonate _
  · exact perf_domainSet aag l block call canDonate _ _
  · intro s t hI hA hs ht
    exact liftE_rr (fun a ha b hb => sc_rr aag l hI hA _ hs ht ha hb)
  · intro s t hI hA hs ht
    exact perfLift_rr aag l (n := invokeSchedControlConfigureFlags _) fun x hx y hy => invokeSchedControl_rr aag l hI hA hs.1 hs.2.1 _ _ _ _ _ hs.2.2 ht.2.2 hx hy
  · intro s t hI hA hs ht
    exact perfLiftRet_rr aag l (n := performPtInvUnmap _ _) fun x hx y hy => (performPtInvUnmap_rr aag l _ _ s t hI hA hs ht x hx y hy).2
  · intro s t hI hA hs ht
    exact perfLiftRet_rr aag l (n := performPgInvMap _ _ _ _ _) fun x hx y hy => (performPgInvMap_rr aag l _ _ _ _ _ s t hI hA hs ht x hx y hy).2
  · intro s t hI hA hs ht
    exact perfLiftRet_rr aag l (n := performPgInvUnmap _ _) fun x hx y hy => (performPgInvUnmap_rr aag l _ _ s t hI hA hs ht x hx y hy).2
  · intro s t hI hA hs ht
    exact perfLiftRet_rr aag l (n := performPtInvMap _ _ _ _ _) fun x hx y hy => (performPtInvMap_rr aag l _ _ _ _ _ s t hI hA hs ht x hx y hy).2
  · intro s t hI hA hs ht
    exact perfLiftRet_rr aag l (n := performAsidControlInvocation (.makePool _ _ _ _)) fun x hx y hy =>
      (performAsidControlInvocation_rr aag l _ _ _ _ s t hI hA hs ht x hx y hy).2
  · intro s t hI hA hs ht
    exact perfLiftRet_rr aag l (n := performAsidPoolInvocation (.assign _ _ _)) fun x hx y hy => (performAsidPoolInvocation_rr aag l _ _ _ s t hI hA hs ht x hx y hy).2

/-- `W` with the C7 arms' preconditions. -/
def Wc7 (aag : PASA L) (l : L) (W : Invocation → State DetExt → Prop) : Invocation → State DetExt → Prop := fun inv => (c7Pre aag l inv).getD (W inv)

/-- **`handleInvocation` respects the equivalence, with the C7 arms.** `hW` is asked only of the arms no layer covers. -/
theorem handleInvocation_rr7 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (W : Invocation → State DetExt → Prop) (blocking calling canDonate firstPhase : Bool) (cptr : CapRef)
    (hW : ∀ inv, ¬ TopCov4 aag inv → ¬ IsRst inv → ¬ IsArchRt inv → c7Pre aag l inv = none → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv))
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hR : DecRel aag s.curThread cptr s t)
    (hs : HiTopP aag K (TopPre4 aag K (Wrst aag K (Warch aag K (Wc7 aag l W))) blocking calling canDonate) blocking calling canDonate firstPhase cptr s)
    (ht : HiTopP aag K (TopPre4 aag K (Wrst aag K (Warch aag K (Wc7 aag l W))) blocking calling canDonate) blocking calling canDonate firstPhase cptr t) :
    ∀ x ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s).1,
      ∀ y ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  refine handleInvocation_rr6 aag l ctx c hcb3 hKe (Wc7 aag l W) blocking calling canDonate firstPhase cptr (fun inv h1 h2 h3 => ?_) hI hA hR hs ht
  unfold Wc7
  cases h : c7Pre aag l inv with
  | some P => exact perf_c7 aag l ctx.wf blocking calling canDonate h
  | none => exact hW inv h1 h2 h3 h

end

end Fl4ProofsA64.P4
