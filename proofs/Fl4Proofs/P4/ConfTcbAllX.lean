/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, every TCB invocation** (l4v `invoke_tcb_reads_respects`): one theorem over the
constructors of `TcbInvocation`, from the per-arm theorems.
Premises: `RdCtxX` (**[W]**/**[P]**) with `X86HwP`; **[S]** `XtallPre`, per constructor. **Excluded** (`XtallPre` is `False` or asks
the opposite): `copyRegisters` with `resumeTarget = true` (`RschPre` is not carried through `restart`), and `writeRegisters` with
`resume = true` on the current thread. No [J].
-/
import Fl4Proofs.P4.ConfTcbCapsTopX
import Fl4Proofs.P4.ConfInvTcbSuspResX
import Fl4Proofs.P4.ConfInvTcbBindNtfnX
import Fl4Proofs.P4.ConfInvTcbCopyX
import Fl4Proofs.P4.ConfInvTcbRegsX
import Fl4Proofs.P4.ConfInvTcbRestartX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What each TCB invocation needs of the two start states. -/
def XtallPre (aag : PASX L) (l : L) (K : State DetExt → Prop) (s t : State DetExt) : TcbInvocation → Prop
  | .writeRegisters dest false _ _ => aag.canRead dest ∧ RschPre aag s
  | .writeRegisters dest true _ _ => aag.canRead dest ∧ dest ≠ s.curThread ∧ RestPreX aag dest s ∧ RestPreX aag dest t ∧
      NoReplyX dest s ∧ NoReplyX dest t
  | .readRegisters src false _ _ => aag.canRead src
  | .readRegisters src true _ _ => aag.canRead src ∧ CxPre aag src s ∧ CxPre aag src t ∧ SuspPreX src s ∧ SuspPreX src t
  | .copyRegisters dest src susp resume _ _ _ => resume = false ∧ aag.canRead dest ∧ aag.canRead src ∧ RschPre aag s ∧
      (susp = true → CxPre aag src s ∧ CxPre aag src t ∧ SuspPreX src s ∧ SuspPreX src t)
  | .threadControlCaps target slot fh th cr vr buffer => aag.canRead slot.1 ∧ aag.canRead target ∧
      XtcapCapsPre aag l K target slot fh th cr vr buffer s t
  | .threadControlSched target slot fh _ prio sc => aag.canRead target ∧ aag.canRead slot.1 ∧
      XtcapPre aag l K s t target 3 fh ∧ XtcapNext aag l (installTcbCap target slot 3 fh) (XtcapSchedArm aag target prio sc) s t
  | .suspend tid => aag.canRead tid ∧ CxPre aag tid s ∧ CxPre aag tid t ∧ SuspPreX tid s ∧ SuspPreX tid t
  | .resume tid => aag.canRead tid ∧ RestPreX aag tid s ∧ RestPreX aag tid t
  | .notificationControl tid _ => aag.canRead tid
  | .setTLSBase tid _ => aag.canRead tid ∧ RschPre aag s
  | .setFlags tid _ _ => aag.canRead tid ∧ FpuObs aag l s ∧ FpuObs aag l t

/-- **`invoke_tcb_reads_respects`**, every constructor, up to the two exclusions above. -/
theorem invokeTcb_rr_all [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (i : TcbInvocation) (h : XtallPre aag l K s t i) :
    ERun aag l (invokeTcb i : PMonad DetExt (List Data)) s t := by
  cases i with
  | writeRegisters dest resume values a =>
    cases resume with
    | false => exact writeRegisters_rr hI hA h.1 values a h.2
    | true =>
      obtain ⟨hd, hne, r, r', n, n'⟩ := h
      exact writeRegisters_resume_rr hI hA hd values a hne r r' n n'
  | readRegisters src susp n a =>
    cases susp with
    | false => exact readRegisters_rr hI hA h n a
    | true =>
      obtain ⟨hs, c, c', y, y'⟩ := h
      exact readRegisters_susp_rr hI hA hs n a c c' y y'
  | copyRegisters dest src susp resume frame integer a =>
    obtain ⟨hr, hd, hs, r, su⟩ := h
    subst hr
    exact copyRegisters_rr hI hA hd hs susp frame integer a r su
  | threadControlCaps target slot fh th cr vr buffer => exact invokeTcb_caps_rr ctx hI hA h.2.2 h.1 h.2.1
  | threadControlSched target slot fh mcp prio sc => exact invokeTcb_sched_all_rr ctx hI hA h.1 h.2.1 h.2.2.1 h.2.2.2
  | suspend tid =>
    obtain ⟨ht, c, c', y, y'⟩ := h
    exact invokeTcb_suspend_rr hI hA ht c c' y y'
  | resume tid => exact invokeTcb_resume_rr hI hA h.1 h.2.1 h.2.2
  | notificationControl tid ntfn =>
    cases ntfn with
    | none => exact invokeTcb_unbindNtfn_rr hI hA h
    | some n => exact invokeTcb_bindNtfn_rr hI hA h n
  | setTLSBase tid v => exact setTLSBase_rr hI hA h.1 v h.2
  | setFlags tid c f => exact setFlags_rr hI hA h.1 c f h.2.1 h.2.2

end

end Fl4Proofs.P4
