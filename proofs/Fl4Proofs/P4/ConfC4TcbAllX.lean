/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, every TCB invocation, the two exclusions of `invokeTcb_rr_all` lifted**
(l4v `invoke_tcb_reads_respects`): `invokeTcb_rr_all'` is `invokeTcb_rr_all` with `Xc4Pre`, whose only changes are two arms.

- `writeRegisters` with `resume = true`: the old premise (target not the current thread, `RestPreX`, `NoReplyX`), or the target is a
  runnable TCB with `RschPre` at entry (so the current thread is covered: `writeRegisters_resume_cur_rr`).
- `copyRegisters` with `resumeTarget = true`: the source is not suspended, `RestPreX` for the target in both runs, `RschPre` at entry
  (`copyRegisters_resume_rr`). Both flags together stay out.

All [S]. [P] `X86HwP`, [W] `RdCtxX` as in `invokeTcb_rr_all`. No [J].
-/
import Fl4Proofs.P4.ConfTcbAllX
import Fl4Proofs.P4.ConfC4CopyResumeX
import Fl4Proofs.P4.ConfC4WriteCurX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What each TCB invocation needs of the two start states, the two resume arms widened. -/
def Xc4Pre (aag : PASX L) (l : L) (K : State DetExt → Prop) (s t : State DetExt) : TcbInvocation → Prop
  | .writeRegisters dest true _ _ => aag.canRead dest ∧ ((dest ≠ s.curThread ∧ RestPreX aag dest s ∧ RestPreX aag dest t ∧
      NoReplyX dest s ∧ NoReplyX dest t) ∨ (XcwRun dest s ∧ RschPre aag s))
  | .copyRegisters dest src susp true _ _ _ => susp = false ∧ aag.canRead dest ∧ aag.canRead src ∧ RschPre aag s ∧
      RestPreX aag dest s ∧ RestPreX aag dest t
  | i => XtallPre aag l K s t i

/-- **`invoke_tcb_reads_respects`**, every constructor, up to `susp ∧ resume` of `copyRegisters`. -/
theorem invokeTcb_rr_all' [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (i : TcbInvocation) (h : Xc4Pre aag l K s t i) :
    ERun aag l (invokeTcb i : PMonad DetExt (List Data)) s t := by
  cases i with
  | writeRegisters dest resume values a =>
    cases resume with
    | false => exact invokeTcb_rr_all ctx hI hA _ h
    | true =>
      obtain ⟨hd, ⟨hne, r, r', n, n'⟩ | ⟨⟨x, hk, hrun⟩, rs⟩⟩ := h
      · exact writeRegisters_resume_rr hI hA hd values a hne r r' n n'
      · exact writeRegisters_resume_cur_rr hI hA hd values a hk hrun rs
  | copyRegisters dest src susp resume frame integer a =>
    cases resume with
    | false => exact invokeTcb_rr_all ctx hI hA _ h
    | true =>
      obtain ⟨rfl, hd, hs, r, p, p'⟩ := h
      exact copyRegisters_resume_rr hI hA hd hs frame integer a r p p'
  | _ => exact invokeTcb_rr_all ctx hI hA _ h

end

end Fl4Proofs.P4
