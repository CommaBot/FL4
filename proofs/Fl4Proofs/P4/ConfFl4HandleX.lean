/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4: `fl4HandleInvocationR` on the entry pair, for any decoded FL4 invocation**.
`xc4fl_handle_rr` is `handleInvocation_rrX` for `fl4HandleInvocationR rep`: the same lookup, fault, error-reply and tail steps; the decode
step and the perform step are the hypotheses `dec` (an `NdSimE` of FL4's decode on the pair) and `perf` (`ERun` of `fl4PerformInvocation`
on the decoded request, and the tail's premise). The deterministic extension arms (`ConfFl4ArmX`) provide them. With `rep` the error
reply needs `RfkPreX` (no IPC buffer), as in `ConfFl4InvX`. [S] `Hi4PreX`. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfFl4Inv2X
import Fl4Proofs.P4.ConfHandleInvX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The error reply of `fl4HandleInvocationR` respects the equivalence. -/
theorem xc4fl_errArm_rr {rep : Bool} {aag : PASX L} {l : L} {calling : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {thread : ObjRef} (hr : aag.canRead thread) (err : SyscallError)
    (hs : calling = true → RfkPreX thread s ∧ RfkPreX thread t) :
    ERun aag l (NonDet.when calling (fl4ReplyFromKernelError rep thread (msgFromSyscallError err)) : SMonad DetExt Unit) s t := by
  intro a ha b hb
  have e : ∀ σ : State DetExt, (calling = true → RfkPreX thread σ) →
      ((NonDet.when calling (fl4ReplyFromKernelError rep thread (msgFromSyscallError err)) : SMonad DetExt Unit) σ).1 =
      ((NonDet.when calling (replyFromKernel thread (msgFromSyscallError err)) : SMonad DetExt Unit) σ).1 := fun σ hσ => by
    unfold NonDet.when
    split_ifs with hc
    · exact xflev_rfk (hσ hc)
    · rfl
  rw [e s (fun hc => (hs hc).1)] at ha
  rw [e t (fun hc => (hs hc).2)] at hb
  exact errArm_rrX hI hA hr err hs a ha b hb

/-- [S] The premises of `fl4HandleInvocationR` on the entry pair. -/
structure Hi4PreX (aag : PASX L) (l : L) [X86HwP] (calling blocking canDonate firstPhase : Bool) (cptr : CapRef)
    (s t : State DetExt) : Prop where
  front : FrontPreX aag s.curThread s
  refT : PasRefined aag t
  reply : calling = true → RfkPreX s.curThread s ∧ RfkPreX s.curThread t
  tail : TailOkX aag calling s.curThread s
  fault : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
    ∀ f, (Except.error f, s) ∈ ((frontX s.curThread cptr info : FMonad DetExt _) s).1 →
      FaultArmPreX aag blocking s.curThread f s t
  dec : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
    ∀ slot cap, (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot s.curThread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
      NdSimE (xflevStep firstPhase cptr s.curThread info (slot, cap, [], none) : SEMonad DetExt Fl4Invocation) s t
  perf : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 → ∀ slot cap oper,
    (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot s.curThread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
    (Except.ok oper, s) ∈ ((xflevStep firstPhase cptr s.curThread info (slot, cap, [], none) : SEMonad DetExt Fl4Invocation) s).1 →
    ∀ s1 t1 : State DetExt, ((), s1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) s).1 →
      ((), t1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) t).1 →
      ReadsEquivX aag s1 t1 → AffectsEquivX aag l s1 t1 →
      ERun aag l (fl4PerformInvocation blocking calling canDonate oper : PMonad DetExt (List Data)) s1 t1 ∧
        ∀ reply s2, (Except.ok reply, s2) ∈ ((fl4PerformInvocation blocking calling canDonate oper : PMonad DetExt (List Data)) s1).1 →
          TailOkX aag calling s.curThread s2

/-- **`fl4HandleInvocationR` respects the equivalence**, given the decode and perform of the decoded request. -/
theorem xc4fl_handle_rr [X86HwP] {aag : PASX L} {l : L} {rep calling blocking canDonate firstPhase : Bool} {cptr : CapRef}
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (h : Hi4PreX aag l calling blocking canDonate firstPhase cptr s t) :
    ERun aag l (fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s t := by
  have hc : aag.canRead s.curThread := canRead_of_owned h.front.own
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h.front
  have cs : (NonDet.gets fun σ : State DetExt => σ.curThread : SMonad DetExt ObjRef) s = ({(s.curThread, s)}, False) := rfl
  have ct : (NonDet.gets fun σ : State DetExt => σ.curThread : SMonad DetExt ObjRef) t = ({(s.curThread, t)}, False) := by
    rw [hI.curThread]; rfl
  obtain ⟨info, ms, mt⟩ : ∃ info : MessageInfo, (getMessageInfo s.curThread : SMonad DetExt MessageInfo) s = ({(info, s)}, False) ∧
      (getMessageInfo s.curThread : SMonad DetExt MessageInfo) t = ({(info, t)}, False) :=
    ⟨_, getMessageInfo_eq hk, getMessageInfo_eq hk'⟩
  have hm : (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 := by rw [ms]; exact rfl
  intro a ha b hb
  rw [xflev_eqR, hiOkEX (hiLiftX cs)] at ha
  rw [xflev_eqR, hiOkEX (hiLiftX ct)] at hb
  unfold withoutPreemption at ha hb
  rw [hiOkEX (hiLiftX ms)] at ha
  rw [hiOkEX (hiLiftX mt)] at hb
  revert a ha b hb
  show ERun aag l (syscall (frontX s.curThread cptr info) _ (xflevStep firstPhase cptr s.curThread info) _ _) s t
  unfold syscall withoutPreemption
  refine err_bind_nd (NdSimE.liftE (front_simX aag hI hA h.front cptr info)) hI hA (fun r hr _ => ?_)
  have hr' : (r, s) ∈ ((ExceptT.run (frontX s.curThread cptr info : FMonad DetExt _)) s).1 := by
    obtain ⟨y, s', hy, e⟩ := liftE_mem hr
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e3 : s' = s := e2.symm
    rw [e3] at hy
    rw [Except.ok.inj e1]; exact hy
  cases r with
  | error f => exact liftE_rr (faultArm_rrX hI hA hc f (h.fault info hm f hr'))
  | ok q =>
    obtain ⟨slot, cap, ex, buf⟩ := q
    obtain ⟨-, -, -, rfl, rfl, hlk⟩ := frontX_ok h.front hr'
    refine err_bind_nd (NdSimE.liftE (h.dec info hm slot cap hlk)) hI hA (fun d hd _ => ?_)
    have hd' : (d, s) ∈ ((ExceptT.run (xflevStep firstPhase cptr s.curThread info (slot, cap, [], none) : SEMonad DetExt Fl4Invocation)) s).1 := by
      obtain ⟨y, s', hy, e⟩ := liftE_mem hd
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have e3 : s' = s := e2.symm
      rw [e3] at hy
      rw [Except.ok.inj e1]; exact hy
    cases d with
    | error err => exact liftE_rr (xc4fl_errArm_rr (rep := rep) hI hA hc err h.reply)
    | ok oper =>
      show ERun aag l (xflevFin s.curThread blocking calling canDonate oper) s t
      unfold xflevFin withoutPreemption
      refine err_bind (liftE_rr (restart_rrX hI hA hc h.tail)) (fun _ s1 t1 g1 g2 I1 A1 => ?_)
      have m1 : ∀ {σ σ1 : State DetExt} {u : Unit}, (Except.ok u, σ1) ∈
          ((NonDetE.liftE (setThreadState s.curThread .restart) : PMonad DetExt Unit) σ).1 →
          ((), σ1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) σ).1 := fun g => by
        obtain ⟨y, s', hy, e⟩ := liftE_mem g
        rw [(Prod.mk.inj e).2]; exact hy
      obtain ⟨pk, tk⟩ := h.perf info hm slot cap oper hlk hd' s1 t1 (m1 g1) (m1 g2) I1 A1
      refine err_bind pk (fun reply s2 t2 p1 _ I2 A2 => ?_)
      exact liftE_rr (tail_rrX I2 A2 hc (tk reply s2 p1) reply)


end

end Fl4Proofs.P4
