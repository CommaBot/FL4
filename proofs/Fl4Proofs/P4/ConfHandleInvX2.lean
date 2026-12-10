/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: `handleInvocation`** (l4v `handle_invocation_reads_respects`): the front, the fault arm, the
decode, the error arm, and `restart` → `performInvocation` → the last step.
Premises (`HiPreX`), all [S], single-state or on the outcomes of earlier stages: `FrontPreX` (the calling thread, no IPC buffer),
`DecTop` for the looked-up cap, `FaultArmPreX` for a lookup fault, no IPC buffer for an error reply, `TailOkX`, and after `restart` the
covered-invocation premises `PerfOkX` with `TailOkX` after the invocation. [P] `X86HwP`. No [J]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfHandleInvX1
import Fl4Proofs.P4.ConfHandleInvArmX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The last phase of `handleInvocation`. -/
def finX (thread : ObjRef) (blocking calling canDonate : Bool) (oper : Invocation) : PMonad DetExt Unit := do
  withoutPreemption <| setThreadState thread .restart
  let reply ← performInvocation blocking calling canDonate oper
  withoutPreemption <| hiTailX thread calling reply

theorem handleInvocation_eqX (calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    (handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) =
      (do
        let thread ← NonDetE.liftE <| NonDet.gets fun s : State DetExt => s.curThread
        let info ← withoutPreemption <| getMessageInfo thread
        syscall (frontX thread cptr info) (fun fault => NonDet.when blocking <| handleFault thread fault)
          (decStepX firstPhase cptr thread info) (fun err => NonDet.when calling <| replyFromKernel thread <| msgFromSyscallError err)
          (finX thread blocking calling canDonate)) := rfl

/-- [S] The premises of `handleInvocation` on the entry pair. -/
structure HiPreX (aag : PASX L) (l : L) [X86HwP] (calling blocking canDonate firstPhase : Bool) (cptr : CapRef)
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
      DecTop aag s t info.miLabel slot cap []
  perf : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 → ∀ slot cap oper,
    (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot s.curThread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
    (Except.ok oper, s) ∈ ((decStepX firstPhase cptr s.curThread info (slot, cap, [], none) : SEMonad DetExt Invocation) s).1 →
    ∀ s1 t1 : State DetExt, ((), s1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) s).1 →
      ((), t1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) t).1 →
      PerfOkX aag l blocking calling canDonate s1 t1 oper ∧
        ∀ reply s2, (Except.ok reply, s2) ∈ ((performInvocation blocking calling canDonate oper : PMonad DetExt (List Data)) s1).1 →
          TailOkX aag calling s.curThread s2

theorem decStep_simX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {thread : ObjRef}
    (h : FrontPreX aag thread s) (ht : PasRefined aag t) (fp : Bool) (cptr : CapRef) (info : MessageInfo) (slot : CslotPtr) (cap : Cap)
    (hr : DecTop aag s t info.miLabel slot cap []) :
    NdSimE (decStepX fp cptr thread info (slot, cap, [], none) : SEMonad DetExt Invocation) s t := by
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h
  have bs := getMrs_noneX hk info
  have bt := getMrs_noneX hk' info
  have sim : NdSim (getMrs thread none info : SMonad DetExt (List Message)) s t := by
    refine ⟨by rw [bs, bt], fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
    · rw [bs] at hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨rfl, by rw [bt]; exact rfl⟩
    · rw [bt] at hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨rfl, by rw [bs]; exact rfl⟩
    · exact ⟨by rw [bs]; exact Set.subsingleton_singleton, fun _ => by rw [bs]; exact Set.singleton_nonempty _⟩
    · exact ⟨by rw [bt]; exact Set.subsingleton_singleton, fun _ => by rw [bt]; exact Set.singleton_nonempty _⟩
  unfold decStepX
  dsimp only
  exact NdSimE.bind (NdSimE.liftE sim) (fun args _ =>
    decodeInvocation_sim aag h.refined ht hI hA fp info.miLabel args cptr slot cap [] none hr)

theorem hiOkEX {S ε α β : Type} {m : NonDetE S ε α} {s s' : S} {a : α} (h : m s = ({(Except.ok a, s')}, False))
    (f : α → NonDetE S ε β) : (m >>= f) s = f a s' := nd_bind_one h (ExceptT.bindCont f)

theorem hiLiftX {S ε α : Type} {n : NonDet S α} {s s' : S} {a : α} (h : n s = ({(a, s')}, False)) :
    (NonDetE.liftE n : NonDetE S ε α) s = ({(Except.ok a, s')}, False) := by
  show (n >>= fun x => (pure (Except.ok x) : NonDet S (Except ε α))) s = _
  rw [nd_bind_one h]; rfl

/-- **`handleInvocation` respects the equivalence.** -/
theorem handleInvocation_rrX [X86HwP] {aag : PASX L} {l : L} {calling blocking canDonate firstPhase : Bool} {cptr : CapRef}
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (h : HiPreX aag l calling blocking canDonate firstPhase cptr s t) :
    ERun aag l (handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s t := by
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
  rw [handleInvocation_eqX, hiOkEX (hiLiftX cs)] at ha
  rw [handleInvocation_eqX, hiOkEX (hiLiftX ct)] at hb
  unfold withoutPreemption at ha hb
  rw [hiOkEX (hiLiftX ms)] at ha
  rw [hiOkEX (hiLiftX mt)] at hb
  revert a ha b hb
  show ERun aag l (syscall (frontX s.curThread cptr info) _ (decStepX firstPhase cptr s.curThread info) _ _) s t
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
    have dt := h.dec info hm slot cap hlk
    refine err_bind_nd (NdSimE.liftE (decStep_simX hI hA h.front h.refT firstPhase cptr info slot cap dt)) hI hA (fun d hd _ => ?_)
    have hd' : (d, s) ∈ ((ExceptT.run (decStepX firstPhase cptr s.curThread info (slot, cap, [], none) : SEMonad DetExt Invocation)) s).1 := by
      obtain ⟨y, s', hy, e⟩ := liftE_mem hd
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have e3 : s' = s := e2.symm
      rw [e3] at hy
      rw [Except.ok.inj e1]; exact hy
    cases d with
    | error err => exact liftE_rr (errArm_rrX hI hA hc err h.reply)
    | ok oper =>
      show ERun aag l (finX s.curThread blocking calling canDonate oper) s t
      unfold finX withoutPreemption
      refine err_bind (liftE_rr (restart_rrX hI hA hc h.tail)) (fun _ s1 t1 g1 g2 I1 A1 => ?_)
      have m1 : ∀ {σ σ1 : State DetExt} {u : Unit}, (Except.ok u, σ1) ∈
          ((NonDetE.liftE (setThreadState s.curThread .restart) : PMonad DetExt Unit) σ).1 →
          ((), σ1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) σ).1 := fun g => by
        obtain ⟨y, s', hy, e⟩ := liftE_mem g
        rw [(Prod.mk.inj e).2]; exact hy
      obtain ⟨pk, tk⟩ := h.perf info hm slot cap oper hlk hd' s1 t1 (m1 g1) (m1 g2)
      refine err_bind (perf_rrX I1 A1 pk) (fun reply s2 t2 p1 _ I2 A2 => ?_)
      exact liftE_rr (tail_rrX I2 A2 hc (tk reply s2 p1) reply)

end

end Fl4Proofs.P4
