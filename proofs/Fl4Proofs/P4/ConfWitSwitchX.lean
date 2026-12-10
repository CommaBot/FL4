/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the `switchThread` witness, part 1: the worlds**. The current thread
`xwp_t1` has a pending switch to a second low thread `xws3_p` of higher priority; the two worlds differ in the hidden thread's
priority. Here: `PasRefined`, the equivalences, `AwInvX`, `ChQX`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedMainX
import Fl4Proofs.P4.ConfWitSchedTopX3
import Fl4Proofs.P4.ConfWitSigX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xws3_p : ObjRef := 0xA80000#64
def xws3_sc : ObjRef := 0xA81000#64
def xws3_tcb : Tcb := { defaultTcb xwp_loD with tcbState := .running, tcbSchedContext := some xws3_sc, tcbPriority := 1 }
def xws3_scv : SchedContext := { xww_sc xws3_p with scRefillMax := 1 }
def xws3_extra : List (ObjRef × KernelObject) := [(xws3_p, .tcb xws3_tcb), (xws3_sc, .schedContext xws3_scv 0)]
def xws3_B (q : Priority) : State DetExt := xww_state (xww_objs q ++ xws3_extra)
def xws3_S (q : Priority) : State DetExt := { xws3_B q with schedulerAction := .switchThread xws3_p, domainTime := 1 }

theorem xws3_loP : wAagSX.objAbs xws3_p = ExL.lo := xwp_lo (by decide)
theorem xws3_loS : wAagSX.objAbs xws3_sc = ExL.lo := xwp_lo (by decide)

theorem xws3_ok (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (xws3_B q).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xww_objs q ++ xws3_extra).lookup p = some ko from h)
  rcases List.mem_append.mp m with m | m
  · exact xws_cleanOk (xww_objsOk q _ m)
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xws_cleanOk ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp [xww_ObjL, xws3_tcb, defaultTcb, tcbStToAuth, xwp_domLo, xws3_loP, xws3_loS]
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xws_cleanOk ⟨?_, trivial⟩
    simp [xww_ObjL, xws3_scv, xww_sc, defaultSchedContext, xws3_loP, xws3_loS]
  exact nomatch m

theorem xws3_pasB (q : Priority) : PasRefined wAagSX (xws3_B q) := xws_refined (fun _ _ h => xws3_ok q h) rfl rfl rfl

theorem xws3_pas (q : Priority) : PasRefined wAagSX (xws3_S q) := PasRefined.of_same (xws3_pasB q) rfl rfl rfl rfl

theorem xws3_joint : ReadsEquivX wAagSX (xws3_S 0) (xws3_S 1) ∧ AffectsEquivX wAagSX ExL.lo (xws3_S 0) (xws3_S 1) ∧
    xws3_S 0 ≠ xws3_S 1 := by
  have ne : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have j : xwe_Joint (xws3_B 0) (xws3_B 1) :=
    xwe_joint (fun p hp => xwe_lookup 0 1 xws3_extra p hp) (xws3_pasB 0) (xws3_pasB 1)
      (fun e => ne (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e))
  obtain ⟨-, -, r, af, -⟩ := j
  exact ⟨{ r with states := fun d hd => { (r.states d hd) with }, schedulerAction := rfl, domainTime := rfl },
    fun hc => { (af hc) with }, fun e => ne (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)⟩

theorem xws3_k1 (q : Priority) : (xws3_S q).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := rfl
theorem xws3_kP (q : Priority) : (xws3_S q).kheap xws3_p = some (.tcb xws3_tcb) := rfl

theorem xws3_act {q : Priority} {p : ObjRef} (h : (xws3_S q).schedulerAction = .switchThread p) : p = xws3_p := by
  have e : SchedulerAction.switchThread xws3_p = .switchThread p := h
  exact (SchedulerAction.switchThread.inj e).symm

theorem xws3_inv (q : Priority) : AwInvX wAagSX ExL.lo (xws3_S q) := by
  have rq : (xws3_S q).releaseQueue = [] := rfl
  refine ⟨fun t ht => (by rw [rq] at ht; cases ht), by rw [rq]; exact List.Pairwise.nil, (xws3_pas q).domMap,
    fun p hp => ?_, fun t ht => (by rw [rq] at ht; cases ht), fun t x sc hk hsc hr => ?_⟩
  · rw [xws3_act hp]
    exact ⟨_, xws3_kP q, rfl⟩
  · have this := (xws3_ok q (show (xws3_B q).kheap t = some (.tcb x) from hk)).1
    simp only [xww_ObjL] at this
    have e := this.2.2.2.1 sc hsc
    change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs t) at hr
    change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs sc)
    rw [e]
    exact hr

theorem xws3_chQ (q : Priority) : ChQX wAagSX ExL.lo (xws3_S q) :=
  ⟨(xws3_pas q).domMap, (fun _ _ _ h => nomatch h), (fun _ h => nomatch h), xwp_silent (p := idleThreadPtr) (by simp [xwp_hiObjs])⟩

theorem xws3_sched : schedulable xwp_t1 (xws3_S 0) = schedulable xwp_t1 (xws3_S 1) := by
  refine schedulable_agreeX (aag := wAagSX) xws3_joint.1 (xwp_read (by decide)) (fun x sc hk hsc => ?_)
  have e : x = xww_tcb xwp_loD xwp_n1 xwp_s1 0 := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans (xws3_k1 0)))
  rw [e] at hsc
  have e' : sc = xwp_s1 := (Option.some.inj hsc).symm
  rw [e']
  exact xwp_read (by decide)

theorem xws3_chk (q : Priority) : ((checkDomainTime : SMonad DetExt Unit) (xws3_S q)).1 = {((), xws3_S q)} := by
  have e : isCurDomainExpired (xws3_S q) = false := by
    simp only [isCurDomainExpired, decide_eq_false_iff_not]
    intro h
    have h2 := h.2
    simp [xws3_S] at h2
  ext x
  unfold checkDomainTime
  simp [bind, pure, NonDet.bind, NonDet.gets, NonDet.when, NonDet.pure, e]

end

end Fl4Proofs.P4
