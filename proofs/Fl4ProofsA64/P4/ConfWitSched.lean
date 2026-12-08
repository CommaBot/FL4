/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for Slice C (the scheduler) at `DetExt`**, two-domain policy `wAagS` on the diagonal graph `gD`.

The pair `sS true` / `sS false` (thread `1` of the subject current in `loD`; the hidden thread `3` of `hiD` in the release queue; the two runs differ in the ready time of its context `8`):
`AwInv`, `AwRel`, `awaken_witness` (one run wakes the hidden thread, the other none: the asynchronous `whileRel` case), `chk_witness` (`checkDomainTime`, not expired).
Two findings: the hooks `hArm` and `hSc` of `schedule_eq_rr` (ConfSchedMain) are unsatisfiable (`hArm_unsat`, `hSc_unsat`), so that theorem is vacuous as stated.
-/
import Fl4ProofsA64.P4.ConfWitTime
import Fl4ProofsA64.P4.ConfSchedAwaken
import Fl4ProofsA64.P4.ConfSchedMain

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The two domains. -/
def loD : Domain := 0
def hiD : Domain := 1

/-- The two-domain policy: the subject `lo`; `hi` owns the threads `3`, the context `8` and the idle thread and context; domain `hiD` belongs to `hi`, every other to `lo`. -/
def wAagS : PASA ExL :=
  { wAag gD ExL.lo with
    objAbs := fun p => if p = 3 ∨ p = 8 ∨ p = idleThreadPtr ∨ p = idleScPtr then ExL.hi else ExL.lo
    domainAbs := fun d => if d = hiD then {ExL.hi} else {ExL.lo} }

theorem wAagS_wfNI : PolicyWfNI wAagS := by
  refine ⟨fun l _ => ?_, fun d => ?_, fun a b hab hne => absurd (show a = b from hab) hne⟩
  · unfold PAS.PolicyWf
    repeat' apply And.intro
    all_goals intros
    all_goals simp_all [wAagS, wAag, gD]
  · by_cases h : d = hiD
    · exact ⟨ExL.hi, by simp [wAagS, h]⟩
    · exact ⟨ExL.lo, by simp [wAagS, h]⟩

/-- `lo` reads only `lo` on the diagonal graph. -/
theorem gD_reads {d : ExL} (h : SubjectReads gD ExL.lo d) : d = ExL.lo := by
  induction h <;> simp_all [gD]

/-- The scheduling context of the subject's thread: sporadic. -/
def scL : SchedContext := { scT with scSporadic := true }

/-- The hidden thread `3`'s context `8`: its refill is ready (`b`) or not. The two runs differ only here. -/
def scH (b : Bool) : SchedContext :=
  { scT with scTcb := some 3, scSporadic := true, scRefills := [{ rTime := if b then 0 else 100, rAmount := MIN_BUDGET }] }

def tLo : Tcb := { tcbF .running none with tcbSchedContext := some 7 }
def tHi : Tcb := { tcbF .running none with tcbSchedContext := some 8, tcbDomain := hiD }

/-- The common state: thread `1` current in the domain `loD` (context `7`), the hidden thread `3` of the domain `hiD` in the release queue, the clock at `10`. -/
def s0 : State DetExt :=
  { (wtS nIdle) with
    kheap := fun p => if p = 1 then some (.tcb tLo) else if p = 3 then some (.tcb tHi) else if p = 7 then some (.schedContext scL 0) else none
    idleThread := idleThreadPtr, curDomain := loD, domainList := [(0, 5), (1, 5)], domainIndex := 0, domainStartIndex := 0,
    domainTime := 3, curTime := 10, readyQueues := fun _ _ => [], releaseQueue := [3], schedulerAction := .resumeCurThread,
    reprogramTimer := false }

def sS (b : Bool) : State DetExt := updK s0 8 (.schedContext (scH b) 0)

theorem sS_k8 (b : Bool) : (sS b).kheap 8 = some (.schedContext (scH b) 0) := by simp [sS, updK_kheap]
theorem sS_k3 (b : Bool) : (sS b).kheap 3 = some (.tcb tHi) := by simp [sS, s0, updK_kheap, Function.update_of_ne]
theorem sS_k1 (b : Bool) : (sS b).kheap 1 = some (.tcb tLo) := by simp [sS, s0, updK_kheap, Function.update_of_ne]
theorem sS_k7 (b : Bool) : (sS b).kheap 7 = some (.schedContext scL 0) := by simp [sS, s0, updK_kheap, Function.update_of_ne]

theorem not_read8 : ¬ wAagS.canRead 8 := fun h => by
  have := gD_reads (d := wAagS.objAbs 8) h
  simp [wAagS] at this

theorem not_read3 : ¬ wAagS.canRead 3 := fun h => by
  have := gD_reads (d := wAagS.objAbs 3) h
  simp [wAagS] at this

theorem sS_equiv : ReadsEquiv wAagS (sS true) (sS false) ∧ AffectsEquiv wAagS ExL.lo (sS true) (sS false) :=
  ⟨(ReadsEquiv.refl wAagS s0).write_unobs (NonArch.schedContext (scH true) 0) (NonArch.schedContext (scH false) 0) not_read8,
    (AffectsEquiv.refl wAagS ExL.lo s0).write_unobs (NonArch.schedContext (scH true) 0) (NonArch.schedContext (scH false) 0)
      (fun h => not_read8 (by have := gD_reads (d := wAagS.objAbs 8) h.2; simp [wAagS] at this))⟩

theorem ne4 {p : ObjRef} (h : p = 1 ∨ p = 7) : ¬ (p = 3 ∨ p = 8 ∨ p = idleThreadPtr ∨ p = idleScPtr) := by
  rcases h with rfl | rfl <;> decide

theorem lo_obj {p : ObjRef} (hp : p = 1 ∨ p = 7) : wAagS.objAbs p = ExL.lo := if_neg (ne4 hp)

theorem lo_ne_hi : loD ≠ hiD := by decide

theorem canRead_lo {p : ObjRef} (hp : p = 1 ∨ p = 7) : wAagS.canRead p := by
  show SubjectReads wAagS.policy wAagS.subject (wAagS.objAbs p)
  rw [lo_obj hp]
  exact SubjectReads.lrefl

theorem silent3 : Silent wAagS ExL.lo 3 :=
  ⟨not_read3, fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this)⟩

theorem sS_tcb {b : Bool} {p : ObjRef} {x : Tcb} (hk : (sS b).kheap p = some (.tcb x)) : (p = 1 ∧ x = tLo) ∨ (p = 3 ∧ x = tHi) := by
  simp only [sS, s0, updK_kheap, Function.update_apply] at hk
  split_ifs at hk <;> simp_all

theorem sS_rq (b : Bool) : (sS b).releaseQueue = [3] := rfl
theorem sS_sa (b : Bool) : (sS b).schedulerAction = .resumeCurThread := rfl

theorem sS_awInv (b : Bool) : AwInv wAagS ExL.lo (sS b) where
  rqOk t ht := by
    rw [sS_rq] at ht
    obtain rfl : t = 3 := List.mem_singleton.mp ht
    exact ⟨tHi, 8, scH b, 0, sS_k3 b, rfl, sS_k8 b, by simp [scH]⟩
  sorted := by
    show List.Pairwise _ [3]
    exact List.pairwise_singleton _ _
  dom p x hk := by
    rcases sS_tcb hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lo_obj (Or.inl rfl)]
      show ExL.lo ∈ wAagS.domainAbs loD
      simp [wAagS, lo_ne_hi]
    · simp [wAagS, tHi, hiD]
  swDom p h := by rw [sS_sa] at h; cases h
  cls t ht := by
    rw [sS_rq] at ht
    obtain rfl : t = 3 := List.mem_singleton.mp ht
    exact Or.inr silent3
  scRead t x sc hk hs hr := by
    rcases sS_tcb hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : sc = 7 := (Option.some.inj hs).symm
      exact canRead_lo (Or.inr rfl)
    · exact absurd hr not_read3

theorem sS_awRel : AwRel wAagS ExL.lo (sS true) (sS false) :=
  ⟨sS_equiv.1.sched, sS_equiv.2, rfl, Or.inl rfl, sS_awInv true, sS_awInv false⟩

/-! ### `awaken`: the run `sS true` wakes the hidden thread `3`, the run `sS false` does not -/

theorem sS_ready (b : Bool) : readReleaseQNonEmptyAndReady (sS b) = some (decide ((refillHd (scH b)).rTime ≤ 10)) :=
  rdy_eq (sS_rq b) (sS_k3 b) rfl (sS_k8 b) (by simp [scH])

theorem sS_notC : ¬ the (readReleaseQNonEmptyAndReady (sS false)) = true := by
  rw [sS_ready, the_someA]
  decide

theorem sS_C : the (readReleaseQNonEmptyAndReady (sS true)) = true := by
  rw [sS_ready, the_someA]
  decide

def sA : State DetExt := swStep (relDeq (sS true) 3 true) 3 tHi

theorem sA_rq : sA.releaseQueue = [] := by
  unfold sA swStep
  split_ifs <;> simp [relDeq, tcbSchedDequeue, sS_rq, rqMap, rqUpd, schedUpd]

theorem rd_mem : ((), sA) ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) (sS true)).1 := by
  unfold tcbReleaseDequeue
  refine bind_mem' ⟨((sS true).releaseQueue, sS true), Set.mem_singleton _, ?_⟩
  refine bind_mem' ⟨((), sS true), ⟨by simp [sS_rq], rfl⟩, ?_⟩
  have e : the (sS true).releaseQueue.head? = 3 := rfl
  rw [e]
  refine bind_mem' ⟨((), relDeq (sS true) 3 true), ?_, ?_⟩
  · rw [tcbReleaseRemove_eq, if_pos ⟨by simp [sS_rq], rfl⟩]
    exact Set.mem_singleton _
  · have hk : (relDeq (sS true) 3 true).kheap 3 = some (.tcb tHi) := sS_k3 true
    have hn : NoSwitch (relDeq (sS true) 3 true) := fun p h => by
      have : (relDeq (sS true) 3 true).schedulerAction = .resumeCurThread := rfl
      rw [this] at h
      cases h
    rw [possibleSwitchTo_eq hk hn]
    exact Set.mem_singleton _

theorem awaken_witness :
    AwRel wAagS ExL.lo (sS true) (sS false) ∧ ∃ x y : Unit × State DetExt, x ∈ ((awaken : SMonad DetExt Unit) (sS true)).1 ∧
      y ∈ ((awaken : SMonad DetExt Unit) (sS false)).1 ∧ AwRel wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have hy : ((), sS false) ∈ ((awaken : SMonad DetExt Unit) (sS false)).1 := (whileLoop_stop sS_notC).2 rfl
  have hx : ((), sA) ∈ ((awaken : SMonad DetExt Unit) (sS true)).1 :=
    NonDet.WhileResults.step sS_C rd_mem (NonDet.WhileResults.done (cond_nil sA_rq))
  refine ⟨sS_awRel, _, _, hx, hy, awaken_rr wAagS ExL.lo sS_awRel wAagS_wfNI.distinct hx hy, fun h => ?_⟩
  have := congrArg (fun σ : State DetExt => σ.releaseQueue) h
  rw [sA_rq, sS_rq] at this
  cases this

/-! ### `schedule_eq_rr`'s hooks are unsatisfiable -/

/-- The witness thread `1` has no FPU flag. -/
theorem tLo_flags : TcbFlag.fpuDisabled ∉ tLo.tcbFlags := by
  simp [tLo, tcbF, defaultTcb]

/-- **`schedule_eq_rr` is vacuous**: its hook `hArm : ∀ u v, SchedRel u v → ArmPre u v` is false at `(u, u)` for the witness state, whose thread `1` lacks `fpuDisabled`
(`ArmPre.qs.sw`), although `SchedRel u u` holds. The hooks range over all related states, not over the outcomes of the run. -/
theorem hArm_unsat (aag : PASA ExL) (l : ExL) : ¬ ∀ u v : State DetExt, SchedRel aag l u v → ArmPre aag l u v := fun h =>
  tLo_flags ((h (sS true) (sS true) (SchedRel.ofReads (ReadsEquiv.refl aag _) (AffectsEquiv.refl aag l _))).qs.sw.2 1 tLo (sS_k1 true)).2

/-- **`schedule_eq_rr`'s other hook is unsatisfiable too**: `hSc` at `u = v =` the witness state with a context object as the current thread, whose `ScPre` needs a TCB there. -/
theorem hSc_unsat : ¬ ∀ u v : State DetExt, SchedEq wAagS u v → AffectsEquiv wAagS ExL.lo u v → CtOut wAagS ExL.lo u.curThread v.curThread →
    u.schedulerAction = .resumeCurThread → v.schedulerAction = .resumeCurThread → ScPre wAagS ExL.lo u v := fun h => by
  obtain ⟨xs, -, -, -, hk, -⟩ := h { sS true with curThread := 7 } { sS true with curThread := 7 } (SchedEq.refl _ _) (AffectsEquiv.refl _ _ _)
    (Or.inl ⟨rfl, Or.inl (canRead_lo (Or.inr rfl))⟩) rfl rfl
  have : (sS true).kheap 7 = some (.tcb xs) := hk
  rw [sS_k7] at this
  cases this

/-! ### `checkDomainTime` -/

theorem sS_noexp (b : Bool) : isCurDomainExpired (sS b) = false := by
  have : (sS b).domainTime = 3 := rfl
  simp [isCurDomainExpired, this]

theorem chk_mem (b : Bool) : ((), sS b) ∈ ((checkDomainTime : SMonad DetExt Unit) (sS b)).1 := by
  unfold checkDomainTime
  refine bind_mem' ⟨(isCurDomainExpired (sS b), sS b), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [sS_noexp]
  unfold NonDet.when
  rw [if_neg (by simp)]
  exact Set.mem_singleton _

theorem chk_witness : ∃ x y : Unit × State DetExt, x ∈ ((checkDomainTime : SMonad DetExt Unit) (sS true)).1 ∧
    y ∈ ((checkDomainTime : SMonad DetExt Unit) (sS false)).1 ∧ SchedRel wAagS ExL.lo x.2 y.2 :=
  ⟨_, _, chk_mem true, chk_mem false, checkDomainTime_rr wAagS ExL.lo (SchedRel.ofReads sS_equiv.1 sS_equiv.2)
    (sS_awInv true).dom (sS_awInv false).dom wAagS_wfNI.distinct (fun p h => by rw [sS_sa] at h; cases h)
    (fun p x sc h => by rw [sS_sa] at h; cases h) (chk_mem true) (chk_mem false)⟩

/-! ### `activateThread` (the subject's thread `1` is running) -/

theorem act_mem (b : Bool) : ((), sS b) ∈ ((activateThread : SMonad DetExt Unit) (sS b)).1 := by
  unfold activateThread
  have hk : (sS b).kheap (sS b).curThread = some (.tcb tLo) := sS_k1 b
  refine bind_mem' ⟨((sS b).curThread, sS b), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(tLo.tcbYieldTo, sS b), by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨((), sS b), ?_, ?_⟩
  · unfold NonDet.when
    rw [if_neg (by simp [tLo, tcbF, defaultTcb])]
    exact Set.mem_singleton _
  · dsimp only
    refine bind_mem' ⟨(tLo.tcbState, sS b), by unfold getThreadState; rw [threadGet_eq _ hk]; exact Set.mem_singleton _, ?_⟩
    exact Set.mem_singleton _

theorem act_witness : ∃ a b : Unit × State DetExt, a ∈ ((activateThread : SMonad DetExt Unit) (sS true)).1 ∧
    b ∈ ((activateThread : SMonad DetExt Unit) (sS false)).1 ∧ SchedEq wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧
      ((a.2.curThread = b.2.curThread ∧ a.2.schedulerAction = b.2.schedulerAction) ∨
        (Silent wAagS ExL.lo a.2.curThread ∧ Silent wAagS ExL.lo b.2.curThread)) := by
  refine ⟨_, _, act_mem true, act_mem false, ?_⟩
  exact activateThread_rr wAagS ExL.lo sS_equiv.1.sched sS_equiv.2 (x := tLo) (y := tLo) (sS_k1 true) (sS_k1 false) (fun _ => rfl) rfl rfl
    (Or.inl ⟨rfl, rfl, canRead_lo (Or.inl rfl), fun sc h => by
      obtain rfl : sc = 7 := (Option.some.inj h).symm
      exact canRead_lo (Or.inr rfl)⟩) (act_mem true) (act_mem false)

end

end Fl4ProofsA64.P4
