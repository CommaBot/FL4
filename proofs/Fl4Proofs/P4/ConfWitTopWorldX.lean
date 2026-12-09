/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: the worlds of the `callKernel` witness** and their run: a spurious interrupt, `schedule`
(resume the current thread). The two worlds differ only at the hidden thread `xwp_t2`; all lines are masked and the clock fields are set so
that `updateTimeStamp` consumes nothing, so no premise on any oracle.
-/
import Fl4Proofs.P4.ConfWitTopRunX
import Fl4Proofs.P4.ConfWitSchedTopX3

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-! ### The worlds -/

/-- The low context, with a refill that covers any budget check. -/
def xtw_sc : SchedContext := { xww_sc xwp_t1 with scRefills := [{ rTime := 0, rAmount := -1 }] }

def xtw_objs (b : Bool) : List (ObjRef × KernelObject) := (xwp_s1, .schedContext xtw_sc 0) :: xaw_objs 0 b

/-- `xwp_t1` current in `lo`, every line masked, the clock at the value the next read returns, a long domain. -/
def xtw_st (b : Bool) : State DetExt :=
  let σ : State DetExt := xww_state (xtw_objs b)
  { σ with machineState := { σ.machineState with irqMasks := fun _ => true },
           curTime := gctCur σ.machineState.timeState σ.machineState.lastMachineTime, domainTime := -1 }

theorem xtw_ok (b : Bool) : ∀ x ∈ xtw_objs b, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | h
  · have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
    have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
    simp [xww_ObjL, xww_Clean, xtw_sc, xww_sc, defaultSchedContext, a1, a2]
  · exact xaw_ok 0 b x h

theorem xtw_refined (b : Bool) : PasRefined wAagSX (xtw_st b) :=
  PasRefined.of_same (xww_pasRefined (xww_local (Z := DetExt) _ (xtw_ok b))) rfl rfl rfl rfl

theorem xtw_k1 (b : Bool) : (xtw_st b).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by
  have e : (xwp_t1 == xwp_s1) = false := by decide
  simp [xtw_st, xww_state, xtw_objs, xaw_objs, List.lookup_cons, e]

theorem xtw_ks (b : Bool) : (xtw_st b).kheap xwp_s1 = some (.schedContext xtw_sc 0) := by
  simp [xtw_st, xww_state, xtw_objs]

theorem xtw_ne2 (p : ObjRef) (h : p ≠ xwp_t2) : (xtw_st false).kheap p = (xtw_st true).kheap p := by
  show (xtw_objs false).lookup p = (xtw_objs true).lookup p
  unfold xtw_objs
  simp only [List.lookup_cons, xaw_lookup 0 0 false true p h]

theorem xtw_k2 (b : Bool) : (xtw_st b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := by
  have e : (xwp_t2 == xwp_s1) = false := by decide
  have f : (xaw_objs 0 b).lookup xwp_t2 = some (.tcb (xaw_t2 0 b)) := by
    have := xaw_k2 0 b xwp_loD none
    simpa [xaw_st, xww_state] using this
  show (xtw_objs b).lookup xwp_t2 = _
  simp only [xtw_objs, List.lookup_cons, e, f]

theorem xtw_states (P : ExL → Prop) (hP : ∀ l, P l → l = ExL.lo) :
    StatesEquivForLabelsX wAagSX P (xtw_st false) (xtw_st true) := by
  have ne : ∀ p, P (wAagSX.objAbs p) → p ≠ xwp_t2 := fun p hp e => by
    subst e
    have := hP _ hp
    rw [xwp_hi (p := xwp_t2) (by decide)] at this
    cases this
  exact
    { kheap := fun p hp => xtw_ne2 p (ne p hp), machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩, cdt := fun _ _ => rfl,
      cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl, irqNode := fun _ _ => rfl,
      x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl, readyQueues := fun _ _ => rfl,
      asids := fun _ _ _ => ⟨rfl, fun _ hp => (by cases hp)⟩, releaseQueue := rfl,
      fpu := fun x _ => by
        have e : ∀ b, ¬(xtw_st b).archState.x64CurrentFpuOwner = some x := fun b h => by cases h
        unfold hwFpuOfX
        rw [if_neg (e false), if_neg (e true)] }

theorem xtw_reads : ReadsEquivX wAagSX (xtw_st false) (xtw_st true) :=
  { states := fun d hd => xtw_states _ (fun l e => by subst e; exact xwp_reads_lo hd), curThread := rfl, curDomain := rfl,
    schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
    curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
    idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl }

theorem xtw_affects : AffectsEquivX wAagSX ExL.lo (xtw_st false) (xtw_st true) :=
  fun _ => xtw_states _ (fun _ x => xwp_reads_lo x)

theorem xtw_stne : xtw_st false ≠ xtw_st true := fun h => by
  have := congrArg (fun s => s.kheap xwp_t2) h
  simp only [xtw_k2] at this
  simp [xaw_t2, xww_tcb] at this

/-! ### The run -/

/-- The state after the event stage (and, unchanged, after `schedule` and `activateThread`). -/
def xtw_e (b : Bool) : State DetExt := irqSet (tsF (xtw_st b)) ((tsF (xtw_st b)).machineState.irqState + 1)

theorem xtw_minb : ¬ (0 + MIN_BUDGET : Word64) ≥ -1 := by
  have k : ∀ k : BitVec 64, ¬ (0 + 2 * k : BitVec 64) ≥ -1 := fun k h => by bv_omega
  exact k kernelWCETTicks

theorem xtw_ts (b : Bool) : (tsF (xtw_st b)).consumedTime = 0 ∧ (tsF (xtw_st b)).domainTime = -1 := by
  have c : gctCur (xtw_st b).machineState.timeState (xtw_st b).machineState.lastMachineTime - (xtw_st b).curTime = 0 :=
    BitVec.sub_self _
  have c0 : (xtw_st b).consumedTime = 0 := rfl
  have d : (xtw_st b).domainTime = -1 := rfl
  refine ⟨?_, ?_⟩
  · show (xtw_st b).consumedTime + (gctCur _ _ - (xtw_st b).curTime) = 0
    rw [c, c0]; exact BitVec.add_zero _
  · show (if numDomains > 1 then (if _ + MIN_BUDGET ≥ (xtw_st b).domainTime then 0 else (xtw_st b).domainTime - _)
      else (xtw_st b).domainTime) = -1
    rw [c, d]
    split_ifs with h1 h2
    · exact absurd h2 xtw_minb
    · exact BitVec.sub_zero _
    · rfl

theorem xtw_suff (b : Bool) : readScRefillSufficient (tsF (xtw_st b)).curSc (tsF (xtw_st b)).consumedTime (tsF (xtw_st b)) = some true := by
  have e : (tsF (xtw_st b)).curSc = xwp_s1 := rfl
  have k : (tsF (xtw_st b)).kheap xwp_s1 = some (.schedContext xtw_sc 0) := xtw_ks b
  have m : MIN_BUDGET ≤ refillCapacity 0 { rTime := 0, rAmount := -1 } := by
    have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
      rw [if_neg (by bv_omega)]; bv_omega
    exact h MIN_BUDGET
  rw [e, (xtw_ts b).1]
  have r : xtw_sc.scRefills = [{ rTime := 0, rAmount := -1 }] := rfl
  unfold readScRefillSufficient readRefillHead readSchedContext readObject
  simp [bind, ReaderT.bind, k, r, refillSufficient, refillHd, m, Lookup.oreturn, Lookup.ofail, Lookup.oassert]
  exact m

theorem xtw_budget (b : Bool) : BudgetOkX wAagSX (tsF (xtw_st b)) := ⟨xwp_read (p := xwp_s1) (by decide), xtw_suff b⟩

theorem xtw_ev (b : Bool) : (∀ x ∈ (evStageX .interrupt (xtw_st b)).1, x.2 = xtw_e b) ∧
    (Except.ok (), xtw_e b) ∈ (evStageX .interrupt (xtw_st b)).1 := by
  have e : (handleEvent .interrupt : PMonad DetExt Unit) = withoutPreemption (do
      updateTimeStamp; let _ ← checkBudget; maybeHandleInterrupt false) := rfl
  have msk : (tsF (xtw_st b)).machineState.irqMasks = fun _ => true := rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨z, hz, ex⟩ := evStage_liftX e hx
    obtain ⟨a, ha, h1⟩ := bind_mem hz
    rw [uts_mem ha] at h1
    obtain ⟨c, hc, h2⟩ := bind_mem h1
    rw [checkBudget_suffX (xtw_suff b) hc] at h2
    rw [ex]
    exact (xtw_mhi msk).1 z h2
  · unfold evStageX
    rw [e]
    have run : ((), xtw_e b) ∈ ((do updateTimeStamp; let _ ← checkBudget; maybeHandleInterrupt false : SMonad DetExt Unit) (xtw_st b)).1 :=
      ⟨((), tsF (xtw_st b)), xne_uts _, (_, tsF (xtw_st b)), xne_checkBudget (xtw_suff b), (xtw_mhi msk).2⟩
    exact ⟨(Except.ok (), xtw_e b), ⟨((), xtw_e b), run, rfl⟩, rfl⟩

theorem xtw_refinedE (b : Bool) : PasRefined wAagSX (xtw_e b) := PasRefined.of_same (xtw_refined b) rfl rfl rfl rfl

theorem xtw_inv (b : Bool) : AwInvX wAagSX ExL.lo (xtw_e b) := by
  have h := xwsc_inv (fun x hx => (xtw_ok b x hx).1)
  exact { h with sorted := List.Pairwise.nil }

theorem xtw_domTime (b : Bool) : (xtw_e b).domainTime ≠ 0 := by
  have e : (xtw_e b).domainTime = -1 := (xtw_ts b).2
  rw [e]
  show (-1 : BitVec 64) ≠ 0
  decide

theorem xtw_sat (b : Bool) : (scAndTimer : SMonad DetExt Unit) (xtw_e b) = ({((), xtw_e b)}, False) :=
  xtw_scAndTimer (x := xww_tcb xwp_loD xwp_n1 xwp_s1 0) (c := xtw_sc) (n := 0) (xtw_k1 b) rfl (xtw_ks b) rfl

theorem xtw_schedule (b : Bool) : (∀ x ∈ ((schedule : SMonad DetExt Unit) (xtw_e b)).1, x = ((), xtw_e b)) ∧
    ((), xtw_e b) ∈ ((schedule : SMonad DetExt Unit) (xtw_e b)).1 := by
  have aw := xwsc_awaken (σ := xtw_e b) rfl
  have ck := xwsc_chk (xtw_domTime b)
  have sa : (xtw_e b).schedulerAction = .resumeCurThread := rfl
  have u : ∀ x ∈ ((schedule : SMonad DetExt Unit) (xtw_e b)).1, x = ((), xtw_e b) := fun x hx => by
    obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
    rw [aw] at ha
    rw [show a = ((), xtw_e b) from ha, ck] at hc
    rw [show c = ((), xtw_e b) from hc] at h
    simp only [sa, armK, xtw_sat] at h
    exact h
  have ne : ∃ y, y ∈ ((schedule : SMonad DetExt Unit) (xtw_e b)).1 := by
    have sat : ∃ y, y ∈ ((scAndTimer : SMonad DetExt Unit) (xtw_e b)).1 := ⟨((), xtw_e b), by rw [xtw_sat]; exact rfl⟩
    unfold schedule
    refine xne_bind ⟨((), xtw_e b), by rw [aw]; exact rfl⟩ fun a ha => ?_
    rw [aw] at ha
    rw [show a = ((), xtw_e b) from ha]
    refine xne_bind ⟨((), xtw_e b), by rw [ck]; exact rfl⟩ fun c hc => ?_
    rw [ck] at hc
    rw [show c = ((), xtw_e b) from hc]
    refine xne_bind (xne_gets _ _) fun d hd => ?_
    rw [show d = ((xtw_e b).curThread, xtw_e b) from hd]
    refine xne_bind (xne_gets _ _) fun f hf => ?_
    rw [show f = (schedulable (xtw_e b).curThread (xtw_e b), xtw_e b) from hf]
    refine xne_bind (xne_gets _ _) fun g hg => ?_
    rw [show g = (SchedulerAction.resumeCurThread, xtw_e b) from hg]
    dsimp only
    exact sat
  refine ⟨u, ?_⟩
  obtain ⟨y, hy⟩ := ne
  rw [u y hy] at hy
  exact hy

end

end Fl4Proofs.P4
