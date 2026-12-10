/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: the budget-charging witness, part 2**: `BudgetPreX` and every premise of
`interrupt_full_rrX` hold on the worlds of `ConfWitTopBudgetRunX`, both runs of the event stage have a result, and the results differ.
This is the event stage of `callKernel`, not the whole entry: after a charge the timer is reprogrammed, and the `opaque` `setDeadline`
has no totality law. No oracle premise. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitTopBudgetRunX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

theorem xwb_ok (b : Bool) : ∀ x ∈ xwb_objs b, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | h
  · have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
    have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
    simp [xww_ObjL, xww_Clean, xwb_sc, xww_sc, defaultSchedContext, a1, a2]
  · exact xaw_ok 0 b x h

theorem xwb_refined (b : Bool) : PasRefined wAagSX (xwb_st b) :=
  PasRefined.of_same (xww_pasRefined (xww_local (Z := DetExt) _ (xwb_ok b))) rfl rfl rfl rfl

theorem xwb_ne2 (p : ObjRef) (h : p ≠ xwp_t2) : (xwb_st false).kheap p = (xwb_st true).kheap p := by
  show (xwb_objs false).lookup p = (xwb_objs true).lookup p
  unfold xwb_objs
  simp only [List.lookup_cons, xaw_lookup 0 0 false true p h]

theorem xwb_states (P : ExL → Prop) (hP : ∀ l, P l → l = ExL.lo) :
    StatesEquivForLabelsX wAagSX P (xwb_st false) (xwb_st true) := by
  have ne : ∀ p, P (wAagSX.objAbs p) → p ≠ xwp_t2 := fun p hp e => by
    subst e
    have := hP _ hp
    rw [xwp_hi (p := xwp_t2) (by decide)] at this
    cases this
  exact
    { kheap := fun p hp => xwb_ne2 p (ne p hp), machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩, cdt := fun _ _ => rfl,
      cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl, irqNode := fun _ _ => rfl,
      x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl, readyQueues := fun _ _ => rfl,
      asids := fun _ _ _ => ⟨rfl, fun _ hp => (by cases hp)⟩, releaseQueue := rfl,
      fpu := fun x _ => by
        have e : ∀ b, ¬(xwb_st b).archState.x64CurrentFpuOwner = some x := fun b h => by cases h
        unfold hwFpuOfX
        rw [if_neg (e false), if_neg (e true)] }

theorem xwb_reads : ReadsEquivX wAagSX (xwb_st false) (xwb_st true) :=
  { xtw_reads with states := fun d hd => xwb_states _ (fun l e => by subst e; exact xwp_reads_lo hd), curSc := fun _ => rfl }

theorem xwb_affects : AffectsEquivX wAagSX ExL.lo (xwb_st false) (xwb_st true) :=
  fun _ => xwb_states _ (fun _ x => xwp_reads_lo x)

theorem xwb_stne : xwb_st false ≠ xwb_st true := fun h => by
  have := congrArg (fun s => s.kheap xwp_t2) h
  simp only [xwb_k2] at this
  simp [xaw_t2, xww_tcb] at this

theorem xwb_pre (b : Bool) : XwbPre (tsF (xwb_st b)) :=
  ⟨rfl, rfl, by show idleScPtr ≠ xwp_s1; decide, xwb_ks b, xwb_k1 b, (xtw_ts b).1, rfl, rfl⟩

theorem xwb_mid (b : Bool) : (chargeMid 0 : SMonad DetExt Unit) (tsF (xwb_st b)) = ({((), { tsF (xwb_st b) with consumedTime := 0 })}, False) := by
  have P := xwb_pre b
  have ne : xwp_s1 ≠ (tsF (xwb_st b)).idleSc := fun h => P.isc h.symm
  have body : (do
      let robin ← isRoundRobin xwp_s1
      if robin then refillResetRr xwp_s1 else refillBudgetCheck 0
      updateSchedContext xwp_s1 (fun sc => { sc with scConsumed := sc.scConsumed + 0 }) : SMonad DetExt Unit) (tsF (xwb_st b))
      = ({((), tsF (xwb_st b))}, False) := by
    rw [nd_bind_one (xwb_rr P.ks)]
    dsimp only
    rw [if_pos rfl, nd_bind_one (xwb_reset P.ks)]
    exact xwb_upd P.ks (by rfl)
  unfold chargeMid
  rw [nd_gets_bind, P.csc, nd_gets_bind]
  rw [nd_bind_one (show (NonDet.when (xwp_s1 ≠ (tsF (xwb_st b)).idleSc) _ : SMonad DetExt Unit) (tsF (xwb_st b))
    = ({((), tsF (xwb_st b))}, False) from (xwb_when ne).trans body)]
  rfl

theorem xwb_read (b : Bool) : ∀ u ∈ ((chargeMid (tsF (xwb_st false)).consumedTime : SMonad DetExt Unit) (tsF (xwb_st b))).1,
    u.2 = { tsF (xwb_st b) with consumedTime := 0 } ∧ PostponePre wAagSX ExL.lo u.2 := fun u hu => by
  rw [(xwb_pre false).cons, xwb_mid b] at hu
  have e : u = ((), { tsF (xwb_st b) with consumedTime := 0 }) := hu
  rw [e]
  refine ⟨rfl, fun sc n tp hk htp => ?_, List.Pairwise.nil, fun y sc hy => ?_⟩
  · have : some (KernelObject.schedContext sc n) = some (.schedContext xwb_sc 0) := hk.symm.trans (xwb_ks b)
    have es : sc = xwb_sc := (KernelObject.schedContext.inj (Option.some.inj this)).1
    rw [es] at htp
    rw [show tp = xwp_t1 from (Option.some.inj htp).symm]
    exact xwp_read (by decide)
  · have : ∃ x, (xwb_st b).kheap y = some (.tcb x) ∧ x.tcbSchedContext = some sc := by
      unfold threadRead Lookup.oliftM at hy
      change (getTcb (Z := DetExt) y _).bind (fun a => some a.tcbSchedContext) = some (some sc) at hy
      obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.1 hy
      refine ⟨x, ?_, Option.some.inj hs⟩
      cases ht : (xwb_st b).kheap y with
      | none =>
        have : getTcb (Z := DetExt) y (xwb_st b) = none := by simp [getTcb, readObject, ht]
        exact absurd (hx.symm.trans this) (by simp)
      | some ko =>
        cases ko with
        | tcb t =>
          have : getTcb (Z := DetExt) y (xwb_st b) = some t := getTcb_someX ht
          rw [show x = t from Option.some.inj (hx.symm.trans this)]
        | _ =>
          have : getTcb (Z := DetExt) y (xwb_st b) = none := by simp [getTcb, readObject, ht]
          exact absurd (hx.symm.trans this) (by simp)
    obtain ⟨x, hk, hs⟩ := this
    have o := (xwb_ok b _ (xww_mem hk)).1
    simp only [xww_ObjL] at o
    have el : wAagSX.objAbs sc = wAagSX.objAbs y := o.2.2.2.1 sc hs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs sc)
      rw [el]; exact h
    · exact ⟨h.1, by rw [el]; exact h.2⟩

theorem xwb_budget : BudgetPreX wAagSX ExL.lo (tsF (xwb_st false)) (tsF (xwb_st true)) := by
  have P := xwb_pre false
  have cr : wAagSX.canRead xwp_t1 := xwp_read (by decide)
  have cs : wAagSX.canRead xwp_s1 := xwp_read (by decide)
  have nsw : ∀ p, (tsF (xwb_st false)).schedulerAction ≠ .switchThread p := fun p h => by
    cases (show SchedulerAction.resumeCurThread = .switchThread p from h)
  refine { sc := cs, ct := cr, hasSc := ⟨_, _, P.ks⟩, hasTcb := ⟨_, P.kt⟩, ctSc := fun x hk c hc => ?_,
           sw := fun p h => absurd h (nsw p), swSc := fun p _ _ h _ _ => absurd h (nsw p), pre := fun u hu => ?_,
           preT := fun u hu => (xwb_read true u hu).2 }
  · have e : x = xww_tcb xwp_loD xwp_n1 xwp_s1 0 := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans P.kt))
    rw [e] at hc
    rw [show c = xwp_s1 from (Option.some.inj hc).symm]; exact cs
  · obtain ⟨e, pp⟩ := xwb_read false u hu
    refine ⟨fun _ sc n hk hper => ?_, pp⟩
    rw [e] at hk
    have : some (KernelObject.schedContext sc n) = some (.schedContext xwb_sc 0) := hk.symm.trans P.ks
    exact absurd (by rw [(KernelObject.schedContext.inj (Option.some.inj this)).1]; rfl) hper

/-- The result of the event stage. -/
def xwb_x (b : Bool) : State DetExt :=
  irqSet (xwb_out (tsF (xwb_st b))) ((xwb_out (tsF (xwb_st b))).machineState.irqState + 1)

theorem xwb_ev (b : Bool) : (∀ x ∈ (evStageX .interrupt (xwb_st b)).1, x.2 = xwb_x b) ∧
    (Except.ok (), xwb_x b) ∈ (evStageX .interrupt (xwb_st b)).1 := by
  have e : (handleEvent .interrupt : PMonad DetExt Unit) = withoutPreemption (do
      updateTimeStamp; let _ ← checkBudget; maybeHandleInterrupt false) := rfl
  have msk : (xwb_out (tsF (xwb_st b))).machineState.irqMasks = fun _ => true := rfl
  have cb := xwb_checkBudget (xwb_pre b)
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨z, hz, ex⟩ := evStage_liftX e hx
    obtain ⟨a, ha, h1⟩ := bind_mem hz
    rw [uts_mem ha] at h1
    obtain ⟨c, hc, h2⟩ := bind_mem h1
    rw [cb] at hc
    rw [show c = (false, xwb_out (tsF (xwb_st b))) from hc] at h2
    rw [ex]
    exact (xtw_mhi msk).1 z h2
  · unfold evStageX
    rw [e]
    have run : ((), xwb_x b) ∈ ((do updateTimeStamp; let _ ← checkBudget; maybeHandleInterrupt false : SMonad DetExt Unit) (xwb_st b)).1 :=
      ⟨((), tsF (xwb_st b)), xne_uts _, (false, xwb_out (tsF (xwb_st b))), by rw [cb]; exact rfl, (xtw_mhi msk).2⟩
    exact ⟨(Except.ok (), xwb_x b), ⟨((), xwb_x b), run, rfl⟩, rfl⟩

/-- **The witness of the charging branch** through `interrupt_full_rrX`. -/
theorem xwb_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwb_st false) ∧ PasRefined wAagSX (xwb_st true) ∧
    xwb_st false ≠ xwb_st true ∧ BudgetPreX wAagSX ExL.lo (tsF (xwb_st false)) (tsF (xwb_st true)) ∧
    (∃ x, x ∈ (evStageX .interrupt (xwb_st false)).1) ∧ (∃ y, y ∈ (evStageX .interrupt (xwb_st true)).1) ∧
    ∀ x ∈ (evStageX .interrupt (xwb_st false)).1, ∀ y ∈ (evStageX .interrupt (xwb_st true)).1,
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧ x.2.releaseQueue = [xwp_t1] ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have hok : ∀ c ∈ ((checkBudget : SMonad DetExt Bool) (tsF (xwb_st false))).1, ∀ irq,
      gaiRes c.2.machineState = some irq → IrqOkX wAagSX c.2 irq := fun c hc irq h => by
    rw [xwb_checkBudget (xwb_pre false)] at hc
    rw [show c = (false, xwb_out (tsF (xwb_st false))) from hc] at h
    rw [xtw_masked _ rfl] at h
    cases h
  have R := interrupt_full_rrX wAagSX ExL.lo xwb_reads xwb_affects xwb_budget hok
  refine ⟨xwp_wfNI, xwb_refined false, xwb_refined true, xwb_stne, xwb_budget, ⟨_, (xwb_ev false).2⟩, ⟨_, (xwb_ev true).2⟩,
    fun x hx y hy => ?_⟩
  obtain ⟨r1, r2⟩ := R x hx y hy
  have ex := (xwb_ev false).1 x hx
  have ey := (xwb_ev true).1 y hy
  have pr : ∀ b, PasRefined wAagSX (xwb_x b) := fun b => PasRefined.of_same (xwb_refined b) rfl rfl rfl rfl
  refine ⟨r1, r2, by rw [ex]; rfl, by rw [ex]; exact pr false, by rw [ey]; exact pr true, fun h => ?_⟩
  rw [ex, ey] at h
  have := congrArg (fun s => s.kheap xwp_t2) h
  have k : ∀ b, (xwb_x b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := xwb_k2
  simp only [k] at this
  simp [xaw_t2, xww_tcb] at this

end

end Fl4Proofs.P4
