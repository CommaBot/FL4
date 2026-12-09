/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: witness of the `yieldTo` arm** (`ConfInvScYieldX1`): the current thread yields to a
second low thread of equal priority, so the yield link is made, both are queued and a reschedule follows. Premises met, both runs have a result,
the results are `PasRefined`, related and different. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvScYieldX1
import Fl4Proofs.P4.ConfWitInvScWorldX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwy_t3 : ObjRef := 0xA05000#64
/-- The target thread, bound to the context. -/
def xwy_x : Tcb := xww_tcb xwp_loD xwp_n1 xwp_s1 0
def xwy_sc : SchedContext := { xwi_sc0 with scTcb := some xwy_t3 }
def xwy_pre : List (ObjRef × KernelObject) :=
  [(xwp_t1, .tcb xwi_t0), (xwp_s1, .schedContext xwy_sc 0), (xwy_t3, .tcb xwy_x)]

theorem xwy_labels : wAagSX.objAbs xwp_t1 = ExL.lo ∧ wAagSX.objAbs xwp_s1 = ExL.lo ∧ wAagSX.objAbs xwp_n1 = ExL.lo ∧
    wAagSX.objAbs xwy_t3 = ExL.lo := ⟨xwp_lo (by decide), xwp_lo (by decide), xwp_lo (by decide), xwp_lo (by decide)⟩

theorem xwy_okT {x : Tcb} {p : ObjRef} (hp : wAagSX.objAbs p = ExL.lo) (h : x = xwi_t0 ∨ x = xwy_x ∨
    x = tcbYieldToUpdate (fun _ => some xwp_s1) xwi_t0) : xww_ObjL wAagSX p (.tcb x) ∧ xww_Clean (.tcb x) := by
  obtain ⟨a, b, c, -⟩ := xwy_labels
  rcases h with rfl | rfl | rfl <;>
    simp [xww_ObjL, xww_Clean, xwi_t0, xwy_x, xww_tcb, defaultTcb, tcbStToAuth, tcbYieldToUpdate, xwp_domLo, hp, b, c]

theorem xwy_okSc {c : SchedContext} (h1 : c.scTcb = some xwy_t3) (h2 : c.scReplies = [])
    (h3 : ∀ t, c.scYieldFrom = some t → t = xwp_t1) : xww_ObjL wAagSX xwp_s1 (.schedContext c 0) ∧ xww_Clean (.schedContext c 0) := by
  obtain ⟨a, b, -, d⟩ := xwy_labels
  refine ⟨⟨fun t ht => ?_, fun r hr => ?_, fun t ht => ?_⟩, trivial⟩
  · rw [h1] at ht; rw [show t = xwy_t3 from (Option.some.inj ht).symm, d, b]
  · rw [h2] at hr; cases hr
  · rw [h3 t ht, a, b]

theorem xwy_low : XwiLow xwy_pre := by
  obtain ⟨a, b, -, d⟩ := xwy_labels
  refine ⟨fun x hx => ?_, by decide⟩
  simp only [xwy_pre, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact xwy_okT a (Or.inl rfl)
  · exact xwy_okSc rfl rfl (fun t h => by cases h)
  · exact xwy_okT d (Or.inr (Or.inl rfl))

theorem xwy_look (b : Bool) (p : ObjRef) (o : KernelObject) (h : xwy_pre.lookup p = some o) :
    (xwi_st xwy_pre b).kheap p = some o := by
  show (xwy_pre ++ xaw_objs 0 b).lookup p = some o
  rw [List.lookup_append, h]; rfl

theorem xwy_ks (b : Bool) : (xwi_st xwy_pre b).kheap xwp_s1 = some (.schedContext xwy_sc 0) := by
  have e : (xwp_s1 == xwp_t1) = false := by decide
  exact xwy_look b _ _ (by simp [xwy_pre, List.lookup_cons, e])
theorem xwy_kt (b : Bool) : (xwi_st xwy_pre b).kheap xwy_t3 = some (.tcb xwy_x) := by
  have e : (xwy_t3 == xwp_t1) = false ∧ (xwy_t3 == xwp_s1) = false := by decide
  exact xwy_look b _ _ (by simp [xwy_pre, List.lookup_cons, e.1, e.2])
theorem xwy_kc (b : Bool) : (xwi_st xwy_pre b).kheap (xwi_st xwy_pre b).curThread = some (.tcb xwi_t0) :=
  xwy_look b xwp_t1 _ (by simp [xwy_pre])

theorem xwy_pre_ok (b : Bool) : YtPreX wAagSX xwp_s1 (xwi_st xwy_pre b) := by
  have suff : refillSufficient 0 (refillHd xwy_sc) = true := by
    refine decide_eq_true ?_
    have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
      rw [if_neg (by bv_omega)]; bv_omega
    exact h MIN_BUDGET
  refine ⟨_, _, xwy_t3, _, _, xwy_ks b, rfl, xwy_kt b, xwy_kc b, xwp_read (by decide), fun p h => ?_, ?_,
    (show xwp_t1 ≠ xwy_t3 by decide), fun p h => ?_, (by intro h; cases h),
    (by show decide ((0 : BitVec 64) + 0 ≤ 0) = true; decide), suff⟩
  · rw [show p = xwp_s1 from (Option.some.inj h).symm]; exact xwp_read (by decide)
  · show wAagSX.canRead xwp_t1
    exact xwp_read (by decide)
  · cases (show SchedulerAction.resumeCurThread = .switchThread p from h)

theorem xwy_sched (b : Bool) : schedulable xwy_t3 (xwi_st xwy_pre b) = true := by
  have a : tcbsOf (xwi_st xwy_pre b) xwy_t3 = some xwy_x := by
    show optMap (xwi_st xwy_pre b).kheap Fl4Spec.tcbOf xwy_t3 = _
    unfold optMap; rw [xwy_kt]; rfl
  have st : optMapSome (tcbsOf (xwi_st xwy_pre b)) Tcb.tcbState xwy_t3 = some .running := by
    unfold optMapSome optMap; rw [a]; rfl
  have c : optMap (optMap (tcbsOf (xwi_st xwy_pre b)) Tcb.tcbSchedContext) (scsOf (xwi_st xwy_pre b)) xwy_t3 = some xwy_sc := by
    have d : optMap (tcbsOf (xwi_st xwy_pre b)) Tcb.tcbSchedContext xwy_t3 = some xwp_s1 := by unfold optMap; rw [a]; rfl
    have e : scsOf (xwi_st xwy_pre b) xwp_s1 = some xwy_sc := by
      show optMap (xwi_st xwy_pre b).kheap Fl4Spec.scOf xwp_s1 = _
      unfold optMap; rw [xwy_ks]; rfl
    have om : ∀ (f : ObjRef → Option ObjRef) (g : ObjRef → Option SchedContext) (x y : ObjRef), f x = some y →
        optMap f g x = g y := fun f g x y h => by unfold optMap; rw [h]
    exact (om _ _ _ _ d).trans e
  unfold schedulable
  refine decide_eq_true ⟨?_, ?_, ?_⟩
  · unfold optPred; rw [st]; rfl
  · unfold optPred; rw [c]; rfl
  · exact List.not_mem_nil

/-- The state after the yield. -/
def xwy_out (b : Bool) : State DetExt := ytStepX (xwi_st xwy_pre b) xwp_s1 xwy_t3 xwp_t1 xwy_sc 0 xwy_x xwi_t0

theorem xwy_run (b : Bool) : (invokeSchedContext (.invokeSchedContextYieldTo xwp_s1) : SMonad DetExt (List Data)) (xwi_st xwy_pre b)
    = ({([], xwy_out b)}, False) := by
  have P := xwy_pre_ok b
  have n : ∀ p, (xwi_st xwy_pre b).schedulerAction ≠ .switchThread p := fun p h => by
    cases (show SchedulerAction.resumeCurThread = .switchThread p from h)
  have rdy : refillReady (xwi_st xwy_pre b).curTime (refillHd xwy_sc) = true := by
    show decide ((0 : BitVec 64) + 0 ≤ 0) = true
    decide
  have suff : refillSufficient 0 (refillHd xwy_sc) = true := by
    obtain ⟨c, m, t, x, xc, hs, -, -, -, -, -, -, -, -, -, -, h⟩ := P
    have e := hs.symm.trans (xwy_ks b)
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    rw [e.1] at h
    exact h
  have none : YtNoneX xwp_s1 (xwi_st xwy_pre b) := fun c m h => by
    have e := h.symm.trans (xwy_ks b)
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    rw [e.1]; rfl
  have res : ytInOutX (xwi_st xwy_pre b) xwp_s1 xwy_t3 xwp_t1 xwy_sc 0 xwy_x xwi_t0 = (false, xwy_out b) := by
    unfold ytInOutX
    rw [if_pos (xwy_sched b), if_neg (show ¬ xwy_x.tcbPriority < xwi_t0.tcbPriority by
      show ¬ (0 : BitVec 8) < 0
      decide)]
    rfl
  rw [yieldTo_none_eqX ⟨_, _, xwy_ks b⟩ none]
  unfold ytRestX
  rw [nd_bind_one (ytResume_nopX (xwy_ks b) rfl (xwy_kt b) (by intro h; cases h) rdy suff),
    nd_bind_one (ytIn_eqX (ct := xwp_t1) (xc := xwi_t0) (xwy_ks b) rfl (xwy_kt b) (xwy_kc b) rfl (by decide) n), res]
  rfl

def xwy_new : List (ObjRef × KernelObject) :=
  (xwp_s1, .schedContext (scYieldFromUpdate (fun _ => some xwp_t1) xwy_sc) 0) ::
    (xwp_t1, .tcb (tcbYieldToUpdate (fun _ => some xwp_s1) xwi_t0)) :: xwy_pre

/-- **The witness of the `yieldTo` arm.** -/
theorem xwy_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwi_st xwy_pre false) ∧ PasRefined wAagSX (xwi_st xwy_pre true) ∧
    xwi_st xwy_pre false ≠ xwi_st xwy_pre true ∧
    XwiOut (invokeSchedContext (.invokeSchedContextYieldTo xwp_s1)) (xwi_st xwy_pre false) (xwi_st xwy_pre true) := by
  have J := xwisc_joint xwy_low
  obtain ⟨a, -, -, -⟩ := xwy_labels
  have L : XwiLow xwy_new :=
    xwi_low_cons (xwi_low_cons xwy_low (xwy_okT a (Or.inr (Or.inr rfl))) (by decide))
      (xwy_okSc rfl rfl (fun t h => (Option.some.inj h).symm)) (by decide)
  have k : ∀ b, (xwy_out b).kheap = fun p => (xwy_new ++ xaw_objs 0 b).lookup p := fun b => by
    show Function.update (Function.update (xwi_st xwy_pre b).kheap _ _) _ _ = _
    rw [xwi_cons]; exact xwi_upd _ _ _
  have ne : xwi_st xwy_pre false ≠ xwi_st xwy_pre true := fun e => by
    have q : ∀ b, (xwi_st xwy_pre b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := fun b => (xwi_lookup b xwy_pre xwy_low.2).1
    have := congrArg (fun s => s.kheap xwp_t2) e
    simp only [q] at this
    simp [xaw_t2, xww_tcb] at this
  refine ⟨xwp_wfNI, xwi_ref xwy_low false rfl rfl rfl rfl, xwi_ref xwy_low true rfl rfl rfl rfl, ne, ?_⟩
  exact xwi_fin L (xwy_run false) (xwy_run true)
    (fun x hx y hy => (invokeSchedContextYieldTo_rrX wAagSX ExL.lo J.1 J.2 (xwp_read (by decide)) (xwy_pre_ok false) (xwy_pre_ok true)
      (fun c m h => by
        have e := h.symm.trans (xwy_ks false)
        simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
        rw [e.1]; rfl)
      (fun c m h => by
        have e := h.symm.trans (xwy_ks true)
        simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
        rw [e.1]; rfl) hx hy).2)
    (k false) (k true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

end

end Fl4Proofs.P4
