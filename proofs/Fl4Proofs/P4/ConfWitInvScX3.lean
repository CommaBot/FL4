/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: witness of `ConfInvScYieldX2/X3`**: `replyFromKernel`, `completeYieldTo` and the `yieldTo`
arm with a pending yield-from. The current thread has yielded to the context before and has no IPC buffer. Premises met, both runs have a
result, the results are `PasRefined`, related and different. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvScYieldX3
import Fl4Proofs.P4.ConfWitInvScX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-- The yielder: current, with a pending `tcbYieldTo`, no IPC buffer. -/
def xwscy_x : Tcb := tcbYieldToUpdate (fun _ => some xwp_s1) xwi_t0
def xwscy_sc : SchedContext := { xwy_sc with scYieldFrom := some xwp_t1 }
def xwscy_pre : List (ObjRef × KernelObject) :=
  [(xwp_t1, .tcb xwscy_x), (xwp_s1, .schedContext xwscy_sc 0), (xwy_t3, .tcb xwy_x)]

theorem xwscy_okX : xww_ObjL wAagSX xwp_t1 (.tcb xwscy_x) ∧ xww_Clean (.tcb xwscy_x) :=
  xwy_okT xwy_labels.1 (Or.inr (Or.inr rfl))

theorem xwscy_low : XwiLow xwscy_pre := by
  obtain ⟨-, -, -, d⟩ := xwy_labels
  refine ⟨fun x hx => ?_, by decide⟩
  simp only [xwscy_pre, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact xwscy_okX
  · exact xwy_okSc rfl rfl (fun t h => (Option.some.inj h).symm)
  · exact xwy_okT d (Or.inr (Or.inl rfl))

theorem xwscy_look (b : Bool) (p : ObjRef) (o : KernelObject) (h : xwscy_pre.lookup p = some o) :
    (xwi_st xwscy_pre b).kheap p = some o := by
  show (xwscy_pre ++ xaw_objs 0 b).lookup p = some o
  rw [List.lookup_append, h]; rfl
theorem xwscy_kt (b : Bool) : (xwi_st xwscy_pre b).kheap xwp_t1 = some (.tcb xwscy_x) := xwscy_look b _ _ (by simp [xwscy_pre])
theorem xwscy_ks (b : Bool) : (xwi_st xwscy_pre b).kheap xwp_s1 = some (.schedContext xwscy_sc 0) := by
  have e : (xwp_s1 == xwp_t1) = false := by decide
  exact xwscy_look b _ _ (by simp [xwscy_pre, List.lookup_cons, e])
theorem xwscy_k3 (b : Bool) : (xwi_st xwscy_pre b).kheap xwy_t3 = some (.tcb xwy_x) := by
  have e : (xwy_t3 == xwp_t1) = false ∧ (xwy_t3 == xwp_s1) = false := by decide
  exact xwscy_look b _ _ (by simp [xwscy_pre, List.lookup_cons, e.1, e.2])

theorem xwscy_cr : wAagSX.canRead xwp_t1 ∧ wAagSX.canRead xwp_s1 ∧ wAagSX.canRead xwy_t3 :=
  ⟨xwp_read (by decide), xwp_read (by decide), xwp_read (by decide)⟩

theorem xwscy_ne : xwi_st xwscy_pre false ≠ xwi_st xwscy_pre true := fun e => by
  have q : ∀ b, (xwi_st xwscy_pre b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := fun b => (xwi_lookup b xwscy_pre xwscy_low.2).1
  have := congrArg (fun s => s.kheap xwp_t2) e
  simp only [q] at this
  simp [xaw_t2, xww_tcb] at this

def xwscy_msg : List Word := wordsFromTime (consVX xwscy_sc).1
def xwscy_c1 : SchedContext := scYieldFromUpdate (fun _ => none) (cyC xwscy_sc)
def xwscy_x3 : Tcb := tcbYieldToUpdate (fun _ => none) (rfkT3 xwscy_x 0 xwscy_msg)

/-- The objects `replyFromKernel` writes. -/
def xwscy_reply : List (ObjRef × KernelObject) :=
  (xwp_t1, .tcb (rfkT3 xwscy_x 0 xwscy_msg)) :: (xwp_t1, .tcb (rfkT2 xwscy_x xwscy_msg)) :: (xwp_t1, .tcb (rfkT1 xwscy_x)) :: xwscy_pre

/-- The objects after `completeYieldTo`. -/
def xwscy_done : List (ObjRef × KernelObject) :=
  (xwp_t1, .tcb xwscy_x3) :: (xwp_s1, .schedContext xwscy_c1 0) :: (xwp_t1, .tcb (rfkT3 xwscy_x 0 xwscy_msg)) ::
    (xwp_t1, .tcb (rfkT2 xwscy_x xwscy_msg)) :: (xwp_t1, .tcb (rfkT1 xwscy_x)) :: (xwp_s1, .schedContext (cyC xwscy_sc) 0) :: xwscy_pre

theorem xwscy_replyLow : XwiLow xwscy_reply :=
  xwi_low_cons (o := .tcb (rfkT3 xwscy_x 0 xwscy_msg)) (xwi_low_cons (o := .tcb (rfkT2 xwscy_x xwscy_msg))
    (xwi_low_cons (o := .tcb (rfkT1 xwscy_x)) xwscy_low xwscy_okX (by decide)) xwscy_okX (by decide)) xwscy_okX (by decide)

theorem xwscy_doneLow : XwiLow xwscy_done := by
  have c : xww_ObjL wAagSX xwp_s1 (.schedContext (cyC xwscy_sc) 0) ∧ xww_Clean (.schedContext (cyC xwscy_sc) 0) :=
    xwy_okSc rfl rfl (fun t h => (Option.some.inj h).symm)
  have c1 : xww_ObjL wAagSX xwp_s1 (.schedContext xwscy_c1 0) ∧ xww_Clean (.schedContext xwscy_c1 0) :=
    xwy_okSc rfl rfl (fun t h => by cases h)
  exact xwi_low_cons (o := .tcb xwscy_x3) (xwi_low_cons (xwi_low_cons (o := .tcb (rfkT3 xwscy_x 0 xwscy_msg))
    (xwi_low_cons (o := .tcb (rfkT2 xwscy_x xwscy_msg)) (xwi_low_cons (o := .tcb (rfkT1 xwscy_x))
      (xwi_low_cons xwscy_low c (by decide)) xwscy_okX (by decide)) xwscy_okX (by decide)) xwscy_okX (by decide)) c1 (by decide))
    xwscy_okX (by decide)

theorem xwscy_heap (b : Bool) : (xwi_st xwscy_pre b).kheap = fun q => (xwscy_pre ++ xaw_objs 0 b).lookup q := rfl

/-- **`replyFromKernel`.** -/
theorem xwscy_replyW : XwiOut (replyFromKernel xwp_t1 (0, xwscy_msg) : SMonad DetExt Unit)
    (xwi_st xwscy_pre false) (xwi_st xwscy_pre true) := by
  have J := xwisc_joint xwscy_low
  have P : ∀ b, RfkPreX xwp_t1 (xwi_st xwscy_pre b) := fun b => ⟨_, xwscy_kt b, rfl⟩
  have k : ∀ b, (rfkSX (xwi_st xwscy_pre b) xwp_t1 xwscy_x 0 xwscy_msg).kheap = fun p => (xwscy_reply ++ xaw_objs 0 b).lookup p :=
    fun b => by
      show Function.update (Function.update (Function.update (xwi_st xwscy_pre b).kheap _ _) _ _) _ _ = _
      rw [xwscy_heap, xwi_upd, xwi_upd, xwi_upd]; rfl
  exact xwi_fin xwscy_replyLow (replyFromKernel_eqX (xwscy_kt false) rfl 0 xwscy_msg) (replyFromKernel_eqX (xwscy_kt true) rfl 0 xwscy_msg)
    (fun x hx y hy => replyFromKernel_rr wAagSX ExL.lo xwscy_cr.1 0 xwscy_msg J.1 J.2 (P false) (P true) hx hy)
    (k false) (k true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

theorem xwscy_yf (b : Bool) : YfPreX xwp_s1 xwp_t1 (xwi_st xwscy_pre b) := ⟨_, _, _, xwscy_ks b, rfl, xwscy_kt b, rfl, rfl⟩

def xwscy_cy (b : Bool) : State DetExt := cyS (xwi_st xwscy_pre b) xwp_s1 xwp_t1 xwscy_sc 0 xwscy_x

theorem xwscy_cyk (b : Bool) : (xwscy_cy b).kheap = fun p => (xwscy_done ++ xaw_objs 0 b).lookup p := by
  show Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (xwi_st xwscy_pre b).kheap _ _) _ _) _ _) _ _) _ _) _ _ = _
  rw [xwscy_heap, xwi_upd, xwi_upd, xwi_upd, xwi_upd, xwi_upd, xwi_upd]; rfl

/-- **`completeYieldTo`.** -/
theorem xwscy_completeW : XwiOut (completeYieldTo xwp_t1 : SMonad DetExt Unit) (xwi_st xwscy_pre false) (xwi_st xwscy_pre true) := by
  have J := xwisc_joint xwscy_low
  exact xwi_fin xwscy_doneLow (completeYieldTo_eqX (xwscy_ks false) (xwscy_kt false) rfl rfl)
    (completeYieldTo_eqX (xwscy_ks true) (xwscy_kt true) rfl rfl)
    (fun x hx y hy => completeYieldTo_rr wAagSX ExL.lo J.1 J.2 xwscy_cr.2.1 xwscy_cr.1 (xwscy_yf false) (xwscy_yf true) hx hy)
    (xwscy_cyk false) (xwscy_cyk true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

theorem xwscy_cs (b : Bool) : (xwscy_cy b).kheap xwp_s1 = some (.schedContext xwscy_c1 0) := by
  have e : (xwp_s1 == xwp_t1) = false := by decide
  rw [xwscy_cyk]; simp [xwscy_done, List.lookup_cons, e]
theorem xwscy_ct (b : Bool) : (xwscy_cy b).kheap xwp_t1 = some (.tcb xwscy_x3) := by rw [xwscy_cyk]; simp [xwscy_done]
theorem xwscy_c3 (b : Bool) : (xwscy_cy b).kheap xwy_t3 = some (.tcb xwy_x) := by
  have e : (xwy_t3 == xwp_t1) = false ∧ (xwy_t3 == xwp_s1) = false := by decide
  rw [xwscy_cyk]; simp [xwscy_done, xwscy_pre, List.lookup_cons, e.1, e.2]

theorem xwscy_suff : refillSufficient 0 (refillHd xwscy_c1) = true := by
  refine decide_eq_true ?_
  have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
    rw [if_neg (by bv_omega)]; bv_omega
  exact h MIN_BUDGET

theorem xwscy_rdy (b : Bool) : refillReady (xwscy_cy b).curTime (refillHd xwscy_c1) = true := by
  show decide ((0 : BitVec 64) + 0 ≤ 0) = true
  decide

theorem xwscy_nsw (b : Bool) (p : ObjRef) : (xwscy_cy b).schedulerAction ≠ .switchThread p := fun h => by
  cases (show SchedulerAction.resumeCurThread = .switchThread p from h)

theorem xwscy_ytPre (b : Bool) : YtPreX wAagSX xwp_s1 (xwscy_cy b) := by
  refine ⟨_, _, xwy_t3, _, xwscy_x3, xwscy_cs b, rfl, xwscy_c3 b, xwscy_ct b, xwscy_cr.2.2, fun p h => ?_, xwscy_cr.1,
    (show xwp_t1 ≠ xwy_t3 by decide), xwscy_nsw b, (by intro h; cases h), xwscy_rdy b, xwscy_suff⟩
  rw [show p = xwp_s1 from (Option.some.inj h).symm]; exact xwscy_cr.2.1

theorem xwscy_all (b : Bool) : YtAllX wAagSX xwp_s1 (xwi_st xwscy_pre b) :=
  Or.inr ⟨xwp_t1, xwscy_cr.1, xwscy_yf b, fun c m x hs hk => by
    have e := hs.symm.trans (xwscy_ks b)
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    have ex : x = xwscy_x := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans (xwscy_kt b)))
    rw [e.1, e.2, ex]
    exact xwscy_ytPre b⟩

/-- The state after the whole arm: the yield is made again. -/
def xwscy_out (b : Bool) : State DetExt := ytStepX (xwscy_cy b) xwp_s1 xwy_t3 xwp_t1 xwscy_c1 0 xwy_x xwscy_x3

theorem xwscy_sched (b : Bool) : schedulable xwy_t3 (xwscy_cy b) = true := by
  have a : tcbsOf (xwscy_cy b) xwy_t3 = some xwy_x := by
    show optMap (xwscy_cy b).kheap Fl4Spec.tcbOf xwy_t3 = _
    unfold optMap; rw [xwscy_c3]; rfl
  have st : optMapSome (tcbsOf (xwscy_cy b)) Tcb.tcbState xwy_t3 = some .running := by unfold optMapSome optMap; rw [a]; rfl
  have c : optMap (optMap (tcbsOf (xwscy_cy b)) Tcb.tcbSchedContext) (scsOf (xwscy_cy b)) xwy_t3 = some xwscy_c1 := by
    have d : optMap (tcbsOf (xwscy_cy b)) Tcb.tcbSchedContext xwy_t3 = some xwp_s1 := by unfold optMap; rw [a]; rfl
    have e : scsOf (xwscy_cy b) xwp_s1 = some xwscy_c1 := by
      show optMap (xwscy_cy b).kheap Fl4Spec.scOf xwp_s1 = _
      unfold optMap; rw [xwscy_cs]; rfl
    have om : ∀ (f : ObjRef → Option ObjRef) (g : ObjRef → Option SchedContext) (x y : ObjRef), f x = some y →
        optMap f g x = g y := fun f g x y h => by unfold optMap; rw [h]
    exact (om _ _ _ _ d).trans e
  unfold schedulable
  refine decide_eq_true ⟨?_, ?_, ?_⟩
  · unfold optPred; rw [st]; rfl
  · unfold optPred; rw [c]; rfl
  · exact List.not_mem_nil

theorem xwscy_run (b : Bool) : (invokeSchedContext (.invokeSchedContextYieldTo xwp_s1) : SMonad DetExt (List Data)) (xwi_st xwscy_pre b)
    = ({([], xwscy_out b)}, False) := by
  have res : ytInOutX (xwscy_cy b) xwp_s1 xwy_t3 xwp_t1 xwscy_c1 0 xwy_x xwscy_x3 = (false, xwscy_out b) := by
    unfold ytInOutX
    rw [if_pos (xwscy_sched b), if_neg (show ¬ xwy_x.tcbPriority < xwscy_x3.tcbPriority by
      show ¬ (0 : BitVec 8) < 0
      decide)]
    rfl
  rw [yieldTo_some_eqX (xwscy_ks b) rfl (xwscy_kt b) rfl rfl]
  show (ytRestX xwp_s1) (xwscy_cy b) = _
  unfold ytRestX
  rw [nd_bind_one (ytResume_nopX (xwscy_cs b) rfl (xwscy_c3 b) (by intro h; cases h) (xwscy_rdy b) xwscy_suff),
    nd_bind_one (ytIn_eqX (ct := xwp_t1) (xc := xwscy_x3) (xwscy_cs b) rfl (xwscy_c3 b) (xwscy_ct b) rfl (by decide) (xwscy_nsw b)), res]
  rfl

def xwscy_new : List (ObjRef × KernelObject) :=
  (xwp_s1, .schedContext (scYieldFromUpdate (fun _ => some xwp_t1) xwscy_c1) 0) ::
    (xwp_t1, .tcb (tcbYieldToUpdate (fun _ => some xwp_s1) xwscy_x3)) :: xwscy_done

/-- **The witness**: policy, entry states, and the three runs. -/
theorem xwscy_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwi_st xwscy_pre false) ∧ PasRefined wAagSX (xwi_st xwscy_pre true) ∧
    xwi_st xwscy_pre false ≠ xwi_st xwscy_pre true ∧
    XwiOut (replyFromKernel xwp_t1 (0, xwscy_msg) : SMonad DetExt Unit) (xwi_st xwscy_pre false) (xwi_st xwscy_pre true) ∧
    XwiOut (completeYieldTo xwp_t1 : SMonad DetExt Unit) (xwi_st xwscy_pre false) (xwi_st xwscy_pre true) ∧
    XwiOut (invokeSchedContext (.invokeSchedContextYieldTo xwp_s1)) (xwi_st xwscy_pre false) (xwi_st xwscy_pre true) := by
  have J := xwisc_joint xwscy_low
  have L : XwiLow xwscy_new :=
    xwi_low_cons (xwi_low_cons (o := .tcb (tcbYieldToUpdate (fun _ => some xwp_s1) xwscy_x3)) xwscy_doneLow xwscy_okX (by decide))
      (xwy_okSc rfl rfl (fun t h => (Option.some.inj h).symm)) (by decide)
  have k : ∀ b, (xwscy_out b).kheap = fun p => (xwscy_new ++ xaw_objs 0 b).lookup p := fun b => by
    show Function.update (Function.update (xwscy_cy b).kheap _ _) _ _ = _
    rw [xwscy_cyk, xwi_upd, xwi_upd]; rfl
  refine ⟨xwp_wfNI, xwi_ref xwscy_low false rfl rfl rfl rfl, xwi_ref xwscy_low true rfl rfl rfl rfl, xwscy_ne, xwscy_replyW, xwscy_completeW, ?_⟩
  exact xwi_fin L (xwscy_run false) (xwscy_run true)
    (fun x hx y hy => (invokeSchedContextYieldTo_full_rrX wAagSX ExL.lo J.1 J.2 xwscy_cr.2.1 (xwscy_all false) (xwscy_all true) hx hy).2)
    (k false) (k true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

end

end Fl4Proofs.P4
