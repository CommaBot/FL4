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
def xwz_x : Tcb := tcbYieldToUpdate (fun _ => some xwp_s1) xwi_t0
def xwz_sc : SchedContext := { xwy_sc with scYieldFrom := some xwp_t1 }
def xwz_pre : List (ObjRef × KernelObject) :=
  [(xwp_t1, .tcb xwz_x), (xwp_s1, .schedContext xwz_sc 0), (xwy_t3, .tcb xwy_x)]

theorem xwz_okX : xww_ObjL wAagSX xwp_t1 (.tcb xwz_x) ∧ xww_Clean (.tcb xwz_x) :=
  xwy_okT xwy_labels.1 (Or.inr (Or.inr rfl))

theorem xwz_low : XwiLow xwz_pre := by
  obtain ⟨-, -, -, d⟩ := xwy_labels
  refine ⟨fun x hx => ?_, by decide⟩
  simp only [xwz_pre, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact xwz_okX
  · exact xwy_okSc rfl rfl (fun t h => (Option.some.inj h).symm)
  · exact xwy_okT d (Or.inr (Or.inl rfl))

theorem xwz_look (b : Bool) (p : ObjRef) (o : KernelObject) (h : xwz_pre.lookup p = some o) :
    (xwi_st xwz_pre b).kheap p = some o := by
  show (xwz_pre ++ xaw_objs 0 b).lookup p = some o
  rw [List.lookup_append, h]; rfl
theorem xwz_kt (b : Bool) : (xwi_st xwz_pre b).kheap xwp_t1 = some (.tcb xwz_x) := xwz_look b _ _ (by simp [xwz_pre])
theorem xwz_ks (b : Bool) : (xwi_st xwz_pre b).kheap xwp_s1 = some (.schedContext xwz_sc 0) := by
  have e : (xwp_s1 == xwp_t1) = false := by decide
  exact xwz_look b _ _ (by simp [xwz_pre, List.lookup_cons, e])
theorem xwz_k3 (b : Bool) : (xwi_st xwz_pre b).kheap xwy_t3 = some (.tcb xwy_x) := by
  have e : (xwy_t3 == xwp_t1) = false ∧ (xwy_t3 == xwp_s1) = false := by decide
  exact xwz_look b _ _ (by simp [xwz_pre, List.lookup_cons, e.1, e.2])

theorem xwz_cr : wAagSX.canRead xwp_t1 ∧ wAagSX.canRead xwp_s1 ∧ wAagSX.canRead xwy_t3 :=
  ⟨xwp_read (by decide), xwp_read (by decide), xwp_read (by decide)⟩

theorem xwz_ne : xwi_st xwz_pre false ≠ xwi_st xwz_pre true := fun e => by
  have q : ∀ b, (xwi_st xwz_pre b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := fun b => (xwi_lookup b xwz_pre xwz_low.2).1
  have := congrArg (fun s => s.kheap xwp_t2) e
  simp only [q] at this
  simp [xaw_t2, xww_tcb] at this

def xwz_msg : List Word := wordsFromTime (consVX xwz_sc).1
def xwz_c1 : SchedContext := scYieldFromUpdate (fun _ => none) (cyC xwz_sc)
def xwz_x3 : Tcb := tcbYieldToUpdate (fun _ => none) (rfkT3 xwz_x 0 xwz_msg)

/-- The objects `replyFromKernel` writes. -/
def xwz_reply : List (ObjRef × KernelObject) :=
  (xwp_t1, .tcb (rfkT3 xwz_x 0 xwz_msg)) :: (xwp_t1, .tcb (rfkT2 xwz_x xwz_msg)) :: (xwp_t1, .tcb (rfkT1 xwz_x)) :: xwz_pre

/-- The objects after `completeYieldTo`. -/
def xwz_done : List (ObjRef × KernelObject) :=
  (xwp_t1, .tcb xwz_x3) :: (xwp_s1, .schedContext xwz_c1 0) :: (xwp_t1, .tcb (rfkT3 xwz_x 0 xwz_msg)) ::
    (xwp_t1, .tcb (rfkT2 xwz_x xwz_msg)) :: (xwp_t1, .tcb (rfkT1 xwz_x)) :: (xwp_s1, .schedContext (cyC xwz_sc) 0) :: xwz_pre

theorem xwz_replyLow : XwiLow xwz_reply :=
  xwi_low_cons (o := .tcb (rfkT3 xwz_x 0 xwz_msg)) (xwi_low_cons (o := .tcb (rfkT2 xwz_x xwz_msg))
    (xwi_low_cons (o := .tcb (rfkT1 xwz_x)) xwz_low xwz_okX (by decide)) xwz_okX (by decide)) xwz_okX (by decide)

theorem xwz_doneLow : XwiLow xwz_done := by
  have c : xww_ObjL wAagSX xwp_s1 (.schedContext (cyC xwz_sc) 0) ∧ xww_Clean (.schedContext (cyC xwz_sc) 0) :=
    xwy_okSc rfl rfl (fun t h => (Option.some.inj h).symm)
  have c1 : xww_ObjL wAagSX xwp_s1 (.schedContext xwz_c1 0) ∧ xww_Clean (.schedContext xwz_c1 0) :=
    xwy_okSc rfl rfl (fun t h => by cases h)
  exact xwi_low_cons (o := .tcb xwz_x3) (xwi_low_cons (xwi_low_cons (o := .tcb (rfkT3 xwz_x 0 xwz_msg))
    (xwi_low_cons (o := .tcb (rfkT2 xwz_x xwz_msg)) (xwi_low_cons (o := .tcb (rfkT1 xwz_x))
      (xwi_low_cons xwz_low c (by decide)) xwz_okX (by decide)) xwz_okX (by decide)) xwz_okX (by decide)) c1 (by decide))
    xwz_okX (by decide)

theorem xwz_heap (b : Bool) : (xwi_st xwz_pre b).kheap = fun q => (xwz_pre ++ xaw_objs 0 b).lookup q := rfl

/-- **`replyFromKernel`.** -/
theorem xwz_replyW : XwiOut (replyFromKernel xwp_t1 (0, xwz_msg) : SMonad DetExt Unit)
    (xwi_st xwz_pre false) (xwi_st xwz_pre true) := by
  have J := xwisc_joint xwz_low
  have P : ∀ b, RfkPreX xwp_t1 (xwi_st xwz_pre b) := fun b => ⟨_, xwz_kt b, rfl⟩
  have k : ∀ b, (rfkSX (xwi_st xwz_pre b) xwp_t1 xwz_x 0 xwz_msg).kheap = fun p => (xwz_reply ++ xaw_objs 0 b).lookup p :=
    fun b => by
      show Function.update (Function.update (Function.update (xwi_st xwz_pre b).kheap _ _) _ _) _ _ = _
      rw [xwz_heap, xwi_upd, xwi_upd, xwi_upd]; rfl
  exact xwi_fin xwz_replyLow (replyFromKernel_eqX (xwz_kt false) rfl 0 xwz_msg) (replyFromKernel_eqX (xwz_kt true) rfl 0 xwz_msg)
    (fun x hx y hy => replyFromKernel_rr wAagSX ExL.lo xwz_cr.1 0 xwz_msg J.1 J.2 (P false) (P true) hx hy)
    (k false) (k true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

theorem xwz_yf (b : Bool) : YfPreX xwp_s1 xwp_t1 (xwi_st xwz_pre b) := ⟨_, _, _, xwz_ks b, rfl, xwz_kt b, rfl, rfl⟩

def xwz_cy (b : Bool) : State DetExt := cyS (xwi_st xwz_pre b) xwp_s1 xwp_t1 xwz_sc 0 xwz_x

theorem xwz_cyk (b : Bool) : (xwz_cy b).kheap = fun p => (xwz_done ++ xaw_objs 0 b).lookup p := by
  show Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (xwi_st xwz_pre b).kheap _ _) _ _) _ _) _ _) _ _) _ _ = _
  rw [xwz_heap, xwi_upd, xwi_upd, xwi_upd, xwi_upd, xwi_upd, xwi_upd]; rfl

/-- **`completeYieldTo`.** -/
theorem xwz_completeW : XwiOut (completeYieldTo xwp_t1 : SMonad DetExt Unit) (xwi_st xwz_pre false) (xwi_st xwz_pre true) := by
  have J := xwisc_joint xwz_low
  exact xwi_fin xwz_doneLow (completeYieldTo_eqX (xwz_ks false) (xwz_kt false) rfl rfl)
    (completeYieldTo_eqX (xwz_ks true) (xwz_kt true) rfl rfl)
    (fun x hx y hy => completeYieldTo_rr wAagSX ExL.lo J.1 J.2 xwz_cr.2.1 xwz_cr.1 (xwz_yf false) (xwz_yf true) hx hy)
    (xwz_cyk false) (xwz_cyk true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

theorem xwz_cs (b : Bool) : (xwz_cy b).kheap xwp_s1 = some (.schedContext xwz_c1 0) := by
  have e : (xwp_s1 == xwp_t1) = false := by decide
  rw [xwz_cyk]; simp [xwz_done, List.lookup_cons, e]
theorem xwz_ct (b : Bool) : (xwz_cy b).kheap xwp_t1 = some (.tcb xwz_x3) := by rw [xwz_cyk]; simp [xwz_done]
theorem xwz_c3 (b : Bool) : (xwz_cy b).kheap xwy_t3 = some (.tcb xwy_x) := by
  have e : (xwy_t3 == xwp_t1) = false ∧ (xwy_t3 == xwp_s1) = false := by decide
  rw [xwz_cyk]; simp [xwz_done, xwz_pre, List.lookup_cons, e.1, e.2]

theorem xwz_suff : refillSufficient 0 (refillHd xwz_c1) = true := by
  refine decide_eq_true ?_
  have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
    rw [if_neg (by bv_omega)]; bv_omega
  exact h MIN_BUDGET

theorem xwz_rdy (b : Bool) : refillReady (xwz_cy b).curTime (refillHd xwz_c1) = true := by
  show decide ((0 : BitVec 64) + 0 ≤ 0) = true
  decide

theorem xwz_nsw (b : Bool) (p : ObjRef) : (xwz_cy b).schedulerAction ≠ .switchThread p := fun h => by
  cases (show SchedulerAction.resumeCurThread = .switchThread p from h)

theorem xwz_ytPre (b : Bool) : YtPreX wAagSX xwp_s1 (xwz_cy b) := by
  refine ⟨_, _, xwy_t3, _, xwz_x3, xwz_cs b, rfl, xwz_c3 b, xwz_ct b, xwz_cr.2.2, fun p h => ?_, xwz_cr.1,
    (show xwp_t1 ≠ xwy_t3 by decide), xwz_nsw b, (by intro h; cases h), xwz_rdy b, xwz_suff⟩
  rw [show p = xwp_s1 from (Option.some.inj h).symm]; exact xwz_cr.2.1

theorem xwz_all (b : Bool) : YtAllX wAagSX xwp_s1 (xwi_st xwz_pre b) :=
  Or.inr ⟨xwp_t1, xwz_cr.1, xwz_yf b, fun c m x hs hk => by
    have e := hs.symm.trans (xwz_ks b)
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    have ex : x = xwz_x := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans (xwz_kt b)))
    rw [e.1, e.2, ex]
    exact xwz_ytPre b⟩

/-- The state after the whole arm: the yield is made again. -/
def xwz_out (b : Bool) : State DetExt := ytStepX (xwz_cy b) xwp_s1 xwy_t3 xwp_t1 xwz_c1 0 xwy_x xwz_x3

theorem xwz_sched (b : Bool) : schedulable xwy_t3 (xwz_cy b) = true := by
  have a : tcbsOf (xwz_cy b) xwy_t3 = some xwy_x := by
    show optMap (xwz_cy b).kheap Fl4Spec.tcbOf xwy_t3 = _
    unfold optMap; rw [xwz_c3]; rfl
  have st : optMapSome (tcbsOf (xwz_cy b)) Tcb.tcbState xwy_t3 = some .running := by unfold optMapSome optMap; rw [a]; rfl
  have c : optMap (optMap (tcbsOf (xwz_cy b)) Tcb.tcbSchedContext) (scsOf (xwz_cy b)) xwy_t3 = some xwz_c1 := by
    have d : optMap (tcbsOf (xwz_cy b)) Tcb.tcbSchedContext xwy_t3 = some xwp_s1 := by unfold optMap; rw [a]; rfl
    have e : scsOf (xwz_cy b) xwp_s1 = some xwz_c1 := by
      show optMap (xwz_cy b).kheap Fl4Spec.scOf xwp_s1 = _
      unfold optMap; rw [xwz_cs]; rfl
    have om : ∀ (f : ObjRef → Option ObjRef) (g : ObjRef → Option SchedContext) (x y : ObjRef), f x = some y →
        optMap f g x = g y := fun f g x y h => by unfold optMap; rw [h]
    exact (om _ _ _ _ d).trans e
  unfold schedulable
  refine decide_eq_true ⟨?_, ?_, ?_⟩
  · unfold optPred; rw [st]; rfl
  · unfold optPred; rw [c]; rfl
  · exact List.not_mem_nil

theorem xwz_run (b : Bool) : (invokeSchedContext (.invokeSchedContextYieldTo xwp_s1) : SMonad DetExt (List Data)) (xwi_st xwz_pre b)
    = ({([], xwz_out b)}, False) := by
  have res : ytInOutX (xwz_cy b) xwp_s1 xwy_t3 xwp_t1 xwz_c1 0 xwy_x xwz_x3 = (false, xwz_out b) := by
    unfold ytInOutX
    rw [if_pos (xwz_sched b), if_neg (show ¬ xwy_x.tcbPriority < xwz_x3.tcbPriority by
      show ¬ (0 : BitVec 8) < 0
      decide)]
    rfl
  rw [yieldTo_some_eqX (xwz_ks b) rfl (xwz_kt b) rfl rfl]
  show (ytRestX xwp_s1) (xwz_cy b) = _
  unfold ytRestX
  rw [nd_bind_one (ytResume_nopX (xwz_cs b) rfl (xwz_c3 b) (by intro h; cases h) (xwz_rdy b) xwz_suff),
    nd_bind_one (ytIn_eqX (ct := xwp_t1) (xc := xwz_x3) (xwz_cs b) rfl (xwz_c3 b) (xwz_ct b) rfl (by decide) (xwz_nsw b)), res]
  rfl

def xwz_new : List (ObjRef × KernelObject) :=
  (xwp_s1, .schedContext (scYieldFromUpdate (fun _ => some xwp_t1) xwz_c1) 0) ::
    (xwp_t1, .tcb (tcbYieldToUpdate (fun _ => some xwp_s1) xwz_x3)) :: xwz_done

/-- **The witness**: policy, entry states, and the three runs. -/
theorem xwz_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwi_st xwz_pre false) ∧ PasRefined wAagSX (xwi_st xwz_pre true) ∧
    xwi_st xwz_pre false ≠ xwi_st xwz_pre true ∧
    XwiOut (replyFromKernel xwp_t1 (0, xwz_msg) : SMonad DetExt Unit) (xwi_st xwz_pre false) (xwi_st xwz_pre true) ∧
    XwiOut (completeYieldTo xwp_t1 : SMonad DetExt Unit) (xwi_st xwz_pre false) (xwi_st xwz_pre true) ∧
    XwiOut (invokeSchedContext (.invokeSchedContextYieldTo xwp_s1)) (xwi_st xwz_pre false) (xwi_st xwz_pre true) := by
  have J := xwisc_joint xwz_low
  have L : XwiLow xwz_new :=
    xwi_low_cons (xwi_low_cons (o := .tcb (tcbYieldToUpdate (fun _ => some xwp_s1) xwz_x3)) xwz_doneLow xwz_okX (by decide))
      (xwy_okSc rfl rfl (fun t h => (Option.some.inj h).symm)) (by decide)
  have k : ∀ b, (xwz_out b).kheap = fun p => (xwz_new ++ xaw_objs 0 b).lookup p := fun b => by
    show Function.update (Function.update (xwz_cy b).kheap _ _) _ _ = _
    rw [xwz_cyk, xwi_upd, xwi_upd]; rfl
  refine ⟨xwp_wfNI, xwi_ref xwz_low false rfl rfl rfl rfl, xwi_ref xwz_low true rfl rfl rfl rfl, xwz_ne, xwz_replyW, xwz_completeW, ?_⟩
  exact xwi_fin L (xwz_run false) (xwz_run true)
    (fun x hx y hy => (invokeSchedContextYieldTo_full_rrX wAagSX ExL.lo J.1 J.2 xwz_cr.2.1 (xwz_all false) (xwz_all true) hx hy).2)
    (k false) (k true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

end

end Fl4Proofs.P4
