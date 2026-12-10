/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: witness of `ConfInvScCtlX1/X2`** (`invokeSchedControlConfigureFlags`): the current context is
configured (so `commitTime` runs) and its bound thread is a second low thread, which becomes the switch target through `possibleSwitchTo`.
Premises met, both runs have a result, the results are `PasRefined`, related and different. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvScCtlX2
import Fl4Proofs.P4.ConfWitInvScX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwcf_c0 : SchedContext := { xwy_sc with scConsumed := xwy_sc.scConsumed + 0 }
/-- The context after the refill stage: period equal to budget, so a round-robin context. -/
def xwcf_c1 : SchedContext := cfgScX xwcf_c0 0 xwy_sc true (-1) (-1) 2
def xwcf_c2 : SchedContext := scBadgeUpdate (fun _ => 0) xwcf_c1
def xwcf_c3 : SchedContext := scSporadicUpdate (fun _ => testBit (0 : Data) scSporadicFlag) xwcf_c2

/-- After release removal and the ready-queue dequeue. -/
def xwcf_deq (b : Bool) : State DetExt :=
  rqMap (relDeq (xwi_st xwy_pre b) xwy_t3 (xwi_st xwy_pre b).reprogramTimer) xwy_x.tcbDomain xwy_x.tcbPriority (tcbSchedDequeue xwy_t3)
/-- After `commitTime`. -/
def xwcf_com (b : Bool) : State DetExt := { updK (xwcf_deq b) xwp_s1 (.schedContext xwcf_c0 0) with consumedTime := 0 }
/-- After the refill stage. -/
def xwcf_mid (b : Bool) : State DetExt := updK (xwcf_com b) xwp_s1 (.schedContext xwcf_c1 0)
def xwcf_out (b : Bool) : State DetExt :=
  updK (updK { xwcf_mid b with schedulerAction := .switchThread xwy_t3 } xwp_s1 (.schedContext xwcf_c2 0)) xwp_s1 (.schedContext xwcf_c3 0)

theorem xwcf_commit (b : Bool) : (commitTime : SMonad DetExt Unit) (xwcf_deq b) = ({((), xwcf_com b)}, False) := by
  have hs : (xwcf_deq b).kheap xwp_s1 = some (.schedContext xwy_sc 0) := xwy_ks b
  have ga : (getScActive xwp_s1 : SMonad DetExt Bool) (xwcf_deq b) = ({(true, xwcf_deq b)}, False) := by
    have e : readScActive xwp_s1 (xwcf_deq b) = some true := by
      unfold readScActive readSchedContext readObject
      simp [Bind.bind, ReaderT.bind, Option.bind, hs, Lookup.oreturn]
      decide
    show (NonDet.assertOpt (readScActive xwp_s1 (xwcf_deq b)) : SMonad DetExt Bool) (xwcf_deq b) = _
    rw [e]; rfl
  unfold commitTime
  rw [nd_gets_bind]
  show (getScActive xwp_s1 >>= _) (xwcf_deq b) = _
  rw [nd_bind_one ga, nd_gets_bind]
  refine (nd_bind_one (a := ()) (s' := updK (xwcf_deq b) xwp_s1 (.schedContext xwcf_c0 0)) ?_ _).trans rfl
  unfold NonDet.when
  rw [if_pos ⟨rfl, show xwp_s1 ≠ (xwcf_deq b).idleSc by show xwp_s1 ≠ idleScPtr; decide⟩, nd_gets_bind,
    if_neg (show ¬ 0 < (xwcf_deq b).consumedTime by show ¬ (0 : BitVec 64) < 0; decide),
    nd_bind_one (show (NonDet.pure () : SMonad DetExt Unit) (xwcf_deq b) = ({((), xwcf_deq b)}, False) from rfl)]
  exact xsc_updSc _ hs

theorem xwcf_ks0 (b : Bool) : (xwcf_com b).kheap xwp_s1 = some (.schedContext xwcf_c0 0) := updK_self_sc _ _ _ _
theorem xwcf_ks1 (b : Bool) : (xwcf_mid b).kheap xwp_s1 = some (.schedContext xwcf_c1 0) := updK_self_sc _ _ _ _
theorem xwcf_ne3 : xwy_t3 ≠ xwp_s1 := by decide
theorem xwcf_kt0 (b : Bool) : (xwcf_com b).kheap xwy_t3 = some (.tcb xwy_x) := by
  show Function.update (xwi_st xwy_pre b).kheap xwp_s1 (some (KernelObject.schedContext xwcf_c0 0)) xwy_t3 = _
  rw [Function.update_of_ne xwcf_ne3]; exact xwy_kt b
theorem xwcf_kt1 (b : Bool) : (xwcf_mid b).kheap xwy_t3 = some (.tcb xwy_x) := by
  show Function.update (xwcf_com b).kheap xwp_s1 (some (KernelObject.schedContext xwcf_c1 0)) xwy_t3 = _
  rw [Function.update_of_ne xwcf_ne3]; exact xwcf_kt0 b

theorem xwcf_first (b : Bool) : (do cfgPreX xwp_s1 xwy_sc; cfgRefillX xwp_s1 xwy_sc (-1) (-1) 2 : SMonad DetExt Unit) (xwi_st xwy_pre b)
    = ({((), xwcf_mid b)}, False) := by
  have pre : (cfgPreX xwp_s1 xwy_sc : SMonad DetExt Unit) (xwi_st xwy_pre b) = ({((), xwcf_com b)}, False) := by
    unfold cfgPreX NonDet.when
    rw [if_pos (show xwy_sc.scTcb ≠ none by intro h; cases h),
      nd_bind_one (show (NonDet.assertOpt xwy_sc.scTcb : SMonad DetExt ObjRef) (xwi_st xwy_pre b) = ({(xwy_t3, xwi_st xwy_pre b)}, False) from rfl),
      nd_bind_one (tcbReleaseRemove_eqZ _ xwy_t3),
      if_neg (show ¬((xwi_st xwy_pre b).releaseQueue ≠ [] ∧ the (xwi_st xwy_pre b).releaseQueue.head? = xwy_t3) from fun h => h.1 rfl),
      nd_bind_one (tcbSchedAction_eqZ tcbSchedDequeue (show (relDeq (xwi_st xwy_pre b) xwy_t3 (xwi_st xwy_pre b).reprogramTimer).kheap xwy_t3 = some (.tcb xwy_x) from xwy_kt b)),
      nd_gets_bind]
    refine (if_pos (show (xwcf_deq b).curSc = xwp_s1 from rfl)).symm ▸ ?_
    exact xwcf_commit b
  rw [nd_bind_one pre]
  exact cfgRefill_eqX (run := true) (xwcf_ks0 b) (fun tp h => by cases h; exact ⟨_, xwcf_kt0 b, rfl⟩) _ _ _

theorem xwcf_suff : refillSufficient 0 (refillHd xwcf_c1) = true := by
  refine decide_eq_true ?_
  have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
    rw [if_neg (by bv_omega)]; bv_omega
  exact h MIN_BUDGET

theorem xwcf_tail (b : Bool) : (cfgTailX xwp_s1 xwy_sc 0 0 : SMonad DetExt Unit) (xwcf_mid b) = ({((), xwcf_out b)}, False) := by
  have res := ytResume_nopX (xwcf_ks1 b) rfl (xwcf_kt1 b) (by intro h; cases h)
    (show refillReady (xwcf_mid b).curTime (refillHd xwcf_c1) = true by show decide ((0 : BitVec 64) + 0 ≤ 0) = true; decide) xwcf_suff
  have pst : (possibleSwitchTo xwy_t3 : SMonad DetExt Unit) (xwcf_mid b)
      = ({((), { xwcf_mid b with schedulerAction := .switchThread xwy_t3 })}, False) := by
    unfold possibleSwitchTo getTcbObjRef
    rw [nd_bind_one (threadGet_eq _ (xwcf_kt1 b)), nd_gets_bind]
    unfold NonDet.when
    rw [if_pos ⟨(by intro h; cases h), (by show ¬ decide (xwy_t3 ∈ ([] : List ObjRef)) = true; simp)⟩, nd_gets_bind,
      nd_bind_one (threadGet_eq _ (xwcf_kt1 b)), nd_gets_bind,
      if_neg (show ¬ xwy_x.tcbDomain ≠ (xwcf_mid b).curDomain from fun h => h rfl),
      if_neg (show ¬ (xwcf_mid b).schedulerAction ≠ .resumeCurThread from fun h => h rfl)]
    rfl
  have w : ∀ (σ : State DetExt) (c : SchedContext) (f : SchedContext → SchedContext), σ.kheap xwp_s1 = some (.schedContext c 0) →
      (updateSchedContext xwp_s1 f : SMonad DetExt Unit) σ = ({((), updK σ xwp_s1 (.schedContext (f c) 0))}, False) :=
    fun σ c f h => xsc_updSc f h
  unfold cfgTailX
  refine (nd_bind_one (a := ()) (s' := { xwcf_mid b with schedulerAction := .switchThread xwy_t3 }) ?_ _).trans ?_
  · unfold NonDet.when
    rw [if_pos (show xwy_sc.scTcb ≠ none by intro h; cases h), nd_bind_one res,
      nd_bind_one (show (NonDet.assertOpt xwy_sc.scTcb : SMonad DetExt ObjRef) (xwcf_mid b) = ({(xwy_t3, xwcf_mid b)}, False) from rfl)]
    unfold getThreadState
    rw [nd_bind_one (threadGet_eq _ (xwcf_kt1 b)), nd_gets_bind,
      if_neg (show xwy_t3 ≠ (xwcf_mid b).curThread by show xwy_t3 ≠ xwp_t1; decide),
      if_pos (show runnable xwy_x.tcbState = true by decide)]
    exact pst
  · unfold setScObjRef
    rw [nd_bind_one (w { xwcf_mid b with schedulerAction := .switchThread xwy_t3 } xwcf_c1 _ (xwcf_ks1 b))]
    exact w _ _ _ (updK_self_sc _ _ _ _)

theorem xwcf_run (b : Bool) : (invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags xwp_s1 (-1) (-1) 2 0 0) : SMonad DetExt Unit)
    (xwi_st xwy_pre b) = ({((), xwcf_out b)}, False) := by
  rw [cfg_splitX, nd_bind_one (xsc_getSc (xwy_ks b)), nd_bind_one (xwcf_first b)]
  exact xwcf_tail b

/-- Every low table over the base worlds binds a thread only to a context of its own label. -/
theorem xwcf_schedRead {new : List (ObjRef × KernelObject)} (h : XwiLow new) (b : Bool) {τ : State DetExt}
    (hk : τ.kheap = fun p => (new ++ xaw_objs 0 b).lookup p) : SchedRead wAagSX ExL.lo τ := by
  intro y sc hy
  have ex : ∃ x, τ.kheap y = some (.tcb x) ∧ x.tcbSchedContext = some sc := by
    have g : threadRead Tcb.tcbSchedContext y τ = (getTcb y τ).map Tcb.tcbSchedContext := by
      unfold threadRead Lookup.oliftM
      cases h : getTcb y τ <;> simp [Bind.bind, ReaderT.bind, Option.bind, h, Lookup.oreturn]
    rw [g] at hy
    unfold getTcb readObject at hy
    cases e : τ.kheap y with
    | none => simp [e] at hy
    | some o =>
      cases o <;> simp [e] at hy
      exact ⟨_, rfl, hy⟩
  obtain ⟨x, kx, hs⟩ := ex
  rw [hk] at kx
  obtain ⟨l1, l2, el, -⟩ := List.lookup_eq_some_iff.1 kx
  have mem : (y, KernelObject.tcb x) ∈ new ++ xaw_objs 0 b := by rw [el]; simp
  have ok : xww_ObjL wAagSX y (.tcb x) := ((List.mem_append.1 mem).elim (h.1 _) (xaw_ok 0 b _)).1
  have e : wAagSX.objAbs sc = wAagSX.objAbs y := ok.2.2.2.1 sc hs
  constructor <;> intro r
  · unfold PAS.canRead at r ⊢; rw [e]; exact r
  · unfold PAS.canAffect at r ⊢; rw [e]; exact r

def xwcf_new : List (ObjRef × KernelObject) :=
  (xwp_s1, .schedContext xwcf_c1 0) :: (xwp_s1, .schedContext xwcf_c0 0) :: xwy_pre

theorem xwcf_ok {c : SchedContext} (h1 : c.scTcb = some xwy_t3) (h2 : c.scReplies = []) (h3 : c.scYieldFrom = none) :
    xww_ObjL wAagSX xwp_s1 (.schedContext c 0) ∧ xww_Clean (.schedContext c 0) :=
  xwy_okSc h1 h2 (fun t h => by rw [h3] at h; cases h)

theorem xwcf_newLow : XwiLow xwcf_new :=
  xwi_low_cons (xwi_low_cons xwy_low (xwcf_ok (c := xwcf_c0) rfl rfl rfl) (by decide)) (xwcf_ok (c := xwcf_c1) rfl rfl rfl) (by decide)

theorem xwcf_midK (b : Bool) : (xwcf_mid b).kheap = fun p => (xwcf_new ++ xaw_objs 0 b).lookup p := by
  show Function.update (Function.update (xwi_st xwy_pre b).kheap _ _) _ _ = _
  rw [show (xwi_st xwy_pre b).kheap = fun p => (xwy_pre ++ xaw_objs 0 b).lookup p from rfl, xwi_upd, xwi_upd]; rfl

theorem xwcf_cfgPre (b : Bool) : CfgPreX wAagSX xwp_s1 (xwi_st xwy_pre b) :=
  ⟨_, _, xwy_ks b, fun tp h => by cases h; exact ⟨xwp_read (by decide), _, xwy_kt b⟩⟩

theorem xwcf_tailPre (b : Bool) : TailPreX wAagSX ExL.lo xwp_s1 xwy_sc (xwcf_mid b) := by
  refine ⟨fun tp h => ?_, ?_, xwcf_schedRead xwcf_newLow b (xwcf_midK b), fun p h => ?_, fun p x r h => ?_⟩
  · cases h
    refine ⟨fun c n hc => ?_, xwp_read (by decide), _, xwcf_kt1 b, fun q hq => ?_⟩
    · have e := hc.symm.trans (xwcf_ks1 b)
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
      rw [e.1]; rfl
    · rw [show q = xwp_s1 from (Option.some.inj hq).symm]; exact xwp_read (by decide)
  · exact List.Pairwise.nil
  · cases (show SchedulerAction.resumeCurThread = .switchThread p from h)
  · cases (show SchedulerAction.resumeCurThread = .switchThread p from h)

def xwcf_fin : List (ObjRef × KernelObject) :=
  (xwp_s1, .schedContext xwcf_c3 0) :: (xwp_s1, .schedContext xwcf_c2 0) :: xwcf_new

/-- **The witness**: policy, entry states, premises, and the run. -/
theorem xwcf_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwi_st xwy_pre false) ∧ PasRefined wAagSX (xwi_st xwy_pre true) ∧
    xwi_st xwy_pre false ≠ xwi_st xwy_pre true ∧
    XwiOut (invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags xwp_s1 (-1) (-1) 2 0 0) : SMonad DetExt Unit)
      (xwi_st xwy_pre false) (xwi_st xwy_pre true) := by
  have J := xwisc_joint xwy_low
  have L : XwiLow xwcf_fin :=
    xwi_low_cons (xwi_low_cons xwcf_newLow (xwcf_ok (c := xwcf_c2) rfl rfl rfl) (by decide)) (xwcf_ok (c := xwcf_c3) rfl rfl rfl) (by decide)
  have k : ∀ b, (xwcf_out b).kheap = fun p => (xwcf_fin ++ xaw_objs 0 b).lookup p := fun b => by
    show Function.update (Function.update (xwcf_mid b).kheap _ _) _ _ = _
    rw [xwcf_midK, xwi_upd, xwi_upd]; rfl
  have ne : xwi_st xwy_pre false ≠ xwi_st xwy_pre true := fun e => by
    have q : ∀ b, (xwi_st xwy_pre b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := fun b => (xwi_lookup b xwy_pre xwy_low.2).1
    have := congrArg (fun s => s.kheap xwp_t2) e
    simp only [q] at this
    simp [xaw_t2, xww_tcb] at this
  have tp : ∀ b sc n, (xwi_st xwy_pre b).kheap xwp_s1 = some (.schedContext sc n) →
      ∀ z ∈ ((do cfgPreX xwp_s1 sc; cfgRefillX xwp_s1 sc (-1) (-1) 2 : SMonad DetExt Unit) (xwi_st xwy_pre b)).1,
        TailPreX wAagSX ExL.lo xwp_s1 sc z.2 := fun b sc n h z hz => by
    have e := h.symm.trans (xwy_ks b)
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    rw [e.1] at hz ⊢
    rw [xwcf_first] at hz
    rw [show z = ((), xwcf_mid b) from hz]
    exact xwcf_tailPre b
  refine ⟨xwp_wfNI, xwi_ref xwy_low false rfl rfl rfl rfl, xwi_ref xwy_low true rfl rfl rfl rfl, ne, ?_⟩
  exact xwi_fin L (xwcf_run false) (xwcf_run true)
    (fun x hx y hy => invokeSchedControl_rrX wAagSX ExL.lo J.1 J.2 (xwp_read (by decide)) (xwcf_cfgPre false) (-1) (-1) 2 0 0
      (tp false) (tp true) hx hy)
    (k false) (k true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

end

end Fl4Proofs.P4
