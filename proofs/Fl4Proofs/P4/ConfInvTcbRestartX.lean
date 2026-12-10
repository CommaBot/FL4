/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 TCB, `restart`** (`invokeTcb`'s `resume`, l4v `restart_reads_respects`; port of the A64
`ConfInvTcbRestart`, whose `CancelKeepA` premise is proved in `ConfInvTcbKeepX`).

`restart t` does nothing when the thread is runnable or idle. Otherwise it runs `cancelIpc t` (`cancelIpc_rr`), sets the state `restart`,
runs the refill test and `schedContextResume` on the thread's context (both no-ops under the premises below) and `testPossibleSwitchTo t`.

Premises, single-state, all [S] (`RestPreX`), asked only of a thread that is neither runnable nor idle: `CxPre` (the shapes `cancelIpc_rr`
covers); `RschPre` (readable pending switch target and its context); the thread's context, if any, is readable, not sporadic, bound back to
the thread, and its head refill is ready and sufficient. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvTcbKeepX
import Fl4Proofs.P4.ConfInvScBindX2
import Fl4Proofs.P4.ConfTcbBaseX
import Fl4Proofs.P4.ConfSchedActX
import Fl4Proofs.P4.ConfSchedAwakenX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The context of the thread being restarted: nothing to unblock or postpone. -/
def XtrsScOk (t p : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c n, σ.kheap p = some (.schedContext c n) ∧ c.scSporadic = false ∧ c.scTcb = some t ∧ c.scRefills ≠ [] ∧
    refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true

/-- The premises of `restart t`. -/
def RestPreX (aag : PASX L) (t : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x, σ.kheap t = some (.tcb x) ∧ (¬runnable x.tcbState ∧ ¬idle x.tcbState → CxPre aag t σ ∧ RschPre aag σ ∧
    ∀ p, x.tcbSchedContext = some p → aag.canRead p ∧ XtrsScOk t p σ)

theorem xtrs_refill_nop {σ : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext c n)) (hs : c.scSporadic = false) :
    ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) (some p) σ = ({((), σ)}, False) := by
  unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  rw [nd_bind_one (xsc_getSc hk), nd_gets_bind, nd_pure_bind']
  unfold NonDet.when
  rw [if_neg (fun h => by simp [hs] at h)]
  rfl

theorem xtrs_resume_nop {σ : State DetExt} {p t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (h : XtrsScOk t p σ) :
    (schedContextResume p : SMonad DetExt Unit) σ = ({((), σ)}, False) := by
  obtain ⟨c, n, hsc, -, hct, hne, hr1, hr2⟩ := h
  have rd : (getScRefillReady p : SMonad DetExt Bool) σ = ({(true, σ)}, False) := by
    have h : readScRefillReady p σ = some true := by
      unfold readScRefillReady
      simp [bind, ReaderT.bind, readRefillHead_eq hsc, Lookup.asks, Lookup.oreturn, Lookup.oassert, hne]
      exact hr1
    show (NonDet.assertOpt (readScRefillReady p σ) : SMonad DetExt Bool) _ = _
    rw [h]; rfl
  have su : (getScRefillSufficient p 0 : SMonad DetExt Bool) σ = ({(true, σ)}, False) := by
    have h : readScRefillSufficient p 0 σ = some true := by
      unfold readScRefillSufficient
      simp [bind, ReaderT.bind, readRefillHead_eq hsc, Lookup.oreturn, Lookup.oassert, hne]
      exact hr2
    show (NonDet.assertOpt (readScRefillSufficient p 0 σ) : SMonad DetExt Bool) _ = _
    rw [h]; rfl
  unfold schedContextResume
  rw [nd_bind_one (xsc_getSc hsc), hct]
  rw [nd_bind_one (show (NonDet.assertOpt (some t) : SMonad DetExt ObjRef) σ = ({(t, σ)}, False) from rfl), nd_gets_bind]
  unfold NonDet.when
  by_cases hS : schedulable t σ = true
  · rw [if_pos hS, nd_bind_one (threadGet_eq _ hk), nd_bind_one rd, nd_bind_one su, if_neg (fun h => h.2.2 ⟨rfl, rfl⟩)]
    rfl
  · rw [if_neg hS]
    rfl

/-- The state after `setThreadState t .restart`. -/
def xtrs_st (τ : State DetExt) (t : ObjRef) (x : Tcb) : State DetExt := stsAct (updK τ t (.tcb { x with tcbState := .restart })) t

theorem xtrs_tail_run {τ : State DetExt} {t : ObjRef} {x : Tcb} {scOpt : Option ObjRef} (hk : τ.kheap t = some (.tcb x))
    (h : ∀ p, scOpt = some p → XtrsScOk t p τ) :
    (do setThreadState t .restart
        ifSporadicCurScTestRefillUnblockCheck scOpt
        NonDet.maybeM schedContextResume scOpt
        testPossibleSwitchTo t : SMonad DetExt Unit) τ = (testPossibleSwitchTo t : SMonad DetExt Unit) (xtrs_st τ t x) := by
  rw [nd_bind_one (setThreadState_eq (Z := DetExt) .restart hk)]
  change (_ : SMonad DetExt Unit) (xtrs_st τ t x) = _
  have kk : (xtrs_st τ t x).kheap = Function.update τ.kheap t (some (.tcb { x with tcbState := .restart })) := by
    rw [xtrs_st, stsAct_kheap]; rfl
  have ct : (xtrs_st τ t x).curTime = τ.curTime := by
    unfold xtrs_st stsAct; split_ifs <;> rfl
  cases scOpt with
  | none =>
    rw [nd_bind_one (show ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) none (xtrs_st τ t x) =
      ({((), xtrs_st τ t x)}, False) from rfl)]
    rw [nd_bind_one (show (NonDet.maybeM schedContextResume none : SMonad DetExt Unit) (xtrs_st τ t x) =
      ({((), xtrs_st τ t x)}, False) from rfl)]
  | some p =>
    obtain ⟨c, n, hsc, hsp, hct, hne, hr1, hr2⟩ := h p rfl
    have hpt : p ≠ t := fun e => by rw [e, hk] at hsc; cases hsc
    have hsc' : (xtrs_st τ t x).kheap p = some (.schedContext c n) := by rw [kk, Function.update_of_ne hpt]; exact hsc
    have ok : XtrsScOk t p (xtrs_st τ t x) := ⟨c, n, hsc', hsp, hct, hne, by rw [ct]; exact hr1, hr2⟩
    rw [nd_bind_one (xtrs_refill_nop hsc' hsp)]
    rw [nd_bind_one (show (NonDet.maybeM schedContextResume (some p) : SMonad DetExt Unit) (xtrs_st τ t x) =
      ({((), xtrs_st τ t x)}, False) from xtrs_resume_nop (by rw [kk, Function.update_self]) ok)]

/-- **`restart_reads_respects`**. -/
theorem restart_rr {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    {t : ObjRef} (ht : aag.canRead t) (h : RestPreX aag t s) (h' : RestPreX aag t s') :
    ERun aag l (restart t : SMonad DetExt Unit) s s' := fun a ha b hb => by
  obtain ⟨x, hk, hb0⟩ := h
  obtain ⟨x', hk', hb0'⟩ := h'
  have ex : x' = x := by
    have e := xcl_kheap hI hA (Or.inl ht)
    rw [hk, hk'] at e
    exact (KernelObject.tcb.inj (Option.some.inj e)).symm
  rw [ex] at hk' hb0'
  unfold restart at ha hb
  rw [nd_bind_one (getThreadState_eq hk),
    nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext t s = ({(x.tcbSchedContext, s)}, False) from threadGet_eq _ hk)] at ha
  rw [nd_bind_one (getThreadState_eq hk'),
    nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext t s' = ({(x.tcbSchedContext, s')}, False) from threadGet_eq _ hk')] at hb
  unfold NonDet.when at ha hb
  by_cases hc : ¬runnable x.tcbState ∧ ¬idle x.tcbState
  swap
  · rw [if_neg hc] at ha hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    exact ⟨rfl, hI, hA⟩
  rw [if_pos hc] at ha hb
  obtain ⟨cx, rs, ok⟩ := hb0 hc
  obtain ⟨cx', -, ok'⟩ := hb0' hc
  obtain ⟨c, hcm, ha1⟩ := bind_mem ha
  obtain ⟨d, hdm, hb1⟩ := bind_mem hb
  obtain ⟨-, hI1, hA1⟩ := cancelIpc_rr aag l t ht s s' hI hA cx cx' c hcm d hdm
  have keep := xtrs_cancel_keep cx hk hcm
  have keep' := xtrs_cancel_keep cx' hk' hdm
  obtain ⟨⟨z, kz, -⟩, -⟩ := xsp_survive cx hk hcm
  have kz' : d.2.kheap t = some (.tcb z) := (xcl_kheap hI1 hA1 (Or.inl ht)).symm.trans kz
  have zsc : z.tcbSchedContext = x.tcbSchedContext := by
    obtain ⟨z0, h0, e0⟩ := keep.tcb t z kz
    rw [hk] at h0
    rw [← e0, KernelObject.tcb.inj (Option.some.inj h0)]
  have post : ∀ (σ τ : State DetExt), XtrsKeep σ τ → (∀ p, x.tcbSchedContext = some p → aag.canRead p ∧ XtrsScOk t p σ) →
      ∀ p, x.tcbSchedContext = some p → XtrsScOk t p τ := fun σ τ kp o p e => by
    obtain ⟨-, c0, n, hsc, hsp, hct, hne, hr1, hr2⟩ := o p e
    obtain ⟨rs', hr⟩ := kp.sc p c0 n hsc
    exact ⟨_, n, hr, hsp, hct, hne, by rw [kp.time]; exact hr1, hr2⟩
  rw [xtrs_tail_run kz (post s c.2 keep ok)] at ha1
  rw [xtrs_tail_run kz' (post s' d.2 keep' ok')] at hb1
  set z' : Tcb := { z with tcbState := ThreadState.restart } with hz'
  have w := xbl_write2 hI1 hA1 t (a := .tcb z') (b := .tcb z') trivial trivial (fun _ => rfl)
  have kS : (updK c.2 t (.tcb z')).kheap t = some (.tcb z') := Function.update_self ..
  have zrd : ∀ p, z'.tcbSchedContext = some p → aag.canRead p := fun p e => (ok p (zsc.symm.trans e)).1
  have sch := schedulable_agreeX w.1 ht (fun y sc hy e => by
    rw [kS] at hy
    rw [← KernelObject.tcb.inj (Option.some.inj hy)] at e
    exact zrd sc e)
  have st := stsAct_relX aag l t w.1 w.2 sch
  have kk : ∀ τ : State DetExt, (xtrs_st τ t z).kheap t = some (.tcb z') := fun τ => by
    rw [xtrs_st, stsAct_kheap]; exact Function.update_self ..
  have keepT : XtrsKeep s (xtrs_st c.2 t z) := by
    have w2 := keep.updTcb (z := z') kz rfl
    unfold xtrs_st stsAct
    split_ifs
    · exact { tcb := w2.tcb, sc := w2.sc, time := w2.time, act := Or.inr rfl }
    · exact w2
  have rsT : RschPre aag (xtrs_st c.2 t z) := by
    have back : ∀ p, (xtrs_st c.2 t z).schedulerAction = .switchThread p → s.schedulerAction = .switchThread p := fun p e => by
      rcases keepT.act with a | a
      · exact a.symm.trans e
      · rw [a] at e; cases e
    refine ⟨fun p e => rs.sw p (back p e), fun p y sc e hy hs => ?_⟩
    obtain ⟨y0, h0, e0⟩ := keepT.tcb p y hy
    exact rs.sc p y0 sc (back p e) h0 (e0.trans hs)
  have schT : schedulable t (xtrs_st c.2 t z) = schedulable t (xtrs_st d.2 t z) := by
    have e : ∀ τ : State DetExt, schedulable t (xtrs_st τ t z) = schedulable t (updK τ t (.tcb z')) := fun τ => by
      unfold xtrs_st stsAct; split_ifs <;> rfl
    rw [e, e]; exact sch
  unfold testPossibleSwitchTo at ha1 hb1
  rw [nd_gets_bind] at ha1 hb1
  rw [← schT] at hb1
  unfold NonDet.when at ha1 hb1
  by_cases hS : schedulable t (xtrs_st c.2 t z) = true
  · rw [if_pos hS] at ha1 hb1
    have r := possibleSwitchTo_rrX aag l st.1 st.2 rsT.sw rsT.sc ht (kk c.2) (kk d.2) ha1 hb1
    exact ⟨rfl, r.1, r.2.1⟩
  · rw [if_neg hS] at ha1 hb1
    rw [Set.mem_singleton_iff.mp ha1, Set.mem_singleton_iff.mp hb1]
    exact ⟨rfl, st.1, st.2⟩

end

end Fl4Proofs.P4
