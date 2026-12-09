/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the donating-notification witness, part 1: worlds and donation**. A low
notification holds the context `xwns_sc` (no holder, always ready and sufficient); the low thread `xwns_d` has no context.
Every state is the base world with new values for the notification, the thread and the context; the two worlds differ in the
hidden thread's priority. Here: labelling, `PasRefined`, `SchedRead`, and the run of `maybeDonateSc`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfNtfnScX1
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.ConfWitEquivX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwns_d : ObjRef := 0xAA0000#64
def xwns_n : ObjRef := 0xAA1000#64
def xwns_sc : ObjRef := 0xAA2000#64
def xwns_c : SchedContext :=
  { defaultSchedContext with scRefillMax := 1, scRefills := [{ rTime := 0, rAmount := BitVec.allOnes 64 }] }
def xwns_c1 : SchedContext := scTcbUpdate (fun _ => some xwns_d) xwns_c
def xwns_extra (nt : Notification) (x : Tcb) (c : SchedContext) : List (ObjRef × KernelObject) :=
  [(xwns_d, .tcb x), (xwns_n, .notification nt), (xwns_sc, .schedContext c 0)]
def xwns_T (q : Priority) (nt : Notification) (x : Tcb) (c : SchedContext) : State DetExt :=
  xww_state (xww_objs q ++ xwns_extra nt x c)

theorem xwns_loD : wAagSX.objAbs xwns_d = ExL.lo := xwp_lo (by decide)
theorem xwns_loN : wAagSX.objAbs xwns_n = ExL.lo := xwp_lo (by decide)
theorem xwns_loS : wAagSX.objAbs xwns_sc = ExL.lo := xwp_lo (by decide)

/-- The values the three objects take. -/
structure XwnsOk (nt : Notification) (x : Tcb) (c : SchedContext) : Prop where
  obj : xww_ObjL wAagSX xwns_d (.tcb x) ∧ xww_Clean (.tcb x)
  ntfn : ∀ s, nt.ntfnSc = some s → s = xwns_sc
  ctx : xww_ObjL wAagSX xwns_sc (.schedContext c 0)

theorem xwns_ok {q : Priority} {nt x c} (h : XwnsOk nt x c) {p : ObjRef} {ko : KernelObject}
    (hk : (xwns_T q nt x c).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xww_objs q ++ xwns_extra nt x c).lookup p = some ko from hk)
  rcases List.mem_append.mp m with m | m
  · exact xws_cleanOk (xww_objsOk q _ m)
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact xws_cleanOk h.obj
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xws_cleanOk ⟨fun s hs => ?_, trivial⟩
    rw [h.ntfn s hs, xwns_loS, xwns_loN]
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact xws_cleanOk ⟨h.ctx, trivial⟩
  exact nomatch m

theorem xwns_pas {q nt x c} (h : XwnsOk nt x c) : PasRefined wAagSX (xwns_T q nt x c) :=
  xws_refined (fun _ _ k => xwns_ok h k) rfl rfl rfl

theorem xwns_kd (q nt x c) : (xwns_T q nt x c).kheap xwns_d = some (.tcb x) := rfl
theorem xwns_kn (q nt x c) : (xwns_T q nt x c).kheap xwns_n = some (.notification nt) := rfl
theorem xwns_ks (q nt x c) : (xwns_T q nt x c).kheap xwns_sc = some (.schedContext c 0) := rfl

theorem xwns_lookup (a b : List (ObjRef × KernelObject)) (k p : ObjRef) (v v' : KernelObject) (h : p ≠ k) :
    (a ++ (k, v) :: b).lookup p = (a ++ (k, v') :: b).lookup p := by
  have e : (p == k) = false := beq_eq_false_iff_ne.2 h
  rw [List.lookup_append, List.lookup_append]
  simp [List.lookup_cons, e]

theorem xwns_updD (q nt x c x') : updK (xwns_T q nt x c) xwns_d (.tcb x') = xwns_T q nt x' c := by
  have h : Function.update (xwns_T q nt x c).kheap xwns_d (some (.tcb x')) = (xwns_T q nt x' c).kheap := by
    funext p
    by_cases e : p = xwns_d
    · rw [e, Function.update_self]
      rfl
    · rw [Function.update_of_ne e]
      exact xwns_lookup (xww_objs q) _ _ _ _ _ e
  unfold updK
  rw [h]
  rfl

theorem xwns_updN (q nt x c nt') : updK (xwns_T q nt x c) xwns_n (.notification nt') = xwns_T q nt' x c := by
  have h : Function.update (xwns_T q nt x c).kheap xwns_n (some (.notification nt')) = (xwns_T q nt' x c).kheap := by
    funext p
    by_cases e : p = xwns_n
    · rw [e, Function.update_self]
      rfl
    · rw [Function.update_of_ne e]
      have k := xwns_lookup (xww_objs q ++ [(xwns_d, .tcb x)]) [(xwns_sc, .schedContext c 0)] xwns_n p
        (.notification nt) (.notification nt') e
      simpa [xwns_T, xww_state, xwns_extra, List.append_assoc] using k
  unfold updK
  rw [h]
  rfl

theorem xwns_updS (q nt x c c') : updK (xwns_T q nt x c) xwns_sc (.schedContext c' 0) = xwns_T q nt x c' := by
  have h : Function.update (xwns_T q nt x c).kheap xwns_sc (some (.schedContext c' 0)) = (xwns_T q nt x c').kheap := by
    funext p
    by_cases e : p = xwns_sc
    · rw [e, Function.update_self]
      rfl
    · rw [Function.update_of_ne e]
      have k := xwns_lookup (xww_objs q ++ [(xwns_d, .tcb x), (xwns_n, .notification nt)]) [] xwns_sc p
        (.schedContext c 0) (.schedContext c' 0) e
      simpa [xwns_T, xww_state, xwns_extra, List.append_assoc] using k
  unfold updK
  rw [h]
  rfl

theorem xwns_schedRead {q nt x c} (h : XwnsOk nt x c) : SchedRead wAagSX ExL.lo (xwns_T q nt x c) := by
  intro y s hy
  have ex : ∃ v, (xwns_T q nt x c).kheap y = some (.tcb v) ∧ v.tcbSchedContext = some s := by
    have g : threadRead Tcb.tcbSchedContext y (xwns_T q nt x c) =
        (getTcb y (xwns_T q nt x c)).map Tcb.tcbSchedContext := by
      unfold threadRead Lookup.oliftM
      cases h' : getTcb y (xwns_T q nt x c) <;> simp [Bind.bind, ReaderT.bind, Option.bind, h', Lookup.oreturn]
    rw [g] at hy
    unfold getTcb readObject at hy
    cases e : (xwns_T q nt x c).kheap y with
    | none => simp [e] at hy
    | some o =>
      cases o <;> simp [e] at hy
      exact ⟨_, rfl, hy⟩
  obtain ⟨v, kv, hs⟩ := ex
  have this := (xwns_ok h kv).1
  simp only [xww_ObjL] at this
  have e := this.2.2.2.1 s hs
  constructor <;> intro r
  · unfold PAS.canRead at r ⊢
    rw [e]
    exact r
  · unfold PAS.canAffect at r ⊢
    rw [e]
    exact r

/-- A low thread value without caps, notification or receive state; `run`: it is runnable. -/
structure XwnsTcb (x : Tcb) : Prop where
  dom : x.tcbDomain = xwp_loD
  run : runnable x.tcbState = true
  obj : xww_ObjL wAagSX xwns_d (.tcb x) ∧ xww_Clean (.tcb x)

theorem xwns_sched {q nt x} (h : XwnsTcb x) (hs : x.tcbSchedContext = some xwns_sc) :
    schedulable xwns_d (xwns_T q nt x xwns_c1) = true := by
  have rq : (xwns_T q nt x xwns_c1).releaseQueue = [] := rfl
  have a : scActive xwns_c1 = true := by decide
  simp [schedulable, optPred, optMap, optMapSome, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4Spec.tcbOf, Fl4Spec.scOf, xwns_kd, xwns_ks, hs, h.run,
    a, rq]

theorem xwns_resume {q nt x} (h : XwnsTcb x) (hs : x.tcbSchedContext = some xwns_sc) :
    schedContextResume (Z := DetExt) xwns_sc (xwns_T q nt x xwns_c1) = ({((), xwns_T q nt x xwns_c1)}, False) := by
  have hd : refillHd xwns_c1 = { rTime := 0, rAmount := BitVec.allOnes 64 } := rfl
  have ne : xwns_c1.scRefills ≠ [] := by
    show [_] ≠ []
    exact List.cons_ne_nil _ _
  have rh : readRefillHead (Z := DetExt) xwns_sc (xwns_T q nt x xwns_c1) = some (refillHd xwns_c1) := by
    unfold readRefillHead readSchedContext
    simp [readObject, xwns_ks, bind, ReaderT.bind, Option.bind, Lookup.oreturn, Lookup.oassert, ne]
  have ready : refillReady (xwns_T q nt x xwns_c1).curTime (refillHd xwns_c1) = true := by
    rw [hd]
    refine decide_eq_true ?_
    show (0 : Time) + 0 ≤ _
    rw [BitVec.le_def]
    have z : ((0 : Time) + 0).toNat = 0 := by decide
    omega
  have suff : refillSufficient 0 (refillHd xwns_c1) = true := by
    rw [hd]
    refine decide_eq_true ?_
    have c : refillCapacity 0 { rTime := 0, rAmount := BitVec.allOnes 64 } = BitVec.allOnes 64 := by
      unfold refillCapacity
      simp
    rw [c, BitVec.le_def]
    have a : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
    have b := MIN_BUDGET.isLt
    omega
  have gr : getScRefillReady (Z := DetExt) xwns_sc (xwns_T q nt x xwns_c1) = ({(true, xwns_T q nt x xwns_c1)}, False) := by
    have e : readScRefillReady (Z := DetExt) xwns_sc (xwns_T q nt x xwns_c1) = some true := by
      unfold readScRefillReady
      simp [rh, bind, ReaderT.bind, Option.bind, Lookup.oreturn, Lookup.asks, ready]
    simp [getScRefillReady, NonDet.getsThe, e, NonDet.assertOpt]
    rfl
  have gs : getScRefillSufficient (Z := DetExt) xwns_sc 0 (xwns_T q nt x xwns_c1) =
      ({(true, xwns_T q nt x xwns_c1)}, False) := by
    have e : readScRefillSufficient (Z := DetExt) xwns_sc 0 (xwns_T q nt x xwns_c1) = some true := by
      unfold readScRefillSufficient
      simp [rh, bind, ReaderT.bind, Option.bind, Lookup.oreturn]
      exact suff
    show NonDet.assertOpt (readScRefillSufficient (Z := DetExt) xwns_sc 0 (xwns_T q nt x xwns_c1)) (xwns_T q nt x xwns_c1) = _
    rw [e]
    rfl
  unfold schedContextResume
  rw [nd_bind_one (xsc_getScG (xwns_ks q nt x xwns_c1)),
    nd_bind_one (show NonDet.assertOpt xwns_c1.scTcb (xwns_T q nt x xwns_c1) = ({(xwns_d, _)}, False) from rfl),
    nd_gets_bind, xwns_sched h hs]
  unfold NonDet.when
  rw [if_pos rfl, nd_bind_one (threadGet_eq _ (xwns_kd q nt x xwns_c1)), nd_bind_one gr, nd_bind_one gs,
    if_neg (fun k => k.2.2 ⟨rfl, rfl⟩)]
  rfl

/-- The thread with the donated context. -/
abbrev xwns_given (x : Tcb) : Tcb := tcbSchedContextUpdate (fun _ => some xwns_sc) x

theorem xwns_donate {q nt x} (h : XwnsTcb (xwns_given x)) (hn : x.tcbSchedContext = none) (hs : nt.ntfnSc = some xwns_sc) :
    maybeDonateSc (Z := DetExt) xwns_d xwns_n (xwns_T q nt x xwns_c) =
      ({((), xwns_T q nt (xwns_given x) xwns_c1)}, False) := by
  have don : schedContextDonate (Z := DetExt) xwns_sc xwns_d (xwns_T q nt x xwns_c) =
      ({((), xwns_T q nt (xwns_given x) xwns_c1)}, False) := by
    rw [xsc_donate_none (xwns_ks q nt x xwns_c) rfl (xwns_kd q nt x xwns_c), xwns_updS, xwns_updD]
    rfl
  unfold maybeDonateSc
  rw [nd_bind_one (xsc_getTcbObjRef (xwns_kd q nt x xwns_c) _), hn]
  unfold NonDet.when
  rw [if_pos rfl]
  show (getNtfnObjRef Notification.ntfnSc xwns_n >>= _) _ = _
  rw [nd_bind_one (xrc_getNtfnObjRef (xwns_kn q nt x xwns_c) _), hs]
  simp only [NonDet.maybeM]
  rw [nd_bind_one (xsc_getScObjRef (xwns_ks q nt x xwns_c) _), if_pos (show xwns_c.scTcb = none from rfl),
    nd_bind_one don]
  exact xwns_resume h rfl

end

end Fl4Proofs.P4
