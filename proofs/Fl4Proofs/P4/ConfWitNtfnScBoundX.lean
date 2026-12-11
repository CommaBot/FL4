/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the bound-Signal witness, part 1: worlds**: the low thread `xwnb_d`, bound to
the idle notification `xwnb_n` and holding the context `xwnb_sc`, waits on the endpoint `xwnb_e`; the two worlds differ in the
hidden thread's priority. Here: labelling, `PasRefined`, and the states after the cancel and the badge. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfNtfnScBoundX
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.ConfWitEquivX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwnb_d : ObjRef := 0xAB0000#64
def xwnb_n : ObjRef := 0xAB1000#64
def xwnb_e : ObjRef := 0xAB2000#64
def xwnb_sc : ObjRef := 0xAB3000#64
def xwnb_x : Tcb := { defaultTcb xwp_loD with
  tcbState := .blockedOnReceive xwnb_e none { receiverCanGrant := false },
  tcbBoundNotification := some xwnb_n, tcbSchedContext := some xwnb_sc }
def xwnb_nt : Notification := { defaultNotification with ntfnBoundTcb := some xwnb_d }
def xwnb_c : SchedContext := { xww_sc xwnb_d with scRefillMax := 1 }
def xwnb_extra : List (ObjRef × KernelObject) :=
  [(xwnb_d, .tcb xwnb_x), (xwnb_n, .notification xwnb_nt), (xwnb_e, .endpoint (.recvEP [xwnb_d])),
    (xwnb_sc, .schedContext xwnb_c 0)]
def xwnb_S (q : Priority) : State DetExt := xww_state (xww_objs q ++ xwnb_extra)

theorem xwnb_loD : wAagSX.objAbs xwnb_d = ExL.lo := xwp_lo (by decide)
theorem xwnb_loN : wAagSX.objAbs xwnb_n = ExL.lo := xwp_lo (by decide)
theorem xwnb_loE : wAagSX.objAbs xwnb_e = ExL.lo := xwp_lo (by decide)
theorem xwnb_loS : wAagSX.objAbs xwnb_sc = ExL.lo := xwp_lo (by decide)

theorem xwnb_ok (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (xwnb_S q).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xww_objs q ++ xwnb_extra).lookup p = some ko from h)
  rcases List.mem_append.mp m with m | m
  · exact xws_cleanOk (xww_objsOk q _ m)
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xws_cleanOk ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp [xww_ObjL, xwnb_x, defaultTcb, tcbStToAuth, xwp_domLo, xwnb_loD, xwnb_loN, xwnb_loE, xwnb_loS]
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact xws_cleanOk ⟨fun s hs => (by cases hs), trivial⟩
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact xws_cleanOk ⟨trivial, trivial⟩
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xws_cleanOk ⟨?_, trivial⟩
    simp [xww_ObjL, xwnb_c, xww_sc, defaultSchedContext, xwnb_loD, xwnb_loS]
  exact nomatch m

theorem xwnb_pas (q : Priority) : PasRefined wAagSX (xwnb_S q) := xws_refined (fun _ _ h => xwnb_ok q h) rfl rfl rfl

def xwnb_x1 : Tcb := { cx_x1 xwnb_x with tcbState := .inactive }
def xwnb_z (b : Badge) : Tcb := xnkTcb xwnb_x1 b
/-- After the cancel. -/
def xwnb_C (q : Priority) : State DetExt :=
  xbl_blockStep (updK (updK (xwnb_S q) xwnb_d (.tcb (cx_x1 xwnb_x))) xwnb_e
    (.endpoint (cx_epDeq (.recvEP [xwnb_d]) xwnb_d))) xwnb_d (cx_x1 xwnb_x) .inactive
def xwnb_R (q : Priority) (b : Badge) : State DetExt := xnscRun (xwnb_C q) xwnb_d xwnb_x1 b
def xwnb_E (q : Priority) (b : Badge) : State DetExt := { xwnb_R q b with schedulerAction := .switchThread xwnb_d }

theorem xwnb_cancelRun (q : Priority) : cancelIpc (Z := DetExt) xwnb_d (xwnb_S q) = ({((), xwnb_C q)}, False) :=
  cx_cancel_ep (σ := xwnb_S q) (x := xwnb_x) rfl (Or.inr ⟨_, rfl⟩) rfl (List.mem_singleton_self _)

theorem xwnb_kC (q : Priority) : (xwnb_C q).kheap xwnb_d = some (.tcb xwnb_x1) := by
  unfold xwnb_C
  rw [xbl_blockStep_kheap, Function.update_self]
  rfl

theorem xwnb_frame (q : Priority) : (xwnb_C q).curThread = xwp_t1 ∧ (xwnb_C q).schedulerAction = .resumeCurThread ∧
    (xwnb_C q).releaseQueue = [] ∧ (xwnb_C q).curDomain = xwp_loD ∧ (xwnb_C q).interruptIrqNode = (xwnb_S q).interruptIrqNode ∧
    (xwnb_C q).cdt = (xwnb_S q).cdt ∧ (xwnb_C q).archState = (xwnb_S q).archState := by
  unfold xwnb_C xbl_blockStep
  split_ifs with h
  · exact absurd h.1 (show xwnb_d ≠ xwp_t1 by decide)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem xwnb_kR (q : Priority) (b : Badge) : (xwnb_R q b).kheap xwnb_d = some (.tcb (xwnb_z b)) := by
  unfold xwnb_R xnscRun
  rw [updK_kheap, Function.update_self]
  rfl

theorem xwnb_other (q : Priority) (b : Badge) {p : ObjRef} (h1 : p ≠ xwnb_d) (h2 : p ≠ xwnb_e) :
    (xwnb_R q b).kheap p = (xwnb_S q).kheap p := by
  unfold xwnb_R xnscRun xwnb_C
  rw [updK_kheap, Function.update_of_ne h1, xbl_blockStep_kheap, Function.update_of_ne h1, updK_kheap,
    Function.update_of_ne h2, updK_kheap, Function.update_of_ne h1]

theorem xwnb_okR (q : Priority) (b : Badge) {p : ObjRef} {ko : KernelObject} (h : (xwnb_R q b).kheap p = some ko) :
    xws_Ok p ko := by
  by_cases h1 : p = xwnb_d
  · rw [h1, xwnb_kR] at h
    rw [← Option.some.inj h, h1]
    refine xws_cleanOk ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp [xww_ObjL, xwnb_z, xnkTcb, setReg, xwnb_x1, xwnb_x, defaultTcb, tcbStToAuth, xwp_domLo, xwnb_loD, xwnb_loN, xwnb_loS]
  by_cases h2 : p = xwnb_e
  · have e : (xwnb_R q b).kheap xwnb_e = some (.endpoint (cx_epDeq (.recvEP [xwnb_d]) xwnb_d)) := by
      unfold xwnb_R xnscRun xwnb_C
      rw [updK_kheap, Function.update_of_ne (show xwnb_e ≠ xwnb_d by decide), xbl_blockStep_kheap,
        Function.update_of_ne (show xwnb_e ≠ xwnb_d by decide), updK_kheap, Function.update_self]
    rw [h2, e] at h
    rw [← Option.some.inj h]
    exact xws_cleanOk ⟨trivial, trivial⟩
  rw [xwnb_other q b h1 h2] at h
  exact xwnb_ok q h

theorem xwnb_pasR (q : Priority) (b : Badge) : PasRefined wAagSX (xwnb_R q b) := by
  obtain ⟨-, -, -, -, a, c, d⟩ := xwnb_frame q
  exact xws_refined (fun _ _ h => xwnb_okR q b h) a c d

theorem xwnb_sched (q : Priority) (b : Badge) : schedulable xwnb_d (xwnb_R q b) = true := by
  have rq : (xwnb_R q b).releaseQueue = [] := (xwnb_frame q).2.2.1
  have ks : (xwnb_R q b).kheap xwnb_sc = some (.schedContext xwnb_c 0) := by
    rw [xwnb_other q b (show xwnb_sc ≠ xwnb_d by decide) (show xwnb_sc ≠ xwnb_e by decide)]
    rfl
  have a : scActive xwnb_c = true := by decide
  have s1 : (xwnb_z b).tcbSchedContext = some xwnb_sc := rfl
  have s2 : runnable (xwnb_z b).tcbState = true := rfl
  simp [schedulable, optPred, optMap, optMapSome, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4Spec.tcbOf, Fl4Spec.scOf, xwnb_kR,
    ks, s1, s2, a, rq]

end

end Fl4Proofs.P4
