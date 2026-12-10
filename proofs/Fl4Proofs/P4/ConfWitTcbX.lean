/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 TCB core, the witness**: the current thread `xwp_t1`, a second unbound thread and an
unbound notification of the subject; the two worlds differ at the hidden thread.
`xwtcb_tls_witness`: `invokeTcb (setTLSBase xwp_t1 …)` writes the register and, the target being current, reschedules (`RschPre` holds: no
switch is pending). `xwtcb_bind_witness`: `invokeTcb (notificationControl …)` binds the second thread to the notification (two writes).
Each: entry and exit `PasRefined`, runs on both sides, results equal, exits related and different.
Not covered: `readRegisters`, `writeRegisters`, `setFlags`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvTcbBindNtfnX
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.ConfWitCsRunX
import Fl4Proofs.P3.NtfnSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwtcb_t3 : ObjRef := 0xA06000#64
def xwtcb_n4 : ObjRef := 0xA08000#64
def xwtcb_tcb1 : Tcb := xww_tcb xwp_loD xwp_n1 xwp_s1 0
def xwtcb_tcb3 : Tcb := { defaultTcb xwp_loD with tcbState := .running }
def xwtcb_objs (q : Priority) : List (ObjRef × KernelObject) :=
  (xwtcb_t3, .tcb xwtcb_tcb3) :: (xwtcb_n4, .notification defaultNotification) :: xww_objs q
def xwtcb_S (q : Priority) : State DetExt := xww_state (xwtcb_objs q)

theorem xwtcb_lo : wAagSX.objAbs xwp_t1 = ExL.lo ∧ wAagSX.objAbs xwp_s1 = ExL.lo ∧ wAagSX.objAbs xwp_n1 = ExL.lo ∧
    wAagSX.objAbs xwtcb_t3 = ExL.lo ∧ wAagSX.objAbs xwtcb_n4 = ExL.lo :=
  ⟨xwp_lo (by decide), xwp_lo (by decide), xwp_lo (by decide), xwp_lo (by decide), xwp_lo (by decide)⟩

theorem xwtcb_ok {q : Priority} {p : ObjRef} {ko : KernelObject} (h : (xwtcb_S q).kheap p = some ko) : xws_Ok p ko := by
  obtain ⟨-, -, -, a4, a5⟩ := xwtcb_lo
  rcases List.mem_cons.mp (xww_mem (show (xwtcb_objs q).lookup p = some ko from h)) with e | m
  · cases e
    refine ⟨by simp [xww_ObjL, xwtcb_tcb3, defaultTcb, tcbStToAuth, xwp_domLo, a4], fun i c e => ?_⟩
    have : c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwtcb_tcb3, defaultTcb] at e
      split_ifs at e <;> simp_all
    subst this
    exact xws_null _
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact ⟨by simp [xww_ObjL, defaultNotification], fun i c e => by cases e⟩
  · exact xws_cleanOk (xww_objsOk q _ m)

theorem xwtcb_refined (q : Priority) : PasRefined wAagSX (xwtcb_S q) := xws_refined (fun _ _ h => xwtcb_ok h) rfl rfl rfl

theorem xwtcb_joint : xwe_Joint (xwtcb_S 0) (xwtcb_S 1) := by
  refine xwe_joint (fun p h => ?_) (xwtcb_refined 0) (xwtcb_refined 1) (fun e => ?_)
  · have e := xwe_lookup 0 1 [] p h
    rw [List.append_nil, List.append_nil] at e
    simp only [xwtcb_objs, List.lookup_cons, e]
  · have q : (0 : Priority) ≠ 1 := by decide
    let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
    exact q (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)

/-- Exits that keep the hidden thread are different. -/
theorem xwtcb_ne {x y : State DetExt} (hx : x.kheap xwp_t2 = (xwtcb_S 0).kheap xwp_t2)
    (hy : y.kheap xwp_t2 = (xwtcb_S 1).kheap xwp_t2) : x ≠ y := fun e => by
  have h : (xwtcb_S 0).kheap xwp_t2 = (xwtcb_S 1).kheap xwp_t2 :=
    hx.symm.trans ((congrArg (fun s : State DetExt => s.kheap xwp_t2) e).trans hy)
  have q : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  exact q (congrArg f h)

/-- A write of an object that is fine at its address keeps the world refined. -/
theorem xwtcb_upd {σ : State DetExt} (h : ∀ p ko, σ.kheap p = some ko → xws_Ok p ko) {a : ObjRef} {o : KernelObject}
    (ha : xws_Ok a o) : ∀ p ko, (updHeap σ a o).kheap p = some ko → xws_Ok p ko := fun p ko e => by
  change Function.update σ.kheap a (some o) p = some ko at e
  rw [Function.update_apply] at e
  split_ifs at e with c
  · cases e; rw [c]; exact ha
  · exact h p ko e

/-! ### `setTLSBase` on the current thread -/

def xwtcb_v : Word := sanitiseRegister false tlsBaseRegister 0x1000
def xwtcb_tcb1' : Tcb :=
  { xwtcb_tcb1 with tcbArch := (archTcbContextSet
      ⟨(archTcbContextGet xwtcb_tcb1.tcbArch).userFpuState,
        Function.update (archTcbContextGet xwtcb_tcb1.tcbArch).userRegs tlsBaseRegister xwtcb_v⟩ xwtcb_tcb1.tcbArch) }
def xwtcb_T (q : Priority) : State DetExt :=
  { updHeap (xwtcb_S q) xwp_t1 (.tcb xwtcb_tcb1') with schedulerAction := .chooseNewThread }

theorem xwtcb_tlsRun (q : Priority) : (Except.ok [], xwtcb_T q) ∈
    ((invokeTcb (.setTLSBase xwp_t1 0x1000) : PMonad DetExt (List Data)) (xwtcb_S q)).1 := by
  have h1 : (xwtcb_S q).kheap xwp_t1 = some (.tcb xwtcb_tcb1) := rfl
  unfold invokeTcb
  refine ⟨([], xwtcb_T q), ?_, rfl⟩
  refine bind_ex (false, xwtcb_S q) rfl ?_
  refine bind_ex ((), updHeap (xwtcb_S q) xwp_t1 (.tcb xwtcb_tcb1')) ?_ ?_
  · unfold asUser
    refine bind_ex (xwtcb_tcb1, xwtcb_S q) ?_ (bind_ex (_, _) rfl ?_)
    · unfold NonDet.getsThe getTcb readObject
      rw [h1]; rfl
    refine bind_ex (((), ⟨(archTcbContextGet xwtcb_tcb1.tcbArch).userFpuState,
      Function.update (archTcbContextGet xwtcb_tcb1.tcbArch).userRegs tlsBaseRegister xwtcb_v⟩), xwtcb_S q) ⟨rfl, rfl⟩ ?_
    refine bind_ex (xwtcb_tcb1', xwtcb_S q) rfl (bind_ex (_, _) (setObject_mk h1 rfl) rfl)
  refine bind_ex (xwp_t1, _) rfl (bind_ex ((), xwtcb_T q) ?_ rfl)
  unfold NonDet.when
  rw [if_pos rfl]
  unfold rescheduleRequired
  refine bind_ex (SchedulerAction.resumeCurThread, _) rfl ?_
  dsimp only
  first | exact rfl | exact bind_ex (_, _) rfl rfl

theorem xwtcb_tlsRefined (q : Priority) : PasRefined wAagSX (xwtcb_T q) := by
  obtain ⟨a1, a2, a3, -, -⟩ := xwtcb_lo
  have ok1 : xws_Ok xwp_t1 (.tcb xwtcb_tcb1') := by
    refine ⟨by simp [xww_ObjL, xwtcb_tcb1', xwtcb_tcb1, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3],
      fun i c e => ?_⟩
    have : c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwtcb_tcb1', xwtcb_tcb1, xww_tcb, defaultTcb] at e
      split_ifs at e <;> simp_all
    subst this
    exact xws_null _
  have p : PasRefined wAagSX (updHeap (xwtcb_S q) xwp_t1 (.tcb xwtcb_tcb1')) :=
    xws_refined (xwtcb_upd (fun _ _ h => xwtcb_ok h) ok1) rfl rfl rfl
  exact PasRefined.of_same p rfl rfl rfl rfl

/-- **The `setTLSBase` witness.** -/
theorem xwtcb_tls_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwtcb_S 0) ∧ PasRefined wAagSX (xwtcb_S 1) ∧
    xwtcb_S 0 ≠ xwtcb_S 1 ∧ RschPre wAagSX (xwtcb_S 0) ∧
    ∃ x y, x ∈ ((invokeTcb (.setTLSBase xwp_t1 0x1000) : PMonad DetExt (List Data)) (xwtcb_S 0)).1 ∧
      y ∈ ((invokeTcb (.setTLSBase xwp_t1 0x1000) : PMonad DetExt (List Data)) (xwtcb_S 1)).1 ∧
      x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have j := xwtcb_joint
  have pre : RschPre wAagSX (xwtcb_S 0) := ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  have hx := xwtcb_tlsRun 0
  have hy := xwtcb_tlsRun 1
  have r := setTLSBase_rr j.2.2.1 j.2.2.2.1 (xwp_read (p := xwp_t1) (by decide)) 0x1000 pre _ hx _ hy
  exact ⟨xwp_wfNI, j.1, j.2.1, j.2.2.2.2.2.2, pre, _, _, hx, hy, r.1, r.2.1, r.2.2, xwtcb_tlsRefined 0,
    xwtcb_tlsRefined 1, xwtcb_ne rfl rfl⟩

/-! ### Bind notification -/

def xwtcb_n4' : Notification := ntfnBoundTcbUpdate (fun _ => some xwtcb_t3) defaultNotification
def xwtcb_tcb3' : Tcb := tcbBoundNotificationUpdate (fun _ => some xwtcb_n4) xwtcb_tcb3
def xwtcb_B (q : Priority) : State DetExt :=
  updHeap (updHeap (xwtcb_S q) xwtcb_n4 (.notification xwtcb_n4')) xwtcb_t3 (.tcb xwtcb_tcb3')

theorem xwtcb_bindRun (q : Priority) : (Except.ok [], xwtcb_B q) ∈
    ((invokeTcb (.notificationControl xwtcb_t3 (some xwtcb_n4)) : PMonad DetExt (List Data)) (xwtcb_S q)).1 := by
  have hn : (xwtcb_S q).kheap xwtcb_n4 = some (.notification defaultNotification) := rfl
  have ht : (updHeap (xwtcb_S q) xwtcb_n4 (.notification xwtcb_n4')).kheap xwtcb_t3 = some (.tcb xwtcb_tcb3) := rfl
  unfold invokeTcb
  refine ⟨([], xwtcb_B q), ?_, rfl⟩
  refine bind_ex ((), xwtcb_B q) ?_ rfl
  unfold bindNotification
  refine bind_ex ((), updHeap (xwtcb_S q) xwtcb_n4 (.notification xwtcb_n4')) ?_ ?_
  · unfold setNtfnObjRef updateSkObjRef getSimpleKo setSimpleKo
    refine bind_ex (defaultNotification, xwtcb_S q)
      (bind_ex (_, _) (getObject_mk hn) (bind_ex ((), xwtcb_S q) ⟨by simp [isSimpleType, aType], rfl⟩
        (by dsimp only; rw [Fl4Proofs.P3.Notif.partialInv_ntfn]; exact rfl))) ?_
    refine bind_ex (_, _) (getObject_mk hn) (bind_ex ((), xwtcb_S q) ⟨by simp [isSimpleType, aType], rfl⟩ ?_)
    exact bind_ex ((), xwtcb_S q) ⟨by simp [Fl4Proofs.P3.Notif.partialInv_ntfn], rfl⟩ (setObject_mk hn rfl)
  unfold setTcbObjRef threadSet
  refine bind_ex (xwtcb_tcb3, _) ?_ (setObject_mk ht rfl)
  unfold NonDet.getsThe getTcb readObject
  rw [ht]; rfl

theorem xwtcb_bindRefined (q : Priority) : PasRefined wAagSX (xwtcb_B q) := by
  obtain ⟨-, -, -, a4, a5⟩ := xwtcb_lo
  have okn : xws_Ok xwtcb_n4 (.notification xwtcb_n4') :=
    ⟨by simp [xww_ObjL, xwtcb_n4', ntfnBoundTcbUpdate, defaultNotification], fun i c e => by cases e⟩
  have okt : xws_Ok xwtcb_t3 (.tcb xwtcb_tcb3') := by
    refine ⟨by simp [xww_ObjL, xwtcb_tcb3', tcbBoundNotificationUpdate, xwtcb_tcb3, defaultTcb, tcbStToAuth, xwp_domLo, a4, a5],
      fun i c e => ?_⟩
    have : c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwtcb_tcb3', tcbBoundNotificationUpdate, xwtcb_tcb3, defaultTcb] at e
      split_ifs at e <;> simp_all
    subst this
    exact xws_null _
  exact xws_refined (xwtcb_upd (xwtcb_upd (fun _ _ h => xwtcb_ok h) okn) okt) rfl rfl rfl

/-- **The bind witness.** -/
theorem xwtcb_bind_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwtcb_S 0) ∧ PasRefined wAagSX (xwtcb_S 1) ∧
    xwtcb_S 0 ≠ xwtcb_S 1 ∧
    ∃ x y, x ∈ ((invokeTcb (.notificationControl xwtcb_t3 (some xwtcb_n4)) : PMonad DetExt (List Data)) (xwtcb_S 0)).1 ∧
      y ∈ ((invokeTcb (.notificationControl xwtcb_t3 (some xwtcb_n4)) : PMonad DetExt (List Data)) (xwtcb_S 1)).1 ∧
      x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have j := xwtcb_joint
  have hx := xwtcb_bindRun 0
  have hy := xwtcb_bindRun 1
  have r := invokeTcb_bindNtfn_rr j.2.2.1 j.2.2.2.1 (xwp_read (p := xwtcb_t3) (by decide)) xwtcb_n4 _ hx _ hy
  exact ⟨xwp_wfNI, j.1, j.2.1, j.2.2.2.2.2.2, _, _, hx, hy, r.1, r.2.1, r.2.2, xwtcb_bindRefined 0, xwtcb_bindRefined 1,
    xwtcb_ne rfl rfl⟩

end

end Fl4Proofs.P4
