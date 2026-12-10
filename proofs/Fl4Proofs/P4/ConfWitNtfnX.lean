/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, the I5 witness** (non-vacuity of the blocking Wait, the active Wait, the waking
Signal and the bound-thread Signal on `wAagSX`).

`σXn q`: the world `σX q` plus a thread without a context, an idle and an active notification, a notification with a queued waiter,
and a notification bound to a thread blocked on a receive. The runs differ in the hidden thread's priority. Each of the four calls
has its precondition in both runs and one outcome in each, `PasRefined`, and the two outcomes differ. No [J]/[P]/[W], no premise.
-/
import Fl4Proofs.P4.ConfWitIpc2X
import Fl4Proofs.P4.ConfNtfnWaitX
import Fl4Proofs.P4.ConfNtfnCompleteX
import Fl4Proofs.P4.ConfNtfnSignalX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xwn_t : ObjRef := 0xA70000#64
def xwn_ni : ObjRef := 0xA71000#64
def xwn_na : ObjRef := 0xA72000#64
def xwn_nw : ObjRef := 0xA73000#64
def xwn_d : ObjRef := 0xA74000#64
def xwn_nb : ObjRef := 0xA75000#64
def xwn_tb : ObjRef := 0xA76000#64
def xwn_ep : ObjRef := 0xA77000#64

def xwn_idle : Notification := { ntfnObj := .idleNtfn, ntfnBoundTcb := none, ntfnSc := none }
def xwn_act : Notification := { ntfnObj := .activeNtfn 5, ntfnBoundTcb := none, ntfnSc := none }
def xwn_wait : Notification := { ntfnObj := .waitingNtfn [xwn_d], ntfnBoundTcb := none, ntfnSc := none }
def xwn_bound : Notification := { ntfnObj := .idleNtfn, ntfnBoundTcb := some xwn_tb, ntfnSc := none }
def xwn_tT : Tcb := { defaultTcb xwp_loD with tcbState := .running }
def xwn_tD : Tcb := { defaultTcb xwp_loD with tcbState := .blockedOnNotification xwn_nw }
def xwn_tB : Tcb := { defaultTcb xwp_loD with
  tcbState := .blockedOnReceive xwn_ep none { receiverCanGrant := false }, tcbBoundNotification := some xwn_nb }

def xwn_extra : List (ObjRef × KernelObject) :=
  [(xwn_t, .tcb xwn_tT), (xwn_ni, .notification xwn_idle), (xwn_na, .notification xwn_act),
   (xwn_nw, .notification xwn_wait), (xwn_d, .tcb xwn_tD), (xwn_nb, .notification xwn_bound), (xwn_tb, .tcb xwn_tB),
   (xwn_ep, .endpoint (.recvEP [xwn_tb]))]

def σXn (q : Priority) : State DetExt := xww_state (xww_objs q ++ xwn_extra)

theorem xwn_lo {p : ObjRef} (h : p ∉ xwp_hiObjs) : wAagSX.objAbs p = ExL.lo := xwp_lo h

theorem xwn_tcbOk {p : ObjRef} (hp : wAagSX.objAbs p = ExL.lo) (x : Tcb) (hd : x.tcbDomain = xwp_loD)
    (hst : ∀ y ∈ tcbStToAuth x.tcbState, wAagSX.objAbs y.1 = ExL.lo)
    (hb : ∀ n, x.tcbBoundNotification = some n → wAagSX.objAbs n = ExL.lo) (hs : x.tcbSchedContext = none)
    (hr : ∀ ep r pl, x.tcbState ≠ .blockedOnReceive ep (some r) pl) (hc : xww_Clean (.tcb x)) :
    xww_ObjL wAagSX p (.tcb x) ∧ xww_Clean (.tcb x) :=
  xw2_tcbOk hp x hd hst hb (fun s h => by rw [hs] at h; cases h) (fun ep r pl h => absurd h (hr ep r pl)) hc

theorem xwn_ntfnOk (p : ObjRef) (x : Notification) (h : x.ntfnSc = none) :
    xww_ObjL wAagSX p (.notification x) ∧ xww_Clean (.notification x) :=
  ⟨fun s hs => (by rw [h] at hs; cases hs), trivial⟩

theorem xwn_ok (q : Priority) : ∀ x ∈ xww_objs q ++ xwn_extra, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact xww_objsOk q x h
  simp only [xwn_extra, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact xwn_tcbOk (xwn_lo (by decide)) _ rfl (fun y hy => by simp [xwn_tT, tcbStToAuth] at hy) (fun _ h => by cases h) rfl
      (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact xwn_ntfnOk _ _ rfl
  · exact xwn_ntfnOk _ _ rfl
  · exact xwn_ntfnOk _ _ rfl
  · refine xwn_tcbOk (xwn_lo (by decide)) _ rfl (fun y hy => ?_) (fun _ h => by cases h) rfl (fun _ _ _ h => by cases h)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have e : y = (xwn_nw, Auth.receive) := hy
    rw [e]; exact xwn_lo (by decide)
  · exact xwn_ntfnOk _ _ rfl
  · refine xwn_tcbOk (xwn_lo (by decide)) _ rfl (fun y hy => ?_) (fun n h => by cases h; exact xwn_lo (by decide)) rfl
      (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have e : y.1 = xwn_ep := by
      simp only [xwn_tB, tcbStToAuth] at hy
      rcases hy with h | ⟨-, h⟩ <;> rw [h]
    rw [e]; exact xwn_lo (by decide)
  · exact ⟨trivial, trivial⟩

theorem xwn_pas (q : Priority) : PasRefined wAagSX (σXn q) := xww_pasRefined (xww_local _ (xwn_ok q))
theorem xwn_k2 (q) : (σXn q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := rfl

theorem xwn_joint {q q' : Priority} (h : q ≠ q') : xwe_Joint (σXn q) (σXn q') :=
  xwe_joint (fun p hp => xwe_lookup q q' xwn_extra p hp) (xwn_pas q) (xwn_pas q') (fun e => by
    have := congrArg (fun st : State DetExt => st.kheap xwp_t2) (show σXn q = σXn q' from e)
    simp only [xwn_k2, Option.some.injEq, KernelObject.tcb.injEq] at this
    exact h (congrArg Tcb.tcbPriority this))

theorem xwn_peer {p n : ObjRef} (hp : wAagSX.objAbs p = ExL.lo) (hn : wAagSX.objAbs n = ExL.lo) : xbl_EpPeer wAagSX p n :=
  ⟨.receive, Or.inr (Or.inr rfl), by
    show (wAagSX.objAbs p, Auth.receive, wAagSX.objAbs n) ∈ xwp_gD
    rw [hp, hn]; rfl⟩

/-! ### The preconditions -/

theorem xwn_waitPre (q) : XnwPre wAagSX xwn_t xwn_ni (σXn q) where
  thread := ⟨xwn_tT, rfl, fun x hx => by
    obtain rfl : x = xwn_idle := by
      have e : (σXn q).kheap xwn_ni = some (.notification xwn_idle) := rfl
      rw [e] at hx; simpa using hx.symm
    exact fun c => c.2 rfl⟩
  peer := xwn_peer (xwn_lo (by decide)) (xwn_lo (by decide))
  ntfn := ⟨xwn_idle, rfl, fun _ h => (by cases h), fun y hy => (by cases hy)⟩

theorem xwn_actPre (q) : XnxPre xwn_t xwn_na (σXn q) := ⟨⟨xwn_tT, rfl, rfl⟩, ⟨xwn_act, 5, rfl, rfl, rfl⟩⟩

theorem xwn_wakePre (q) : XnkPre xwn_nw xwn_d [] (σXn q) :=
  ⟨⟨xwn_wait, rfl, rfl, rfl⟩, ⟨xwn_tD, rfl, rfl, rfl⟩, (by show xwn_d ≠ xwp_t1; decide)⟩

theorem xwn_boundPre (q) : XnsPre wAagSX xwn_nb xwn_tb (σXn q) :=
  ⟨⟨xwn_bound, rfl, rfl, rfl, rfl⟩, ⟨xwn_tB, rfl, rfl, rfl⟩,
    Or.inl ⟨xwn_ep, xwn_tB, _, rfl, rfl, xwn_tB, .recvEP [xwn_tb], rfl, Or.inr ⟨_, rfl⟩, rfl,
      (by simp [Endpoint.epQueue])⟩, (by show xwn_tb ≠ xwp_t1; decide)⟩

/-! ### The outcomes -/

/-- One refined outcome that keeps the hidden thread. -/
def XwnOne (m : SMonad DetExt Unit) (q : Priority) : Prop :=
  ∃ a : State DetExt, m (σXn q) = ({((), a)}, False) ∧ PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXn q).kheap xwp_t2

theorem xwn_block (q) (b : Badge) (r : CapRights) : XwnOne (receiveSignal xwn_t (.notificationCap xwn_ni b r) true) q := by
  refine ⟨_, xnw_out (xwn_waitPre q) b r (xt := xwn_tT) (x := xwn_idle) rfl rfl, ?_, ?_⟩
  · have g := (Xw2G.base (xwn_ok q)).block xwn_t xwn_tT (.blockedOnNotification xwn_ni)
      (xwn_tcbOk (xwn_lo (by decide)) _ rfl (fun y hy => by
        have e : y = (xwn_ni, Auth.receive) := hy
        rw [e]; exact xwn_lo (by decide)) (fun _ h => by cases h) rfl (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact (g.upd xwn_ni _ (xwn_ntfnOk _ _ rfl)).pas (xwn_ok q)
  · unfold xnwStep
    rw [updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwn_ni), xbl_blockStep_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwn_t)]

theorem xwn_active (q) (b : Badge) (r : CapRights) : XwnOne (receiveSignal xwn_t (.notificationCap xwn_na b r) true) q := by
  refine ⟨_, (xnx_receiveSignal_out (xwn_actPre q) b r).1, ?_⟩
  rw [← xnc_csStep_eq (σ := σXn q) (x := xwn_tT) (nt := xwn_act) (b := 5) rfl rfl rfl]
  unfold xncStep
  have o : xww_ObjL wAagSX xwn_t (.tcb (setReg xwn_tT badge_register 5)) ∧ xww_Clean (.tcb (setReg xwn_tT badge_register 5)) :=
    xwn_tcbOk (xwn_lo (by decide)) _ rfl (fun y hy => by simp [setReg, xwn_tT, tcbStToAuth] at hy) (fun _ h => by cases h) rfl
      (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨(((Xw2G.base (xwn_ok q)).upd _ _ o).upd xwn_na _ (xwn_ntfnOk _ _ rfl)).pas (xwn_ok q), ?_⟩
  rw [updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwn_na), updK_kheap,
    Function.update_of_ne (by decide : xwp_t2 ≠ xwn_t)]

theorem xwn_running {p : ObjRef} (hp : wAagSX.objAbs p = ExL.lo) (x : Tcb) (b : Badge) (hd : x.tcbDomain = xwp_loD)
    (hb : ∀ n, x.tcbBoundNotification = some n → wAagSX.objAbs n = ExL.lo) (hs : x.tcbSchedContext = none)
    (hc : xww_Clean (.tcb x)) : xww_ObjL wAagSX p (.tcb (xnkTcb x b)) ∧ xww_Clean (.tcb (xnkTcb x b)) :=
  xwn_tcbOk hp _ hd (fun y hy => by simp [xnkTcb, setReg, tcbStToAuth] at hy) hb hs
    (fun _ _ _ h => by simp [xnkTcb, setReg] at h) hc

theorem xwn_wake (q) (b : Badge) : XwnOne (sendSignal xwn_nw b) q := by
  refine ⟨_, xnk_out (xwn_wakePre q) b (x := xwn_wait) (xd := xwn_tD) rfl rfl, ?_, ?_⟩
  · unfold xnkStep
    refine (((Xw2G.base (xwn_ok q)).upd xwn_nw _ (xwn_ntfnOk _ _ rfl)).upd xwn_d _
      (xwn_running (xwn_lo (by decide)) xwn_tD b rfl (fun _ h => by cases h) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)).pas (xwn_ok q)
  · unfold xnkStep
    rw [updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwn_d), updK_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwn_nw)]

theorem xwn_boundSig (q) (b : Badge) : XwnOne (sendSignal xwn_nb b) q := by
  have h := xwn_boundPre q
  have hc := cx_cancel_ep (σ := σXn q) (t := xwn_tb) (e := xwn_ep) (x := xwn_tB) (z := .recvEP [xwn_tb]) rfl
    (Or.inr ⟨_, rfl⟩) rfl (by simp [Endpoint.epQueue])
  have k : (xbl_blockStep (updK (updK (σXn q) xwn_tb (.tcb (cx_x1 xwn_tB))) xwn_ep (.endpoint (cx_epDeq (.recvEP [xwn_tb]) xwn_tb)))
      xwn_tb (cx_x1 xwn_tB) .inactive).kheap xwn_tb = some (.tcb { cx_x1 xwn_tB with tcbState := .inactive }) := by
    rw [xbl_blockStep_kheap, Function.update_self]
  refine ⟨_, xns_out h b hc k rfl ?_ ?_, ?_, ?_⟩
  · rw [xbl_blockStep_kheap, Function.update_of_ne (by decide : xwn_nb ≠ xwn_tb), updK_kheap,
      Function.update_of_ne (by decide : xwn_nb ≠ xwn_ep), updK_kheap, Function.update_of_ne (by decide : xwn_nb ≠ xwn_tb)]
  · unfold xbl_blockStep; split_ifs <;> rfl
  · have o1 : xww_ObjL wAagSX xwn_tb (.tcb (cx_x1 xwn_tB)) ∧ xww_Clean (.tcb (cx_x1 xwn_tB)) :=
      xwn_ok q (xwn_tb, .tcb xwn_tB) (by simp [xwn_extra])
    have o2 : xww_ObjL wAagSX xwn_tb (.tcb { cx_x1 xwn_tB with tcbState := .inactive }) ∧
        xww_Clean (.tcb { cx_x1 xwn_tB with tcbState := .inactive }) :=
      xwn_tcbOk (xwn_lo (by decide)) _ rfl (fun y hy => by simp [tcbStToAuth] at hy)
        (fun n h => by cases h; exact xwn_lo (by decide)) rfl (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have g := (((Xw2G.base (xwn_ok q)).upd _ _ o1).upd xwn_ep (.endpoint (cx_epDeq (.recvEP [xwn_tb]) xwn_tb))
      ⟨trivial, trivial⟩).block xwn_tb (cx_x1 xwn_tB) .inactive o2
    exact (g.upd _ _ (xwn_running (xwn_lo (by decide)) { cx_x1 xwn_tB with tcbState := .inactive } b rfl
      (fun n h => by cases h; exact xwn_lo (by decide)) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)).pas (xwn_ok q)
  · rw [updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwn_tb), xbl_blockStep_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwn_tb), updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwn_ep),
      updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwn_tb)]

/-- Two such outcomes differ. -/
def XwnTwo (m : SMonad DetExt Unit) (q q' : Priority) : Prop :=
  ∃ a b : State DetExt, m (σXn q) = ({((), a)}, False) ∧ m (σXn q') = ({((), b)}, False) ∧
    PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b

theorem xwn_two {m : SMonad DetExt Unit} {q q' : Priority} (h : q ≠ q') (x : XwnOne m q) (y : XwnOne m q') : XwnTwo m q q' := by
  obtain ⟨a, a1, a2, a3⟩ := x
  obtain ⟨b, b1, b2, b3⟩ := y
  refine ⟨a, b, a1, b1, a2, b2, fun e => ?_⟩
  rw [e, b3, xwn_k2, xwn_k2] at a3
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at a3
  exact h (congrArg Tcb.tcbPriority a3).symm

/-- **The I5 witness.** -/
theorem xwn_gate {q q' : Priority} (h : q ≠ q') (b : Badge) (r : CapRights) :
    PolicyWfNI wAagSX ∧ xwe_Joint (σXn q) (σXn q') ∧ wAagSX.canRead xwn_t ∧ wAagSX.canRead xwn_na ∧ wAagSX.canRead xwn_tb ∧
    (wAagSX.subject, Auth.notify, wAagSX.objAbs xwn_nw) ∈ wAagSX.policy ∧
    (XnwPre wAagSX xwn_t xwn_ni (σXn q) ∧ XwnTwo (receiveSignal xwn_t (.notificationCap xwn_ni b r) true) q q') ∧
    (XnxPre xwn_t xwn_na (σXn q) ∧ XwnTwo (receiveSignal xwn_t (.notificationCap xwn_na b r) true) q q') ∧
    (XnkPre xwn_nw xwn_d [] (σXn q) ∧ XwnTwo (sendSignal xwn_nw b) q q') ∧
    (XnsPre wAagSX xwn_nb xwn_tb (σXn q) ∧ XwnTwo (sendSignal xwn_nb b) q q') := by
  refine ⟨xwp_wfNI, xwn_joint h, xwp_read (by decide), xwp_read (by decide), xwp_read (by decide), ?_,
    ⟨xwn_waitPre q, xwn_two h (xwn_block q b r) (xwn_block q' b r)⟩,
    ⟨xwn_actPre q, xwn_two h (xwn_active q b r) (xwn_active q' b r)⟩,
    ⟨xwn_wakePre q, xwn_two h (xwn_wake q b) (xwn_wake q' b)⟩,
    ⟨xwn_boundPre q, xwn_two h (xwn_boundSig q b) (xwn_boundSig q' b)⟩⟩
  show (ExL.lo, Auth.notify, wAagSX.objAbs xwn_nw) ∈ xwp_gD
  rw [xwn_lo (by decide : xwn_nw ∉ xwp_hiObjs)]; rfl

end

end Fl4Proofs.P4
