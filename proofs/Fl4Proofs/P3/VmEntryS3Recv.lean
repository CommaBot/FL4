/-
P3, x86 VM stage 3. The receive dispatcher at the shared joint state.

The projections used by `handle_recvJStG` are already available on `JAtZB`.
Use those projections to instantiate `handle_recv_refinesH` at the VM relation.
The lookup-fault leaf uses `VmEptState.handleFaultVX`. Polling a non-active
notification and receiving an active one use the shared register and
notification writes with their native footprints. The active bound-notification
endpoint case uses the same writes. The remaining [J] premise is at the selected
endpoint outside the polling and active bound-notification cases. The blocking
notification paths use `JAtZB.recvSigBlockB`, `JAtZB.recvSigBlockPreB` and
`JAtZB.maybeReturnB`.
-/
import Fl4Proofs.P3.VmHandleX
import Fl4Proofs.P3.VmHandle
import Fl4Proofs.P3.VmMidBlock
import Fl4Proofs.P3.P3JRecvCls
import Fl4Proofs.P3.ScSignalJN
import Fl4Proofs.P3.XTopJointRecvIpc
import Fl4Proofs.P3.XTopJointRecvIpcAct
import Fl4Proofs.P3.XTopJointRecvSigRet

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
  Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The nonblocking receive of a non-active notification, including its VM and EPT frame. -/
theorem VmEptState.recvSigPollVE
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification}
    (hk : σ.kheap n.bv = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (cb : Fl4Spec.Badge) (cr : Fl4Spec.CapRights) :
    notification.receive_signal st arI s a t n false ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb cr) false σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  refine WP.spec_mono (receive_signal_poll_eq (arI := arI) (a := a) hI.1 hn hk hna) ?_
  rintro r rfl
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb t ht
  have hXb := badge_wr_irel B.ip hI ht hkt 0#u64
  rw [badgeRegA_eq_regA] at hXb
  obtain ⟨B', F⟩ := B.regWrJFixed ht hkt Fl4Spec.badge_register 0#u64 hXb
  have hspec : Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb cr) false σ =
      ({((), updK σ t.bv (.tcb (setReg xt Fl4Spec.badge_register (0#u64 : U64).bv)))}, False) := by
    rw [receiveSignal_notActive hk hna]
    unfold Fl4Spec.receiveSignalBlocked Fl4Spec.doNbrecvFailedTransfer
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nd_bind_one (asUser_setRegister_eq _ _ hkt)]
    rfl
  rw [hspec, badgeRegA_eq_regA]
  exact ⟨_, Set.mem_singleton _, (J.ofNat (V' := Z.vs) B' F).anyX arI⟩

set_option maxHeartbeats 8000000 in
/-- Direct receive and bound-notification completion share the badge and notification writes, at a resumed entry
or any mid state keeping `CurInv` (the current thread keeps running). -/
theorem VmEptState.recvActiveMidVE (hAT : P0.ArchTotal arI)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv)
    (hC : CurInv σ) (hni : σ.curThread ≠ σ.idleThread) (hrun : CurRun σ)
    (hnsw : σ.schedulerAction ≠ .switchThread σ.curThread) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    {b0 : Fl4Spec.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (blocking : Bool) (cb : Fl4Spec.Badge) (cr : Fl4Spec.CapRights) :
    (notification.receive_signal st arI s a t n blocking ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb cr) blocking σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄) ∧
    (notification.complete_signal st arI s a n t ⦃ r =>
      ∃ z ∈ (Fl4Spec.completeSignal (Z := Unit) n.bv t.bv σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄) := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb t ht
  obtain ⟨xc, hkc, hscc, -⟩ := hC.tcb
  rw [hcur, hkt] at hkc
  cases hkc
  obtain ⟨ys, ms, hks⟩ := hC.sc
  have hrn : Fl4Spec.runnable xt.tcbState = true := hrun xt (by rw [hcur]; exact hkt)
  have hcb := B.canBlockInvB ht hcur hkt hC hni hrn (by rw [← hcur]; exact hnq)
    (fun v hv e => hnsw (by rw [hv, e, hcur]))
  have hx := hI.1.toN.at_ntfn hn hk
  have hst : stOf (L.mem s) n = obj.NTFN_ACTIVE := stOf_active (T := Z.T) (hact ▸ hx.obj) rfl
  have hb0 : (L.mem s (nBadgeA n)).bv = b0 := by
    have := hx.obj
    rw [hact] at this
    exact this.2.2
  have hXb := badge_wr_irel B.ip hI ht hkt (L.mem s (nBadgeA n))
  rw [badgeRegA_eq_regA] at hXb
  obtain ⟨B1, F1⟩ := B.regWrJFixed ht hkt Fl4Spec.badge_register _ hXb
  rw [hb0] at B1 F1
  have hnt : n.bv ≠ t.bv := by
    intro e
    rw [e, hkt] at hk
    cases hk
  have hk1 : (updK σ t.bv (.tcb (setReg xt Fl4Spec.badge_register b0))).kheap n.bv = some (.notification x) := by
    simp [updK, hnt, hk]
  have hI1 := B1.xtop.irelK B1.ks B1.buf
  obtain ⟨hR2, hW2, hS2⟩ := set_idle_relI B1.ip hI1.1 hn hk1 hact
  have hSch2 := hI1.2.2.1.stable hW2 hS2
  obtain ⟨Q, R, hc, hs⟩ := hSch2.lists
  obtain ⟨xt2, hkt2, -, -, hsct2, -⟩ := hs.tcb t ht
  have hkt2' : (updK (updK σ t.bv (.tcb (setReg xt Fl4Spec.badge_register b0))) n.bv
      (.notification (Fl4Spec.ntfnObjUpdate (fun _ => .idleNtfn) x))).kheap t.bv =
      some (.tcb (setReg xt Fl4Spec.badge_register b0)) := by
    simp [updK, hnt.symm]
  rw [hkt2'] at hkt2
  cases hkt2
  have hsw : optRef (L.mem (recvActS st s t n) (P1.scA t)) = some σ.curSc := hsct2.symm.trans hscc
  have h0 : L.mem (recvActS st s t n) (P1.scA t) ≠ 0#u64 := by
    intro e
    rw [e, optRef_zero] at hsw
    cases hsw
  have hcw : L.mem (recvActS st s t n) (P1.scA t) =
      Sched.nodeW st (recvActS st s t n) (L.cpu (recvActS st s t n)) layout.node.CUR_SC := by
    apply P1.eq_of_bv
    rw [Notif.optRef_ne h0] at hsw
    rw [Option.some.inj hsw]
    exact hs.curSc.trans
      (congrArg (fun q => (Sched.nodeW st (recvActS st s t n) q layout.node.CUR_SC).bv) hc.cur).symm
  have heq := spec_eq_ok (receive_signal_active_eq (arI := arI) (a := a) blocking hst h0 hcw)
  obtain ⟨⟨Q0, R0, h0'⟩, hB0, hX0, hS0, hSg0⟩ := B.blk
  have hp1 := P1.notification.receive_signal.ipc hAT s a t n blocking Q0 R0 h0' hB0 hX0 hS0 hSg0 hcb
    (B.zH.2.2.2 n hn) (B.zH.2.2.2 n hn) (by rw [epState_eq, hst, ntfn_consts.2.2]; decide)
  rw [heq, WP.spec_ok] at hp1
  simp only [WP.uncurry'_pair] at hp1
  have hxw : ∀ l, x.ntfnObj ≠ .waitingNtfn l := fun l h => by rw [hact] at h; cases h
  have F2 := B1.badgeN hk1
    (y := Fl4Spec.ntfnObjUpdate (fun _ => .idleNtfn) x)
    ⟨_, rfl, hR2, hS2, hW2, NoBlock.ntfnUpd _ _ _⟩
  obtain ⟨σ', hsp', -, B2⟩ := B1.signal_badge_post hn hk1 hxw
    (y := Fl4Spec.ntfnObjUpdate (fun _ => .idleNtfn) x) (fun l h => by cases h) rfl rfl rfl
    ⟨_, rfl, hR2, hS2, hW2, NoBlock.ntfnUpd _ _ _⟩ hp1
  obtain rfl := (congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hsp').1))
  have hspec : Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb cr) blocking σ =
      specRecvTail t.bv n.bv (updK (updK σ t.bv (.tcb (setReg xt Fl4Spec.badge_register b0))) n.bv
        (.notification (Fl4Spec.ntfnObjUpdate (fun _ => .idleNtfn) x))) := by
    rw [receiveSignal_cap hk]
    simp only [hact]
    rw [nd_bind_one (asUser_setRegister_eq _ _ hkt), nd_bind_one (setNotification_eq _ hk1)]
  have hct : σ.curSc ≠ t.bv := fun e => by rw [e, hkt] at hks; cases hks
  have hcn : σ.curSc ≠ n.bv := fun e => by rw [e, hk] at hks; cases hks
  have hVE := (J.ofNat (V' := Z.vs) B2 (B.natTrans F1 F2)).anyX arI
  constructor
  · rw [hspec, specRecvTail_cur hkt2' hscc (y := ys) (m := ms) (by simp [updK, hct, hcn, hks]), heq, WP.spec_ok]
    exact ⟨_, Set.mem_singleton _, hVE⟩
  · have ht0 : t ≠ 0#u64 := fun e => by
      obtain ⟨Q1, R1, hc1, -⟩ := B.xtop.fin.1.1.1.lists
      exact (hc1.tcbs t ht).ne0 (by rw [e]; rfl)
    rw [completeSignal_cur hkt hk hact hscc hks hct hcn hnt,
      spec_eq_ok (complete_signal_cur_eq (arI := arI) (a := a) ht0 hst h0 hcw), WP.spec_ok]
    exact ⟨_, Set.mem_singleton _, hVE⟩

/-- Direct receive and bound-notification completion at a resumed entry. -/
private theorem VmEptState.recvActiveVE (hAT : P0.ArchTotal arI)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    {b0 : Fl4Spec.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (blocking : Bool) (cb : Fl4Spec.Badge) (cr : Fl4Spec.CapRights) :
    (notification.receive_signal st arI s a t n blocking ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb cr) blocking σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄) ∧
    (notification.complete_signal st arI s a n t ⦃ r =>
      ∃ z ∈ (Fl4Spec.completeSignal (Z := Unit) n.bv t.bv σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄) :=
  J.recvActiveMidVE hAT ht hcur (J.1.1.curInv (by rw [hni.2]; intro e; cases e)) hni.1
    (J.1.1.curRun.run hni) (by rw [hni.2]; intro e; cases e) hnq hn hk hact blocking cb cr

/-- Receiving an active notification changes only the receiver's badge and the notification's state. -/
theorem VmEptState.recvSigActiveVE (hAT : P0.ArchTotal arI)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    {b0 : Fl4Spec.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (blocking : Bool) (cb : Fl4Spec.Badge) (cr : Fl4Spec.CapRights) :
    notification.receive_signal st arI s a t n blocking ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb cr) blocking σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  (J.recvActiveVE hAT ht hcur hni hnq hn hk hact blocking cb cr).1

/-- Both endpoint polling reductions produce the same zero-badge VM frame. -/
theorem VmEptState.recvIpcPollFrame {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {xt : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb xt)) {e : U64} (cb : U64) (c1 c2 c3 c4 : Bool)
    {rc : capability.Cap} {rc' : Fl4Spec.Cap}
    (hpoll : endpoint.receive_ipc st arI s a t (.Endpoint e cb c1 c2 c3 c4) false rc ⦃ r =>
      r = (L.wr s (regA t (regIdx Fl4Spec.badge_register)) 0#u64, a) ⦄)
    (b : Fl4Spec.Badge) (rights : Fl4Spec.CapRights) {reply : Option Fl4Spec.ObjRef}
    (hsp : Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) false rc' σ =
      Fl4Spec.receiveIpcBlocked false t.bv e.bv reply σ) :
    endpoint.receive_ipc st arI s a t (.Endpoint e cb c1 c2 c3 c4) false rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) false rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  refine WP.spec_mono hpoll ?_
  rintro r rfl
  have hspec : Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) false rc' σ =
      ({((), updK σ t.bv (.tcb (setReg xt Fl4Spec.badge_register (0#u64 : U64).bv)))}, False) := by
    rw [hsp]
    unfold Fl4Spec.receiveIpcBlocked Fl4Spec.doNbrecvFailedTransfer
    rw [if_neg (by simp), nd_bind_one (asUser_setRegister_eq _ _ hkt)]
    rfl
  have hXb := badge_wr_irel B.ip hI ht hkt 0#u64
  rw [badgeRegA_eq_regA] at hXb
  obtain ⟨B1, F1⟩ := B.regWrJFixed ht hkt Fl4Spec.badge_register 0#u64 hXb
  rw [hspec]
  exact ⟨_, Set.mem_singleton _, (J.ofNat (V' := Z.vs) B1 F1).anyX arI⟩

/-- Poll a non-sending endpoint with no bound notification and a null or free reply. -/
theorem VmEptState.recvIpcPollVE {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {xt : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb xt)) (hbn : xt.tcbBoundNotification = none)
    {e : U64} (he : e ∈ Z.E) {x : Fl4Spec.Endpoint} (hk : σ.kheap e.bv = some (.endpoint x))
    (hns : ∀ q, x ≠ .sendEP q) (cb : U64) (c1 c2 c3 c4 : Bool)
    {rc : capability.Cap} {rc' : Fl4Spec.Cap} {rv : U64} (hrc : ReplyArg Z.R (L.mem s) rc rc' rv)
    (b : Fl4Spec.Badge) (rights : Fl4Spec.CapRights) :
    endpoint.receive_ipc st arI s a t (.Endpoint e cb c1 c2 c3 c4) false rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) false rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  have hR := hI.1.toE
  have hx := hR.at_ep he hk
  have hxt := hR.at_tcb ht hkt
  have hbound : L.mem s (tBoundA t) = 0#u64 := optRef_none (hxt.bound.symm.trans hbn)
  have hst : stOf (L.mem s) e = 0#u64 ∨ stOf (L.mem s) e = 2#u64 := by
    cases x with
    | idleEP => exact Or.inl hx.1
    | recvEP q => exact Or.inr hx.1
    | sendEP q => exact absurd rfl (hns q)
  exact J.recvIpcPollFrame ht hkt cb c1 c2 c3 c4 (receive_ipc_poll_eq hrc hbound hst) b rights
    (receiveIpc_noSend b rights false (replyArg_spec B.ip.e hR hrc) hkt hbn hk hns)

/-- Poll a non-sending endpoint with a bound non-active notification and a null or free reply. -/
theorem VmEptState.recvIpcPollBoundVE {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {xt : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb xt))
    {n : U64} (hn : n ∈ Z.N) (hbn : xt.tcbBoundNotification = some n.bv)
    {xn : Fl4Spec.Notification} (hkn : σ.kheap n.bv = some (.notification xn))
    (hna : Fl4Spec.isActive xn = false)
    {e : U64} (he : e ∈ Z.E) {x : Fl4Spec.Endpoint} (hk : σ.kheap e.bv = some (.endpoint x))
    (hns : ∀ q, x ≠ .sendEP q) (cb : U64) (c1 c2 c3 c4 : Bool)
    {rc : capability.Cap} {rc' : Fl4Spec.Cap} {rv : U64} (hrc : ReplyArg Z.R (L.mem s) rc rc' rv)
    (b : Fl4Spec.Badge) (rights : Fl4Spec.CapRights) :
    endpoint.receive_ipc st arI s a t (.Endpoint e cb c1 c2 c3 c4) false rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) false rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  have hR := hI.1.toE
  have hx := hR.at_ep he hk
  have hxt := hR.at_tcb ht hkt
  have hst : stOf (L.mem s) e = 0#u64 ∨ stOf (L.mem s) e = 2#u64 := by
    cases x with
    | idleEP => exact Or.inl hx.1
    | recvEP q => exact Or.inr hx.1
    | sendEP q => exact absurd rfl (hns q)
  have hb1 : optRef (L.mem s (tBoundA t)) = some n.bv := hxt.bound.symm.trans hbn
  have hbz : L.mem s (tBoundA t) ≠ 0#u64 := fun e => by rw [e, optRef_zero] at hb1; cases hb1
  have hbound : L.mem s (tBoundA t) = n := by
    rw [Notif.optRef_ne hbz] at hb1; exact P1.eq_of_bv (Option.some.inj hb1)
  have hxn := hI.1.toN.at_ntfn hn hkn
  have hstN : stOf (L.mem s) n ≠ obj.NTFN_ACTIVE := by
    have ho := hxn.obj
    cases hxo : xn.ntfnObj with
    | activeNtfn b0 => simp [Fl4Spec.isActive, hxo] at hna
    | idleNtfn => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
    | waitingNtfn q => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
  exact J.recvIpcPollFrame ht hkt cb c1 c2 c3 c4
    (receive_ipc_pollN_pre hrc hbound (by rw [← hbound]; exact hbz) hstN (receive_ipc_poll_cont hst)) b rights
    (receiveIpc_boundNA b rights false (replyArg_spec B.ip.e hR hrc) hkt hbn hk hns hkn hna (fun h => by cases h))

theorem JAtZB.recvReplyArg {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {rc : capability.Cap} {rc' : Fl4Spec.Cap}
    (hrc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hrr : rc = .Null ∨ ∃ q g', rc = .Reply q g' ∧ L.mem s (rTcbA q) = 0#u64) :
    ∃ rv, ReplyArg Z.R (L.mem s) rc rc' rv := by
  rcases hrc with ⟨rfl, rfl⟩ | ⟨hcr, q, g', rfl, xr, hkr⟩
  · exact ⟨0#u64, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · have hrc' : rc' = absCap (.Reply q g') := hcr.abs
    subst hrc'
    obtain ⟨r, hr, h⟩ := J.obj.reply _ xr hkr
    rw [Sched.bv_inj h] at hr
    have h0 : L.mem s (rTcbA q) = 0#u64 := by
      rcases hrr with h | ⟨q', g'', h, h0⟩
      · cases h
      · cases h; exact h0
    exact ⟨q, Or.inr ⟨g', _, rfl, rfl, hr, h0⟩⟩

/-- Resolve the endpoint polling case from the selected endpoint and reply. -/
theorem VmEptState.recvIpcPollCaseVE
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (ht : ct ∈ Z.T) (blocking : Bool)
    (p b : U64) (sd g gr : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap)
    (hEp : ∃ x, σ.kheap p.bv = some (.endpoint x))
    (hRc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hPoll : RecvIpcPollCase (L := L) ct blocking s σ p rc) :
    endpoint.receive_ipc st arI s a ct (.Endpoint p b sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  obtain ⟨xe, hke⟩ := hEp
  obtain ⟨e, he, h⟩ := B.obj.ep _ xe hke
  rw [Sched.bv_inj h] at he
  obtain ⟨rfl, hbn, hns, hrr⟩ := hPoll
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb ct ht
  obtain ⟨rv, hra⟩ := B.recvReplyArg hRc hrr
  rcases hbn xt hkt with hb | ⟨n0, xn, hb, hkn, hna⟩
  · exact J.recvIpcPollVE ht hkt hb he hke (hns xe hke) b sd true g gr hra b.bv (rightsOf sd true g gr)
  · obtain ⟨n, hn, rfl⟩ := B.obj.ntfn _ xn hkn
    exact J.recvIpcPollBoundVE ht hkt hn hb hkn hna he hke (hns xe hke) b sd true g gr hra b.bv
      (rightsOf sd true g gr)

/-- Resolve an endpoint receive that completes its active bound notification, with a null or free reply. -/
theorem VmEptState.recvIpcActCaseVE (hAT : P0.ArchTotal arI)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (blocking : Bool)
    (p b : U64) (sd g gr : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap)
    (hEp : ∃ x, σ.kheap p.bv = some (.endpoint x))
    (hRc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hAct : RecvIpcActCase (L := L) ct s σ rc) :
    endpoint.receive_ipc st arI s a ct (.Endpoint p b sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xe, hke⟩ := hEp
  obtain ⟨⟨xt, np, xn, badge, hkt, hbn, hkn, hactive⟩, hrr⟩ := hAct
  obtain ⟨n, hn, rfl⟩ := B.obj.ntfn _ xn hkn
  obtain ⟨rv, hra⟩ := B.recvReplyArg hRc hrr
  have hxt := hI.1.toE.at_tcb ht hkt
  have hb : optRef (L.mem s (tBoundA ct)) = some n.bv := hxt.bound.symm.trans hbn
  have hb0 : L.mem s (tBoundA ct) ≠ 0#u64 := fun e => by rw [e, optRef_zero] at hb; cases hb
  have hbound : L.mem s (tBoundA ct) = n := by
    rw [Notif.optRef_ne hb0] at hb
    exact P1.eq_of_bv (Option.some.inj hb)
  have hst : stOf (L.mem s) n = obj.NTFN_ACTIVE :=
    stOf_active (T := Z.T) (hactive ▸ (hI.1.toN.at_ntfn hn hkn).obj) rfl
  let rights := rightsOf sd true g gr
  rw [show absCap (.Endpoint p b sd true g gr) = .endpointCap p.bv b.bv rights from rfl,
    receiveIpc_active b.bv rights blocking (replyArg_spec B.ip.e hI.1.toE hra) hkt hbn hke hkn hactive]
  exact receive_ipc_preA s a ct p b sd true g gr blocking rc rc' rv hra hbound
    (by rw [← hbound]; exact hb0) hst (J.recvActiveVE hAT ht hcur hni hnq hn hkn hactive blocking b.bv rights).2

/-- The [J] post at the selected endpoint and checked reply cap outside the proven endpoint cases. -/
def RecvEndpointVE (ar : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop)
    (th : TypedHeap) (s : S) (a : A) (σ : Fl4Spec.State Unit) (ct : U64) (blocking : Bool) : Prop :=
  ∀ p b sd g gr rc rc', (∃ x, σ.kheap p.bv = some (.endpoint x)) →
    ((rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x))) →
    JHeld (L := L) th s (.Endpoint p b sd true g gr) →
    (∀ q g', rc = .Reply q g' → JHeld (L := L) th s rc) →
    ¬ RecvIpcPollCase (L := L) ct blocking s σ p rc →
    ¬ RecvIpcActCase (L := L) ct s σ rc →
    endpoint.receive_ipc st ar s a ct (.Endpoint p b sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) ar AR r.1 r.2 z.2 ⦄

set_option maxHeartbeats 4000000 in
/-- Receive from a non-active notification and return its scheduling context. -/
theorem VmEptState.recvSigReturnVE
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (hsc : x.ntfnSc = some σ.curSc)
    (hcov : (∀ k, Z.th n = some k → Covered (L.mem s) Z.G n.val (n.val + max (objSize k) 1)) ∧
      (∀ k, H n = some k → Covered (L.mem s) Z.G n.val (n.val + 2 ^ k.bits)))
    (cb : Fl4Spec.Badge) (rt : Fl4Spec.CapRights) :
    notification.receive_signal st arI s a t n true ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb rt) true σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb t ht
  have hC := B.curInv (by rw [hni.2]; intro e; cases e)
  obtain ⟨xc, hkc, hscc, -⟩ := hC.tcb
  rw [hcur, hkt] at hkc
  cases hkc
  obtain ⟨i, hiC, hib⟩ := B.nsc n hn x σ.curSc hk hsc
  have hx := hI.1.toN.at_ntfn hn hk
  have hst : stOf (L.mem s) n = obj.NTFN_IDLE ∨ stOf (L.mem s) n = obj.NTFN_WAITING := by
    have h := hx.obj
    cases he : x.ntfnObj with
    | idleNtfn => exact Or.inl (stOf_idle (T := Z.T) (he ▸ h) rfl)
    | waitingNtfn q => exact Or.inr (stOf_waiting (T := Z.T) (he ▸ h) rfl)
    | activeNtfn b => exact absurd he (hna b)
  refine receive_signal_split hst (B.recvSigBlockPreB hkt ht hcur hni hnq hn hk hna hcov cb rt) ?_
  rintro s4 ⟨σ3, hspec, hnrw, hkt3, ⟨q, hkn3⟩, hact3, -, hid3, B3, F3⟩
  refine WP.spec_mono (B3.maybeReturnB ht hn hiC hkt3 hkn3 (by rw [hib]; exact hscc) (by rw [hib]; exact hsc)
    (by rfl) hnrw (fun u hu => by rw [hact3] at hu; cases hu) (by rw [hid3, ← hcur]; exact hni.1)) ?_
  rintro s5 ⟨σ5, he5, Ac', Lst', B5, F5⟩
  exact ⟨((), σ5), by rw [hspec, he5]; exact Set.mem_singleton _,
    (J.ofNat (V' := Z.vs) B5 (B.natTrans F3 ⟨F5.ss, F5.fw, F5.fk⟩)).anyX arI⟩

set_option maxHeartbeats 4000000 in
/-- Resolve both capability lookups, the bound-TCB read, the fault route, every
notification branch, and the active or polling endpoint cases from the VM state.
The remaining [J] input is `RecvEndpointVE`. -/
theorem VmEptState.handleRecvV
    (hAT : P0.ArchTotal arI)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (blocking canReply : Bool)
    (hIpc : RecvEndpointVE (L := L) arI AR Z.th s a σ ct blocking) :
    syscall.handle_recv st arI s a blocking canReply ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) blocking canReply σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  obtain ⟨hcur, -⟩ := B.curEq hct
  obtain ⟨htcb, xs, hks⟩ := B.xtop.curTcb hcur
  have hctT : ct ∈ Z.T := TopSR.cur_mem B.xtop.fin.1 hcur.symm
  have hI := B.xtop.irelK B.ks B.buf
  have hxs := hI.1.toE.at_tcb hctT hks
  have hR := B.xtop.rel.2.1.1
  have hV := B.xtop.rel.2.1.2.1
  refine handle_recv_refinesH (VEAnyX (L := L) arI AR) (JHeld (L := L) Z.th s) s a σ
    blocking canReply ct hct hcur hks
    (by rw [← regIdx_cap]; exact hxs.regs _)
    (by rw [← regIdx_reply]; exact hxs.regs _)
    (fun cptr => lookup_cap_refines Z.th s σ hR hV ct htcb cptr)
    (fun cptr => WP.spec_mono (lookup_cap_held Z.th s σ hR hV ct htcb cptr) fun r hr c hc => ⟨?_, hr c hc⟩)
    ⟨?_, ?_, recv_bound_leaf hI.1 B.obj, ?_⟩
  · obtain ⟨y, hy, hcv⟩ := hr c hc
    obtain ⟨Tr, Cq, hJ⟩ := B.jpl
    cases c with
    | Endpoint p b x1 x2 x3 x4 =>
      obtain ⟨xe, hke, -⟩ := hI.1.ep p (B.hset.1 p ((hJ.typed _ hy).1 p b x1 x2 x3 x4 hcv))
      exact ⟨xe, hke⟩
    | Reply p g =>
      obtain ⟨xr, hkr, -⟩ := hI.1.reply p (B.hset.2.2 p ((hJ.typed _ hy).2.2 p g hcv))
      exact ⟨xr, hkr⟩
    | Notification p b w r =>
      obtain ⟨xn, hkn, -⟩ := hI.1.ntfn p (B.capN ⟨y, b, w, r, hy, hcv⟩).1
      exact ⟨xn, hkn⟩
    | _ => trivial
  · intro p b sd g gr rc rc' hEp hRc hHeld hReply
    by_cases hPoll : RecvIpcPollCase (L := L) ct blocking s σ p rc
    · exact J.recvIpcPollCaseVE hctT blocking p b sd g gr rc rc' hEp hRc hPoll
    · by_cases hAct : RecvIpcActCase (L := L) ct s σ rc
      · exact J.recvIpcActCaseVE hAT hni hnq hctT hcur blocking p b sd g gr rc rc' hEp hRc hAct
      · exact hIpc p b sd g gr rc rc' hEp hRc hHeld hReply hPoll hAct
  · rintro p b w rd ac hcr ⟨x, hk⟩ hh
    obtain ⟨n, hn, h⟩ := B.obj.ntfn _ x hk
    rw [Sched.bv_inj h] at hn
    by_cases hs : ∃ badge, x.ntfnObj = .activeNtfn badge
    · obtain ⟨badge, hactive⟩ := hs
      rw [hcr.abs]
      exact J.recvSigActiveVE hAT hctT hcur hni hnq hn hk hactive blocking b.bv (rightsOf w rd false false)
    have hna : ∀ badge, x.ntfnObj ≠ .activeNtfn badge := fun badge h => hs ⟨badge, h⟩
    cases blocking
    · rw [hcr.abs]
      exact J.recvSigPollVE hctT hn hk hna b.bv (rightsOf w rd false false)
    · obtain ⟨y, hy, hcv⟩ := hh
      have hHn : H p = some .ntfn := B.zH.2.2.2 p hn
      have hfit := B.kern.heap.fits p _ hHn
      simp only [P1.HKind.bits] at hfit
      have hcov := B.cover_cap (P1.WritesIn.refl s _) hy (by rw [capAt_capV, hcv]) (fun h => by cases h)
        (ok_inj (phys_eq _).symm) rfl (range_ntfn p b w rd hfit) fun k hk' => by
          rw [hHn] at hk'; cases hk'
          exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩
      rw [hcr.abs]
      by_cases hsc : x.ntfnSc = some σ.curSc
      · exact J.recvSigReturnVE hctT hcur hni hnq hn hk hna hsc hcov b.bv (rightsOf w rd false false)
      exact WP.spec_mono (B.recvSigBlockB hAT hctT hcur hni hnq hn hk hna hsc hcov b.bv (rightsOf w rd false false))
        fun _ ⟨z, hz, B', F⟩ => ⟨z, hz, (J.ofNat (V' := Z.vs) B' F).anyX arI⟩
  · intro cptr lf lf' h
    exact WP.spec_mono (J.handleFaultVX arI hAT hni hct hnq hvfh (f := .Cap cptr true lf)
      (f' := .capFault (Fl4Spec.ofBl (Fl4Spec.toBl cptr.bv)) true lf')
      ⟨cptr, true, lf, lf', rfl, by rw [ofBl_toBl64], h⟩)
      fun _ ⟨z, hz, _, hJ⟩ => ⟨z, hz, hJ⟩

end
end Fl4Proofs.P3
