/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I5: Signal to a bound thread that is blocked on a receive** (l4v
`send_signal_reads_respects`, bound branch): `xns_sendSignal_bound_rr`. The bound thread `t`'s IPC is cancelled (`cancelIpc_rr`),
it is set Running and receives the badge. **[S]** (scope): neither `t` nor the notification has a scheduling context, so the
donation and scheduler tail does nothing (X-C3). `t` is readable, not the current thread, and is a parameter of the
precondition. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfNtfnWakeX
import Fl4Proofs.P4.ConfIpcCancelX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The idle notification `n` is bound to `t`, which is blocked on a receive (with or without a Reply object). -/
structure XnsPre (aag : PASX L) (n t : ObjRef) (σ : State DetExt) : Prop where
  ntfn : ∃ x, σ.kheap n = some (.notification x) ∧ x.ntfnObj = .idleNtfn ∧ x.ntfnBoundTcb = some t ∧ x.ntfnSc = none
  thread : ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = none ∧ receiveBlocked x.tcbState = true
  blocked : (∃ e x d, σ.kheap t = some (.tcb x) ∧ x.tcbState = .blockedOnReceive e none d ∧ CxEpPre t e σ) ∨
    (∃ e r, PasRefined aag σ ∧ CxRcvPre t e r σ)
  cur : t ≠ σ.curThread

theorem XnsPre.cx {aag : PASX L} {n t : ObjRef} {σ : State DetExt} (h : XnsPre aag n t σ) : CxPre aag t σ := by
  rcases h.blocked with ⟨e, -, -, -, -, h⟩ | ⟨e, r, hp, h⟩
  · exact Or.inr (Or.inl ⟨e, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, r, hp, h⟩))

/-- What `cancel_ipc` of the blocked receiver leaves behind. -/
theorem xns_cancel_run {aag : PASX L} {n t : ObjRef} {σ : State DetExt} (h : XnsPre aag n t σ) :
    ∃ σ1 x1, cancelIpc (Z := DetExt) t σ = ({((), σ1)}, False) ∧ σ1.kheap t = some (.tcb x1) ∧ x1.tcbSchedContext = none ∧
      σ1.kheap n = σ.kheap n ∧ σ1.curThread = σ.curThread := by
  obtain ⟨nx, hkn, -⟩ := h.ntfn
  obtain ⟨x, hk, hsc, -⟩ := h.thread
  have nt : n ≠ t := fun e => by rw [e, hk] at hkn; cases hkn
  have bcur : ∀ (u : State DetExt) (p : ObjRef) (y : Tcb) (ts : ThreadState), (xbl_blockStep u p y ts).curThread = u.curThread :=
    fun u p y ts => by unfold xbl_blockStep; split_ifs <;> rfl
  rcases h.blocked with ⟨e, x', d, hk', hs, x'', z, hk'', hs', hke, hq⟩ | ⟨e, r, -, x', z, xr, d, hk', hs, hke, hq, hkr, hback⟩
  · obtain rfl : x = x' := by rw [hk] at hk'; simpa using hk'
    have ne : n ≠ e := fun c => by rw [c, hke] at hkn; cases hkn
    refine ⟨_, { cx_x1 x with tcbState := .inactive }, cx_cancel_ep hk (Or.inr ⟨d, hs⟩) hke hq,
      by rw [xbl_blockStep_kheap, Function.update_self], hsc, ?_, ?_⟩
    · rw [xbl_blockStep_kheap, Function.update_of_ne nt, updK_kheap, Function.update_of_ne ne, updK_kheap,
        Function.update_of_ne nt]
    · rw [bcur]; rfl
  · obtain rfl : x = x' := by rw [hk] at hk'; simpa using hk'
    have ne : n ≠ e := fun c => by rw [c, hke] at hkn; cases hkn
    have nr : n ≠ r := fun c => by rw [c, hkr] at hkn; cases hkn
    refine ⟨_, { cx_x1 x with tcbState := .inactive }, cx_cancel_rcv hk hs hke hq hkr hback,
      by rw [xbl_blockStep_kheap, Function.update_self], hsc, ?_, ?_⟩
    · rw [xbl_blockStep_kheap, Function.update_of_ne nt, xbl_blockStep_kheap, Function.update_of_ne nt, updK_kheap,
        Function.update_of_ne nr, updK_kheap, Function.update_of_ne ne, updK_kheap, Function.update_of_ne nt]
    · rw [bcur, bcur]; rfl

theorem xns_out {aag : PASX L} {n t : ObjRef} {σ σ1 : State DetExt} (h : XnsPre aag n t σ) (b : Badge) {x1 : Tcb}
    (hc : cancelIpc (Z := DetExt) t σ = ({((), σ1)}, False)) (hk1 : σ1.kheap t = some (.tcb x1)) (hsc : x1.tcbSchedContext = none)
    (hn1 : σ1.kheap n = σ.kheap n) (hcur : σ1.curThread = σ.curThread) :
    sendSignal (Z := DetExt) n b σ = ({((), updK σ1 t (.tcb (xnkTcb x1 b)))}, False) := by
  obtain ⟨nx, hkn, hidle, hbt, hns⟩ := h.ntfn
  obtain ⟨x, hk, -, hrb⟩ := h.thread
  have nt : n ≠ t := fun e => by rw [e, hk] at hkn; cases hkn
  have run : setThreadState (Z := DetExt) t .running σ1 = ({((), updK σ1 t (.tcb { x1 with tcbState := .running }))}, False) := by
    rw [xsp_sts_unsched_eq hk1 hsc]
    unfold xbl_blockStep
    rw [if_neg (fun c => h.cur (c.1.trans hcur))]
  have k2 : (updK σ1 t (.tcb { x1 with tcbState := .running })).kheap t = some (.tcb { x1 with tcbState := .running }) := by
    rw [updK_kheap, Function.update_self]
  have reg : asUser (Z := DetExt) t (setRegister badge_register b) (updK σ1 t (.tcb { x1 with tcbState := .running })) =
      ({((), updK σ1 t (.tcb (xnkTcb x1 b)))}, False) := by
    rw [asUser_setRegister_eq _ _ k2]
    unfold xnkTcb updK
    simp only [Function.update_idem]
  have k3 : (updK σ1 t (.tcb (xnkTcb x1 b))).kheap t = some (.tcb (xnkTcb x1 b)) := by rw [updK_kheap, Function.update_self]
  have n3 : (updK σ1 t (.tcb (xnkTcb x1 b))).kheap n = some (.notification nx) := by
    rw [updK_kheap, Function.update_of_ne nt, hn1]; exact hkn
  obtain ⟨md, sw, g⟩ := xnk_tail_eq (x := nx) (xd := xnkTcb x1 b) n3 k3 hsc hns nt
  unfold sendSignal
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hkn)]
  obtain ⟨o, bt, sc⟩ := nx
  simp only at hidle hbt
  subst hidle hbt
  show (getThreadState t >>= _) σ = _
  rw [nd_bind_one (getThreadState_eq hk)]
  simp only [hrb, ↓reduceIte]
  rw [nd_bind_one hc, nd_bind_one run, nd_bind_one reg, nd_bind_one md, nd_gets_bind]
  have w : (NonDet.when (schedulable t (updK σ1 t (.tcb (xnkTcb x1 b))) = true) (possibleSwitchTo (Z := DetExt) t))
      (updK σ1 t (.tcb (xnkTcb x1 b))) = ({((), updK σ1 t (.tcb (xnkTcb x1 b)))}, False) := by
    unfold NonDet.when
    split_ifs
    · exact sw
    · rfl
  rw [nd_bind_one w, nd_bind_one g]
  rfl

/-- **A Signal to a bound, receive-blocked thread without a scheduling context respects reads.** -/
theorem xns_sendSignal_bound_rr (aag : PASX L) (l : L) (n t : ObjRef) (b : Badge) (hsub : aag.canRead t) :
    ReadsRespectsX aag l (XnsPre aag n t) (sendSignal n b : SMonad DetExt Unit) := by
  intro s s' hI hA hs ht x hx y hy
  obtain ⟨u, xu, cu, ku, scu, nu, curu⟩ := xns_cancel_run hs
  obtain ⟨v, xv, cv, kv, scv, nv, curv⟩ := xns_cancel_run ht
  rw [xns_out hs b cu ku scu nu curu] at hx
  rw [xns_out ht b cv kv scv nv curv] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  refine ⟨rfl, ?_⟩
  have m1 : ((), u) ∈ ((cancelIpc t : SMonad DetExt Unit) s).1 := by rw [cu]; rfl
  have m2 : ((), v) ∈ ((cancelIpc t : SMonad DetExt Unit) s').1 := by rw [cv]; rfl
  have w := (cancelIpc_rr aag l t hsub s s' hI hA hs.cx ht.cx _ m1 _ m2).2
  obtain rfl : xu = xv := xix_tcb_eq w.1 w.2 (Or.inl hsub) ku kv
  exact xbl_write2 w.1 w.2 t (a := .tcb (xnkTcb xu b)) (b := .tcb (xnkTcb xu b)) trivial trivial fun _ => rfl

end

end Fl4Proofs.P4
