/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 Wave 2: the receive witness**: `Wait` on a receive cap to an idle endpoint while the
caller's bound notification is active, so `receiveIpc` completes the signal (`RecvArmX.complete`: the caller has a scheduling context),
through `callKernel_event_rr2`. The worlds are `ConfWitSyscallX1`'s with three objects written. `Recv` (which also looks up a Reply cap)
is not witnessed. No premises beyond [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitTop2CloseX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xwtop2_e : ObjRef := 0xA07000#64
def xwtop2_rcap : Cap := .endpointCap xwtop2_e 0 {AllowRecv}
def xwtop2_rcs : CnodeContents := fun ix => if ix.length = 1 then some (if ix = [false] then xwtop2_rcap else .nullCap) else none
def xwtop2_na : Notification := ntfnObjUpdate (fun _ => .activeNtfn 5) (xww_ntfn xwp_t1)
def xwtop2_ni : Notification := ntfnObjUpdate (fun _ => .idleNtfn) xwtop2_na
def xwtop2_x : Tcb := setReg xwsy_tcb badge_register 5
def xwtop2_st (b : Bool) : State DetExt :=
  updK (updK (updK (xwsy_st b) xws_cn (.cnode 1 xwtop2_rcs)) xwtop2_e (.endpoint .idleEP)) xwp_n1 (.notification xwtop2_na)
def xwtop2_r0 (b : Bool) : State DetExt := tsF (xwtop2_st b)
def xwtop2_rfin (b : Bool) : State DetExt := updK (updK (xwtop2_r0 b) xwp_t1 (.tcb xwtop2_x)) xwp_n1 (.notification xwtop2_ni)

theorem xwtop2_ne : xwp_t1 ≠ xws_cn ∧ xwp_t1 ≠ xwtop2_e ∧ xwp_t1 ≠ xwp_n1 ∧ xwp_s1 ≠ xws_cn ∧ xwp_s1 ≠ xwtop2_e ∧ xwp_s1 ≠ xwp_n1 ∧
    xws_cn ≠ xwtop2_e ∧ xws_cn ≠ xwp_n1 ∧ xwtop2_e ≠ xwp_n1 ∧ xwp_t2 ≠ xws_cn ∧ xwp_t2 ≠ xwtop2_e ∧ xwp_t2 ≠ xwp_n1 ∧
    xwp_t2 ≠ xwp_t1 ∧ xwp_n1 ≠ xwp_t1 := by decide

theorem xwtop2_upd (s : State DetExt) (p : ObjRef) (o : KernelObject) (q : ObjRef) :
    (updK s p o).kheap q = if q = p then some o else s.kheap q := by
  show Function.update s.kheap p (some o) q = _
  rw [Function.update_apply]
theorem xwtop2_at {p : ObjRef} (h1 : p ≠ xws_cn) (h2 : p ≠ xwtop2_e) (h3 : p ≠ xwp_n1) (b : Bool) :
    (xwtop2_st b).kheap p = (xwsy_st b).kheap p := by
  unfold xwtop2_st
  rw [xwtop2_upd, if_neg h3, xwtop2_upd, if_neg h2, xwtop2_upd, if_neg h1]
theorem xwtop2_rk1 (b : Bool) : (xwtop2_r0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) :=
  (xwtop2_at xwtop2_ne.1 xwtop2_ne.2.1 xwtop2_ne.2.2.1 b).trans (xwsy_k1 b)
theorem xwtop2_rks (b : Bool) : (xwtop2_r0 b).kheap xwp_s1 = some (.schedContext xwsy_sc 0) :=
  (xwtop2_at xwtop2_ne.2.2.2.1 xwtop2_ne.2.2.2.2.1 xwtop2_ne.2.2.2.2.2.1 b).trans (xwsy_ks b)
theorem xwtop2_rkn (b : Bool) : (xwtop2_r0 b).kheap xwp_n1 = some (.notification xwtop2_na) := by
  show (xwtop2_st b).kheap xwp_n1 = _
  unfold xwtop2_st
  rw [xwtop2_upd, if_pos rfl]
theorem xwtop2_rke (b : Bool) : (xwtop2_r0 b).kheap xwtop2_e = some (.endpoint .idleEP) := by
  show (xwtop2_st b).kheap xwtop2_e = _
  unfold xwtop2_st
  rw [xwtop2_upd, if_neg xwtop2_ne.2.2.2.2.2.2.2.2.1, xwtop2_upd, if_pos rfl]
theorem xwtop2_rkc (b : Bool) : (xwtop2_r0 b).kheap xws_cn = some (.cnode 1 xwtop2_rcs) := by
  show (xwtop2_st b).kheap xws_cn = _
  unfold xwtop2_st
  rw [xwtop2_upd, if_neg xwtop2_ne.2.2.2.2.2.2.2.1, xwtop2_upd, if_neg xwtop2_ne.2.2.2.2.2.2.1, xwtop2_upd, if_pos rfl]

theorem xwtop2_nOk (o : Ntfn) (h : o = .idleNtfn ∨ o = .activeNtfn 5) :
    xws_Ok xwp_n1 (.notification (ntfnObjUpdate (fun _ => o) (xww_ntfn xwp_t1))) := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  refine ⟨?_, fun i c e => (by cases e)⟩
  rcases h with rfl | rfl <;> simp [xww_ObjL, ntfnObjUpdate, xww_ntfn, defaultNotification, a1, a3]

theorem xwtop2_stOk (b : Bool) : ∀ p ko, (xwtop2_st b).kheap p = some ko → xws_Ok p ko := by
  have a4 : wAagSX.objAbs xws_cn = ExL.lo := xwp_lo (by decide)
  have a5 : wAagSX.objAbs xwtop2_e = ExL.lo := xwp_lo (by decide)
  have c : xws_Ok xws_cn (.cnode 1 xwtop2_rcs) := by
    refine ⟨trivial, fun i c e => ?_⟩
    have : c = xwtop2_rcap ∨ c = .nullCap := by
      simp only [capOf, xwtop2_rcs] at e
      split_ifs at e <;> simp_all
    rcases this with rfl | rfl
    · constructor <;> simp [xwtop2_rcap, objRefsAc, objRefs, untypedRange, capIrqsControlled, a4, a5]
    · exact xws_null _
  have ep : xws_Ok xwtop2_e (.endpoint .idleEP) := ⟨by simp [xww_ObjL], fun i c e => (by cases e)⟩
  exact xwsy_okUpd (σ := updK (updK (xwsy_st b) xws_cn (.cnode 1 xwtop2_rcs)) xwtop2_e (.endpoint .idleEP))
    (xwsy_okUpd (σ := updK (xwsy_st b) xws_cn (.cnode 1 xwtop2_rcs))
      (xwsy_okUpd (σ := xwsy_st b) (fun _ _ h => xwsy_ok b h) c) ep) (xwtop2_nOk _ (Or.inr rfl))

theorem xwtop2_pairW {s t : State DetExt} (h : ReadsEquivX wAagSX s t ∧ AffectsEquivX wAagSX ExL.lo s t) (p : ObjRef) (ko : KernelObject)
    (na : NonArchObj ko) : ReadsEquivX wAagSX (updK s p ko) (updK t p ko) ∧ AffectsEquivX wAagSX ExL.lo (updK s p ko) (updK t p ko) :=
  ⟨xcb_reads_write h.1 (p := p) (ko := ko) (ko' := ko) na na (fun _ => rfl),
    xcb_affects_write h.2 (p := p) (ko := ko) (ko' := ko) na na (fun _ => rfl)⟩

theorem xwtop2_stE : ReadsEquivX wAagSX (xwtop2_st false) (xwtop2_st true) ∧
    AffectsEquivX wAagSX ExL.lo (xwtop2_st false) (xwtop2_st true) :=
  xwtop2_pairW (xwtop2_pairW (xwtop2_pairW ⟨xwsy_reads, xwsy_affects⟩ xws_cn (.cnode 1 xwtop2_rcs) trivial)
    xwtop2_e (.endpoint .idleEP) trivial) xwp_n1 (.notification xwtop2_na) trivial

theorem xwtop2_suff (b : Bool) : readScRefillSufficient (xwtop2_r0 b).curSc (xwtop2_r0 b).consumedTime (xwtop2_r0 b) = some true := by
  have e : (xwtop2_r0 b).curSc = xwp_s1 := rfl
  have c : (xwtop2_r0 b).consumedTime = 0 := (xwsy_ts b).1
  have m : MIN_BUDGET ≤ refillCapacity 0 { rTime := 0, rAmount := -1 } := by
    have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
      rw [if_neg (by bv_omega)]; bv_omega
    exact h MIN_BUDGET
  rw [e, c]
  have r : xwsy_sc.scRefills = [{ rTime := 0, rAmount := -1 }] := rfl
  unfold readScRefillSufficient readRefillHead readSchedContext readObject
  simp [bind, ReaderT.bind, xwtop2_rks b, r, refillSufficient, refillHd, m, Lookup.oreturn, Lookup.ofail, Lookup.oassert]
  exact m
theorem xwtop2_nexp (b : Bool) : isCurDomainExpired (xwtop2_r0 b) = false := xwsy_nexp b

theorem xwtop2_look (b : Bool) : (lookupCap xwp_t1 xwsy_cref : LFMonad DetExt Cap) (xwtop2_r0 b)
    = ({(Except.ok xwtop2_rcap, xwtop2_r0 b)}, False) := by
  have ht : getTcb xwp_t1 (xwtop2_r0 b) = some xwsy_tcb := by unfold getTcb readObject; rw [xwtop2_rk1]
  have cr : xwsy_cref = false :: List.replicate 63 false := by decide
  have wf : wellFormedCnodeN 1 xwtop2_rcs := by
    ext x
    simp only [dom, xwtop2_rcs, Set.mem_setOf_eq]
    split_ifs <;> simp_all
  have gc : (getCap (xws_cn, [false]) : SMonad DetExt Cap) (xwtop2_r0 b) = ({(xwtop2_rcap, xwtop2_r0 b)}, False) := by
    unfold getCap
    dsimp only
    rw [nd_bind_one (getObject_eq (xwtop2_rkc b))]
    dsimp only
    rw [nd_bind_one (show (NonDet.assert (wellFormedCnodeN 1 xwtop2_rcs) : SMonad DetExt Unit) (xwtop2_r0 b)
      = ({((), xwtop2_r0 b)}, False) by unfold NonDet.assert; simp [wf])]
    rw [nd_pure_bind']; rfl
  have slot : (lookupSlotForThread xwp_t1 xwsy_cref : LFMonad DetExt (CslotPtr × CapRef)) (xwtop2_r0 b)
      = ({(Except.ok ((xws_cn, [false]), List.replicate 63 false), xwtop2_r0 b)}, False) := by
    unfold lookupSlotForThread
    rw [hiOkEX (a := xwsy_tcb) (s' := xwtop2_r0 b) (hiLiftX (by
      show (NonDet.assertOpt (getTcb xwp_t1 (xwtop2_r0 b)) : SMonad DetExt Tcb) (xwtop2_r0 b) = _
      rw [ht]; rfl))]
    show (resolveAddressBits (.cnodeCap xws_cn 1 [], xwsy_cref) : LFMonad DetExt (CslotPtr × CapRef)) (xwtop2_r0 b) = _
    rw [cr]
    unfold resolveAddressBits resolveAddressBits'
    simp [NonDetE.whenE, NonDetE.returnOk, List.replicate]
    rw [hiOkEX (hiLiftX gc), if_neg (show ¬ isCnodeCap xwtop2_rcap = true by decide)]
    rfl
  unfold lookupCap
  rw [hiOkEX slot]
  exact hiLiftX gc

/-- A thread with a scheduling context takes none from the notification. -/
theorem xwtop2_donate {σ : State DetExt} (hk : σ.kheap xwp_t1 = some (.tcb xwtop2_x)) (n : ObjRef) :
    (maybeDonateSc xwp_t1 n : SMonad DetExt Unit) σ = ({((), σ)}, False) := by
  unfold maybeDonateSc
  rw [nd_bind_one (show (getTcbObjRef Tcb.tcbSchedContext xwp_t1 : SMonad DetExt (Option ObjRef)) σ = ({(some xwp_s1, σ)}, False)
    from threadGet_eq _ hk)]
  unfold NonDet.when
  rw [if_neg (show ¬ (some xwp_s1 : Option ObjRef) = none by simp)]
  rfl

theorem xwtop2_cpl (b : Bool) : Xtop2Complete wAagSX xwp_t1 xwtop2_e xwp_n1 (xwtop2_r0 b) := by
  refine ⟨⟨_, xwtop2_rk1 b, rfl⟩, ⟨_, xwtop2_rke b⟩, fun l => ⟨⟨_, xwtop2_rk1 b⟩, ⟨_, 5, xwtop2_rkn b, rfl⟩, fun x nt badge hx hn ha => ?_⟩⟩
  have ex : x = xwsy_tcb := KernelObject.tcb.inj (Option.some.inj (hx.symm.trans (xwtop2_rk1 b)))
  have en : nt = xwtop2_na := KernelObject.notification.inj (Option.some.inj (hn.symm.trans (xwtop2_rkn b)))
  subst ex en
  have eb : badge = 5 := (Ntfn.activeNtfn.inj (show Ntfn.activeNtfn 5 = Ntfn.activeNtfn badge from ha)).symm
  rw [eb]
  have kt : (updK (updK (xwtop2_r0 b) xwp_t1 (.tcb xwtop2_x)) xwp_n1 (.notification xwtop2_ni)).kheap xwp_t1 = some (.tcb xwtop2_x) := by
    rw [xwtop2_upd, if_neg xwtop2_ne.2.2.1, xwtop2_upd, if_pos rfl]
  have kn : (updK (updK (xwtop2_r0 b) xwp_t1 (.tcb xwtop2_x)) xwp_n1 (.notification xwtop2_ni)).kheap xwp_n1
      = some (.notification xwtop2_ni) := by
    rw [xwtop2_upd, if_pos rfl]
  refine ⟨⟨⟨_, kt⟩, ⟨_, kn⟩, fun y nt' sc hy _ hnone => ?_⟩, fun a ha' => ?_⟩
  · have e : y = xwtop2_x := KernelObject.tcb.inj (Option.some.inj (hy.symm.trans kt))
    rw [e] at hnone; cases hnone
  · have m := xwtop2_donate kt xwp_n1
    change a ∈ ((maybeDonateSc xwp_t1 xwp_n1 : SMonad DetExt Unit)
      (updK (updK (xwtop2_r0 b) xwp_t1 (.tcb xwtop2_x)) xwp_n1 (.notification xwtop2_ni))).1 at ha'
    rw [m] at ha'
    rw [Set.mem_singleton_iff.mp ha']
    exact ⟨⟨_, kt, fun sc h => by
      rw [show sc = xwp_s1 from (Option.some.inj h).symm]; exact ⟨xwp_read (by decide), xwp_read (p := xwp_s1) (by decide)⟩⟩, _, kn⟩

theorem xwtop2_complete (b : Bool) : (completeSignal xwp_n1 xwp_t1 : SMonad DetExt Unit) (xwtop2_r0 b) = ({((), xwtop2_rfin b)}, False) := by
  have kn1 : (updK (xwtop2_r0 b) xwp_t1 (.tcb xwtop2_x)).kheap xwp_n1 = some (.notification xwtop2_na) := by
    rw [xwtop2_upd, if_neg xwtop2_ne.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact xwtop2_rkn b
  have kt : (xwtop2_rfin b).kheap xwp_t1 = some (.tcb xwtop2_x) := by
    unfold xwtop2_rfin
    rw [xwtop2_upd, if_neg xwtop2_ne.2.2.1, xwtop2_upd, if_pos rfl]
  have ks : (xwtop2_rfin b).kheap xwp_s1 = some (.schedContext xwsy_sc 0) := by
    unfold xwtop2_rfin
    rw [xwtop2_upd, if_neg xwtop2_ne.2.2.2.2.2.1, xwtop2_upd, if_neg xwsy_ne1.1]; exact xwtop2_rks b
  have gt : (getTcbObjRef Tcb.tcbSchedContext xwp_t1 : SMonad DetExt (Option ObjRef)) (xwtop2_rfin b)
      = ({(some xwp_s1, xwtop2_rfin b)}, False) := threadGet_eq _ kt
  unfold completeSignal
  rw [nd_bind_one (getNotification_eq (xwtop2_rkn b))]
  show ((do
    asUser xwp_t1 (setRegister badge_register 5)
    setNotification xwp_n1 (ntfnObjUpdate (fun _ => .idleNtfn) xwtop2_na)
    maybeDonateSc xwp_t1 xwp_n1
    let scOpt ← getTcbObjRef Tcb.tcbSchedContext xwp_t1
    NonDet.maybeM (fun scp => do
        let sc ← getSchedContext scp
        NonDet.when sc.scSporadic <| do
          let ntfnScp ← getNtfnObjRef Notification.ntfnSc xwp_n1
          let curScPtr ← NonDet.gets fun s : State DetExt => s.curSc
          NonDet.when (scOpt = ntfnScp ∧ scp ≠ curScPtr) <| refillUnblockCheck scp)
      scOpt : SMonad DetExt Unit)) (xwtop2_r0 b) = _
  rw [nd_bind_one (asUser_setRegister_eq badge_register 5 (xwtop2_rk1 b))]
  show (setNotification xwp_n1 (ntfnObjUpdate (fun _ => .idleNtfn) xwtop2_na) >>= _) (updK (xwtop2_r0 b) xwp_t1 (.tcb xwtop2_x)) = _
  rw [nd_bind_one (setNotification_eq (σ := updK (xwtop2_r0 b) xwp_t1 (.tcb xwtop2_x)) _ kn1)]
  show (maybeDonateSc xwp_t1 xwp_n1 >>= _) (xwtop2_rfin b) = _
  rw [nd_bind_one (show (maybeDonateSc xwp_t1 xwp_n1 : SMonad DetExt Unit) (xwtop2_rfin b) = _ from xwtop2_donate kt xwp_n1)]
  rw [nd_bind_one gt]
  show (getSchedContext xwp_s1 >>= _) (xwtop2_rfin b) = _
  rw [nd_bind_one (xsc_getSc ks)]
  unfold NonDet.when
  rw [if_neg (show ¬ xwsy_sc.scSporadic = true by decide)]
  rfl

theorem xwtop2_body (b : Bool) : (recvBodyX xwp_t1 xwsy_cref true false : FMonad DetExt Unit) (xwtop2_r0 b)
    = ({(Except.ok (), xwtop2_rfin b)}, False) := by
  have look : (capFaultOnFailure (ofBl xwsy_cref) true (lookupCap xwp_t1 xwsy_cref) : FMonad DetExt Cap) (xwtop2_r0 b)
      = ({(Except.ok xwtop2_rcap, xwtop2_r0 b)}, False) := by
    unfold capFaultOnFailure NonDetE.handleE
    show (NonDet.bind (lookupCap xwp_t1 xwsy_cref : LFMonad DetExt Cap) _) (xwtop2_r0 b) = _
    rw [nd_bind_one' (xwtop2_look b)]
    rfl
  unfold recvBodyX
  rw [hiOkEX look]
  unfold xwtop2_rcap
  dsimp only
  rw [if_pos (show AllowRecv ∈ ({AllowRecv} : CapRights) from rfl), if_neg (by simp),
    hiOkEX (show (NonDetE.returnOk .nullCap : FMonad DetExt Cap) (xwtop2_r0 b) = ({(Except.ok .nullCap, xwtop2_r0 b)}, False) from rfl)]
  refine hiLiftX ?_
  rw [xtop2_recvComplete_eq (l := ExL.lo) (xwtop2_cpl b)]
  exact xwtop2_complete b

theorem xwtop2_recv (b : Bool) : (handleRecv true false : SMonad DetExt Unit) (xwtop2_r0 b) = ({((), xwtop2_rfin b)}, False) := by
  have g : (NonDet.gets fun σ : State DetExt => σ.curThread : SMonad DetExt ObjRef) (xwtop2_r0 b) = ({(xwp_t1, xwtop2_r0 b)}, False) := rfl
  have r : (NonDet.liftM dataToCptr <| asUser xwp_t1 <| getRegister cap_register : SMonad DetExt CapRef) (xwtop2_r0 b)
      = ({(xwsy_cref, xwtop2_r0 b)}, False) := by
    show (asUser xwp_t1 (getRegister cap_register) >>= fun y => (pure (dataToCptr y) : SMonad DetExt CapRef)) (xwtop2_r0 b) = _
    rw [nd_bind_one (asUser_getRegister_eq (xwtop2_rk1 b) _)]; rfl
  rw [handleRecv_eqX, nd_bind_one g, nd_bind_one r]
  show (NonDet.bind (ExceptT.run (recvBodyX xwp_t1 xwsy_cref true false : FMonad DetExt Unit)) _) (xwtop2_r0 b) = _
  exact (nd_bind_one' (m := ExceptT.run (recvBodyX xwp_t1 xwsy_cref true false : FMonad DetExt Unit)) (xwtop2_body b) _).trans rfl

end

end Fl4Proofs.P4
