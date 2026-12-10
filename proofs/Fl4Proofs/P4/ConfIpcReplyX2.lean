/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I7: the fault arm of the Reply invocation** (port of the A64 `ConfFaultReply`,
l4v `do_reply_transfer_reads_respects`, `handle_fault_reply` branch): the caller `d` is blocked on `r` with a fault `f`; the
sender's message writes the sanitised registers, the fault is cleared and `d` becomes `restart` or `inactive`
(`xrf_reply_fault_rr`). **[S]** (scope): no scheduling context's stack holds `r`, the caller has no context and is not current,
the sender is not the caller, and the sender has **no IPC buffer** (the A64 theorem also covers buffer words; not ported here).
The sender is readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcReplyX1
import Fl4Proofs.P3.IpcFaultReply

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif Fl4Proofs.P3.Ipc
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `as_user` of a computation with one outcome. -/
theorem xrf_asUser_det {α : Type} {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {f : UserMonad α} {a : α} {uc' : UserContext} (hf : f (archTcbContextGet x.tcbArch) = ({(a, uc')}, False)) :
    asUser (Z := DetExt) t f σ = ({(a, updK σ t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }))}, False) := by
  unfold asUser
  show (NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (Fl4Proofs.P3.Notif.getTcb_eq hk)]
  show ((pure _ : NonDet (State DetExt) UserContext) >>= _) σ = _
  rw [nd_pure_bind']
  show (NonDet.selectF _ >>= _) σ = _
  rw [nd_bind_one (show NonDet.selectF (σ := State DetExt) (f (archTcbContextGet x.tcbArch)) σ = (({((a, uc'), σ)}), False) by
    rw [hf]; simp only [NonDet.selectF]
    ext ⟨a', b⟩ <;> simp)]
  show ((pure _ : NonDet (State DetExt) Tcb) >>= _) σ = _
  rw [nd_pure_bind']
  exact (nd_bind_one (setObject_eq (o' := KernelObject.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }) hk rfl) _).trans rfl

/-- Whether to restart, and the caller's TCB after the register writes. -/
def xrfTcb : Fault → Tcb → Data → List Word → Bool × Tcb
  | .capFault _ _ _, x, _, _ => (true, x)
  | .unknownSyscallException _, x, lab, V => (decide (lab = 0), sanRegs x syscallMessage V)
  | .userException _ _, x, lab, V => (decide (lab = 0), sanRegs x exceptionMessage V)
  | .timeout _, x, lab, V => (decide (lab = 0), sanRegs x timeoutMessage V)
  | .archFault _, x, _, _ => (true, x)

theorem xrf_san_out {σ : State DetExt} {d : ObjRef} {x : Tcb} (hk : σ.kheap d = some (.tcb x)) (rl : List Register) (V : List Word)
    (lab : Data) :
    (do
      let g ← archGetSanitiseRegisterInfo d
      asUser (Z := DetExt) d <| NonDet.zipWithMx (fun r v => setRegister r <| sanitiseRegister g r v) rl V
      return decide (lab = 0) : SMonad DetExt Bool) σ =
      ({(decide (lab = 0), updK σ d (.tcb (sanRegs x rl V)))}, False) := by
  rw [nd_bind_one (show archGetSanitiseRegisterInfo (Z := DetExt) d σ = ({(false, σ)}, False) from rfl),
    nd_bind_one (xrf_asUser_det hk (zipSan_uc _ rl V)), sanRegs_eq]
  rfl

theorem xrf_handle_out {σ : State DetExt} {d : ObjRef} {x : Tcb} (hk : σ.kheap d = some (.tcb x)) (f : Fault) (lab : Data)
    (V : List Word) :
    handleFaultReply (Z := DetExt) f d lab V σ = ({((xrfTcb f x lab V).1, updK σ d (.tcb (xrfTcb f x lab V).2))}, False) := by
  have self : updK σ d (.tcb x) = σ := by
    have e : Function.update σ.kheap d (some (.tcb x)) = σ.kheap := by rw [← hk]; exact Function.update_eq_self d σ.kheap
    unfold updK; rw [e]
  cases f with
  | capFault c rp lf => simp only [handleFaultReply, xrfTcb]; rw [self]; rfl
  | unknownSyscallException n => exact xrf_san_out hk syscallMessage V lab
  | userException e c => exact xrf_san_out hk exceptionMessage V lab
  | timeout b => exact xrf_san_out hk timeoutMessage V lab
  | archFault af => simp only [handleFaultReply, xrfTcb, handleArchFaultReply]; rw [self]; rfl

theorem xrf_sanRegs_sc : ∀ (x : Tcb) (rs : List Register) (vs : List Word), (sanRegs x rs vs).tcbSchedContext = x.tcbSchedContext
  | x, r :: rs, v :: vs => by rw [sanRegs, xrf_sanRegs_sc _ rs vs]; rfl
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl

theorem xrf_sc (f : Fault) (x : Tcb) (lab : Data) (V : List Word) : (xrfTcb f x lab V).2.tcbSchedContext = x.tcbSchedContext := by
  cases f <;> simp [xrfTcb, xrf_sanRegs_sc]

/-- A Reply to a caller with the fault `f` and no scheduling context, from a sender without an IPC buffer. -/
structure XrfHead (p r d : ObjRef) (f : Fault) (σ : State DetExt) : Prop where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d
  caller : ∃ x, σ.kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnReply r ∧ x.tcbSchedContext = none ∧ x.tcbFault = some f
  unbound : ∀ q y n, σ.kheap q = some (.schedContext y n) → r ∉ y.scReplies
  sender : ∃ xs, σ.kheap p = some (.tcb xs) ∧ ipcBufOf false xs = none
  pd : p ≠ d
  dcur : d ≠ σ.curThread

/-- The caller's new TCB, from the sender's and the caller's old ones. -/
def xrfNew (f : Fault) (xs xd : Tcb) (um : Word → Word8) : Tcb :=
  let mi := dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)
  let r := xrfTcb f xd mi.miLabel (specMrs xs.tcbArch.tcbContext.userRegs none um (unat mi.miLength))
  { r.2 with tcbFault := none, tcbState := if r.1 then .restart else .inactive }

def xrfStep (σ : State DetExt) (p r d : ObjRef) (f : Fault) : State DetExt :=
  updK (xspUnlink σ d r) d (.tcb (xrfNew f (xix_tcbD (xspUnlink σ d r) p) (xix_tcbD (xspUnlink σ d r) d) (fun _ => 0)))

theorem xrfNew_um (f : Fault) (xs xd : Tcb) (um um' : Word → Word8) : xrfNew f xs xd um = xrfNew f xs xd um' := rfl

theorem xrf_out {p r d : ObjRef} {f : Fault} {g : Bool} {σ : State DetExt} (h : XrfHead p r d f σ) :
    doReplyTransfer (Z := DetExt) p r g σ = ({((), xrfStep σ p r d f)}, False) := by
  obtain ⟨y, hy, hback⟩ := h.reply
  obtain ⟨x, hx, hst, hnsc, hf⟩ := h.caller
  obtain ⟨xs, hkp, hbuf⟩ := h.sender
  have rd : r ≠ d := fun e => by rw [e, hx] at hy; cases hy
  have rp : r ≠ p := fun e => by rw [e, hkp] at hy; cases hy
  have d1 : (xspUnlink σ d r).kheap d = some (.tcb { x with tcbState := .inactive }) := by
    rw [xry_unlink_eq hy hx, xbl_blockStep_kheap, Function.update_self]
  have p1 : (xspUnlink σ d r).kheap p = some (.tcb xs) := by
    rw [xry_unlink_eq hy hx, xbl_blockStep_kheap, Function.update_of_ne h.pd, updK_kheap, Function.update_of_ne rp.symm]
    exact hkp
  have hcur := xry_unlink_cur σ d r
  have hrr : replyRemove (Z := DetExt) d r σ = ({((), xspUnlink σ d r)}, False) := by
    rw [xry_unlink_eq hy hx]
    exact xsc_replyRemove_none hy hback hx (Or.inl hst) (xry_scWithReply_none h.unbound)
  have g1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspUnlink σ d r) = ({(none, xspUnlink σ d r)}, False) := by
    rw [← hnsc]; exact threadGet_eq (x := { x with tcbState := .inactive }) _ d1
  have ft : threadGet (Z := DetExt) Tcb.tcbFault d (xspUnlink σ d r) = ({(some f, xspUnlink σ d r)}, False) := by
    rw [← hf]; exact threadGet_eq (x := { x with tcbState := .inactive }) _ d1
  have nop : ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) none (xspUnlink σ d r) = ({((), xspUnlink σ d r)}, False) := rfl
  have mi := getMessageInfo_eq p1
  have lb : lookupIpcBuffer (Z := DetExt) false p (xspUnlink σ d r) = ({(none, xspUnlink σ d r)}, False) := by
    rw [lookupIpcBuffer_eq p1, hbuf]
  have mrs : ∀ m : MessageInfo, getMrs (Z := DetExt) p none m (xspUnlink σ d r) =
      ({(specMrs xs.tcbArch.tcbContext.userRegs none (fun _ => 0) (unat m.miLength), xspUnlink σ d r)}, False) := by
    intro m
    unfold getMrs
    rw [nd_bind_one (threadGet_eq _ p1), nd_pure_bind']
    dsimp only
    rw [nd_pure_bind', nd_pure_apply']
    rfl
  generalize hm : dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register) = m
  generalize hV : specMrs xs.tcbArch.tcbContext.userRegs none (fun _ => 0) (unat m.miLength) = V
  have hfr := xrf_handle_out (x := { x with tcbState := .inactive }) d1 f m.miLabel V
  generalize hR : xrfTcb f { x with tcbState := .inactive } m.miLabel V = R at hfr
  have rsc : R.2.tcbSchedContext = none := by rw [← hR, xrf_sc]; exact hnsc
  have k1 : (updK (xspUnlink σ d r) d (.tcb R.2)).kheap d = some (.tcb R.2) := by rw [updK_kheap, Function.update_self]
  have ts : threadSet (Z := DetExt) (fun tcb => { tcb with tcbFault := none }) d (updK (xspUnlink σ d r) d (.tcb R.2)) =
      ({((), updK (xspUnlink σ d r) d (.tcb { R.2 with tcbFault := none }))}, False) := by
    rw [threadSet_eq _ k1]
    unfold updK
    simp only [Function.update_idem]
  have k2 : (updK (xspUnlink σ d r) d (.tcb { R.2 with tcbFault := none })).kheap d = some (.tcb { R.2 with tcbFault := none }) := by
    rw [updK_kheap, Function.update_self]
  have sts : setThreadState (Z := DetExt) d (if R.1 then .restart else .inactive)
      (updK (xspUnlink σ d r) d (.tcb { R.2 with tcbFault := none })) = ({((), xrfStep σ p r d f)}, False) := by
    rw [xsp_sts_unsched_eq k2 rsc]
    unfold xbl_blockStep
    rw [if_neg (fun c => h.dcur (c.1.trans hcur))]
    have e : xrfStep σ p r d f = updK (xspUnlink σ d r) d (.tcb { { R.2 with tcbFault := none } with
        tcbState := if R.1 then .restart else .inactive }) := by
      unfold xrfStep xrfNew
      rw [xix_tcbD_eq p1, xix_tcbD_eq d1]
      simp only [hm, hV, hR]
    rw [e]
    unfold updK
    simp only [Function.update_idem]
  have k3 : (xrfStep σ p r d f).kheap d = some (.tcb { { R.2 with tcbFault := none } with
      tcbState := if R.1 then .restart else .inactive }) := by
    unfold xrfStep xrfNew
    rw [updK_kheap, Function.update_self, xix_tcbD_eq p1, xix_tcbD_eq d1]
    simp only [hm, hV, hR]
  have g2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xrfStep σ p r d f) = ({(none, xrfStep σ p r d f)}, False) := by
    rw [← rsc]; exact threadGet_eq (x := { { R.2 with tcbFault := none } with
      tcbState := if R.1 then .restart else .inactive }) _ k3
  have st2 := getThreadState_eq k3
  unfold doReplyTransfer
  rw [nd_bind_one (getReplyTcb_eq hy), hback]
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getThreadState_eq hx), hst]
  dsimp only
  rw [nd_bind_one (xsc_assert rfl σ), nd_bind_one hrr, nd_bind_one g1, nd_bind_one nop, nd_bind_one ft]
  dsimp only
  rw [nd_bind_one mi, hm, nd_bind_one lb, nd_bind_one (mrs m), hV, nd_bind_one hfr, nd_bind_one ts, nd_bind_one sts,
    nd_bind_one g2, nd_bind_one st2]
  unfold NonDet.when
  rw [if_neg (fun c => c.1 rfl)]
  rfl

/-- **The fault arm of the Reply respects reads.** -/
theorem xrf_reply_fault_rr (aag : PASX L) (l : L) (p r d : ObjRef) (f : Fault) (g : Bool) (hp : aag.canRead p) :
    ReadsRespectsX aag l (XrfHead p r d f) (doReplyTransfer p r g : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xrfStep σ p r d f) (fun σ h => congrArg Prod.fst (xrf_out h)) (fun s t hI hA hs ht => ?_)
  obtain ⟨ys, hys, -⟩ := hs.reply
  obtain ⟨yt, hyt, -⟩ := ht.reply
  obtain ⟨xs, hxs, -⟩ := hs.caller
  obtain ⟨xt, hxt, -⟩ := ht.caller
  obtain ⟨ps, hps, -⟩ := hs.sender
  obtain ⟨pt, hpt, -⟩ := ht.sender
  have rds : r ≠ d := fun e => by have a := hys; rw [e, hxs] at a; cases a
  have rps : r ≠ p := fun e => by have a := hys; rw [e, hps] at a; cases a
  have rpt : r ≠ p := fun e => by have a := hyt; rw [e, hpt] at a; cases a
  have w := xbl_write2 hI hA r (a := .reply { ys with replyTcb := none }) (b := .reply { yt with replyTcb := none })
    trivial trivial fun h => by
      have c := xix_kheap_eq hI hA h
      rw [hys, hyt] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  have U : ReadsEquivX aag (xspUnlink s d r) (xspUnlink t d r) ∧ AffectsEquivX aag l (xspUnlink s d r) (xspUnlink t d r) := by
    rw [xry_unlink_eq hys hxs, xry_unlink_eq hyt hxt]
    exact xbl_blockStep_equiv w.1 w.2 .inactive (by rw [updK_kheap, Function.update_of_ne rds.symm]; exact hxs)
      (by rw [updK_kheap, Function.update_of_ne rds.symm]; exact hxt)
  have ps0 : (xspUnlink s d r).kheap p = some (.tcb ps) := by
    rw [xry_unlink_eq hys hxs, xbl_blockStep_kheap, Function.update_of_ne hs.pd, updK_kheap, Function.update_of_ne rps.symm]
    exact hps
  have pt0 : (xspUnlink t d r).kheap p = some (.tcb pt) := by
    rw [xry_unlink_eq hyt hxt, xbl_blockStep_kheap, Function.update_of_ne ht.pd, updK_kheap, Function.update_of_ne rpt.symm]
    exact hpt
  have ds0 : (xspUnlink s d r).kheap d = some (.tcb { xs with tcbState := .inactive }) := by
    rw [xry_unlink_eq hys hxs, xbl_blockStep_kheap, Function.update_self]
  have dt0 : (xspUnlink t d r).kheap d = some (.tcb { xt with tcbState := .inactive }) := by
    rw [xry_unlink_eq hyt hxt, xbl_blockStep_kheap, Function.update_self]
  unfold xrfStep
  refine xbl_write2 U.1 U.2 d (a := .tcb (xrfNew f (xix_tcbD (xspUnlink s d r) p) (xix_tcbD (xspUnlink s d r) d) fun _ => 0))
    (b := .tcb (xrfNew f (xix_tcbD (xspUnlink t d r) p) (xix_tcbD (xspUnlink t d r) d) fun _ => 0)) trivial trivial fun h => ?_
  have ed := xix_tcb_eq U.1 U.2 h ds0 dt0
  have ep := xix_tcb_eq U.1 U.2 (Or.inl hp) ps0 pt0
  rw [xix_tcbD_eq ps0, xix_tcbD_eq pt0, xix_tcbD_eq ds0, xix_tcbD_eq dt0, ed, ep]

end

end Fl4Proofs.P4
