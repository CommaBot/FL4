/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I7: the fault transfer** (port of the A64 `ConfFaultTransfer`, l4v
`do_fault_transfer_reads_respects`) into a receiver without an IPC buffer: one outcome (`xfx_transfer_eq`), a function of the
sender's TCB and the receiver's old TCB, and `xfx_doFaultTransfer_rr`. **[S]** (scope): no receive buffer; a timeout fault only for
a sender without a scheduling context (else the consumed time is updated). The sender is readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcReplyX2
import Fl4Proofs.P3.EpFaultNone

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The label and words of the fault message, from the faulting thread's TCB. -/
def xfxMsg : Fault → Tcb → Data × List Data
  | .capFault cptr rp lf, x => (1, x.tcbArch.tcbContext.userRegs .faultIP :: cptr :: (if rp then 1 else 0) :: msgFromLookupFailure lf)
  | .unknownSyscallException n, x => (2, syscallMessage.map x.tcbArch.tcbContext.userRegs ++ [n])
  | .userException ex code, x => (3, exceptionMessage.map x.tcbArch.tcbContext.userRegs ++ [ex, code])
  | .timeout badge, _ => (5, [badge])
  | .archFault (.vmFault vptr ad), x => (6, x.tcbArch.tcbContext.userRegs .faultIP :: vptr :: ad)

theorem xfx_mapM_get (u : UserContext) : ∀ rs : List Register,
    NonDet.mapM getRegister rs u = ({(rs.map u.userRegs, u)}, False)
  | [] => rfl
  | r :: rs => by
    show (getRegister r >>= fun v => NonDet.mapM getRegister rs >>= fun vs => pure (v :: vs)) u = _
    rw [nd_bind_one (show getRegister r u = ({(u.userRegs r, u)}, False) from rfl), nd_bind_one (xfx_mapM_get u rs)]
    rfl

/-- `as_user` of a read. -/
theorem xfx_asUser_read {α : Type} {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {f : UserMonad α}
    {a : α} (hf : f (archTcbContextGet x.tcbArch) = ({(a, archTcbContextGet x.tcbArch)}, False)) :
    asUser (Z := DetExt) t f σ = ({(a, σ)}, False) := by
  rw [xrf_asUser_det hk hf]
  have e : Function.update σ.kheap t (some (.tcb x)) = σ.kheap := by rw [← hk]; exact Function.update_eq_self t σ.kheap
  have c : ({ x with tcbArch := archTcbContextSet (archTcbContextGet x.tcbArch) x.tcbArch } : Tcb) = x := rfl
  rw [c]
  unfold updK
  rw [e]

theorem xfx_makeMsg {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (f : Fault)
    (ht : ∀ b, f = .timeout b → x.tcbSchedContext = none) :
    makeFaultMsg (Z := DetExt) f t σ = ({(xfxMsg f x, σ)}, False) := by
  cases f with
  | capFault c rp lf =>
    rw [makeFaultMsg, show getRestartPC = getRegister .faultIP from rfl,
      nd_bind_one (xfx_asUser_read hk (f := getRegister .faultIP) rfl)]
    rfl
  | unknownSyscallException n =>
    rw [makeFaultMsg, nd_bind_one (xfx_asUser_read hk (xfx_mapM_get _ _))]
    rfl
  | userException ex code =>
    rw [makeFaultMsg, nd_bind_one (xfx_asUser_read hk (xfx_mapM_get _ _))]
    rfl
  | timeout b =>
    rw [makeFaultMsg, nd_bind_one (Fl4Proofs.P3.Notif.getTcb_eq hk), ht b rfl]
    rfl
  | archFault af =>
    cases af with
    | vmFault vptr ad =>
      rw [makeFaultMsg, makeArchFaultMsg, show getRestartPC = getRegister .faultIP from rfl,
        nd_bind_one (xfx_asUser_read hk (f := getRegister .faultIP) rfl)]
      rfl

/-- The receiver's TCB after the fault message: the message registers, the message info and the badge. -/
def xfxTcb (xr xs : Tcb) (f : Fault) (badge : Data) : Tcb :=
  setReg (setReg (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs (xfxMsg f xs).2)) msg_info_register
    (messageInfoToData ⟨natToLen (min 4 (xfxMsg f xs).2.length), 0, 0, (xfxMsg f xs).1⟩)) badge_register badge

theorem xfx_transfer_eq {σ : State DetExt} {snd rcv : ObjRef} {xs xr : Tcb} (hks : σ.kheap snd = some (.tcb xs))
    (hkr : σ.kheap rcv = some (.tcb xr)) {f : Fault} (hf : xs.tcbFault = some f)
    (ht : ∀ b, f = .timeout b → xs.tcbSchedContext = none) (badge : Data) :
    doFaultTransfer (Z := DetExt) badge snd rcv none σ = ({((), updK σ rcv (.tcb (xfxTcb xr xs f badge)))}, False) := by
  have mrs : setMrs (Z := DetExt) rcv none (xfxMsg f xs).2 σ = ({(natToLen (min 4 (xfxMsg f xs).2.length),
      updK σ rcv (.tcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs (xfxMsg f xs).2))))}, False) := by
    unfold setMrs
    rw [nd_bind_one (Fl4Proofs.P3.Notif.getTcb_eq hkr), nd_pure_bind', nd_pure_bind']
    erw [nd_bind_one (setObject_eq (o' := .tcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs (xfxMsg f xs).2))) hkr rfl)]
    rw [nd_pure_bind']
    rfl
  unfold doFaultTransfer
  rw [nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_pure_bind', nd_bind_one (xfx_makeMsg hks f ht)]
  show (setMrs rcv none (xfxMsg f xs).2 >>= _) σ = _
  rw [nd_bind_one mrs]
  have hkm : (updK σ rcv (.tcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs (xfxMsg f xs).2)))).kheap rcv =
      some (.tcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs (xfxMsg f xs).2))) := by
    rw [updK_kheap, Function.update_self]
  unfold setMessageInfo xfxTcb
  rw [nd_bind_one (asUser_setRegister_eq _ _ hkm), asUser_setRegister_eq (x := setReg
    (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs (xfxMsg f xs).2)) msg_info_register
    (messageInfoToData ⟨natToLen (min 4 (xfxMsg f xs).2.length), 0, 0, (xfxMsg f xs).1⟩)) _ _
    (by simp only [updK_kheap, Function.update_self])]
  simp only [updK, Function.update_idem]

/-- A faulting sender and a receiver, both threads. -/
def XfxPre (snd rcv : ObjRef) (f : Fault) (σ : State DetExt) : Prop :=
  ∃ xs xr, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = some f ∧
    ∀ b, f = .timeout b → xs.tcbSchedContext = none

/-- The state after the transfer, as a function of the state. -/
def xfxStep (σ : State DetExt) (snd rcv : ObjRef) (f : Fault) (badge : Data) : State DetExt :=
  updK σ rcv (.tcb (xfxTcb (xix_tcbD σ rcv) (xix_tcbD σ snd) f badge))

theorem xfx_step_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {snd rcv : ObjRef} (hp : aag.canRead snd) {f : Fault} (badge : Data) (hs : XfxPre snd rcv f s) (ht : XfxPre snd rcv f t) :
    ReadsEquivX aag (xfxStep s snd rcv f badge) (xfxStep t snd rcv f badge) ∧
      AffectsEquivX aag l (xfxStep s snd rcv f badge) (xfxStep t snd rcv f badge) := by
  obtain ⟨xs, xr, hks, hkr, -⟩ := hs
  obtain ⟨ys, yr, hks', hkr', -⟩ := ht
  unfold xfxStep
  refine xbl_write2 hI hA rcv (a := .tcb (xfxTcb (xix_tcbD s rcv) (xix_tcbD s snd) f badge))
    (b := .tcb (xfxTcb (xix_tcbD t rcv) (xix_tcbD t snd) f badge)) trivial trivial fun h => ?_
  rw [xix_tcbD_eq hks, xix_tcbD_eq hkr, xix_tcbD_eq hks', xix_tcbD_eq hkr', xix_tcb_eq hI hA h hkr hkr',
    xix_tcb_eq hI hA (Or.inl hp) hks hks']

theorem xfx_doFaultTransfer_rr (aag : PASX L) (l : L) (snd rcv : ObjRef) (f : Fault) (badge : Data) (hp : aag.canRead snd) :
    ReadsRespectsX aag l (XfxPre snd rcv f) (doFaultTransfer badge snd rcv none : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xfxStep σ snd rcv f badge) (fun σ h => ?_)
    (fun s t hI hA hs ht => xfx_step_equiv hI hA hp badge hs ht)
  obtain ⟨xs, xr, hks, hkr, hf, htm⟩ := h
  rw [xfx_transfer_eq hks hkr hf htm]
  unfold xfxStep
  rw [xix_tcbD_eq hks, xix_tcbD_eq hkr]

end

end Fl4Proofs.P4
