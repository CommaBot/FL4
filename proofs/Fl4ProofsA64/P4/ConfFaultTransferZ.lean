/-
P4 (DESIGN.md §9), confidentiality **C6-3b S1: the fault transfer on `State DetExt`** (`ConfFaultTransfer` is `State Unit`: its P3 equations are).

Copies at `DetExt` of the P3 `State Unit` equations the fault branch of `do_ipc_transfer` needs (`makeFaultMsg_*A`, `setMrs_eq*A`, `mrState*`, `doFaultTransfer_eq*A`; to be folded into the P3 `{Z}`-lift with
`ConfInvGenLemmas`), and `doIpcTransfer_fault_reads_respects_D`: `ConfFaultTransfer.doIpcTransfer_fault_reads_respects` on `State DetExt`. No new premise (`FaultPreD` is `FaultPre`).
-/
import Fl4ProofsA64.P4.ConfFaultTransfer
import Fl4ProofsA64.P4.ConfInvTcbRegs

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}
theorem makeFaultMsg_eqD {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {f : Fault}
    (hto : ∀ b, f = .timeout b → x.tcbSchedContext = none) :
    makeFaultMsg (Z := DetExt) f t σ = ({(faultMsgOf x f, σ)}, False) := by
  cases f with
  | capFault c rp lf =>
    rw [makeFaultMsg, show getRestartPC = getRegister .faultIP from rfl, nd_bind_one (asUser_getRegister_eqAD hk .faultIP)]; rfl
  | unknownSyscallException n =>
    rw [makeFaultMsg, nd_bind_one (asUser_read_eq hk (mapM_getRegister_eq _ _))]; rfl
  | userException e c =>
    rw [makeFaultMsg, nd_bind_one (asUser_read_eq hk (mapM_getRegister_eq _ _))]; rfl
  | timeout b =>
    rw [makeFaultMsg]
    show (Fl4Spec.NonDet.getsThe _ >>= _) σ = _
    rw [nd_bind_one (getTcb_oneAD hk), hto b rfl]; rfl
  | archFault af =>
    cases af with
    | vmFault a d =>
      rw [makeFaultMsg, makeArchFaultMsg, show getRestartPC = getRegister .faultIP from rfl, nd_bind_one (asUser_getRegister_eqAD hk .faultIP)]; rfl
    | vcpuFault h => rfl
    | vppiEvent irq => rfl
    | vgicMaintenance d =>
      cases d with
      | none => rw [makeFaultMsg, makeArchFaultMsg, nd_pure_bind']; rfl
      | some i => rw [makeFaultMsg, makeArchFaultMsg, nd_pure_bind']; rfl

/-- The state after `set_mrs rcv none ms` / `set_mrs rcv (some p) ms`. -/
def mrStateNAD (σ : State DetExt) (rcv : ObjRef) (x : Tcb) (ms : List Word) : State DetExt :=
  updK σ rcv (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms)))

def mrStateZ (σ : State DetExt) (rcv : ObjRef) (x : Tcb) (p : ObjRef) (ms : List Word) : State DetExt :=
  setUmD (updK σ rcv (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms)))) (mrMem σ.machineState.underlyingMemory p (mrPairs ms))

theorem mrStateNAD_kheap (σ : State DetExt) (rcv : ObjRef) (x : Tcb) (ms : List Word) :
    (mrStateNAD σ rcv x ms).kheap rcv = some (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) := by
  unfold mrStateNAD; rw [updK_kheap, Function.update_self]

theorem mrStateD_kheap (σ : State DetExt) (rcv : ObjRef) (x : Tcb) (p : ObjRef) (ms : List Word) :
    (mrStateZ σ rcv x p ms).kheap rcv = some (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) := by
  show (updK σ rcv _).kheap rcv = _
  rw [updK_kheap, Function.update_self]

theorem setMrs_eqNAD {σ : State DetExt} {rcv : ObjRef} {x : Tcb} (hk : σ.kheap rcv = some (.tcb x)) (ms : List Word) :
    setMrs (Z := DetExt) rcv none ms σ = ({(natToLen (min 4 ms.length), mrStateNAD σ rcv x ms)}, False) := by
  unfold setMrs
  rw [nd_bind_one (getTcb_oneAD hk), nd_pure_bind', nd_pure_bind']
  erw [nd_bind_one (setObject_eq (o' := .tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) hk rfl)]
  rw [nd_pure_bind']
  rfl

theorem zipWithMx_storeZ (p : ObjRef) : ∀ (xs : List Nat) (ys : List Word) (σ : State DetExt),
    (∀ q ∈ xs.zip ys, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) →
    Fl4Spec.NonDet.zipWithMx (fun x v => storeWordOffs (Z := DetExt) p x v) xs ys σ =
      ({((), setUmD σ (mrMem σ.machineState.underlyingMemory p (xs.zip ys)))}, False)
  | [], _, σ, _ => by
    show (pure () : Fl4Spec.NonDet (State DetExt) Unit) σ = _
    rw [nd_pure_apply']; rfl
  | _ :: _, [], σ, _ => by
    show (pure () : Fl4Spec.NonDet (State DetExt) Unit) σ = _
    rw [nd_pure_apply']; rfl
  | x :: xs, y :: ys, σ, h => by
    obtain ⟨h1, h2⟩ := h (x, y) (by simp)
    unfold Fl4Spec.NonDet.zipWithMx
    rw [nd_bind_one' (storeWordOffs_eqD σ p x y h1 h2)]
    rw [zipWithMx_storeZ p xs ys _ fun q hq => by
      obtain ⟨g1, g2⟩ := h q (by simp [hq]); exact ⟨g1, g2⟩]
    rfl

theorem setMrsZ_eqD {σ : State DetExt} {rcv : ObjRef} {x : Tcb} (hk : σ.kheap rcv = some (.tcb x)) (p : ObjRef)
    (ms : List Word) (hal : ∀ q ∈ mrPairs ms, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) :
    setMrs (Z := DetExt) rcv (some p) ms σ = ({(natToLen (min ms.length msgMaxLength), mrStateZ σ rcv x p ms)}, False) := by
  unfold setMrs
  rw [nd_bind_one (getTcb_oneAD hk), nd_pure_bind', nd_pure_bind']
  erw [nd_bind_one (setObject_eq (o' := .tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) hk rfl)]
  rw [nd_pure_bind']
  dsimp only
  rw [nd_bind_one (zipWithMx_storeZ p _ _ _ (fun q hq => by
    obtain ⟨g1, g2⟩ := hal q hq
    exact ⟨g1, inUserFrame_updKD hk (fun _ h => by cases h) _ g2⟩))]
  rfl

theorem doFaultTransfer_eqNAD {σ σm : State DetExt} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σm.kheap rcv = some (.tcb xr)) {f : Fault}
    (hf : xs.tcbFault = some f) {label : Data} {ms : List Word}
    (hmsg : makeFaultMsg (Z := DetExt) f snd σ = ({((label, ms), σm)}, False)) (badge : Data) :
    doFaultTransfer (Z := DetExt) badge snd rcv none σ =
      ({((), updK (mrStateNAD σm rcv xr ms) rcv (.tcb (setReg (setReg
        (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
        (messageInfoToData ⟨natToLen (min 4 ms.length), 0, 0, label⟩)) badge_register badge)))}, False) := by
  unfold doFaultTransfer
  rw [nd_bind_one (threadGet_eqAD _ hks), hf]
  dsimp only
  rw [nd_pure_bind', nd_bind_one hmsg]
  dsimp only
  rw [nd_bind_one (setMrs_eqNAD hkr ms)]
  unfold setMessageInfo
  rw [nd_bind_one (asUser_setRegister_eq _ _ (mrStateNAD_kheap σm rcv xr ms)), asUser_setRegister_eq (x := setReg
    (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
    (messageInfoToData ⟨natToLen (min 4 ms.length), 0, 0, label⟩)) _ _
    (by simp only [updK_kheap, Function.update_self])]
  simp only [updK, Function.update_idem]

theorem doFaultTransfer_eqAD {σ σm : State DetExt} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σm.kheap rcv = some (.tcb xr)) {f : Fault}
    (hf : xs.tcbFault = some f) {label : Data} {ms : List Word}
    (hmsg : makeFaultMsg (Z := DetExt) f snd σ = ({((label, ms), σm)}, False)) (p : ObjRef)
    (hal : ∀ q ∈ mrPairs ms, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σm) (badge : Data) :
    doFaultTransfer (Z := DetExt) badge snd rcv (some p) σ =
      ({((), updK (mrStateZ σm rcv xr p ms) rcv (.tcb (setReg (setReg
        (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
        (messageInfoToData ⟨natToLen (min ms.length msgMaxLength), 0, 0, label⟩)) badge_register badge)))}, False) := by
  unfold doFaultTransfer
  rw [nd_bind_one (threadGet_eqAD _ hks), hf]
  dsimp only
  rw [nd_pure_bind', nd_bind_one hmsg]
  dsimp only
  rw [nd_bind_one (setMrsZ_eqD hkr p ms hal)]
  unfold setMessageInfo
  rw [nd_bind_one (asUser_setRegister_eq _ _ (mrStateD_kheap σm rcv xr p ms)), asUser_setRegister_eq (x := setReg
    (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
    (messageInfoToData ⟨natToLen (min ms.length msgMaxLength), 0, 0, label⟩)) _ _
    (by simp only [updK_kheap, Function.update_self])]
  simp only [updK, Function.update_idem]

def fStepD (rbo : Option ObjRef) (σ : State DetExt) (rcv : ObjRef) (xr : Tcb) (ms : List Word) (label badge : Data) : State DetExt :=
  match rbo with
  | none => updK (mrStateNAD σ rcv xr ms) rcv (.tcb (fTcb xr ms label badge (min 4 ms.length)))
  | some p => updK (mrStateZ σ rcv xr p ms) rcv (.tcb (fTcb xr ms label badge (min ms.length msgMaxLength)))

theorem fStepD_equiv (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (rbo : Option ObjRef) (rcv : ObjRef) (xr : Tcb) (ms : List Word) (label badge : Data) :
    ReadsEquiv aag (fStepD rbo s rcv xr ms label badge) (fStepD rbo t rcv xr ms label badge) ∧
      AffectsEquiv aag l (fStepD rbo s rcv xr ms label badge) (fStepD rbo t rcv xr ms label badge) := by
  have hB := hI.write_same rcv (NonArch.tcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)))
  have hB' := hA.write_same rcv (NonArch.tcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)))
  cases rbo with
  | none => exact ⟨hB.write_same rcv (NonArch.tcb _), hB'.write_same rcv (NonArch.tcb _)⟩
  | some p =>
    refine ⟨(hB.setUm_agree _ _ ?_).write_same rcv (NonArch.tcb _), (hB'.setUm_agree _ _ ?_).write_same rcv (NonArch.tcb _)⟩
    · intro x hx
      exact mrMem_agree (R := fun y => aag.canRead y) p (mrPairs ms) (fun y hy => mem_eq_of_obs hI hy) x hx
    · intro hc x hx
      exact mrMem_agree (R := fun y => SubjectReads aag.policy l (aag.objAbs y)) p (mrPairs ms)
        (fun y hy => (hA hc).machine.1 y hy) x hx

/-- The per-run precondition of the fault branch: the sender has a fault, a timeout only without SC, and the words `set_mrs` writes to the receiver's
buffer (if any) are aligned and in a user frame. -/
def FaultPreD (snd rcv : ObjRef) (σ : State DetExt) : Prop :=
  ∃ xs xr f, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = some f ∧
    (∀ b, f = .timeout b → xs.tcbSchedContext = none) ∧
    ∀ p, ipcBufOfA true xr = some p → ∀ q ∈ mrPairs (faultMsgOf xs f).2,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ

theorem doIpcTransfer_fault_eqD {σ : State DetExt} {snd rcv : ObjRef} (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    {xs xr : Tcb} {f : Fault} (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (hf : xs.tcbFault = some f)
    (hto : ∀ b, f = .timeout b → xs.tcbSchedContext = none)
    (hal : ∀ p, ipcBufOfA true xr = some p → ∀ q ∈ mrPairs (faultMsgOf xs f).2,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) :
    doIpcTransfer (Z := DetExt) snd ep badge grant rcv σ =
      ({((), fStepD (ipcBufOfA true xr) σ rcv xr (faultMsgOf xs f).2 (faultMsgOf xs f).1 badge)}, False) := by
  have hmsg := makeFaultMsg_eqD hks hto
  unfold doIpcTransfer
  rw [nd_bind_one (lookupIpcBuffer_eqAD hkr true), nd_bind_one (threadGet_eqAD _ hks), hf]
  dsimp only
  cases hb : ipcBufOfA true xr with
  | none => exact doFaultTransfer_eqNAD hks hkr hf hmsg badge
  | some p => exact doFaultTransfer_eqAD hks hkr hf hmsg p (hal p hb) badge

/-- **`reads_respects` of the fault branch of `do_ipc_transfer`**: the sender readable (its TCB, hence the message, is equal in two related runs), the
receiver readable. -/
theorem doIpcTransfer_fault_reads_respects_D (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hsnd : aag.canRead snd) (hrcv : aag.canRead rcv) :
    ReadsRespects aag l (FaultPreD snd rcv) (doIpcTransfer snd ep badge grant rcv : SMonad DetExt Unit) := by
  refine ReadsRespects.of_outcome_unit aag l
    (fun s => fStepD (ipcBufOfA true (tcbD s rcv)) s rcv (tcbD s rcv)
      (faultMsgOf (tcbD s snd) ((tcbD s snd).tcbFault.getD (.timeout 0))).2
      (faultMsgOf (tcbD s snd) ((tcbD s snd).tcbFault.getD (.timeout 0))).1 badge) (fun s hs => ?_) (fun s t hI hA hs ht => ?_)
  · obtain ⟨xs, xr, f, hks, hkr, hf, hto, hal⟩ := hs
    rw [doIpcTransfer_fault_eqD ep badge grant hks hkr hf hto hal, tcbD_eq hks, tcbD_eq hkr, hf]
    rfl
  · obtain ⟨xs, xr, f, hks, hkr, hf, hto, hal⟩ := hs
    obtain ⟨xs', xr', f', hks', hkr', hf', hto', hal'⟩ := ht
    have ex : xs' = xs := by
      have := kheap_eq_of_obs hI hA (Or.inl hsnd : aag.canRead snd ∨ aag.canAffect l snd)
      rw [hks, hks'] at this
      exact (KernelObject.tcb.inj (Option.some.inj this)).symm
    have er : xr' = xr := by
      have := kheap_eq_of_obs hI hA (Or.inl hrcv : aag.canRead rcv ∨ aag.canAffect l rcv)
      rw [hkr, hkr'] at this
      exact (KernelObject.tcb.inj (Option.some.inj this)).symm
    subst ex er
    rw [tcbD_eq hks, tcbD_eq hkr, tcbD_eq hks', tcbD_eq hkr']
    exact fStepD_equiv aag l hI hA _ rcv xr' _ _ badge

end

end Fl4ProofsA64.P4
