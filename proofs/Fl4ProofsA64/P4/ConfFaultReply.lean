/-
P4 (DESIGN.md §9), confidentiality **C3d pass 2, the Reply invocation, fault arm** (`doReplyTransfer sender reply grant` where the caller `d` is
blocked on the Reply object with a fault `f`; l4v `do_reply_transfer_reads_respects`, the `handle_fault_reply` branch).

After `replyRemove` (the caller has no scheduling context and the Reply object is on no stack: `replyUnlinkTcb` alone, as in `ConfReplyXfer`), the
spec reads the **sender's** message (`getMessageInfo`, `lookupIpcBuffer false`, `getMrs`: registers and, with an IPC buffer, its words), hands it to
`handleFaultReply f d label mrs`, which for the unknown-syscall / user-exception / timeout faults writes the sanitised words into the caller's
registers (`sanitiseRegister`, the caller's VCPU link selects the guest rule), clears the caller's fault and sets it to `restart` or `inactive`.
Everything written is a function of the caller's old TCB (its VCPU link), the sender's TCB and the sender's buffer words, so in two related runs the
same TCB is written when the caller is observed (`frObj`). The sender is readable, its buffer is readable (`FaultReplyHead.sender`: the buffer half of
`BufRead`), the caller's TCB is equal when observed.

**Scope preconditions ([S], fields of `FaultReplyHead`)**: `unbound` (no stack holds `r`: `valid_replies`), `dcur` (the caller is not current), the
sender is not the caller, the sender's buffer words are aligned. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfReplyTop
import Fl4ProofsA64.P4.ConfExtraTransfer
import Fl4ProofsA64.P3.EpFaultReplyA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-! ### `handleFaultReply` as a function of the caller's TCB -/

/-- The writes of a fault reply: each register of `rl` with the sanitised message word. -/
def frPairs (g : Bool) (rl : List Register) (V : List Word) : List (Register × Word) :=
  (rl.zip V).map fun p => (p.1, Fl4SpecA64.sanitiseRegister g p.1 p.2)

/-- Whether to restart, and the caller's TCB after the register writes. -/
def faultTcb : Fault → Bool → Tcb → Data → List Word → Bool × Tcb
  | .capFault _ _ _, _, x, _, _ => (true, x)
  | .unknownSyscallException _, g, x, lab, V => (decide (lab = 0), faultRegsA x (frPairs g syscallMessage V))
  | .userException _ _, g, x, lab, V => (decide (lab = 0), faultRegsA x (frPairs g exceptionMessage V))
  | .timeout _, g, x, lab, V => (decide (lab = 0), faultRegsA x (frPairs g timeoutMessage V))
  | .archFault _, _, x, _, _ => (true, x)

theorem zipWithMx_setReg_san (b : Bool) : ∀ (rl : List Register) (V : List Word) (u : UserContext),
    Fl4Spec.NonDet.zipWithMx (fun r v => setRegister r <| Fl4SpecA64.sanitiseRegister b r v) rl V u =
      ({((), faultUcA u (frPairs b rl V))}, False)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | r :: rl, v :: V, u => by
    unfold Fl4Spec.NonDet.zipWithMx
    rw [nd_bind_one' (show setRegister r (Fl4SpecA64.sanitiseRegister b r v) u =
      ({((), setRegUc u r (Fl4SpecA64.sanitiseRegister b r v))}, False) from rfl), zipWithMx_setReg_san b rl V]
    rfl

theorem hfr_reg_san {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (rl : List Register) (V : List Word)
    (label : Data) :
    (do
      let g ← archGetSanitiseRegisterInfo t
      asUser (Z := Unit) t <| Fl4Spec.NonDet.zipWithMx
        (fun r v => setRegister r <| Fl4SpecA64.sanitiseRegister g r v) rl V
      return decide (label = 0) : SMonad Unit Bool) σ =
      ({(decide (label = 0), updK σ t (.tcb (faultRegsA x (frPairs (decide (x.tcbArch.tcbVcpu ≠ none)) rl V))))}, False) := by
  have hg : archGetSanitiseRegisterInfo (Z := Unit) t σ = ({(decide (x.tcbArch.tcbVcpu ≠ none), σ)}, False) := by
    unfold archGetSanitiseRegisterInfo
    rw [nd_bind_singleA (show archThreadGet (Z := Unit) ArchTcb.tcbVcpu t σ = ({(x.tcbArch.tcbVcpu, σ)}, False) by
      unfold archThreadGet
      rw [nd_bind_singleA (getTcb_oneA hk)]
      rfl)]
    rfl
  rw [nd_bind_singleA hg, nd_bind_one (asUser_writeA hk (zipWithMx_setReg_san _ rl V _)), faultRegsA_eq]
  rfl

theorem handleFaultReply_out {σ : State Unit} {d : ObjRef} {x : Tcb} (hk : σ.kheap d = some (.tcb x)) (f : Fault) (lab : Data)
    (V : List Word) :
    handleFaultReply (Z := Unit) f d lab V σ =
      ({((faultTcb f (decide (x.tcbArch.tcbVcpu ≠ none)) x lab V).1,
        updK σ d (.tcb (faultTcb f (decide (x.tcbArch.tcbVcpu ≠ none)) x lab V).2))}, False) := by
  cases f with
  | capFault c rp lf => simp only [handleFaultReply, faultTcb]; rw [updK_selfA hk]; rfl
  | unknownSyscallException n => exact hfr_reg_san hk syscallMessage V lab
  | userException e c => exact hfr_reg_san hk exceptionMessage V lab
  | timeout b => exact hfr_reg_san hk timeoutMessage V lab
  | archFault af => simp only [handleFaultReply, faultTcb, handleArchFaultReply]; rw [updK_selfA hk]; rfl

theorem faultTcb_sc (f : Fault) (g : Bool) (x : Tcb) (lab : Data) (V : List Word) :
    (faultTcb f g x lab V).2.tcbSchedContext = x.tcbSchedContext := by
  cases f <;> simp [faultTcb, faultRegsA_eq]

/-! ### The head, the state function, the outcome -/

/-- A Reply to a caller with a fault and no scheduling context; the sender's buffer (if any) is aligned and readable. -/
structure FaultReplyHead (aag : PASA L) (p r d : ObjRef) (f : Fault) (σ : State Unit) : Prop where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d
  caller : ∃ x, σ.kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnReply r ∧ x.tcbSchedContext = none ∧ x.tcbFault = some f
  unbound : ∀ q y n, σ.kheap q = some (.schedContext y n) → r ∉ y.scReplies
  sender : ∃ xs, σ.kheap p = some (.tcb xs) ∧ ∀ sb, ipcBufOfA false xs = some sb →
    (∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0) ∧ sb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange sb msgAlignBits, aag.canRead a
  pd : p ≠ d
  dcur : d ≠ σ.curThread

/-- The caller's new object, a function of the state after the unlink. -/
def frObj (f : Fault) (σ0 : State Unit) (p d : ObjRef) : KernelObject :=
  let xs := tcbD σ0 p
  let mi := dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)
  let xd := tcbD σ0 d
  let r := faultTcb f (decide (xd.tcbArch.tcbVcpu ≠ none)) xd mi.miLabel
    (specMrsA xs.tcbArch.tcbContext.userRegs (ipcBufOfA false xs) σ0.machineState.underlyingMemory (unat mi.miLength))
  .tcb { r.2 with tcbFault := none, tcbState := if r.1 then .restart else .inactive }

def faultReplyStep (σ : State Unit) (p r d : ObjRef) (f : Fault) : State Unit :=
  updK (unlinkStep σ d r) d (frObj f (unlinkStep σ d r) p d)

theorem unlinkStep_kheap_ne {σ : State Unit} {r d z : ObjRef} (hd : z ≠ d) (hr : z ≠ r) :
    (unlinkStep σ d r).kheap z = σ.kheap z := by
  unfold unlinkStep
  rw [blockStep_kheap, Function.update_of_ne hd, updK_kheap, Function.update_of_ne hr]

theorem unlinkStep_um (σ : State Unit) (d r : ObjRef) : (unlinkStep σ d r).machineState = σ.machineState := by
  unfold unlinkStep blockStep
  split_ifs <;> rfl

theorem kd (u : State Unit) {d : ObjRef} (x : Tcb) : (updK u d (.tcb x)).kheap d = some (.tcb x) := by
  rw [updK_kheap, Function.update_self]

theorem updK_updK (σ : State Unit) (d : ObjRef) (a b : KernelObject) : updK (updK σ d a) d b = updK σ d b := by
  unfold updK; simp [Function.update_idem]

theorem stsAct_updK_run {σ : State Unit} {d : ObjRef} {x : Tcb} {ts : ThreadState} (hsc : x.tcbSchedContext = none)
    (hd : d ≠ σ.curThread) : stsAct (updK σ d (.tcb { x with tcbState := ts })) d = updK σ d (.tcb { x with tcbState := ts }) := by
  rw [stsAct_unsched (Or.inr hsc)]
  unfold blockStep
  rw [if_neg (fun c => hd c.1)]

theorem doReplyTransfer_fault_out {aag : PASA L} {p r d : ObjRef} {f : Fault} {g : Bool} {σ : State Unit}
    (h : FaultReplyHead aag p r d f σ) :
    doReplyTransfer (Z := Unit) p r g σ = ({((), faultReplyStep σ p r d f)}, False) := by
  obtain ⟨y, hy, hback⟩ := h.reply
  obtain ⟨x, hx, hst, hnsc, hf⟩ := h.caller
  obtain ⟨xs, hkp, hbuf⟩ := h.sender
  have rd : r ≠ d := by intro e; rw [e, hx] at hy; cases hy
  have rp : r ≠ p := by intro e; rw [e, hkp] at hy; cases hy
  have e1 : replyUnlinkTcb (Z := Unit) d r σ = ({((), unlinkStep σ d r)}, False) := by
    rw [replyUnlinkTcb_reply_eq hy hback hx hst, stsAct_unsched (ts := .inactive) (Or.inl rfl), unlinkStep_facts hy hx]
  have d1 : (unlinkStep σ d r).kheap d = some (.tcb { x with tcbState := .inactive }) := by
    rw [unlinkStep_facts hy hx, blockStep_kheap, Function.update_self]
  have p1 : (unlinkStep σ d r).kheap p = some (.tcb xs) := by rw [unlinkStep_kheap_ne h.pd rp.symm]; exact hkp
  have hcur : (unlinkStep σ d r).curThread = σ.curThread := by
    unfold unlinkStep; rw [blockStep_cur]; rfl
  have hrr : replyRemove (Z := Unit) d r σ = ({((), unlinkStep σ d r)}, False) := by
    unfold replyRemove
    rw [nd_bind_one (getReply_eq hy), nd_bind_one (assert_true hback σ),
      nd_bind_one (show NonDet.gets (scWithReply r) σ = ({(none, σ)}, False) by
        rw [← scWithReply_none' h.unbound]; rfl)]
    dsimp only
    exact e1
  have hal : ∀ sb, ipcBufOfA false xs = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0 := fun sb hs => (hbuf sb hs).1
  unfold doReplyTransfer
  rw [nd_bind_one (getReplyTcb_eq hy), hback]
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getThreadState_eq hx), hst]
  dsimp only
  rw [nd_bind_one (assert_true rfl σ)]
  rw [nd_bind_one hrr]
  rw [nd_bind_one (getTcbObjRef_eq d1)]
  dsimp only
  rw [hnsc, ifSporadic_none_pure, nd_pure_bind', nd_bind_one (threadGet_eq _ d1)]
  dsimp only
  rw [hf]
  dsimp only
  rw [nd_bind_one (getMessageInfo_eqA p1), nd_bind_one (lookupIpcBuffer_eqA p1 false),
    nd_bind_one (getMrs_eqA p1 _ hal _), nd_bind_one (handleFaultReply_out d1 f _ _)]
  rw [nd_bind_one (threadSet_eq _ (kd _ _)), nd_bind_one (setThreadState_eq _ (kd _ _))]
  rw [stsAct_updK_run (by simp only [faultTcb_sc]; exact hnsc)]
  rw [nd_bind_one (getTcbObjRef_eq (kd _ _)), nd_bind_one (getThreadState_eq (kd _ _))]
  dsimp only
  unfold NonDet.when
  rw [if_neg (fun hh => hh.1 (by simp only [faultTcb_sc]; exact hnsc))]
  have eD : tcbD (unlinkStep σ d r) d = { x with tcbState := .inactive } := tcbD_eq d1
  have eP : tcbD (unlinkStep σ d r) p = xs := tcbD_eq p1
  unfold faultReplyStep frObj
  simp only [eD, eP, updK_updK]
  rfl
  · simpa only [updK] using fun e => h.dcur (by rw [← hcur]; exact e)


end

end Fl4ProofsA64.P4
