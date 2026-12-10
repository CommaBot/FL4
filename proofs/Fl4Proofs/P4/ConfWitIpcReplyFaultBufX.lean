/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the witness of the fault Reply from a sender with an IPC buffer**, on the world of
`ConfWitIpcBufBaseX`: the receiver there is now a caller with an unknown-syscall fault, blocked on a Reply object; the sender's message
has length 6, so buffer words 5 and 6 are read. `xwrfb_witness`: every premise of `xrfb_reply_fault_rr` holds, `doReplyTransfer` has a run in
both worlds, the caller's register that takes word 5 changes from 0, and the exits are related, refined and different.
Not covered: a caller with a scheduling context (`ConfIpcReplyX2`'s [S]). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitIpcBufBaseX
import Fl4Proofs.P4.ConfIpcReplyFaultBufX
import Fl4Proofs.P4.ConfWitTcbX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif Fl4Proofs.P3.Ipc
open Classical

noncomputable section

def xwrfb_rep : ObjRef := 0xA92000#64
def xwrfb_fault : Fault := .unknownSyscallException 7
def xwrfb_ar : ArchTcb := (setReg (defaultTcb xwp_loD) msg_info_register 6).tcbArch
def xwrfb_st : Tcb := xwibf_tcb xwibf_ps xwrfb_ar none
def xwrfb_ct : Tcb := { xwibf_rt with tcbState := .blockedOnReply xwrfb_rep, tcbFault := some xwrfb_fault }
def xwrfb_reply : Reply := { replyTcb := some xwibf_r, replySc := none }
def xwrfb_S (q : Priority) : State DetExt :=
  updK (updK (xwibf_S xwrfb_st q) xwibf_r (.tcb xwrfb_ct)) xwrfb_rep (.reply xwrfb_reply)

theorem xwrfb_loRep : wAagSX.objAbs xwrfb_rep = ExL.lo := xwp_lo (by decide)

theorem xwrfb_tcbOk (ar : ArchTcb) (st : ThreadState) (fl : Option Fault) (h : ∀ x ∈ tcbStToAuth st, wAagSX.objAbs x.1 = ExL.lo)
    (hr : ∀ ep r pl, st ≠ .blockedOnReceive ep (some r) pl) :
    xws_Ok xwibf_r (.tcb { xwibf_rt with tcbArch := ar, tcbState := st, tcbFault := fl }) := by
  refine ⟨⟨?_, fun x hx => (h x hx).trans xwibf_loR.symm, fun _ e => (by cases e), fun _ e => (by cases e),
    fun ep r pl e => absurd e (hr ep r pl)⟩, fun i c e => ?_⟩
  · show wAagSX.objAbs xwibf_r ∈ wAagSX.domainAbs xwp_loD
    rw [xwp_domLo, xwibf_loR]; rfl
  have : c = xwibf_frame xwibf_pr ∨ c = .nullCap := by
    simp only [capOf, tcbCnodeMap, Function.update_apply, xwibf_rt, xwibf_tcb, defaultTcb] at e
    split_ifs at e <;> simp_all
  rcases this with rfl | rfl
  · exact xwibf_capL xwibf_loR (Or.inr rfl)
  · exact xws_null _

theorem xwrfb_ok (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (xwrfb_S q).kheap p = some ko) : xws_Ok p ko := by
  have rok : xws_Ok xwrfb_rep (.reply xwrfb_reply) :=
    ⟨fun t e => (by cases e; exact xwibf_loR.trans xwrfb_loRep.symm), fun i c e => by cases e⟩
  have cok : xws_Ok xwibf_r (.tcb xwrfb_ct) := by
    refine xwrfb_tcbOk xwibf_rt.tcbArch (.blockedOnReply xwrfb_rep) (some xwrfb_fault) (fun x hx => ?_) (fun _ _ _ e => by cases e)
    simp [tcbStToAuth] at hx
  change Function.update (Function.update (xwibf_B xwrfb_st q).kheap xwibf_r (some (.tcb xwrfb_ct))) xwrfb_rep
    (some (.reply xwrfb_reply)) p = some ko at h
  rw [Function.update_apply] at h
  split_ifs at h with c1
  · cases h; exact c1 ▸ rok
  rw [Function.update_apply] at h
  split_ifs at h with c2
  · cases h; exact c2 ▸ cok
  exact xwibf_ok _ _ q h

theorem xwrfb_pas (q : Priority) : PasRefined wAagSX (xwrfb_S q) := xws_refined (fun _ _ h => xwrfb_ok q h) rfl rfl rfl

theorem xwrfb_kr (q : Priority) : (xwrfb_S q).kheap xwrfb_rep = some (.reply xwrfb_reply) := by
  unfold xwrfb_S; rw [updK_kheap, Function.update_self]

theorem xwrfb_kd (q : Priority) : (xwrfb_S q).kheap xwibf_r = some (.tcb xwrfb_ct) := by
  unfold xwrfb_S; rw [updK_kheap, Function.update_of_ne (show xwibf_r ≠ xwrfb_rep by decide), updK_kheap, Function.update_self]

theorem xwrfb_ks (q : Priority) : (xwrfb_S q).kheap xwibf_s = some (.tcb xwrfb_st) := by
  unfold xwrfb_S; rw [updK_kheap, Function.update_of_ne (show xwibf_s ≠ xwrfb_rep by decide), updK_kheap,
    Function.update_of_ne (show xwibf_s ≠ xwibf_r by decide)]; rfl

theorem xwrfb_head (q : Priority) : XrfbHead xwibf_s xwrfb_rep xwibf_r xwibf_ps xwrfb_fault (xwrfb_S q) := by
  have unb : ∀ c y n, (xwrfb_S q).kheap c = some (.schedContext y n) → xwrfb_rep ∉ y.scReplies := fun c y n h hm => by
    have o := (xwrfb_ok q h).1
    have l := o.2.1 _ hm
    change Function.update (Function.update (xwibf_B xwrfb_st q).kheap xwibf_r (some (.tcb xwrfb_ct))) xwrfb_rep
      (some (.reply xwrfb_reply)) c = some (.schedContext y n) at h
    rw [Function.update_apply, Function.update_apply] at h
    split_ifs at h <;> try (cases h; done)
    have m := xww_mem (show (xww_objs q ++ xwibf_extra xwrfb_st).lookup c = some (.schedContext y n) from h)
    simp only [xww_objs, xwibf_extra, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      reduceCtorEq, and_false, false_or, KernelObject.schedContext.injEq] at m
    rcases m with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> cases hm
  exact { reply := ⟨_, xwrfb_kr q, rfl⟩, caller := ⟨_, xwrfb_kd q, rfl, rfl, rfl⟩, unbound := unb,
          sender := ⟨_, xwrfb_ks q, xwibf_buf _ (Or.inl rfl) _ _ _⟩,
          aligned := by decide, pd := by decide, dcur := show xwibf_r ≠ xwp_t1 by decide }

theorem xwrfb_joint : ReadsEquivX wAagSX (xwrfb_S 0) (xwrfb_S 1) ∧ AffectsEquivX wAagSX ExL.lo (xwrfb_S 0) (xwrfb_S 1) := by
  have j := xwibf_joint xwrfb_ar none
  have w := xbl_write2 j.1 j.2 xwibf_r (a := .tcb xwrfb_ct) (b := .tcb xwrfb_ct) trivial trivial (fun _ => rfl)
  exact xbl_write2 w.1 w.2 xwrfb_rep (a := .reply xwrfb_reply) (b := .reply xwrfb_reply) trivial trivial (fun _ => rfl)

def xwrfb_X (q : Priority) : State DetExt := xrfbStep (xwrfb_S q) xwibf_s xwrfb_rep xwibf_r xwibf_ps xwrfb_fault

def xwrfb_z : Tcb := xrfbNew xwrfb_fault xwibf_ps xwrfb_st { xwrfb_ct with tcbState := .inactive } xwibf_um

theorem xwrfb_shape (q : Priority) : (xwrfb_X q).kheap xwibf_r = some (.tcb xwrfb_z) ∧
    (∀ p, p ≠ xwibf_r → p ≠ xwrfb_rep → (xwrfb_X q).kheap p = (xwrfb_S q).kheap p) ∧
    (xwrfb_X q).kheap xwrfb_rep = some (.reply { xwrfb_reply with replyTcb := none }) ∧
    (xwrfb_X q).interruptIrqNode = (xwrfb_S q).interruptIrqNode ∧ (xwrfb_X q).cdt = (xwrfb_S q).cdt ∧
    (xwrfb_X q).archState = (xwrfb_S q).archState := by
  have U : xspUnlink (xwrfb_S q) xwibf_r xwrfb_rep = xbl_blockStep
      (updK (xwrfb_S q) xwrfb_rep (.reply { xwrfb_reply with replyTcb := none })) xwibf_r xwrfb_ct .inactive := by
    rw [xry_unlink_eq (xwrfb_kr q) (xwrfb_kd q)]
  have ku : (xspUnlink (xwrfb_S q) xwibf_r xwrfb_rep).kheap = Function.update (Function.update (xwrfb_S q).kheap xwrfb_rep
      (some (.reply { xwrfb_reply with replyTcb := none }))) xwibf_r (some (.tcb { xwrfb_ct with tcbState := .inactive })) := by
    rw [U, xbl_blockStep_kheap]; rfl
  have p1 : (xspUnlink (xwrfb_S q) xwibf_r xwrfb_rep).kheap xwibf_s = some (.tcb xwrfb_st) := by
    rw [ku, Function.update_of_ne (xwrfb_head q).pd, Function.update_of_ne (show xwibf_s ≠ xwrfb_rep by decide), xwrfb_ks]
  have d1 : (xspUnlink (xwrfb_S q) xwibf_r xwrfb_rep).kheap xwibf_r = some (.tcb { xwrfb_ct with tcbState := .inactive }) := by
    rw [ku, Function.update_self]
  have e : xwrfb_X q = updK (xspUnlink (xwrfb_S q) xwibf_r xwrfb_rep) xwibf_r (.tcb xwrfb_z) := by
    unfold xwrfb_X xrfbStep xwrfb_z
    rw [xix_tcbD_eq p1, xix_tcbD_eq d1]
    rfl
  have fr : ∀ (σ : State DetExt) (z : Tcb), (xbl_blockStep σ xwibf_r z .inactive).interruptIrqNode = σ.interruptIrqNode ∧
      (xbl_blockStep σ xwibf_r z .inactive).cdt = σ.cdt ∧ (xbl_blockStep σ xwibf_r z .inactive).archState = σ.archState :=
    fun σ z => by unfold xbl_blockStep; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  rw [e]
  refine ⟨by rw [updK_kheap, Function.update_self], fun p a b => ?_, ?_, ?_, ?_, ?_⟩
  · rw [updK_kheap, Function.update_of_ne a, ku, Function.update_of_ne a, Function.update_of_ne b]
  · have n : xwrfb_rep ≠ xwibf_r := by decide
    rw [updK_kheap, Function.update_of_ne n, ku, Function.update_of_ne n, Function.update_self]
  · show (xspUnlink _ _ _).interruptIrqNode = _
    rw [U]; exact (fr _ _).1
  · show (xspUnlink _ _ _).cdt = _
    rw [U]; exact (fr _ _).2.1
  · show (xspUnlink _ _ _).archState = _
    rw [U]; exact (fr _ _).2.2

theorem xwrfb_Xrefined (q : Priority) : PasRefined wAagSX (xwrfb_X q) := by
  obtain ⟨kd, ko, kr, i, c, a⟩ := xwrfb_shape q
  have zok : xws_Ok xwibf_r (.tcb xwrfb_z) := by
    have e : xwrfb_z = { xwibf_rt with tcbArch := xwrfb_z.tcbArch, tcbState := xwrfb_z.tcbState, tcbFault := none } := rfl
    have s : xwrfb_z.tcbState = .restart := by decide
    rw [e]
    refine xwrfb_tcbOk _ _ none (fun x hx => ?_) (fun _ _ _ h => ?_)
    · rw [s] at hx; simp [tcbStToAuth] at hx
    · rw [s] at h; cases h
  refine xws_refined (fun p o h => ?_) i c a
  by_cases e1 : p = xwibf_r
  · rw [e1, kd] at h; cases h; exact e1 ▸ zok
  by_cases e2 : p = xwrfb_rep
  · rw [e2, kr] at h; cases h; exact e2 ▸ ⟨fun _ h => (by cases h), fun _ _ h => by cases h⟩
  rw [ko p e1 e2] at h
  exact xwrfb_ok q h

set_option maxRecDepth 20000 in
/-- **The fault-Reply-from-a-buffer witness.** -/
theorem xwrfb_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwrfb_S 0) ∧ PasRefined wAagSX (xwrfb_S 1) ∧
    ((), xwrfb_X 0) ∈ ((doReplyTransfer xwibf_s xwrfb_rep false : SMonad DetExt Unit) (xwrfb_S 0)).1 ∧
    ((), xwrfb_X 1) ∈ ((doReplyTransfer xwibf_s xwrfb_rep false : SMonad DetExt Unit) (xwrfb_S 1)).1 ∧
    xwrfb_ct.tcbArch.tcbContext.userRegs (syscallMessage.getD 4 .faultIP) = 0 ∧
    xwrfb_z.tcbArch.tcbContext.userRegs (syscallMessage.getD 4 .faultIP) ≠ 0 ∧
    ReadsEquivX wAagSX (xwrfb_X 0) (xwrfb_X 1) ∧ AffectsEquivX wAagSX ExL.lo (xwrfb_X 0) (xwrfb_X 1) ∧
    PasRefined wAagSX (xwrfb_X 0) ∧ PasRefined wAagSX (xwrfb_X 1) ∧ xwrfb_X 0 ≠ xwrfb_X 1 := by
  have run : ∀ q, ((), xwrfb_X q) ∈ ((doReplyTransfer xwibf_s xwrfb_rep false : SMonad DetExt Unit) (xwrfb_S q)).1 :=
    fun q => by rw [xrfb_out (xwrfb_head q)]; rfl
  have j := xwrfb_joint
  have r := xrfb_reply_fault_rr wAagSX ExL.lo xwibf_s xwrfb_rep xwibf_r xwibf_ps xwrfb_fault false
    (xwp_read (p := xwibf_s) (by decide)) xwibf_snw xwibf_sread _ _ j.1 j.2 (xwrfb_head 0) (xwrfb_head 1) _ (run 0) _ (run 1)
  refine ⟨xwp_wfNI, xwrfb_pas 0, xwrfb_pas 1, run 0, run 1, by decide, by decide, r.2.1, r.2.2, xwrfb_Xrefined 0,
    xwrfb_Xrefined 1, fun e => ?_⟩
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have k : ∀ q, f ((xwrfb_X q).kheap xwp_t2) = q := fun q => by
    rw [(xwrfb_shape q).2.1 xwp_t2 (by decide) (by decide)]
    rfl
  exact (show (0 : Priority) ≠ 1 by decide) ((k 0).symm.trans ((congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e).trans (k 1)))

end

end Fl4Proofs.P4
