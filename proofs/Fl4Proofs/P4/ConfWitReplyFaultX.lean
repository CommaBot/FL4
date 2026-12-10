/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, the I7 witness for the fault Reply** (non-vacuity of `xrf_reply_fault_rr`).

`σXz q`: the world `σX q` plus a caller without a context, blocked on a Reply object with an unknown-syscall fault (the fault whose
reply writes registers). The runs differ in the hidden thread's priority. The current thread, which has no IPC buffer, replies:
`XrfHead` holds in both runs and the call has one outcome in each, `PasRefined`, and the two outcomes differ. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitIpc2X
import Fl4Proofs.P4.ConfIpcReplyX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xwz_r : ObjRef := 0xA90000#64
def xwz_d : ObjRef := 0xA91000#64

def xwz_f : Fault := .unknownSyscallException 0
def xwz_tD : Tcb := { defaultTcb xwp_loD with tcbState := .blockedOnReply xwz_r, tcbFault := some xwz_f }
def xwz_extra : List (ObjRef × KernelObject) :=
  [(xwz_d, .tcb xwz_tD), (xwz_r, .reply { replyTcb := some xwz_d, replySc := none })]

def σXz (q : Priority) : State DetExt := xww_state (xww_objs q ++ xwz_extra)

theorem xwz_loR : wAagSX.objAbs xwz_r = ExL.lo := xwp_lo (by decide)
theorem xwz_loD : wAagSX.objAbs xwz_d = ExL.lo := xwp_lo (by decide)

theorem xwz_ok (q : Priority) : ∀ x ∈ xww_objs q ++ xwz_extra, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact xww_objsOk q x h
  simp only [xwz_extra, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine xw2_tcbOk xwz_loD _ rfl (fun y hy => ?_) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have e : y.1 = xwz_r := by
      simp only [xwz_tD, tcbStToAuth] at hy
      first
        | (rcases hy with h | ⟨-, h⟩ <;> rw [h])
        | exact hy.elim
    rw [e]; exact xwz_loR
  · exact ⟨fun t h => (by cases h; exact xwz_loD.trans xwz_loR.symm), trivial⟩

theorem xwz_pas (q : Priority) : PasRefined wAagSX (σXz q) := xww_pasRefined (xww_local _ (xwz_ok q))
theorem xwz_k2 (q) : (σXz q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := rfl
theorem xwz_k1 (q) : (σXz q).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := rfl
theorem xwz_kd (q) : (σXz q).kheap xwz_d = some (.tcb xwz_tD) := rfl
theorem xwz_kr (q) : (σXz q).kheap xwz_r = some (.reply { replyTcb := some xwz_d, replySc := none }) := rfl

theorem xwz_joint {q q' : Priority} (h : q ≠ q') : xwe_Joint (σXz q) (σXz q') :=
  xwe_joint (fun p hp => xwe_lookup q q' xwz_extra p hp) (xwz_pas q) (xwz_pas q') (fun e => by
    have := congrArg (fun st : State DetExt => st.kheap xwp_t2) (show σXz q = σXz q' from e)
    simp only [xwz_k2, Option.some.injEq, KernelObject.tcb.injEq] at this
    exact h (congrArg Tcb.tcbPriority this))

theorem xwz_head (q) : XrfHead xwp_t1 xwz_r xwz_d xwz_f (σXz q) where
  reply := ⟨_, xwz_kr q, rfl⟩
  caller := ⟨_, xwz_kd q, rfl, rfl, rfl⟩
  unbound x y n hk hm := by
    have m := xww_mem (show (xww_objs q ++ xwz_extra).lookup x = some (.schedContext y n) from hk)
    simp only [xww_objs, xwz_extra, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, reduceCtorEq, and_false, false_or, KernelObject.schedContext.injEq] at m
    rcases m with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [xww_sc, defaultSchedContext] at hm
  sender := ⟨_, xwz_k1 q, rfl⟩
  pd := by decide
  dcur := by show xwz_d ≠ xwp_t1; decide

/-- The caller with other registers, no fault, in a state with no edges. -/
theorem xwz_okD (A : ArchTcb) (ts : ThreadState) (hts : tcbStToAuth ts = ∅) (hr : ∀ ep r pl, ts ≠ .blockedOnReceive ep (some r) pl) :
    xww_ObjL wAagSX xwz_d (.tcb { { xwz_tD with tcbArch := A } with tcbFault := none, tcbState := ts }) ∧
      xww_Clean (.tcb { { xwz_tD with tcbArch := A } with tcbFault := none, tcbState := ts }) :=
  xw2_tcbOk xwz_loD _ rfl (fun y hy => by rw [hts] at hy; exact hy.elim) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun ep r pl h => absurd h (hr ep r pl)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem xwz_reply (q : Priority) : ∃ a : State DetExt, doReplyTransfer (Z := DetExt) xwp_t1 xwz_r false (σXz q) = ({((), a)}, False) ∧
    PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXz q).kheap xwp_t2 := by
  refine ⟨_, xrf_out (xwz_head q), ?_⟩
  have uk : (xspUnlink (σXz q) xwz_d xwz_r).kheap = Function.update (Function.update (σXz q).kheap xwz_r
      (some (.reply { replyTcb := none, replySc := none }))) xwz_d (some (.tcb { xwz_tD with tcbState := .inactive })) := by
    rw [xry_unlink_eq (xwz_kr q) (xwz_kd q), xbl_blockStep_kheap, updK_kheap]
  have kd : (xspUnlink (σXz q) xwz_d xwz_r).kheap xwz_d = some (.tcb { xwz_tD with tcbState := .inactive }) := by
    rw [uk, Function.update_self]
  have gU : Xw2G (xww_objs q ++ xwz_extra) (xspUnlink (σXz q) xwz_d xwz_r) := by
    rw [xry_unlink_eq (xwz_kr q) (xwz_kd q)]
    refine ((Xw2G.base (xwz_ok q)).upd xwz_r (.reply { replyTcb := none, replySc := none })
      ⟨fun _ h => (by cases h), trivial⟩).block _ _ _ ?_
    exact xw2_tcbOk xwz_loD _ rfl (fun y hy => by simp [tcbStToAuth] at hy) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · unfold xrfStep
    refine (gU.upd _ _ ?_).pas (xwz_ok q)
    rw [xix_tcbD_eq kd]
    unfold xrfNew xrfTcb xwz_f
    simp only
    rw [← Fl4Proofs.P3.Endp.sanRegs_eq]
    refine xwz_okD _ _ ?_ ?_
    · split_ifs <;> rfl
    · intro ep r pl h
      split_ifs at h <;> cases h
  · unfold xrfStep
    rw [updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwz_d), uk, Function.update_of_ne (by decide : xwp_t2 ≠ xwz_d),
      Function.update_of_ne (by decide : xwp_t2 ≠ xwz_r)]

/-- **The fault-Reply witness.** -/
theorem xwz_gate {q q' : Priority} (h : q ≠ q') :
    PolicyWfNI wAagSX ∧ xwe_Joint (σXz q) (σXz q') ∧ wAagSX.canRead xwp_t1 ∧
    XrfHead xwp_t1 xwz_r xwz_d xwz_f (σXz q) ∧ XrfHead xwp_t1 xwz_r xwz_d xwz_f (σXz q') ∧
    ∃ a b : State DetExt, doReplyTransfer (Z := DetExt) xwp_t1 xwz_r false (σXz q) = ({((), a)}, False) ∧
      doReplyTransfer (Z := DetExt) xwp_t1 xwz_r false (σXz q') = ({((), b)}, False) ∧
      PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b := by
  obtain ⟨a, a1, a2, a3⟩ := xwz_reply q
  obtain ⟨b, b1, b2, b3⟩ := xwz_reply q'
  refine ⟨xwp_wfNI, xwz_joint h, xwp_read (by decide), xwz_head q, xwz_head q', a, b, a1, b1, a2, b2, fun e => ?_⟩
  rw [e, b3, xwz_k2, xwz_k2] at a3
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at a3
  exact h (congrArg Tcb.tcbPriority a3).symm

end

end Fl4Proofs.P4
