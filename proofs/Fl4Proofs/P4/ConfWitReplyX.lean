/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, the I7 witness** (non-vacuity of the plain Reply and of `handle_fault` with a
null handler on `wAagSX`).

`σXy q`: the world `σX q` plus a caller without a context blocked on a Reply object. The runs differ in the hidden thread's priority.
The current thread replies to the caller (`XryHead`), and a thread with a null fault handler faults (`XfhNull`): each precondition
holds in both runs and the call has one outcome in each, `PasRefined`, and the two outcomes differ. Not witnessed here: the Reply
object with no caller and the endpoint fault handler. No [J]/[P]/[W], no premise.
-/
import Fl4Proofs.P4.ConfWitIpc2X
import Fl4Proofs.P4.ConfIpcReplyX1
import Fl4Proofs.P4.ConfIpcFaultX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xwy_r : ObjRef := 0xA80000#64
def xwy_d : ObjRef := 0xA81000#64

def xwy_tD : Tcb := { defaultTcb xwp_loD with tcbState := .blockedOnReply xwy_r }
def xwy_extra : List (ObjRef × KernelObject) :=
  [(xwy_d, .tcb xwy_tD), (xwy_r, .reply { replyTcb := some xwy_d, replySc := none })]

def σXy (q : Priority) : State DetExt := xww_state (xww_objs q ++ xwy_extra)

theorem xwy_loR : wAagSX.objAbs xwy_r = ExL.lo := xwp_lo (by decide)
theorem xwy_loD : wAagSX.objAbs xwy_d = ExL.lo := xwp_lo (by decide)

theorem xwy_ok (q : Priority) : ∀ x ∈ xww_objs q ++ xwy_extra, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact xww_objsOk q x h
  simp only [xwy_extra, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine xw2_tcbOk xwy_loD _ rfl (fun y hy => ?_) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have e : y.1 = xwy_r := by
      simp only [xwy_tD, tcbStToAuth] at hy
      first
        | (rcases hy with h | ⟨-, h⟩ <;> rw [h])
        | exact hy.elim
    rw [e]; exact xwy_loR
  · exact ⟨fun t h => (by cases h; exact xwy_loD.trans xwy_loR.symm), trivial⟩

theorem xwy_pas (q : Priority) : PasRefined wAagSX (σXy q) := xww_pasRefined (xww_local _ (xwy_ok q))
theorem xwy_k2 (q) : (σXy q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := rfl
theorem xwy_k1 (q) : (σXy q).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := rfl
theorem xwy_kd (q) : (σXy q).kheap xwy_d = some (.tcb xwy_tD) := rfl
theorem xwy_kr (q) : (σXy q).kheap xwy_r = some (.reply { replyTcb := some xwy_d, replySc := none }) := rfl

theorem xwy_joint {q q' : Priority} (h : q ≠ q') : xwe_Joint (σXy q) (σXy q') :=
  xwe_joint (fun p hp => xwe_lookup q q' xwy_extra p hp) (xwy_pas q) (xwy_pas q') (fun e => by
    have := congrArg (fun st : State DetExt => st.kheap xwp_t2) (show σXy q = σXy q' from e)
    simp only [xwy_k2, Option.some.injEq, KernelObject.tcb.injEq] at this
    exact h (congrArg Tcb.tcbPriority this))

theorem xwy_unlinkKheap (q) : (xspUnlink (σXy q) xwy_d xwy_r).kheap =
    Function.update (Function.update (σXy q).kheap xwy_r (some (.reply { replyTcb := none, replySc := none }))) xwy_d
      (some (.tcb { xwy_tD with tcbState := .inactive })) := by
  rw [xry_unlink_eq (xwy_kr q) (xwy_kd q), xbl_blockStep_kheap, updK_kheap]

theorem xwy_head (q) : XryHead xwp_t1 xwy_r xwy_d false (σXy q) where
  reply := ⟨_, xwy_kr q, rfl⟩
  caller := ⟨_, xwy_kd q, rfl, rfl, rfl⟩
  unbound x y n hk hm := by
    have m := xww_mem (show (xww_objs q ++ xwy_extra).lookup x = some (.schedContext y n) from hk)
    simp only [xww_objs, xwy_extra, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, reduceCtorEq, and_false, false_or, KernelObject.schedContext.injEq] at m
    rcases m with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [xww_sc, defaultSchedContext] at hm
  xfer := by
    have k1 : (xspUnlink (σXy q) xwy_d xwy_r).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by
      rw [xwy_unlinkKheap, Function.update_of_ne (by decide : xwp_t1 ≠ xwy_d),
        Function.update_of_ne (by decide : xwp_t1 ≠ xwy_r)]
      exact xwy_k1 q
    have kd : (xspUnlink (σXy q) xwy_d xwy_r).kheap xwy_d = some (.tcb { xwy_tD with tcbState := .inactive }) := by
      rw [xwy_unlinkKheap, Function.update_self]
    exact ⟨(by decide : xwp_t1 ≠ xwy_d), _, _, k1, kd, rfl, rfl, Or.inl rfl⟩
  dcur := by show xwy_d ≠ xwp_t1; decide

theorem xwy_okD (A : ArchTcb) (ts : ThreadState) (hts : tcbStToAuth ts = ∅) (hr : ∀ ep r pl, ts ≠ .blockedOnReceive ep (some r) pl) :
    xww_ObjL wAagSX xwy_d (.tcb { { xwy_tD with tcbArch := A } with tcbState := ts }) ∧
      xww_Clean (.tcb { { xwy_tD with tcbArch := A } with tcbState := ts }) :=
  xw2_tcbOk xwy_loD _ rfl (fun y hy => by rw [hts] at hy; exact hy.elim) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun ep r pl h => absurd h (hr ep r pl)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plain Reply: one refined outcome that keeps the hidden thread. -/
theorem xwy_reply (q : Priority) : ∃ a : State DetExt, doReplyTransfer (Z := DetExt) xwp_t1 xwy_r false (σXy q) = ({((), a)}, False) ∧
    PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXy q).kheap xwp_t2 := by
  refine ⟨_, xry_reply_plain_out (xwy_head q), ?_⟩
  have kd : (xspUnlink (σXy q) xwy_d xwy_r).kheap xwy_d = some (.tcb { xwy_tD with tcbState := .inactive }) := by
    rw [xwy_unlinkKheap, Function.update_self]
  have k1 : (xspUnlink (σXy q) xwy_d xwy_r).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by
    rw [xwy_unlinkKheap, Function.update_of_ne (by decide : xwp_t1 ≠ xwy_d), Function.update_of_ne (by decide : xwp_t1 ≠ xwy_r)]
    exact xwy_k1 q
  obtain ⟨A, hA⟩ := xwi_xfer_shape { xwy_tD with tcbState := .inactive } (xww_tcb xwp_loD xwp_n1 xwp_s1 0) 0
  have gU : Xw2G (xww_objs q ++ xwy_extra) (xspUnlink (σXy q) xwy_d xwy_r) := by
    rw [xry_unlink_eq (xwy_kr q) (xwy_kd q)]
    exact ((Xw2G.base (xwy_ok q)).upd xwy_r (.reply { replyTcb := none, replySc := none })
      ⟨fun _ h => (by cases h), trivial⟩).block _ _ _ (xwy_okD xwy_tD.tcbArch .inactive rfl (fun _ _ _ h => by cases h))
  have kx : (updK (xspUnlink (σXy q) xwy_d xwy_r) xwy_d (.tcb { { xwy_tD with tcbArch := A } with tcbState := .inactive })).kheap
      xwy_d = some (.tcb { { xwy_tD with tcbArch := A } with tcbState := .inactive }) := by rw [updK_kheap, Function.update_self]
  have e : xryStep (σXy q) xwp_t1 xwy_r xwy_d = xbl_blockStep
      (updK (xspUnlink (σXy q) xwy_d xwy_r) xwy_d (.tcb { { xwy_tD with tcbArch := A } with tcbState := .inactive })) xwy_d
      { { xwy_tD with tcbArch := A } with tcbState := .inactive } .running := by
    have e0 : xferTcb { xwy_tD with tcbState := .inactive } (xww_tcb xwp_loD xwp_n1 xwp_s1 0) 0 =
        { { xwy_tD with tcbArch := A } with tcbState := .inactive } := hA
    unfold xryStep xspRun
    rw [xix_tcbD_eq kd, xix_tcbD_eq k1, e0, xix_tcbD_eq kx]
  refine ⟨?_, ?_⟩
  · rw [e]
    exact ((gU.upd _ _ (xwy_okD A .inactive rfl (fun _ _ _ h => by cases h))).block _ _ _
      (xwy_okD A .running rfl (fun _ _ _ h => by cases h))).pas (xwy_ok q)
  · rw [e, xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwy_d), updK_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwy_d), xwy_unlinkKheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwy_d),
      Function.update_of_ne (by decide : xwp_t2 ≠ xwy_r)]

/-- A fault of the current thread, whose handler is null. -/
theorem xwy_fault (q : Priority) (f : Fault) : ∃ a : State DetExt, handleFault (Z := DetExt) xwp_t1 f (σXy q) = ({((), a)}, False) ∧
    PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXy q).kheap xwp_t2 := by
  refine ⟨_, xfh_null_eq (xwy_k1 q) rfl f, ?_, ?_⟩
  · refine ((Xw2G.base (xwy_ok q)).block _ _ _ (xw2_tcbOk (xwp_lo (by decide)) _ rfl (fun y hy => by simp [tcbStToAuth] at hy)
      (fun _ h => by cases h; exact xwp_lo (by decide)) (fun _ h => by cases h; exact xwp_lo (by decide))
      (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)).pas (xwy_ok q)
  · rw [xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwp_t1)]

/-- **The I7 witness.** -/
theorem xwy_gate {q q' : Priority} (h : q ≠ q') (f : Fault) :
    PolicyWfNI wAagSX ∧ xwe_Joint (σXy q) (σXy q') ∧ wAagSX.canRead xwp_t1 ∧
    (XryHead xwp_t1 xwy_r xwy_d false (σXy q) ∧ XryHead xwp_t1 xwy_r xwy_d false (σXy q') ∧
      ∃ a b : State DetExt, doReplyTransfer (Z := DetExt) xwp_t1 xwy_r false (σXy q) = ({((), a)}, False) ∧
        doReplyTransfer (Z := DetExt) xwp_t1 xwy_r false (σXy q') = ({((), b)}, False) ∧
        PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b) ∧
    (XfhNull xwp_t1 (σXy q) ∧ XfhNull xwp_t1 (σXy q') ∧
      ∃ a b : State DetExt, handleFault (Z := DetExt) xwp_t1 f (σXy q) = ({((), a)}, False) ∧
        handleFault (Z := DetExt) xwp_t1 f (σXy q') = ({((), b)}, False) ∧
        PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b) := by
  have differ : ∀ (a b : State DetExt), a.kheap xwp_t2 = (σXy q).kheap xwp_t2 → b.kheap xwp_t2 = (σXy q').kheap xwp_t2 →
      a ≠ b := fun a b ha hb e => by
    rw [e, hb, xwy_k2, xwy_k2] at ha
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at ha
    exact h (congrArg Tcb.tcbPriority ha).symm
  obtain ⟨a, a1, a2, a3⟩ := xwy_reply q
  obtain ⟨b, b1, b2, b3⟩ := xwy_reply q'
  obtain ⟨c, c1, c2, c3⟩ := xwy_fault q f
  obtain ⟨d, d1, d2, d3⟩ := xwy_fault q' f
  exact ⟨xwp_wfNI, xwy_joint h, xwp_read (by decide),
    ⟨xwy_head q, xwy_head q', a, b, a1, b1, a2, b2, differ a b a3 b3⟩,
    ⟨⟨_, xwy_k1 q, rfl⟩, ⟨_, xwy_k1 q', rfl⟩, c, d, c1, d1, c2, d2, differ c d c3 d3⟩⟩

end

end Fl4Proofs.P4
