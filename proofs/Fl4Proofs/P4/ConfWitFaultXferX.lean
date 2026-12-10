/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, the fault-transfer witness** (non-vacuity of `xfw_handleFault_rr`).

`σXh q`: a thread `xwh_t` whose fault handler is an endpoint cap with Grant, the endpoint with the thread `xwh_d` waiting and its
Reply object. The runs differ in the hidden thread's priority. `XfwHead` holds in both runs for an unknown-syscall fault (its
message is the thread's registers), `handle_fault` has one outcome in each, `PasRefined`, and the two outcomes differ.
No [J]/[P]/[W], no premise.
-/
import Fl4Proofs.P4.ConfWitIpc2X
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.ConfIpcFaultX3

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xwh_t : ObjRef := 0xAA0000#64
def xwh_ep : ObjRef := 0xAA1000#64
def xwh_d : ObjRef := 0xAA2000#64
def xwh_r : ObjRef := 0xAA3000#64

def xwh_R : CapRights := {Rights.allowGrant}
def xwh_cap : Cap := .endpointCap xwh_ep 0 xwh_R
def xwh_f : Fault := .unknownSyscallException 0
def xwh_pl : ReceiverPayload := { receiverCanGrant := false }
def xwh_tT : Tcb := { defaultTcb xwp_loD with tcbState := .running, tcbFaultHandler := xwh_cap }
def xwh_tD : Tcb := { defaultTcb xwp_loD with tcbState := .blockedOnReceive xwh_ep (some xwh_r) xwh_pl }

def xwh_objs (q : Priority) : List (ObjRef × KernelObject) :=
  (xwh_t, .tcb xwh_tT) :: (xwh_ep, .endpoint (.recvEP [xwh_d])) :: (xwh_d, .tcb xwh_tD) ::
    (xwh_r, .reply { replyTcb := some xwh_d, replySc := none }) :: xww_objs q

def σXh (q : Priority) : State DetExt := xww_state (xwh_objs q)

theorem xwh_loT : wAagSX.objAbs xwh_t = ExL.lo := xwp_lo (by decide)
theorem xwh_loE : wAagSX.objAbs xwh_ep = ExL.lo := xwp_lo (by decide)
theorem xwh_loD : wAagSX.objAbs xwh_d = ExL.lo := xwp_lo (by decide)
theorem xwh_loR : wAagSX.objAbs xwh_r = ExL.lo := xwp_lo (by decide)

/-- The handler cap reaches the subject's label only. -/
theorem xwh_capL : xww_CapL wAagSX xwh_t xwh_cap := by
  constructor <;> simp [xwh_cap, objRefsAc, objRefs, untypedRange, capIrqsControlled, xwh_loE, xwh_loT]

/-- A subject thread of the world: its edges stay in the label, its only cap is the handler or null. -/
theorem xwh_tcbOk {p : ObjRef} (hp : wAagSX.objAbs p = ExL.lo) (x : Tcb) (hd : x.tcbDomain = xwp_loD)
    (hst : ∀ y ∈ tcbStToAuth x.tcbState, wAagSX.objAbs y.1 = ExL.lo) (hb : x.tcbBoundNotification = none)
    (hs : x.tcbSchedContext = none) (hr : ∀ ep r pl, x.tcbState = .blockedOnReceive ep (some r) pl → wAagSX.objAbs r = ExL.lo)
    (hc : ∀ i c, capOf (.tcb x) i = some c → xww_CapL wAagSX p c) : xws_Ok p (.tcb x) := by
  refine ⟨⟨by rw [hd, xwp_domLo, hp]; rfl, fun y hy => (hst y hy).trans hp.symm, fun n h => (by rw [hb] at h; cases h),
    fun s h => (by rw [hs] at h; cases h), fun ep r pl h => (hr ep r pl h).trans hp.symm⟩, hc⟩

theorem xwh_capsT {x : Tcb} (h0 : x.tcbCtable = .nullCap) (h1 : x.tcbVtable = .nullCap) (h2 : x.tcbIpcframe = .nullCap)
    (h3 : x.tcbFaultHandler = xwh_cap) (h4 : x.tcbTimeoutHandler = .nullCap) (h5 : x.tcbEpt = .nullCap) :
    ∀ i c, capOf (.tcb x) i = some c → xww_CapL wAagSX xwh_t c := by
  intro i c e
  have : c = xwh_cap ∨ c = .nullCap := by
    simp only [capOf, tcbCnodeMap, Function.update_apply, h0, h1, h2, h3, h4, h5] at e
    split_ifs at e <;> simp_all
  rcases this with rfl | rfl
  · exact xwh_capL
  · exact xws_null _

theorem xwh_clean {p : ObjRef} {x : Tcb} (h : xww_Clean (.tcb x)) : ∀ i c, capOf (.tcb x) i = some c → xww_CapL wAagSX p c :=
  fun i c e => by rw [xww_cleanCap h e]; exact xws_null p

theorem xwh_ok (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (σXh q).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xwh_objs q).lookup p = some ko from h)
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact xwh_tcbOk xwh_loT _ rfl (fun y hy => by simp [xwh_tT, tcbStToAuth] at hy) rfl rfl (fun _ _ _ h => by cases h)
      (xwh_capsT rfl rfl rfl rfl rfl rfl)
  rcases List.mem_cons.mp m with e | m
  · cases e; exact xws_cleanOk ⟨trivial, trivial⟩
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xwh_tcbOk xwh_loD _ rfl (fun y hy => ?_) rfl rfl (fun ep r pl h => ?_) (xwh_clean ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · have e : y.1 = xwh_ep := by
        simp only [xwh_tD, tcbStToAuth] at hy
        rcases hy with h | ⟨-, h⟩ <;> rw [h]
      rw [e]; exact xwh_loE
    · simp only [xwh_tD, ThreadState.blockedOnReceive.injEq, Option.some.injEq] at h
      rw [← h.2.1]; exact xwh_loR
  rcases List.mem_cons.mp m with e | m
  · cases e; exact xws_cleanOk ⟨fun t h => (by cases h; exact xwh_loD.trans xwh_loR.symm), trivial⟩
  exact xws_cleanOk (xww_objsOk q _ m)

theorem xwh_pas (q : Priority) : PasRefined wAagSX (σXh q) := xws_refined (fun _ _ h => xwh_ok q h) rfl rfl rfl
theorem xwh_k2 (q) : (σXh q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := rfl

theorem xwh_joint {q q' : Priority} (h : q ≠ q') : xwe_Joint (σXh q) (σXh q') :=
  xwe_joint (fun p hp => by
      have e := xwe_lookup q q' [] p hp
      rw [List.append_nil, List.append_nil] at e
      simp only [xwh_objs, List.lookup_cons, e]) (xwh_pas q) (xwh_pas q') (fun e => by
    have := congrArg (fun st : State DetExt => st.kheap xwp_t2) (show σXh q = σXh q' from e)
    simp only [xwh_k2, Option.some.injEq, KernelObject.tcb.injEq] at this
    exact h (congrArg Tcb.tcbPriority this))

theorem xwh_head (q) : XfwHead xwh_t xwh_ep xwh_d xwh_r 0 xwh_R xwh_f (σXh q) :=
  ⟨⟨xwh_tT, rfl, rfl, rfl⟩, ⟨[], rfl⟩, ⟨xwh_tD, xwh_pl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by decide,
    Or.inl (by simp [xwh_R])⟩

/-- Every object of the heap is local, and the rest of what `PasRefined` reads is the entry's. -/
structure XwhG (σ : State DetExt) : Prop where
  rest : σ.interruptIrqNode = (fun _ => xww_irqN) ∧ σ.cdt = (fun _ => none) ∧ σ.archState = initArchState
  obj : ∀ p ko, σ.kheap p = some ko → xws_Ok p ko

theorem XwhG.pas {σ} (h : XwhG σ) : PasRefined wAagSX σ := xws_refined h.obj h.rest.1 h.rest.2.1 h.rest.2.2

theorem XwhG.upd {σ} (h : XwhG σ) (a : ObjRef) (o : KernelObject) (ho : xws_Ok a o) : XwhG (updK σ a o) := by
  refine ⟨h.rest, fun p ko hk => ?_⟩
  rw [updK_kheap] at hk
  by_cases e : p = a
  · rw [e, Function.update_self] at hk; cases hk; rw [e]; exact ho
  · rw [Function.update_of_ne e] at hk; exact h.obj p ko hk

theorem XwhG.block {σ} (h : XwhG σ) (a : ObjRef) (x : Tcb) (ts : ThreadState) (ho : xws_Ok a (.tcb { x with tcbState := ts })) :
    XwhG (xbl_blockStep σ a x ts) := by
  have w := h.upd a _ ho
  unfold xbl_blockStep
  split_ifs
  · exact ⟨w.rest, w.obj⟩
  · exact w

theorem xwh_okD (A : ArchTcb) (ts : ThreadState) (hts : tcbStToAuth ts = ∅) (hr : ∀ ep r pl, ts ≠ .blockedOnReceive ep (some r) pl) :
    xws_Ok xwh_d (.tcb { { xwh_tD with tcbArch := A } with tcbState := ts }) :=
  xwh_tcbOk xwh_loD _ rfl (fun y hy => by rw [hts] at hy; exact hy.elim) rfl rfl (fun ep r pl h => absurd h (hr ep r pl))
    (xwh_clean ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem xwh_run (q : Priority) : ∃ a : State DetExt, handleFault (Z := DetExt) xwh_t xwh_f (σXh q) = ({((), a)}, False) ∧
    PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXh q).kheap xwp_t2 := by
  have h := xwh_head q
  refine ⟨_, xfw_out h, ?_⟩
  obtain ⟨x, xd, pl, y, hx, -, -, hst, -, -, hback, f1, t2, d2, t3, d3, r3, -, -, rt, rd, -⟩ := xfw_facts h
  obtain rfl : x = xwh_tT := by
    have e : (σXh q).kheap xwh_t = some (.tcb xwh_tT) := rfl
    rw [e] at hx; simpa using hx.symm
  have kd : (xspDeq (xfwF (σXh q) xwh_t xwh_f) xwh_ep xwh_d).kheap xwh_d = some (.tcb xwh_tD) := by
    unfold xspDeq xfwF
    rw [updK_kheap, Function.update_of_ne (by decide : xwh_d ≠ xwh_ep), updK_kheap,
      Function.update_of_ne (by decide : xwh_d ≠ xwh_t)]
    rfl
  obtain rfl : xd = xwh_tD := by rw [kd] at d2; simpa using d2.symm
  have kr : (xfwX (σXh q) xwh_t xwh_ep xwh_d xwh_f 0).kheap xwh_r = some (.reply { replyTcb := some xwh_d, replySc := none }) := by
    unfold xfwX xfxStep xspDeq xfwF
    rw [updK_kheap, Function.update_of_ne (by decide : xwh_r ≠ xwh_d), updK_kheap,
      Function.update_of_ne (by decide : xwh_r ≠ xwh_ep), updK_kheap, Function.update_of_ne (by decide : xwh_r ≠ xwh_t)]
    rfl
  obtain rfl : y = { replyTcb := some xwh_d, replySc := none } := by rw [kr] at r3; simpa using r3.symm
  have okT : xws_Ok xwh_t (.tcb { xwh_tT with tcbFault := some xwh_f }) :=
    xwh_tcbOk xwh_loT _ rfl (fun y hy => by simp [xwh_tT, tcbStToAuth] at hy) rfl rfl (fun _ _ _ h => by cases h)
      (xwh_capsT rfl rfl rfl rfl rfl rfl)
  obtain ⟨A, hA⟩ : ∃ A, xfxTcb xwh_tD { xwh_tT with tcbFault := some xwh_f } xwh_f 0 = { xwh_tD with tcbArch := A } := ⟨_, rfl⟩
  have g0 : XwhG (σXh q) := ⟨⟨rfl, rfl, rfl⟩, fun _ _ h => xwh_ok q h⟩
  have g1 : XwhG (xfwF (σXh q) xwh_t xwh_f) := by
    unfold xfwF
    rw [xix_tcbD_eq hx]
    exact g0.upd _ _ okT
  have g2 : XwhG (xspDeq (xfwF (σXh q) xwh_t xwh_f) xwh_ep xwh_d) := g1.upd _ _ (xws_cleanOk ⟨trivial, trivial⟩)
  have g3 : XwhG (xfwX (σXh q) xwh_t xwh_ep xwh_d xwh_f 0) := by
    unfold xfwX xfxStep
    rw [xix_tcbD_eq kd, xix_tcbD_eq t2, hA]
    refine g2.upd _ _ (xwh_tcbOk xwh_loD _ rfl (fun y hy => ?_) rfl rfl (fun ep r pl h => ?_)
      (xwh_clean ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
    · have e : y.1 = xwh_ep := by
        simp only [xwh_tD, tcbStToAuth] at hy
        rcases hy with h | ⟨-, h⟩ <;> rw [h]
      rw [e]; exact xwh_loE
    · simp only [xwh_tD, ThreadState.blockedOnReceive.injEq, Option.some.injEq] at h
      rw [← h.2.1]; exact xwh_loR
  have d3' : (xfwX (σXh q) xwh_t xwh_ep xwh_d xwh_f 0).kheap xwh_d = some (.tcb { xwh_tD with tcbArch := A }) := by
    rw [← hA]; exact d3
  have g4 : XwhG (xspUnlink (xfwX (σXh q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r) := by
    rw [xry_unlink_eq kr d3']
    exact (g3.upd xwh_r (.reply { replyTcb := none, replySc := none })
      (xws_cleanOk ⟨fun _ h => (by cases h), trivial⟩)).block _ _ _ (xwh_okD A .inactive rfl (fun _ _ _ h => by cases h))
  obtain ⟨-, t4, d4, -, d5⟩ := xfw_mid (e := xwh_ep) (pl := pl) t3 d3 r3 hst hback h.td rt rd
  have r4 : (xspUnlink (xfwX (σXh q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r).kheap xwh_r =
      some (.reply { replyTcb := none, replySc := none }) := by
    rw [xry_unlink_eq kr d3', xbl_blockStep_kheap, Function.update_of_ne (by decide : xwh_r ≠ xwh_d), updK_kheap,
      Function.update_self]
  have g5 : XwhG (xspPush (xspUnlink (xfwX (σXh q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r) xwh_t xwh_r) := by
    have er : xspReplyD (xspUnlink (xfwX (σXh q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r) xwh_r =
        { replyTcb := none, replySc := none } := by simp only [xspReplyD, r4]
    unfold xspPush
    rw [er, xix_tcbD_eq t4]
    refine (g4.upd xwh_r (.reply { replyTcb := some xwh_t, replySc := none })
      (xws_cleanOk ⟨fun t h => (by cases h; exact xwh_loT.trans xwh_loR.symm), trivial⟩)).block _ _ _ ?_
    refine xwh_tcbOk xwh_loT _ rfl (fun y hy => ?_) rfl rfl (fun _ _ _ h => by cases h) (xwh_capsT rfl rfl rfl rfl rfl rfl)
    have e : y.1 = xwh_r := by
      simp only [tcbStToAuth] at hy
      first
        | (rcases hy with h | ⟨-, h⟩ <;> rw [h])
        | exact hy.elim
    rw [e]; exact xwh_loR
  have d5' : (xspPush (xspUnlink (xfwX (σXh q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r) xwh_t xwh_r).kheap xwh_d =
      some (.tcb { { xwh_tD with tcbArch := A } with tcbState := .inactive }) := by rw [← hA]; exact d5
  refine ⟨?_, ?_⟩
  · unfold xfwStep xspRun
    rw [xix_tcbD_eq d5']
    exact (g5.block _ _ _ (xwh_okD A .running rfl (fun _ _ _ h => by cases h))).pas
  · unfold xfwStep xspRun xspPush
    rw [xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_d), xbl_blockStep_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwh_t), updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_r),
      xry_unlink_eq kr d3', xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_d), updK_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwh_r)]
    unfold xfwX xfxStep xspDeq xfwF
    rw [updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_d), updK_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwh_ep), updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_t)]

/-- **The fault-transfer witness.** -/
theorem xwh_gate {q q' : Priority} (h : q ≠ q') :
    PolicyWfNI wAagSX ∧ xwe_Joint (σXh q) (σXh q') ∧ wAagSX.canRead xwh_t ∧ wAagSX.canRead xwh_ep ∧
    XfwHead xwh_t xwh_ep xwh_d xwh_r 0 xwh_R xwh_f (σXh q) ∧ XfwHead xwh_t xwh_ep xwh_d xwh_r 0 xwh_R xwh_f (σXh q') ∧
    ∃ a b : State DetExt, handleFault (Z := DetExt) xwh_t xwh_f (σXh q) = ({((), a)}, False) ∧
      handleFault (Z := DetExt) xwh_t xwh_f (σXh q') = ({((), b)}, False) ∧
      PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b := by
  obtain ⟨a, a1, a2, a3⟩ := xwh_run q
  obtain ⟨b, b1, b2, b3⟩ := xwh_run q'
  refine ⟨xwp_wfNI, xwh_joint h, xwp_read (by decide), xwp_read (by decide), xwh_head q, xwh_head q', a, b, a1, b1, a2, b2,
    fun e => ?_⟩
  rw [e, b3, xwh_k2, xwh_k2] at a3
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at a3
  exact h (congrArg Tcb.tcbPriority a3).symm

end

end Fl4Proofs.P4
