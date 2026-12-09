/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, the IPC witness gate 2, send side** (non-vacuity of the I4 `sendIpc` branches
on the two-label policy `wAagSX`).

`σXw q r?`: the world `σX q` plus an endpoint with the thread `xw2_t3` waiting to receive (Reply object `xw2_r` when `r? = some`).
The two runs differ in the hidden thread's priority. For all of them: the joint entry facts (`PasRefined` on both sides, the
equivalences, `s ≠ t`). A plain Send (`XspRecvHead … none`) and a Call (`XspCallHead`) each have one outcome in both runs, `PasRefined`,
and the two outcomes differ. The donating heads `XsdHead` and `XcdHead` are inhabited in both runs (their outcomes are not
exhibited here). No [J]/[P]/[W], no premise.
-/
import Fl4Proofs.P4.ConfWitIpcX
import Fl4Proofs.P4.ConfIpcSendDonateX4

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xw2_ep : ObjRef := 0xA30000#64
def xw2_t3 : ObjRef := 0xA31000#64
def xw2_r : ObjRef := 0xA32000#64

def xw2_pl : ReceiverPayload := { receiverCanGrant := false }

def xw2_tcb3 (r : Option ObjRef) : Tcb := { defaultTcb xwp_loD with tcbState := .blockedOnReceive xw2_ep r xw2_pl }

def xw2_extra (r : Option ObjRef) : List (ObjRef × KernelObject) :=
  [(xw2_ep, .endpoint (.recvEP [xw2_t3])), (xw2_t3, .tcb (xw2_tcb3 r)), (xw2_r, .reply { replyTcb := some xw2_t3, replySc := none })]

def σXw (q : Priority) (r : Option ObjRef) : State DetExt := xww_state (xww_objs q ++ xw2_extra r)

theorem xw2_lo {p : ObjRef} (h : p ∉ xwp_hiObjs) : wAagSX.objAbs p = ExL.lo := xwp_lo h

theorem xw2_loEp : wAagSX.objAbs xw2_ep = ExL.lo := xw2_lo (by decide)
theorem xw2_lo3 : wAagSX.objAbs xw2_t3 = ExL.lo := xw2_lo (by decide)
theorem xw2_loR : wAagSX.objAbs xw2_r = ExL.lo := xw2_lo (by decide)
theorem xw2_lo1 : wAagSX.objAbs xwp_t1 = ExL.lo := xw2_lo (by decide)
theorem xw2_loN : wAagSX.objAbs xwp_n1 = ExL.lo := xw2_lo (by decide)
theorem xw2_loS : wAagSX.objAbs xwp_s1 = ExL.lo := xw2_lo (by decide)

/-- A subject thread whose edges all stay in the subject's label. -/
theorem xw2_tcbOk {p : ObjRef} (hp : wAagSX.objAbs p = ExL.lo) (x : Tcb) (hd : x.tcbDomain = xwp_loD)
    (hst : ∀ y ∈ tcbStToAuth x.tcbState, wAagSX.objAbs y.1 = ExL.lo)
    (hb : ∀ n, x.tcbBoundNotification = some n → wAagSX.objAbs n = ExL.lo)
    (hs : ∀ s, x.tcbSchedContext = some s → wAagSX.objAbs s = ExL.lo)
    (hr : ∀ ep r pl, x.tcbState = .blockedOnReceive ep (some r) pl → wAagSX.objAbs r = ExL.lo)
    (hc : xww_Clean (.tcb x)) : xww_ObjL wAagSX p (.tcb x) ∧ xww_Clean (.tcb x) := by
  refine ⟨⟨?_, fun y hy => (hst y hy).trans hp.symm, fun n h => (hb n h).trans hp.symm, fun s h => (hs s h).trans hp.symm,
    fun ep r pl h => (hr ep r pl h).trans hp.symm⟩, hc⟩
  rw [hd, xwp_domLo, hp]; rfl

theorem xw2_ok (q : Priority) (r : Option ObjRef) (hr : r = none ∨ r = some xw2_r) :
    ∀ x ∈ xww_objs q ++ xw2_extra r, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact xww_objsOk q x h
  simp only [xw2_extra, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨trivial, trivial⟩
  · refine xw2_tcbOk xw2_lo3 _ rfl (fun y hy => ?_) (fun _ h => by cases h) (fun _ h => by cases h) (fun ep r' pl h => ?_)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases hr with rfl | rfl <;>
        simp only [xw2_tcb3, tcbStToAuth, Set.mem_setOf_eq] at hy <;>
        rcases hy with hy | ⟨hy, -⟩ | ⟨hy, -⟩ <;> first | (rw [hy]; simp [xw2_loEp, xw2_loR]) | (cases hy) | skip
    · rcases hr with rfl | rfl
      · cases h
      · simp only [xw2_tcb3, ThreadState.blockedOnReceive.injEq, Option.some.injEq] at h
        rw [← h.2.1]; exact xw2_loR
  · exact ⟨fun t h => by cases h; exact xw2_lo3.trans xw2_loR.symm, trivial⟩

/-! ### Entry facts -/

theorem xw2_k1 (q r) : (σXw q r).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := rfl
theorem xw2_k2 (q r) : (σXw q r).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := rfl
theorem xw2_kS (q r) : (σXw q r).kheap xwp_s1 = some (.schedContext (xww_sc xwp_t1) 0) := rfl
theorem xw2_kE (q r) : (σXw q r).kheap xw2_ep = some (.endpoint (.recvEP [xw2_t3])) := rfl
theorem xw2_k3 (q r) : (σXw q r).kheap xw2_t3 = some (.tcb (xw2_tcb3 r)) := rfl
theorem xw2_kR (q r) : (σXw q r).kheap xw2_r = some (.reply { replyTcb := some xw2_t3, replySc := none }) := rfl

theorem xw2_ne {q q' : Priority} (h : q ≠ q') (r) : σXw q r ≠ σXw q' r := fun e => by
  have := congrArg (fun s : State DetExt => s.kheap xwp_t2) e
  simp only [xw2_k2, Option.some.injEq, KernelObject.tcb.injEq] at this
  exact h (congrArg Tcb.tcbPriority this)

theorem xw2_joint {q q' : Priority} (h : q ≠ q') (r) (hr : r = none ∨ r = some xw2_r) : xwe_Joint (σXw q r) (σXw q' r) :=
  xwe_joint (fun p hp => xwe_lookup q q' (xw2_extra r) p hp) (xww_pasRefined (xww_local _ (xw2_ok q r hr)))
    (xww_pasRefined (xww_local _ (xw2_ok q' r hr))) (xw2_ne h r)

theorem xw2_head (q r) : XspRecvHead xwp_t1 xw2_ep xw2_t3 false r (σXw q r) where
  ep := ⟨[], xw2_kE q r⟩
  xfer := ⟨(by decide : xwp_t1 ≠ xw2_t3), _, _, xw2_k1 q r, xw2_k3 q r, rfl, rfl, Or.inl rfl⟩
  dest x hx := by
    rw [xw2_k3] at hx
    obtain rfl : xw2_tcb3 r = x := by simpa using hx
    exact ⟨⟨xw2_pl, rfl⟩, rfl⟩

theorem xw2_callHead (q) : XspCallHead xwp_t1 xw2_ep xw2_t3 xw2_r false (σXw q (some xw2_r)) :=
  { xw2_head q (some xw2_r) with reply := ⟨_, xw2_kR q _, rfl⟩ }

theorem xw2_owns (q r) : ∀ x, (σXw q r).kheap xwp_t1 = some (.tcb x) → x.tcbSchedContext = some xwp_s1 := fun x hx => by
  rw [xw2_k1] at hx
  obtain rfl : xww_tcb xwp_loD xwp_n1 xwp_s1 0 = x := by simpa using hx
  rfl

theorem xw2_quietSw (q r) : SwOkX wAagSX (σXw q r) ∧ XsdSwSc wAagSX (σXw q r) :=
  have e : (σXw q r).schedulerAction = .resumeCurThread := rfl
  ⟨fun _ h => (by rw [e] at h; cases h), fun _ _ _ h => (by rw [e] at h; cases h)⟩

theorem xw2_donHead (q) : XsdHead wAagSX xwp_t1 xw2_ep xw2_t3 false xwp_s1 (σXw q none) :=
  { xw2_head q none with
    owns := xw2_owns q none, ctx := ⟨_, _, xw2_kS q none, rfl⟩, dcur := (by show xw2_t3 ≠ xwp_t1; decide),
    swok := (xw2_quietSw q none).1, swsc := (xw2_quietSw q none).2 }

theorem xw2_callDonHead (q) : XcdHead wAagSX xwp_t1 xw2_ep xw2_t3 xw2_r false xwp_s1 (σXw q (some xw2_r)) :=
  { xw2_callHead q with
    owns := xw2_owns q _, ctx := ⟨_, _, xw2_kS q _, rfl, fun _ _ h => by cases h⟩, dcur := (by show xw2_t3 ≠ xwp_t1; decide),
    swok := (xw2_quietSw q _).1, swsc := (xw2_quietSw q _).2 }

/-! ### Outcomes stay refined -/

/-- What `PasRefined` reads of an outcome: the base world's CDT, IRQ nodes and arch state, and local objects. -/
structure Xw2G (objs : List (ObjRef × KernelObject)) (σ : State DetExt) : Prop where
  cdt : σ.cdt = (xww_state (Z := DetExt) objs).cdt
  irq : σ.interruptIrqNode = (xww_state (Z := DetExt) objs).interruptIrqNode
  arch : σ.archState = (xww_state (Z := DetExt) objs).archState
  obj : ∀ p ko, σ.kheap p = some ko → xww_ObjL wAagSX p ko ∧ xww_Clean ko

theorem Xw2G.base {objs} (h : ∀ x ∈ objs, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2) : Xw2G objs (xww_state objs) :=
  ⟨rfl, rfl, rfl, fun _ _ hk => h _ (xww_mem hk)⟩

theorem Xw2G.pas {objs σ} (h : Xw2G objs σ) (ho : ∀ x ∈ objs, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2) : PasRefined wAagSX σ :=
  xwi_pas objs ho h.cdt h.irq h.arch h.obj

theorem Xw2G.upd {objs σ} (h : Xw2G objs σ) (a : ObjRef) (o : KernelObject) (ho : xww_ObjL wAagSX a o ∧ xww_Clean o) :
    Xw2G objs (updK σ a o) := by
  refine ⟨h.cdt, h.irq, h.arch, fun p ko hk => ?_⟩
  rw [updK_kheap] at hk
  by_cases e : p = a
  · rw [e, Function.update_self] at hk; cases hk; rw [e]; exact ho
  · rw [Function.update_of_ne e] at hk; exact h.obj p ko hk

theorem Xw2G.block {objs σ} (h : Xw2G objs σ) (a : ObjRef) (x : Tcb) (ts : ThreadState)
    (ho : xww_ObjL wAagSX a (.tcb { x with tcbState := ts }) ∧ xww_Clean (.tcb { x with tcbState := ts })) :
    Xw2G objs (xbl_blockStep σ a x ts) := by
  have w := h.upd a _ ho
  unfold xbl_blockStep
  split_ifs
  · exact ⟨w.cdt, w.irq, w.arch, w.obj⟩
  · exact w

/-- The receiver after the transfer and a change of state with no edges, and with no context. -/
theorem xw2_ok3 (A : ArchTcb) (r : Option ObjRef) (ts : ThreadState) (hts : tcbStToAuth ts = ∅)
    (hr : ∀ ep r' pl, ts ≠ .blockedOnReceive ep (some r') pl) :
    xww_ObjL wAagSX xw2_t3 (.tcb { { xw2_tcb3 r with tcbArch := A } with tcbState := ts }) ∧
      xww_Clean (.tcb { { xw2_tcb3 r with tcbArch := A } with tcbState := ts }) :=
  xw2_tcbOk xw2_lo3 _ rfl (fun y hy => by rw [hts] at hy; exact hy.elim) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun ep r' pl h => absurd h (hr ep r' pl)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After dequeue and transfer. -/
theorem xw2_xfer (q : Priority) (r : Option ObjRef) (hr : r = none ∨ r = some xw2_r) (badge : Badge) :
    ∃ A, (xspXfer (σXw q r) xwp_t1 xw2_ep xw2_t3 badge).kheap xw2_t3 = some (.tcb { xw2_tcb3 r with tcbArch := A }) ∧
      Xw2G (xww_objs q ++ xw2_extra r) (xspXfer (σXw q r) xwp_t1 xw2_ep xw2_t3 badge) := by
  have k : (xspDeq (σXw q r) xw2_ep xw2_t3).kheap xw2_t3 = some (.tcb (xw2_tcb3 r)) := by
    unfold xspDeq; rw [updK_kheap, Function.update_of_ne (by decide : xw2_t3 ≠ xw2_ep)]; exact xw2_k3 q r
  obtain ⟨A, hA⟩ := xwi_xfer_shape (xw2_tcb3 r) (xix_tcbD (xspDeq (σXw q r) xw2_ep xw2_t3) xwp_t1) badge
  have e : xspXfer (σXw q r) xwp_t1 xw2_ep xw2_t3 badge =
      updK (xspDeq (σXw q r) xw2_ep xw2_t3) xw2_t3 (.tcb { xw2_tcb3 r with tcbArch := A }) := by
    unfold xspXfer; rw [xix_tcbD_eq k, hA]
  refine ⟨A, by rw [e, updK_kheap, Function.update_self], ?_⟩
  rw [e]
  have g : Xw2G (xww_objs q ++ xw2_extra r) (xspDeq (σXw q r) xw2_ep xw2_t3) :=
    (Xw2G.base (xw2_ok q r hr)).upd _ _ ⟨trivial, trivial⟩
  have o := xw2_ok q r hr (xw2_t3, .tcb (xw2_tcb3 r)) (by simp [xw2_extra])
  exact g.upd _ _ o

/-- The plain Send: one refined outcome that keeps the hidden thread. -/
theorem xw2_plain (q : Priority) (badge : Badge) : ∃ a : State DetExt,
    sendIpc (Z := DetExt) true false badge false false false xwp_t1 xw2_ep (σXw q none) = ({((), a)}, False) ∧
      PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXw q none).kheap xwp_t2 := by
  refine ⟨_, xsp_sendIpc_plain_out (xw2_head q none) true badge false, ?_, ?_⟩
  · obtain ⟨A, k, g⟩ := xw2_xfer q none (Or.inl rfl) badge
    unfold xspPlain xspRun
    rw [xix_tcbD_eq k]
    exact (g.block _ _ _ (xw2_ok3 A none .running rfl (fun _ _ _ h => by cases h))).pas (xw2_ok q none (Or.inl rfl))
  · have ha := (xsp_prefix_facts (xw2_head q none) badge).2.2.2
    obtain ⟨x, hx, -⟩ := ha.dest
    unfold xspPlain xspRun
    rw [xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xw2_t3),
      ha.rest xwp_t2 (by decide) (by decide)]

/-- The Call: unlink, push on the Reply object, run the receiver. -/
theorem xw2_call (q : Priority) (badge : Badge) : ∃ a : State DetExt,
    sendIpc (Z := DetExt) true true badge false true false xwp_t1 xw2_ep (σXw q (some xw2_r)) = ({((), a)}, False) ∧
      PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXw q (some xw2_r)).kheap xwp_t2 := by
  have h := xw2_callHead q
  refine ⟨_, xsp_sendIpc_call_out h (Or.inr rfl) true badge, ?_⟩
  obtain ⟨A, k, g⟩ := xw2_xfer q (some xw2_r) (Or.inr rfl) badge
  have ha := (xsp_prefix_facts h.toXspRecvHead badge).2.2.2
  generalize hu : xspXfer (σXw q (some xw2_r)) xwp_t1 xw2_ep xw2_t3 badge = u at *
  have k1 : u.kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) :=
    (ha.rest xwp_t1 (by decide) (by decide)).trans (xw2_k1 q _)
  have kr : u.kheap xw2_r = some (.reply { replyTcb := some xw2_t3, replySc := none }) :=
    (ha.rest xw2_r (by decide) (by decide)).trans (xw2_kR q _)
  have er : xspReplyD u xw2_r = { replyTcb := some xw2_t3, replySc := none } := by simp only [xspReplyD, kr]
  have gU : Xw2G (xww_objs q ++ xw2_extra (some xw2_r)) (xspUnlink u xw2_t3 xw2_r) := by
    unfold xspUnlink
    rw [xix_tcbD_eq k, er]
    exact (g.upd xw2_r (.reply { replyTcb := none, replySc := none }) ⟨fun _ h => (by cases h), trivial⟩).block _ _ _
      (xw2_ok3 A (some xw2_r) .inactive rfl (fun _ _ _ h => by cases h))
  have uk : (xspUnlink u xw2_t3 xw2_r).kheap = Function.update (Function.update u.kheap xw2_r
      (some (.reply { replyTcb := none, replySc := none }))) xw2_t3
      (some (.tcb { { xw2_tcb3 (some xw2_r) with tcbArch := A } with tcbState := .inactive })) := by
    unfold xspUnlink; rw [xbl_blockStep_kheap, xix_tcbD_eq k, er, updK_kheap]
  have u1 : (xspUnlink u xw2_t3 xw2_r).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by
    rw [uk, Function.update_of_ne (by decide : xwp_t1 ≠ xw2_t3), Function.update_of_ne (by decide : xwp_t1 ≠ xw2_r)]
    exact k1
  have ur : (xspUnlink u xw2_t3 xw2_r).kheap xw2_r = some (.reply { replyTcb := none, replySc := none }) := by
    rw [uk, Function.update_of_ne (by decide : xw2_r ≠ xw2_t3), Function.update_self]
  have gP : Xw2G (xww_objs q ++ xw2_extra (some xw2_r)) (xspPush (xspUnlink u xw2_t3 xw2_r) xwp_t1 xw2_r) := by
    unfold xspPush
    have er' : xspReplyD (xspUnlink u xw2_t3 xw2_r) xw2_r = { replyTcb := none, replySc := none } := by simp only [xspReplyD, ur]
    rw [xix_tcbD_eq u1, er']
    refine (gU.upd xw2_r (.reply { replyTcb := some xwp_t1, replySc := none })
      ⟨fun t h => by cases h; exact xw2_lo1.trans xw2_loR.symm, trivial⟩).block _ _ _ ?_
    refine xw2_tcbOk xw2_lo1 _ rfl (fun y hy => ?_) (fun _ h => by cases h; exact xw2_loN)
      (fun _ h => by cases h; exact xw2_loS) (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [tcbStToAuth, Set.mem_setOf_eq] at hy
    rcases hy with hy | ⟨hy, -⟩ | ⟨hy, -⟩ <;> first | (rw [hy]; exact xw2_loR) | (cases hy)
  have pk : (xspPush (xspUnlink u xw2_t3 xw2_r) xwp_t1 xw2_r).kheap xw2_t3 =
      some (.tcb { { xw2_tcb3 (some xw2_r) with tcbArch := A } with tcbState := .inactive }) := by
    unfold xspPush
    rw [xbl_blockStep_kheap, Function.update_of_ne (by decide : xw2_t3 ≠ xwp_t1), updK_kheap,
      Function.update_of_ne (by decide : xw2_t3 ≠ xw2_r), uk, Function.update_self]
  constructor
  · unfold xspCall xspRun
    rw [hu, xix_tcbD_eq pk]
    exact (gP.block _ _ _ (xw2_ok3 A (some xw2_r) .running rfl (fun _ _ _ h => by cases h))).pas (xw2_ok q _ (Or.inr rfl))
  · unfold xspCall xspRun xspPush
    rw [hu, xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xw2_t3), xbl_blockStep_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwp_t1), updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xw2_r), uk,
      Function.update_of_ne (by decide : xwp_t2 ≠ xw2_t3), Function.update_of_ne (by decide : xwp_t2 ≠ xw2_r)]
    exact ha.rest xwp_t2 (by decide) (by decide)

/-- **The send-side witness gate.** -/
theorem xw2_gate {q q' : Priority} (h : q ≠ q') (badge : Badge) :
    PolicyWfNI wAagSX ∧
    (xwe_Joint (σXw q none) (σXw q' none) ∧ XspRecvHead xwp_t1 xw2_ep xw2_t3 false none (σXw q none) ∧
      XsdHead wAagSX xwp_t1 xw2_ep xw2_t3 false xwp_s1 (σXw q none) ∧ XsdHead wAagSX xwp_t1 xw2_ep xw2_t3 false xwp_s1 (σXw q' none) ∧
      ∃ a b : State DetExt, sendIpc (Z := DetExt) true false badge false false false xwp_t1 xw2_ep (σXw q none) = ({((), a)}, False) ∧
        sendIpc (Z := DetExt) true false badge false false false xwp_t1 xw2_ep (σXw q' none) = ({((), b)}, False) ∧
        PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b) ∧
    (xwe_Joint (σXw q (some xw2_r)) (σXw q' (some xw2_r)) ∧
      XcdHead wAagSX xwp_t1 xw2_ep xw2_t3 xw2_r false xwp_s1 (σXw q (some xw2_r)) ∧
      XcdHead wAagSX xwp_t1 xw2_ep xw2_t3 xw2_r false xwp_s1 (σXw q' (some xw2_r)) ∧
      ∃ a b : State DetExt,
        sendIpc (Z := DetExt) true true badge false true false xwp_t1 xw2_ep (σXw q (some xw2_r)) = ({((), a)}, False) ∧
        sendIpc (Z := DetExt) true true badge false true false xwp_t1 xw2_ep (σXw q' (some xw2_r)) = ({((), b)}, False) ∧
        PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b) := by
  have differ : ∀ (r : Option ObjRef) (a b : State DetExt), a.kheap xwp_t2 = (σXw q r).kheap xwp_t2 →
      b.kheap xwp_t2 = (σXw q' r).kheap xwp_t2 → a ≠ b := fun r a b ha hb e => by
    rw [e, hb, xw2_k2, xw2_k2] at ha
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at ha
    exact h (congrArg Tcb.tcbPriority ha).symm
  obtain ⟨a, a1, a2, a3⟩ := xw2_plain q badge
  obtain ⟨b, b1, b2, b3⟩ := xw2_plain q' badge
  obtain ⟨c, c1, c2, c3⟩ := xw2_call q badge
  obtain ⟨d, d1, d2, d3⟩ := xw2_call q' badge
  exact ⟨xwp_wfNI,
    ⟨xw2_joint h none (Or.inl rfl), xw2_head q none, xw2_donHead q, xw2_donHead q', a, b, a1, b1, a2, b2, differ none a b a3 b3⟩,
    ⟨xw2_joint h _ (Or.inr rfl), xw2_callDonHead q, xw2_callDonHead q', c, d, c1, d1, c2, d2, differ _ c d c3 d3⟩⟩

end

end Fl4Proofs.P4
