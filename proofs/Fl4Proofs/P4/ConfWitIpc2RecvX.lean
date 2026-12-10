/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, the IPC witness gate 2, receive side** (non-vacuity of the I4 `receiveIpc`
branches on `wAagSX`).

`σXr q pl sco`: the world `σX q` plus an endpoint with the thread `xw3_t3` waiting to send with payload `pl` and context `sco`, an
idle-bound receiver `xw3_t4` without context, a free Reply object and a context naming the sender. A plain receive
(`XrpHead`) and the receive of a Call (`XrpCallWait`) each have one outcome in both runs, `PasRefined`, and the two outcomes
differ. The heads with a sender context, `XrdScHead` and `XrdCallHead`, are inhabited in both runs (outcomes not exhibited here).
Not witnessed here: the no-sender and bound-notification arms of the stitched tops. No [J]/[P]/[W], no premise.
-/
import Fl4Proofs.P4.ConfWitIpc2X
import Fl4Proofs.P4.ConfIpcRecvDonTopX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xw3_ep : ObjRef := 0xA40000#64
def xw3_t3 : ObjRef := 0xA41000#64
def xw3_t4 : ObjRef := 0xA42000#64
def xw3_r : ObjRef := 0xA43000#64
def xw3_sc : ObjRef := 0xA44000#64

def xw3_pl (call : Bool) : SenderPayload :=
  { senderBadge := 7, senderCanGrant := false, senderCanGrantReply := call, senderIsCall := call }

def xw3_snd (call : Bool) (sco : Option ObjRef) : Tcb :=
  { defaultTcb xwp_loD with tcbState := .blockedOnSend xw3_ep (xw3_pl call), tcbSchedContext := sco }
def xw3_rcv : Tcb := { defaultTcb xwp_loD with tcbState := .running }

def xw3_extra (call : Bool) (sco : Option ObjRef) : List (ObjRef × KernelObject) :=
  [(xw3_ep, .endpoint (.sendEP [xw3_t3])), (xw3_t3, .tcb (xw3_snd call sco)), (xw3_t4, .tcb xw3_rcv),
   (xw3_r, .reply { replyTcb := none, replySc := none }), (xw3_sc, .schedContext (xww_sc xw3_t3) 0)]

def σXr (q : Priority) (call : Bool) (sco : Option ObjRef) : State DetExt := xww_state (xww_objs q ++ xw3_extra call sco)

theorem xw3_loEp : wAagSX.objAbs xw3_ep = ExL.lo := xw2_lo (by decide)
theorem xw3_lo3 : wAagSX.objAbs xw3_t3 = ExL.lo := xw2_lo (by decide)
theorem xw3_lo4 : wAagSX.objAbs xw3_t4 = ExL.lo := xw2_lo (by decide)
theorem xw3_loR : wAagSX.objAbs xw3_r = ExL.lo := xw2_lo (by decide)
theorem xw3_loS : wAagSX.objAbs xw3_sc = ExL.lo := xw2_lo (by decide)

theorem xw3_ok (q : Priority) (call : Bool) (sco : Option ObjRef) (hs : sco = none ∨ sco = some xw3_sc) :
    ∀ x ∈ xww_objs q ++ xw3_extra call sco, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact xww_objsOk q x h
  simp only [xw3_extra, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨trivial, trivial⟩
  · refine xw2_tcbOk xw3_lo3 _ rfl (fun y hy => ?_) (fun _ h => by cases h) (fun s h => ?_) (fun _ _ _ h => by cases h)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have e : y.1 = xw3_ep := by
        simp only [xw3_snd, tcbStToAuth] at hy
        rcases hy with h | ⟨-, h | h⟩ | ⟨-, h⟩ <;> rw [h]
      rw [e]; exact xw3_loEp
    · rcases hs with rfl | rfl
      · cases h
      · cases h; exact xw3_loS
  · exact xw2_tcbOk xw3_lo4 _ rfl (fun y hy => by simp [xw3_rcv, tcbStToAuth] at hy) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨fun t h => (by cases h), trivial⟩
  · exact ⟨⟨fun t h => (by cases h; exact xw3_lo3.trans xw3_loS.symm), fun r h => absurd h (by simp [xww_sc, defaultSchedContext]),
      fun t h => (by cases h)⟩, trivial⟩

theorem xw3_k2 (q c s) : (σXr q c s).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := rfl
theorem xw3_kE (q c s) : (σXr q c s).kheap xw3_ep = some (.endpoint (.sendEP [xw3_t3])) := rfl
theorem xw3_k3 (q c s) : (σXr q c s).kheap xw3_t3 = some (.tcb (xw3_snd c s)) := rfl
theorem xw3_k4 (q c s) : (σXr q c s).kheap xw3_t4 = some (.tcb xw3_rcv) := rfl
theorem xw3_kR (q c s) : (σXr q c s).kheap xw3_r = some (.reply { replyTcb := none, replySc := none }) := rfl
theorem xw3_kS (q c s) : (σXr q c s).kheap xw3_sc = some (.schedContext (xww_sc xw3_t3) 0) := rfl

theorem xw3_joint {q q' : Priority} (h : q ≠ q') (c : Bool) (s : Option ObjRef) (hs : s = none ∨ s = some xw3_sc) :
    xwe_Joint (σXr q c s) (σXr q' c s) :=
  xwe_joint (fun p hp => xwe_lookup q q' (xw3_extra c s) p hp) (xww_pasRefined (xww_local _ (xw3_ok q c s hs)))
    (xww_pasRefined (xww_local _ (xw3_ok q' c s hs))) (fun e => by
      have := congrArg (fun st : State DetExt => st.kheap xwp_t2) (show σXr q c s = σXr q' c s from e)
      simp only [xw3_k2, Option.some.injEq, KernelObject.tcb.injEq] at this
      exact h (congrArg Tcb.tcbPriority this))

theorem xw3_head (q : Priority) (c : Bool) (s : Option ObjRef) : XrpHeadG xw3_t4 xw3_ep xw3_t3 (xw3_pl c) s (σXr q c s) where
  ep := ⟨[], xw3_kE q c s⟩
  xfer := ⟨(by decide : xw3_t3 ≠ xw3_t4), _, _, xw3_k3 q c s, xw3_k4 q c s, rfl, rfl, Or.inl rfl⟩
  sender x hx := by
    rw [xw3_k3] at hx
    obtain rfl : xw3_snd c s = x := by simpa using hx
    exact ⟨rfl, rfl⟩
  unbound x hx := by
    rw [xw3_k4] at hx
    obtain rfl : xw3_rcv = x := by simpa using hx
    exact Or.inl rfl

theorem xw3_callWait (q : Priority) : XrpCallWait xw3_t4 xw3_ep xw3_t3 xw3_r (xw3_pl true) (σXr q true none) :=
  { xw3_head q true none with reply := ⟨_, xw3_kR q _ _, rfl⟩ }

theorem xw3_quietSw (q c s) : SwOkX wAagSX (σXr q c s) ∧ XsdSwSc wAagSX (σXr q c s) :=
  have e : (σXr q c s).schedulerAction = .resumeCurThread := rfl
  ⟨fun _ h => (by rw [e] at h; cases h), fun _ _ _ h => (by rw [e] at h; cases h)⟩

theorem xw3_scHead (q) : XrdScHead wAagSX xw3_t4 xw3_ep xw3_t3 (xw3_pl false) xw3_sc (σXr q false (some xw3_sc)) :=
  { xw3_head q false (some xw3_sc) with
    ctx := ⟨_, _, xw3_kS q _ _⟩, dcur := (by show xw3_t3 ≠ xwp_t1; decide), notCall := rfl,
    swok := (xw3_quietSw q _ _).1, swsc := (xw3_quietSw q _ _).2 }

theorem xw3_callDonHead (q) : XrdCallHead wAagSX xw3_t4 xw3_ep xw3_t3 xw3_r (xw3_pl true) xw3_sc (σXr q true (some xw3_sc)) :=
  { xw3_head q true (some xw3_sc) with
    reply := ⟨_, xw3_kR q _ _, rfl⟩,
    ctx := ⟨_, _, xw3_kS q _ _, rfl, fun _ _ h => by cases h⟩,
    calleeNoSc := fun x hx => by
      rw [xw3_k4] at hx
      obtain rfl : xw3_rcv = x := by simpa using hx
      rfl,
    isCall := rfl, grant := Or.inr rfl, swok := (xw3_quietSw q _ _).1, swsc := (xw3_quietSw q _ _).2 }

/-! ### Outcomes -/

/-- After dequeue and transfer. -/
theorem xw3_rx (q : Priority) (c : Bool) (badge : Badge) :
    Xw2G (xww_objs q ++ xw3_extra c none) (xrpRx (σXr q c none) xw3_t4 xw3_ep xw3_t3 badge) := by
  have k3 : (xspDeq (σXr q c none) xw3_ep xw3_t3).kheap xw3_t3 = some (.tcb (xw3_snd c none)) := by
    unfold xspDeq; rw [updK_kheap, Function.update_of_ne (by decide : xw3_t3 ≠ xw3_ep)]; exact xw3_k3 q c none
  have k4 : (xspDeq (σXr q c none) xw3_ep xw3_t3).kheap xw3_t4 = some (.tcb xw3_rcv) := by
    unfold xspDeq; rw [updK_kheap, Function.update_of_ne (by decide : xw3_t4 ≠ xw3_ep)]; exact xw3_k4 q c none
  obtain ⟨A, hA⟩ := xwi_xfer_shape xw3_rcv (xw3_snd c none) badge
  unfold xrpRx
  rw [xix_tcbD_eq k3, xix_tcbD_eq k4, hA]
  have g : Xw2G (xww_objs q ++ xw3_extra c none) (xspDeq (σXr q c none) xw3_ep xw3_t3) :=
    (Xw2G.base (xw3_ok q c none (Or.inl rfl))).upd _ _ ⟨trivial, trivial⟩
  exact g.upd xw3_t4 (.tcb { xw3_rcv with tcbArch := A }) (xw3_ok q c none (Or.inl rfl) (xw3_t4, .tcb xw3_rcv) (by simp [xw3_extra]))

theorem xw3_sndKept (q : Priority) (c : Bool) (badge : Badge) :
    (xrpRx (σXr q c none) xw3_t4 xw3_ep xw3_t3 badge).kheap xw3_t3 = some (.tcb (xw3_snd c none)) ∧
    (xrpRx (σXr q c none) xw3_t4 xw3_ep xw3_t3 badge).kheap xwp_t2 = (σXr q c none).kheap xwp_t2 := by
  have f := xrp_facts_g (xw3_head q c none)
  exact ⟨(f.rest xw3_t3 (by decide) (by decide)).trans (xw3_k3 q c none), f.rest xwp_t2 (by decide) (by decide)⟩

theorem xw3_plain (q : Priority) (R : CapRights) : ∃ a : State DetExt,
    receiveIpc (Z := DetExt) xw3_t4 (.endpointCap xw3_ep 0 R) true .nullCap (σXr q false none) = ({((), a)}, False) ∧
      PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXr q false none).kheap xwp_t2 := by
  refine ⟨_, xrp_plain_out (xw3_head q false none) rfl 0 R true, ?_⟩
  obtain ⟨k, t2⟩ := xw3_sndKept q false (xw3_pl false).senderBadge
  have g := xw3_rx q false (xw3_pl false).senderBadge
  unfold xspRun
  rw [xix_tcbD_eq k]
  refine ⟨(g.block _ _ _ (xw2_tcbOk xw3_lo3 _ rfl (fun y hy => by simp [tcbStToAuth] at hy) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ _ h => by cases h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)).pas (xw3_ok q _ _ (Or.inl rfl)), ?_⟩
  rw [xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xw3_t3)]
  exact t2

theorem xw3_call (q : Priority) (R m : CapRights) : ∃ a : State DetExt,
    receiveIpc (Z := DetExt) xw3_t4 (.endpointCap xw3_ep 0 R) true (.replyCap xw3_r m) (σXr q true none) = ({((), a)}, False) ∧
      PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXr q true none).kheap xwp_t2 := by
  refine ⟨_, xrp_call_out (xw3_callWait q) rfl (Or.inr rfl) 0 R m true, ?_⟩
  obtain ⟨k, t2⟩ := xw3_sndKept q true (xw3_pl true).senderBadge
  have g := xw3_rx q true (xw3_pl true).senderBadge
  have kr : (xrpRx (σXr q true none) xw3_t4 xw3_ep xw3_t3 (xw3_pl true).senderBadge).kheap xw3_r =
      some (.reply { replyTcb := none, replySc := none }) :=
    ((xrp_facts_g (xw3_head q true none)).rest xw3_r (by decide) (by decide)).trans (xw3_kR q _ _)
  generalize xrpRx (σXr q true none) xw3_t4 xw3_ep xw3_t3 (xw3_pl true).senderBadge = u at *
  have er : xspReplyD u xw3_r = { replyTcb := none, replySc := none } := by simp only [xspReplyD, kr]
  unfold xspPush
  rw [xix_tcbD_eq k, er]
  refine ⟨((g.upd xw3_r (.reply { replyTcb := some xw3_t3, replySc := none })
    ⟨fun t h => by cases h; exact xw3_lo3.trans xw3_loR.symm, trivial⟩).block _ _ _ ?_).pas (xw3_ok q _ _ (Or.inl rfl)), ?_⟩
  · refine xw2_tcbOk xw3_lo3 _ rfl (fun y hy => ?_) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [tcbStToAuth, Set.mem_setOf_eq] at hy
    rcases hy with hy | ⟨hy, -⟩ | ⟨hy, -⟩ <;> first | (rw [hy]; exact xw3_loR) | (cases hy)
  · rw [xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xw3_t3), updK_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xw3_r)]
    exact t2

/-- **The receive-side witness gate.** -/
theorem xw3_gate {q q' : Priority} (h : q ≠ q') (R m : CapRights) :
    PolicyWfNI wAagSX ∧ wAagSX.objAbs xw3_t4 = wAagSX.subject ∧
    (xwe_Joint (σXr q false none) (σXr q' false none) ∧
      ∃ a b : State DetExt,
        receiveIpc (Z := DetExt) xw3_t4 (.endpointCap xw3_ep 0 R) true .nullCap (σXr q false none) = ({((), a)}, False) ∧
        receiveIpc (Z := DetExt) xw3_t4 (.endpointCap xw3_ep 0 R) true .nullCap (σXr q' false none) = ({((), b)}, False) ∧
        PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b) ∧
    (xwe_Joint (σXr q true none) (σXr q' true none) ∧
      ∃ a b : State DetExt,
        receiveIpc (Z := DetExt) xw3_t4 (.endpointCap xw3_ep 0 R) true (.replyCap xw3_r m) (σXr q true none) = ({((), a)}, False) ∧
        receiveIpc (Z := DetExt) xw3_t4 (.endpointCap xw3_ep 0 R) true (.replyCap xw3_r m) (σXr q' true none) = ({((), b)}, False) ∧
        PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b) ∧
    (XrdScHead wAagSX xw3_t4 xw3_ep xw3_t3 (xw3_pl false) xw3_sc (σXr q false (some xw3_sc)) ∧
      XrdScHead wAagSX xw3_t4 xw3_ep xw3_t3 (xw3_pl false) xw3_sc (σXr q' false (some xw3_sc)) ∧
      xwe_Joint (σXr q false (some xw3_sc)) (σXr q' false (some xw3_sc))) ∧
    (XrdCallHead wAagSX xw3_t4 xw3_ep xw3_t3 xw3_r (xw3_pl true) xw3_sc (σXr q true (some xw3_sc)) ∧
      XrdCallHead wAagSX xw3_t4 xw3_ep xw3_t3 xw3_r (xw3_pl true) xw3_sc (σXr q' true (some xw3_sc)) ∧
      xwe_Joint (σXr q true (some xw3_sc)) (σXr q' true (some xw3_sc))) := by
  have differ : ∀ (c : Bool) (a b : State DetExt), a.kheap xwp_t2 = (σXr q c none).kheap xwp_t2 →
      b.kheap xwp_t2 = (σXr q' c none).kheap xwp_t2 → a ≠ b := fun c a b ha hb e => by
    rw [e, hb, xw3_k2, xw3_k2] at ha
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at ha
    exact h (congrArg Tcb.tcbPriority ha).symm
  obtain ⟨a, a1, a2, a3⟩ := xw3_plain q R
  obtain ⟨b, b1, b2, b3⟩ := xw3_plain q' R
  obtain ⟨c, c1, c2, c3⟩ := xw3_call q R m
  obtain ⟨d, d1, d2, d3⟩ := xw3_call q' R m
  exact ⟨xwp_wfNI, xw3_lo4, ⟨xw3_joint h _ _ (Or.inl rfl), a, b, a1, b1, a2, b2, differ _ a b a3 b3⟩,
    ⟨xw3_joint h _ _ (Or.inl rfl), c, d, c1, d1, c2, d2, differ _ c d c3 d3⟩,
    ⟨xw3_scHead q, xw3_scHead q', xw3_joint h _ _ (Or.inr rfl)⟩,
    ⟨xw3_callDonHead q, xw3_callDonHead q', xw3_joint h _ _ (Or.inr rfl)⟩⟩

end

end Fl4Proofs.P4
