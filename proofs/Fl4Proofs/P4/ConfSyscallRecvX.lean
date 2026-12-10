/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: `lookupReply` and `handleRecv`** (A64 `ConfTopRecv`): the cap lookup, the reply cap, and
`receiveIpc` / `receiveSignal`, with the lookup faults going to `handleFault`.
Premises (`RecvPreX`), all [S], on the entry pair or on outcomes of earlier steps: the calling thread (`FrontPreX`); for the looked-up cap
and reply cap one of the `RecvArmX` cases (the X-C2 receive theorems); for a bound-notification check, a readable notification; for a
lookup fault, `FaultArmPreX`. No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfHandleInvX2
import Fl4Proofs.P4.ConfIpcRecvTopX
import Fl4Proofs.P4.ConfIpcRecvDonTopX
import Fl4Proofs.P4.ConfNtfnWaitX
import Fl4Proofs.P4.ConfNtfnCompleteX
import Fl4Proofs.P4.ConfWaitX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem lookupReply_simX (aag : PASX L) {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {thread : ObjRef} (h : FrontPreX aag thread s) : NdSimE (lookupReply : FMonad DetExt Cap) s t := by
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h
  have c : t.curThread = thread := by rw [← hI.curThread]; exact h.cur
  have rs := getCapReg_eqX (σ := s) (x := x) (by rw [h.cur]; exact hk) replyRegister
  have rt := getCapReg_eqX (σ := t) (x := x) (by rw [c]; exact hk') replyRegister
  have one : ∀ {α : Type} {m : SMonad DetExt α} {a : α}, m s = ({(a, s)}, False) → m t = ({(a, t)}, False) → NdSim m s t :=
    fun {α m a} ms mt => by
      refine ⟨by rw [ms, mt], fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
      · rw [ms] at hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨rfl, by rw [mt]; exact rfl⟩
      · rw [mt] at hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨rfl, by rw [ms]; exact rfl⟩
      · exact ⟨by rw [ms]; exact Set.subsingleton_singleton, fun _ => by rw [ms]; exact Set.singleton_nonempty _⟩
      · exact ⟨by rw [mt]; exact Set.subsingleton_singleton, fun _ => by rw [mt]; exact Set.singleton_nonempty _⟩
  unfold lookupReply
  refine NdSimE.bind (NdSimE.liftE (one rs rt)) (fun cref _ => ?_)
  have gs : (NonDet.gets fun σ : State DetExt => σ.curThread : SMonad DetExt ObjRef) s = ({(thread, s)}, False) := by rw [← h.cur]; rfl
  have gt : (NonDet.gets fun σ : State DetExt => σ.curThread : SMonad DetExt ObjRef) t = ({(thread, t)}, False) := by rw [← c]; rfl
  refine NdSimE.bind (NdSimE.liftE (one gs gt)) (fun ct hct => ?_)
  have e : ct = thread := by
    obtain ⟨y, s', hy, e⟩ := liftE_mem hct
    rw [gs] at hy
    exact (Except.ok.inj (Prod.mk.inj e).1).trans (Prod.mk.inj (Set.mem_singleton_iff.mp hy)).1
  rw [e]
  unfold capFaultOnFailure
  refine NdSimE.bind (NdSimE.handleE (lookupCap_sim aag l h.refined hI hA h.own cref) (fun _ _ => NdSimE.throwError _ s t))
    (fun cap _ => ?_)
  exact NdSimE.ite (fun _ => NdSimE.returnOk _ s t) (fun _ => NdSimE.throwError _ s t)

/-- The receive of a looked-up cap, on the pair in which it runs. -/
inductive RecvArmX (aag : PASX L) (thread : ObjRef) (block : Bool) (s t : State DetExt) : Cap → Cap → Prop
  | plain (e : ObjRef) (b : Badge) (R : CapRights) : aag.canRead e → XrtPre aag thread e block s → XrtPre aag thread e block t →
      RecvArmX aag thread block s t (.endpointCap e b R) .nullCap
  | plainDon (e : ObjRef) (b : Badge) (R : CapRights) : aag.canRead e → XrtPreD aag thread e block s → XrtPreD aag thread e block t →
      RecvArmX aag thread block s t (.endpointCap e b R) .nullCap
  | reply (e r : ObjRef) (b : Badge) (R m : CapRights) : block = true → aag.canRead e → XrtReplyPre aag thread e r s →
      XrtReplyPre aag thread e r t → RecvArmX aag thread block s t (.endpointCap e b R) (.replyCap r m)
  | replyDon (e r : ObjRef) (b : Badge) (R m : CapRights) : block = true → aag.canRead e → XrtReplyPreD aag thread e r s →
      XrtReplyPreD aag thread e r t → RecvArmX aag thread block s t (.endpointCap e b R) (.replyCap r m)
  | complete (e n : ObjRef) (b : Badge) (R : CapRights) : aag.canRead n → Xtop2Complete aag thread e n s → Xtop2Complete aag thread e n t →
      RecvArmX aag thread block s t (.endpointCap e b R) .nullCap

/-- The signal receive, on the pair in which it runs. -/
inductive SigArmX (aag : PASX L) (thread n : ObjRef) (block : Bool) (s t : State DetExt) : Prop
  | wait : block = true → XnwPre aag thread n s → XnwPre aag thread n t → SigArmX aag thread n block s t
  | active : XnxPre thread n s → XnxPre thread n t → SigArmX aag thread n block s t
  | poll : block = false → PollPre thread n s → PollPre thread n t → SigArmX aag thread n block s t

theorem recvIpc_rrX {aag : PASX L} {l : L} {thread : ObjRef} {block : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hown : aag.objAbs thread = aag.subject) {cap rc : Cap} (h : RecvArmX aag thread block s t cap rc) :
    ERun aag l (receiveIpc thread cap block rc : SMonad DetExt Unit) s t := fun x hx y hy => by
  refine ⟨rfl, ?_⟩
  cases h with
  | complete e n b R hn ps pt =>
    exact (xtop2_recvComplete_rr hI hA (xnc_canRead_subject hown) hn ps pt b R block x hx y hy).2
  | plain e b R he ps pt => exact (xrt_receiveIpc_rr aag l block b R thread e hown he s t hI hA ps pt x hx y hy).2
  | plainDon e b R he ps pt => exact (xrt_receiveIpc_don_rr aag l block b R thread e hown he s t hI hA ps pt x hx y hy).2
  | reply e r b R m hb he ps pt => subst hb; exact (xrt_receiveIpc_reply_rr aag l b R m thread e r hown he s t hI hA ps pt x hx y hy).2
  | replyDon e r b R m hb he ps pt => subst hb; exact (xrt_receiveIpc_reply_don_rr aag l b R m thread e r hown he s t hI hA ps pt x hx y hy).2

theorem recvSig_rrX {aag : PASX L} {l : L} {thread n : ObjRef} {block : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (ht : aag.canRead thread) (hn : aag.canRead n) (b : Badge) (R : CapRights)
    (h : SigArmX aag thread n block s t) : ERun aag l (receiveSignal thread (.notificationCap n b R) block : SMonad DetExt Unit) s t :=
  fun x hx y hy => by
    refine ⟨rfl, ?_⟩
    cases h with
    | wait hb ps pt => subst hb; exact (xnw_receiveSignal_block_rr aag l thread n b R ht s t hI hA ps pt x hx y hy).2
    | active ps pt => exact (xnx_receiveSignal_active_rr aag l thread n hn b R block s t hI hA ps pt x hx y hy).2
    | poll hb ps pt => subst hb; exact (receiveSignal_poll_rr aag l thread n b R s t hI hA ps pt x hx y hy).2

/-- The body of `handleRecv` inside its fault handler. -/
def recvBodyX (thread : ObjRef) (epCptr : CapRef) (isBlocking canReply : Bool) : FMonad DetExt Unit := do
  let epCap ← capFaultOnFailure (ofBl epCptr) true (lookupCap thread epCptr)
  let flt : FMonad DetExt Unit :=
    NonDetE.throwError <| .capFault (ofBl epCptr) true (.missingCapability 0)
  match epCap with
  | .endpointCap _ref _badge rights =>
    if AllowRecv ∈ rights
    then do
      let replyCap ← if canReply then lookupReply else NonDetE.returnOk .nullCap
      NonDetE.liftE <| receiveIpc thread epCap isBlocking replyCap
    else flt
  | .notificationCap ref _badge rights =>
    (if AllowRecv ∈ rights
     then do
       let boundTCB ← NonDetE.liftE <| getNtfnObjRef Notification.ntfnBoundTcb ref
       if boundTCB = some thread ∨ boundTCB = none
       then NonDetE.liftE <| receiveSignal thread epCap isBlocking
       else flt
     else flt)
  | _ => flt

theorem handleRecv_eqX (isBlocking canReply : Bool) : (handleRecv isBlocking canReply : SMonad DetExt Unit) = (do
    let thread ← NonDet.gets fun s : State DetExt => s.curThread
    let epCptr ← NonDet.liftM dataToCptr <| asUser thread <| getRegister cap_register
    NonDetE.catch (recvBodyX thread epCptr isBlocking canReply) (handleFault thread)) := rfl

/-- The cap in the receive register. -/
def recvCptrX (σ : State DetExt) (x : Tcb) : CapRef := dataToCptr (x.tcbArch.tcbContext.userRegs cap_register)

/-- [S] The premises of `handleRecv` on the entry pair. -/
structure RecvPreX (aag : PASX L) (isBlocking canReply : Bool) (s t : State DetExt) : Prop where
  front : FrontPreX aag s.curThread s
  ipc : ∀ x, s.kheap s.curThread = some (.tcb x) → ∀ e b R,
    (Except.ok (.endpointCap e b R), s) ∈ ((lookupCap s.curThread (recvCptrX s x) : LFMonad DetExt Cap) s).1 → AllowRecv ∈ R →
    ∀ rc, (Except.ok rc, s) ∈ (((if canReply then lookupReply else NonDetE.returnOk .nullCap) : FMonad DetExt Cap) s).1 →
      RecvArmX aag s.curThread isBlocking s t (.endpointCap e b R) rc
  sig : ∀ x, s.kheap s.curThread = some (.tcb x) → ∀ n b R,
    (Except.ok (.notificationCap n b R), s) ∈ ((lookupCap s.curThread (recvCptrX s x) : LFMonad DetExt Cap) s).1 → AllowRecv ∈ R →
    aag.canRead n ∧ ∃ nt, s.kheap n = some (.notification nt) ∧
      (nt.ntfnBoundTcb = some s.curThread ∨ nt.ntfnBoundTcb = none → SigArmX aag s.curThread n isBlocking s t)
  fault : ∀ x, s.kheap s.curThread = some (.tcb x) → ∀ f s1 t1,
    (Except.error f, s1) ∈ ((recvBodyX s.curThread (recvCptrX s x) isBlocking canReply) s).1 →
    (Except.error f, t1) ∈ ((recvBodyX s.curThread (recvCptrX s x) isBlocking canReply) t).1 →
      FaultArmPreX aag true s.curThread f s1 t1

theorem recvBody_rrX {aag : PASX L} {l : L} {isBlocking canReply : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (h : RecvPreX aag isBlocking canReply s t) {x : Tcb} (hk : s.kheap s.curThread = some (.tcb x)) :
    ERun aag l (recvBodyX s.curThread (recvCptrX s x) isBlocking canReply) s t := by
  have hc : aag.canRead s.curThread := canRead_of_owned h.front.own
  have flt : ∀ f : Fault, ERun aag l (NonDetE.throwError f : FMonad DetExt Unit) s t := fun f a ha b hb => by
    have e1 : a = (Except.error f, s) := ha
    have e2 : b = (Except.error f, t) := hb
    rw [e1, e2]; exact ⟨rfl, hI, hA⟩
  have lk : NdSimE (capFaultOnFailure (ofBl (recvCptrX s x)) true (lookupCap s.curThread (recvCptrX s x)) : FMonad DetExt Cap) s t := by
    unfold capFaultOnFailure
    exact NdSimE.handleE (lookupCap_sim aag l h.front.refined hI hA h.front.own _) (fun _ _ => NdSimE.throwError _ s t)
  unfold recvBodyX
  refine err_bind_nd lk hI hA (fun cap hcap _ => ?_)
  have hl := capFault_ok_mem hcap
  cases cap with
  | endpointCap e b R =>
    dsimp only
    by_cases hr : AllowRecv ∈ R
    swap
    · rw [if_neg hr]; exact flt _
    rw [if_pos hr]
    have ipc := h.ipc x hk e b R hl hr
    cases canReply with
    | true =>
      rw [if_pos rfl]
      refine err_bind_nd (lookupReply_simX aag hI hA h.front) hI hA (fun rc hrc _ => ?_)
      exact liftE_rr (recvIpc_rrX hI hA h.front.own (ipc rc hrc))
    | false =>
      rw [if_neg (by simp)]
      refine err_bind_nd (NdSimE.returnOk _ s t) hI hA (fun rc hrc _ => ?_)
      exact liftE_rr (recvIpc_rrX hI hA h.front.own (ipc rc hrc))
  | notificationCap n b R =>
    dsimp only
    by_cases hr : AllowRecv ∈ R
    swap
    · rw [if_neg hr]; exact flt _
    rw [if_pos hr]
    obtain ⟨hn, nt, kn, arm⟩ := h.sig x hk n b R hl hr
    have kn' : t.kheap n = some (.notification nt) := by rw [← kheap_obsX hI hA (Or.inl hn)]; exact kn
    have g : ∀ σ : State DetExt, σ.kheap n = some (.notification nt) →
        (getNtfnObjRef Notification.ntfnBoundTcb n : SMonad DetExt (Option ObjRef)) σ = ({(nt.ntfnBoundTcb, σ)}, False) := fun σ hσ => by
      unfold getNtfnObjRef getSkObjRef
      show (getNotification n >>= _) σ = _
      rw [nd_bind_one (getNotification_eq hσ)]; rfl
    intro a ha c hc'
    rw [hiOkEX (hiLiftX (g s kn))] at ha
    rw [hiOkEX (hiLiftX (g t kn'))] at hc'
    by_cases hb : nt.ntfnBoundTcb = some s.curThread ∨ nt.ntfnBoundTcb = none
    · rw [if_pos hb] at ha hc'
      exact liftE_rr (recvSig_rrX hI hA hc hn b R (arm hb)) a ha c hc'
    · rw [if_neg hb] at ha hc'
      exact flt _ a ha c hc'
  | _ => exact flt _

/-- **`handleRecv` respects the equivalence.** -/
theorem handleRecv_rrX {aag : PASX L} {l : L} {isBlocking canReply : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (h : RecvPreX aag isBlocking canReply s t) :
    ERun aag l (handleRecv isBlocking canReply : SMonad DetExt Unit) s t := by
  have hc : aag.canRead s.curThread := canRead_of_owned h.front.own
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h.front
  have run : ∀ σ : State DetExt, σ.curThread = s.curThread → σ.kheap s.curThread = some (.tcb x) →
      (handleRecv isBlocking canReply : SMonad DetExt Unit) σ
        = (NonDetE.catch (recvBodyX s.curThread (recvCptrX s x) isBlocking canReply) (handleFault s.curThread)) σ := fun σ hs hσ => by
    have g : (NonDet.gets fun σ : State DetExt => σ.curThread : SMonad DetExt ObjRef) σ = ({(s.curThread, σ)}, False) := by rw [← hs]; rfl
    have r : (NonDet.liftM dataToCptr <| asUser s.curThread <| getRegister cap_register : SMonad DetExt CapRef) σ
        = ({(recvCptrX s x, σ)}, False) := by
      show (asUser s.curThread (getRegister cap_register) >>= fun y => (pure (dataToCptr y) : SMonad DetExt CapRef)) σ = _
      rw [nd_bind_one (asUser_getRegister_eq hσ _)]; rfl
    rw [handleRecv_eqX, nd_bind_one g, nd_bind_one r]
  intro a ha b hb
  rw [run s rfl hk] at ha
  rw [run t hI.curThread.symm hk'] at hb
  refine ⟨rfl, ?_⟩
  obtain ⟨a1, ha1, a2⟩ := bind_mem (show a ∈ ((NonDet.bind (ExceptT.run (recvBodyX s.curThread (recvCptrX s x) isBlocking canReply)) _) s).1 from ha)
  obtain ⟨b1, hb1, b2⟩ := bind_mem (show b ∈ ((NonDet.bind (ExceptT.run (recvBodyX s.curThread (recvCptrX s x) isBlocking canReply)) _) t).1 from hb)
  obtain ⟨e, I1, A1⟩ := recvBody_rrX hI hA h hk a1 ha1 b1 hb1
  obtain ⟨r1, s1⟩ := a1
  obtain ⟨r2, t1⟩ := b1
  dsimp only at e a2 b2 I1 A1
  subst e
  cases r1 with
  | ok u =>
    have ea : a = (u, s1) := a2
    have eb : b = (u, t1) := b2
    rw [ea, eb]; exact ⟨I1, A1⟩
  | error f =>
    have p := h.fault x hk f s1 t1 ha1 hb1
    have q := faultArm_rrX (blocking := true) I1 A1 hc f p
    exact (q a a2 b b2).2

end

end Fl4Proofs.P4
