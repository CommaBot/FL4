/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D, stage D1b: `handleRecv` respects reads** (l4v `handle_recv_reads_respects`).

`handleRecv isBlocking canReply` reads the current thread and its cap register (`NdSim`, the same in both runs: the thread is the subject's), looks the cap up (`lookupCap_sim`), and dispatches:
an endpoint cap with the receive right goes to `receiveIpc` (no Reply cap, or the Reply cap `lookupReply` returns, which is `NdSimE` too), a notification cap with the receive right goes to the `receiveSignal`
of a non-active notification (`ConfWait` poll, `ConfWaitBlock` block), everything else is the fault `missingCapability`. Every error is handled by `handleFault thread` at the unchanged state.

Premises (all named): **[S] `FhOk`** (a field of `RecvTop`): the current thread's fault handler is null, an endpoint with no receiver, or an endpoint with a waiting receiver (`FhWait`), for every fault (single-state; `handleFault_null_rr`/`handleFault_ep_rr`/`handleFault_ep_wait_rr`). **[S] `RecvArm`**: the state shape the receive needs at the looked-up cap
(`RecvPreI` / `RecvReplyPreI` for an endpoint, `NtfnArm` for a notification: the notification is readable, the subject has `receive` to it and it is not active, or active with no scheduling context on either side: `ActPre`). `EpCapPre` is **derived** from the cap lookup
(`lookupCap_epCapPre`). (`NBRecv`, `isBlocking = false` with a Reply cap, is covered by `ConfTopRecvNb`.)
-/
import Fl4ProofsA64.P4.ConfTopPre
import Fl4ProofsA64.P4.ConfDecodeBase
import Fl4ProofsA64.P4.ConfWait
import Fl4ProofsA64.P4.ConfWaitBlock
import Fl4ProofsA64.P4.ConfTopRecvNb
import Fl4ProofsA64.P4.ConfHandleInv
import Fl4ProofsA64.P4.ConfHandleFaultWait
import Fl4ProofsA64.P4.ConfRecvAct

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- Reading a register of the subject's own thread is the same in both runs. -/
theorem ndSim_getReg {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {th : ObjRef}
    (hown : aag.objAbs th = aag.subject) {x : Tcb} (hk : s.kheap th = some (.tcb x)) (r : Register) :
    NdSim (asUser th (getRegister r) : SMonad Z Word) s t := by
  have hk' : t.kheap th = some (.tcb x) := (kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown))) ▸ hk
  have e1 : (asUser th (getRegister r) : SMonad Z Word) s = NonDet.pure (x.tcbArch.tcbContext.userRegs r) s :=
    Fl4ProofsA64.P3.asUser_getRegister_eqAD hk r
  have e2 : (asUser th (getRegister r) : SMonad Z Word) t = NonDet.pure (x.tcbArch.tcbContext.userRegs r) t :=
    Fl4ProofsA64.P3.asUser_getRegister_eqAD hk' r
  have hp := NdSim.pure (S := State Z) (x.tcbArch.tcbContext.userRegs r) s t
  unfold NdSim NdDet at hp ⊢
  rw [e1, e2]
  exact hp

/-- `getNtfnObjRef` of a readable notification. -/
theorem getNtfnObjRef_simG {s t : State Z} {f : Notification → Option ObjRef} {ref : ObjRef} (h : s.kheap ref = t.kheap ref) :
    NdSim (getNtfnObjRef f ref : SMonad Z (Option ObjRef)) s t := by
  unfold getNtfnObjRef getSkObjRef
  refine NdSim.bind ?_ (fun sc _ => NdSim.pure _ s t)
  unfold getSimpleKo
  refine NdSim.bind (NdSim.ofGetObject ref h) (fun kobj _ => NdSim.bind (NdSim.assert _ s t) (fun _ _ => ?_))
  split <;> first | exact NdSim.pure _ s t | exact NdSim.fail s t

/-- The cap lookup `handleRecv` makes: a cap fault on failure. -/
abbrev lkpCap (th : ObjRef) (cptr : CapRef) : FMonad Z Cap := capFaultOnFailure (ofBl cptr) true (lookupCap th cptr)

/-- A cap the fault-wrapped lookup returns is the cap `lookupCap` returns. -/
theorem lkpCap_ok {σ s' : State Z} {th : ObjRef} {cptr : CapRef} {c : Cap} (h : (Except.ok c, s') ∈ (ExceptT.run (lkpCap th cptr) σ).1) :
    (Except.ok c, s') ∈ (ExceptT.run (lookupCap th cptr : LFMonad Z Cap) σ).1 := by
  rcases handleE_ok_mem h with h1 | ⟨e, s0, -, h2⟩
  · exact h1
  · cases (Prod.mk.inj (throwE_mem h2)).1

/-- **`EpCapPre` from the cap lookup** of a thread of the subject. -/
theorem lookupCap_epCapPre {aag : PASA L} {σ s' : State Z} (hp : PasRefined aag σ) (hk : AcInvQcapA σ) {th : ObjRef}
    (hown : aag.objAbs th = aag.subject) (ht : ∃ x, σ.kheap th = some (.tcb x)) {cptr : CapRef} {e : ObjRef} {badge : Badge} {R : CapRights}
    (h : (Except.ok (.endpointCap e badge R), s') ∈ (ExceptT.run (lookupCap th cptr : LFMonad Z Cap) σ).1) : EpCapPre aag th e R σ := by
  unfold lookupCap at h
  rcases bindE_mem h with ⟨⟨sl, rm⟩, s1, h1, h2⟩ | ⟨e', s1, h1, h2⟩
  swap
  · cases (Prod.mk.inj h2).1
  obtain ⟨es, hs⟩ := lookupSlotForThread_owned hp hown h1
  rw [es] at h2
  obtain ⟨a, s2, g, e2⟩ := liftE_mem h2
  have ec : .endpointCap e badge R = a := Except.ok.inj (Prod.mk.inj e2).1
  refine ⟨hp, hk, ⟨sl, badge, ?_, getCap_holderB g, hs.trans hown.symm⟩, ht⟩
  rw [ec]
  exact (getCap_memC g).1

/-- `getCapReg` of the subject's current thread. -/
theorem getCapReg_sim {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hi : TopInv aag s)
    (r : Register) : NdSim (getCapReg r : SMonad Z CapRef) s t := by
  unfold getCapReg
  refine NdSim.bind (NdSim.gets hI.curThread) (fun ct hct => ?_)
  have : ct = s.curThread := (Prod.mk.inj hct).1
  subst this
  obtain ⟨x, hx⟩ := hi.curTcb
  exact NdSim.liftM _ (ndSim_getReg hI hA hi.own hx r)

/-- **`lookupReply`** is `NdSimE`. -/
theorem lookupReply_sim {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hi : TopInv aag s) :
    NdSimE (lookupReply : FMonad Z Cap) s t := by
  unfold lookupReply
  refine NdSimE.bind (NdSimE.liftE (getCapReg_sim hI hA hi _)) (fun cref _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets hI.curThread)) (fun ct hct => ?_)
  obtain ⟨a, s1, h1, e⟩ := liftE_mem hct
  have hct' : ct = s.curThread := (Except.ok.inj (Prod.mk.inj e).1).trans (Prod.mk.inj h1).1
  subst hct'
  refine NdSimE.bind (NdSimE.handleE (lookupCap_sim _ _ hi.refined hI hA hi.own _) (fun e _ => NdSimE.throwError _ s t)) (fun cap _ => ?_)
  exact NdSimE.ite (fun _ => NdSimE.returnOk _ s t) (fun _ => NdSimE.throwError _ s t)

/-- `lookupReply` returns a Reply cap. -/
theorem lookupReply_isReply {σ s' : State Z} {c : Cap} (h : (Except.ok c, s') ∈ (ExceptT.run (lookupReply : FMonad Z Cap) σ).1) :
    ∃ r m, c = .replyCap r m := by
  unfold lookupReply at h
  rcases bindE_mem h with ⟨a, s1, -, h2⟩ | ⟨e, s1, -, h2⟩
  swap
  · cases (Prod.mk.inj h2).1
  rcases bindE_mem h2 with ⟨a2, s2, -, h3⟩ | ⟨e, s2, -, h3⟩
  swap
  · cases (Prod.mk.inj h3).1
  rcases bindE_mem h3 with ⟨cap, s3, -, h4⟩ | ⟨e, s3, -, h4⟩
  swap
  · cases (Prod.mk.inj h4).1
  by_cases hc : isReplyCap cap = true
  · rw [if_pos hc] at h4
    obtain ⟨e1, -⟩ := Prod.mk.inj (returnOkE_mem h4)
    have ec : c = cap := Except.ok.inj e1
    rw [ec]
    cases cap <;> first | exact ⟨_, _, rfl⟩ | simp [isReplyCap] at hc
  · rw [if_neg hc] at h4
    cases (Prod.mk.inj (throwE_mem h4)).1

/-- **[S] The notification arm's state shape**: readable, the subject may receive from it, and it is a poll / block shape (not active) or an active one (`ActPre`). -/
def NtfnArm (aag : PASA L) (b : Bool) (th n : ObjRef) (σ : State Z) : Prop :=
  aag.canRead n ∧ (aag.subject, Auth.receive, aag.objAbs n) ∈ aag.policy ∧ (((b = true → BlockPre th n σ) ∧ (b = false → PollPre th n σ)) ∨ ActPre th n σ)

/-- The fault handler of `th` is null, an endpoint with no receiver once `f` is written (`FhEp`), or an endpoint with a waiting receiver (`FhWait`; single-state; `ConfHandleFault`, `ConfHandleFaultWait`). -/
def FhOk (aag : PASA L) (th : ObjRef) (f : Fault) (σ : State DetExt) : Prop :=
  FhNull th σ ∨ (∃ e, FhEp aag th e f σ) ∨ ∃ e, FhWait aag th e f σ

/-- **[S] The state shape the receive needs at the looked-up cap** (module docstring). -/
def RecvArm (aag : PASA L) (b cr : Bool) (th : ObjRef) (cap : Cap) (σ : State Z) : Prop :=
  match cap with
  | .endpointCap e _ R => AllowRecv ∈ R → (cr = false → RecvPreI th e b σ) ∧
      (cr = true → ∀ r m, (Except.ok (.replyCap r m), σ) ∈ (ExceptT.run (lookupReply : FMonad Z Cap) σ).1 → RecvReplyPreIb b th e r σ)
  | .notificationCap n _ R => AllowRecv ∈ R → NtfnArm aag b th n σ
  | _ => True

/-- The precondition of the body for the thread `th` and the cap pointer `cptr`. -/
def BodyPre (aag : PASA L) (b cr : Bool) (th : ObjRef) (cptr : CapRef) (σ : State Z) : Prop :=
  TopInv aag σ ∧ σ.curThread = th ∧ ∀ cap, (Except.ok cap, σ) ∈ (ExceptT.run (lkpCap th cptr) σ).1 → RecvArm aag b cr th cap σ

/-- The precondition of `handleRecv`: the entry invariant, `RecvArm` at the cap the register names, and the current thread's fault handler `FhOk` for every fault ([S], single-state). -/
def RecvTop (aag : PASA L) (b cr : Bool) (σ : State DetExt) : Prop :=
  TopInv aag σ ∧ (∀ x, σ.kheap σ.curThread = some (.tcb x) → ∀ cap,
    (Except.ok cap, σ) ∈ (ExceptT.run (lkpCap σ.curThread (dataToCptr (x.tcbArch.tcbContext.userRegs cap_register))) σ).1 →
      RecvArm aag b cr σ.curThread cap σ) ∧ ∀ f, FhOk aag σ.curThread f σ

/-- l4v `handle_recv`'s body after the register read (the part under `catch`). -/
def recvBodyM (b cr : Bool) (thread : ObjRef) (epCptr : CapRef) : FMonad Z Unit := do
  let epCap ← capFaultOnFailure (ofBl epCptr) true (lookupCap thread epCptr)
  let flt : FMonad Z Unit :=
    NonDetE.throwError <| .capFault (ofBl epCptr) true (.missingCapability 0)
  match epCap with
  | .endpointCap _ref _badge rights =>
    if AllowRecv ∈ rights
    then do
      let replyCap ← if cr then lookupReply else NonDetE.returnOk .nullCap
      NonDetE.liftE <| receiveIpc thread epCap b replyCap
    else flt
  | .notificationCap ref _badge rights =>
    (if AllowRecv ∈ rights
     then do
       let boundTCB ← NonDetE.liftE <| getNtfnObjRef Notification.ntfnBoundTcb ref
       if boundTCB = some thread ∨ boundTCB = none
       then NonDetE.liftE <| receiveSignal thread epCap b
       else flt
     else flt)
  | _ => flt

theorem handleRecv_eq (b cr : Bool) : (handleRecv b cr : SMonad Z Unit) =
    (NonDet.gets (fun s : State Z => s.curThread) >>= fun thread =>
      NonDet.liftM dataToCptr (asUser thread (getRegister cap_register)) >>= fun epCptr =>
        NonDetE.catch (recvBodyM b cr thread epCptr) (handleFault thread)) := rfl

/-- **The body's two runs** (module docstring). -/
theorem recvBody_runRel (aag : PASA L) (l : L) (b cr : Bool) {th : ObjRef} {cptr : CapRef} {s t : State Z}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : BodyPre aag b cr th cptr s) (ht : BodyPre aag b cr th cptr t) :
    RunRel aag l (recvBodyM b cr th cptr) s t := by
  obtain ⟨hi, hc, hs'⟩ := hs
  obtain ⟨hi', hc', ht'⟩ := ht
  have hown : aag.objAbs th = aag.subject := hc ▸ hi.own
  have hks : ∃ x, s.kheap th = some (.tcb x) := hc ▸ hi.curTcb
  have hkt : ∃ x, t.kheap th = some (.tcb x) := hc' ▸ hi'.curTcb
  unfold recvBodyM
  refine RunRel.bind_nd (NdSimE.handleE (lookupCap_sim aag l hi.refined hI hA hown cptr) (fun e _ => NdSimE.throwError _ s t))
    (fun cap hcs hct => ?_)
  have hsA := hs' cap hcs
  have htA := ht' cap hct
  cases cap
  case endpointCap e badge R =>
    refine RunRel.ite (c := AllowRecv ∈ R) (fun hR => ?_) (fun _ => RunRel.throw _)
    obtain ⟨hs1, hs2⟩ := hsA hR
    obtain ⟨ht1, ht2⟩ := htA hR
    have eps : EpCapPre aag th e R s := lookupCap_epCapPre hi.refined hi.inv hown hks (lkpCap_ok hcs)
    have ept : EpCapPre aag th e R t := lookupCap_epCapPre hi'.refined hi'.inv hown hkt (lkpCap_ok hct)
    cases cr
    · refine RunRel.bind_nd (NdSimE.returnOk _ s t) (fun rc hrs _ => ?_)
      obtain rfl : rc = .nullCap := Except.ok.inj (Prod.mk.inj (returnOkE_mem hrs)).1
      refine RunRel.liftE ?_
      intro x hx y hy
      exact (receiveIpc_inv_reads_respects aag l b badge R th e hown hR s t hI hA ⟨eps, hs1 rfl⟩ ⟨ept, ht1 rfl⟩ x hx y hy).2
    · refine RunRel.bind_nd (lookupReply_sim hI hA hi) (fun rc hrs hrt => ?_)
      obtain ⟨r, m, rfl⟩ := lookupReply_isReply hrs
      refine RunRel.liftE ?_
      intro x hx y hy
      cases b
      · exact (receiveIpc_reply_nb_inv_reads_respects aag l badge R m th e r hown hR s t hI hA ⟨eps, (hs2 rfl r m hrs).2 rfl⟩
          ⟨ept, (ht2 rfl r m hrt).2 rfl⟩ x hx y hy).2
      · exact (receiveIpc_reply_inv_reads_respects aag l badge R m th e r hown hR s t hI hA ⟨eps, (hs2 rfl r m hrs).1 rfl⟩
          ⟨ept, (ht2 rfl r m hrt).1 rfl⟩ x hx y hy).2
  case notificationCap n badge R =>
    refine RunRel.ite (c := AllowRecv ∈ R) (fun hR => ?_) (fun _ => RunRel.throw _)
    obtain ⟨hcr, hauth, hs3⟩ := hsA hR
    obtain ⟨-, -, ht3⟩ := htA hR
    have hk : s.kheap n = t.kheap n := kheap_eq_of_obs hI hA (Or.inl hcr)
    refine RunRel.bind_nd (NdSimE.liftE (getNtfnObjRef_simG hk))
      (fun bt _ _ => RunRel.ite (fun _ => RunRel.liftE ?_) (fun _ => RunRel.throw _))
    rcases hs3 with ⟨hbl, hpo⟩ | ha <;> rcases ht3 with ⟨hbl', hpo'⟩ | ha'
    · cases b
      · intro x hx y hy
        exact (receiveSignal_poll_reads_respects aag l th n badge R s t hI hA (hpo rfl) (hpo' rfl) x hx y hy).2
      · intro x hx y hy
        exact (receiveSignal_block_reads_respects aag l th n badge R (canRead_of_owned hown) hauth s t hI hA
          ⟨hi.refined, hbl rfl⟩ ⟨hi'.refined, hbl' rfl⟩ x hx y hy).2
    · exact (act_not_normal b hk.symm ha' ⟨hbl, hpo⟩).elim
    · exact (act_not_normal b hk ha ⟨hbl', hpo'⟩).elim
    · intro x hx y hy
      exact (receiveSignal_act_reads_respects aag l th n hcr badge R b s t hI hA ha ha' x hx y hy).2
  all_goals exact RunRel.throw _

/-- A no-receiver handler and a waiting-receiver handler cannot both hold in two related states (the endpoint is readable, so its queue agrees). -/
theorem fh_ep_wait_false (aag : PASA L) (l : L) {u v : State DetExt} {th e : ObjRef} {f : Fault} (hown : aag.objAbs th = aag.subject)
    (hI : ReadsEquiv aag u v) (hA : AffectsEquiv aag l u v) (hu : FhEp aag th e f u) (hv : ∃ e', FhWait aag th e' f v) : False := by
  obtain ⟨x, b, r, hk, hh, hn⟩ := hu
  obtain ⟨e', he, x', b', r', d, hk', hh', -, -, hf, -⟩ := hv
  have ex : x' = x := handler_tcb_eq l hI hA hown hk hk'
  subst ex
  rw [hh] at hh'
  obtain ⟨e2, -, -⟩ := Cap.endpointCap.inj hh'
  subst e2
  have hI' := hI.write_same th (NonArch.tcb { x' with tcbFault := some f })
  have hA' := hA.write_same th (NonArch.tcb { x' with tcbFault := some f })
  obtain ⟨q, hq⟩ : ∃ q, (updK v th (.tcb { x' with tcbFault := some f })).kheap e = some (.endpoint (.recvEP (d :: q))) :=
    hf.elim (·.ep) (fun ⟨_, h⟩ => h.1.ep)
  have heq := kheap_eq_of_obs hI' hA' (Or.inl he)
  rcases hn.noReceiver (.recvEP (d :: q)) (heq.trans hq) with h | ⟨ts, h⟩ <;> cases h

/-- **`handleFault th f` respects the equivalence** (`handleFault_null_rr` / `handleFault_ep_rr` / `handleFault_ep_wait_rr`; the handlers of two related states agree, `handler_tcb_eq`). -/
theorem hf_rr (aag : PASA L) (l : L) {u v : State DetExt} (th : ObjRef) (f : Fault) (hown : aag.objAbs th = aag.subject)
    (hI : ReadsEquiv aag u v) (hA : AffectsEquiv aag l u v) (hu : FhOk aag th f u) (hv : FhOk aag th f v) :
    ∀ x ∈ (handleFault th f u).1, ∀ y ∈ (handleFault th f v).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := fun x hx y hy => by
  rcases hu with ⟨x1, hk1, hn1⟩ | ⟨e1, hu⟩ | ⟨e1, hu⟩ <;> rcases hv with ⟨x2, hk2, hn2⟩ | ⟨e2, hv⟩ | ⟨e2, hv⟩
  · exact (handleFault_null_rr aag l th f u v hI hA ⟨x1, hk1, hn1⟩ ⟨x2, hk2, hn2⟩ x hx y hy).2
  · obtain ⟨x2, b2, r2, hk2, hh2, -⟩ := hv
    rw [handler_tcb_eq l hI hA hown hk1 hk2, hn1] at hh2
    cases hh2
  · obtain ⟨-, x2, b2, r2, d2, hk2, hh2, -⟩ := hv
    rw [handler_tcb_eq l hI hA hown hk1 hk2, hn1] at hh2
    cases hh2
  · obtain ⟨x1, b1, r1, hk1, hh1, -⟩ := hu
    rw [handler_tcb_eq l hI hA hown hk1 hk2, hh1] at hn2
    cases hn2
  · obtain ⟨x1, b1, r1, hk1, hh1, hn1⟩ := hu
    obtain ⟨x2, b2, r2, hk2, hh2, hn2⟩ := hv
    have e12 := handler_tcb_eq l hI hA hown hk1 hk2
    rw [e12] at hk2 hh2 hn2
    rw [hh1] at hh2
    obtain ⟨rfl, rfl, rfl⟩ := Cap.endpointCap.inj hh2
    exact (handleFault_ep_rr aag l hown f u v hI hA ⟨x1, b1, r1, hk1, hh1, hn1⟩ ⟨x1, b1, r1, hk2, hh1, hn2⟩ x hx y hy).2
  · exact (fh_ep_wait_false aag l hown hI hA hu ⟨e2, hv⟩).elim
  · obtain ⟨-, x1, b1, r1, d1, hk1, hh1, -⟩ := hu
    rw [handler_tcb_eq l hI hA hown hk1 hk2, hh1] at hn2
    cases hn2
  · exact (fh_ep_wait_false aag l hown hI.symm hA.symm hv ⟨e1, hu⟩).elim
  · have ee : e1 = e2 := by
      obtain ⟨-, x1, b1, r1, d1, hk1, hh1, -⟩ := hu
      obtain ⟨-, x2, b2, r2, d2, hk2, hh2, -⟩ := hv
      rw [handler_tcb_eq l hI hA hown hk1 hk2, hh1] at hh2
      exact (Cap.endpointCap.inj hh2).1
    subst ee
    exact (handleFault_ep_wait_rr aag l hown f u v hI hA hu hv x hx y hy).2

/-- **`handleRecv` respects reads** (module docstring). -/
theorem handleRecv_rr (aag : PASA L) (l : L) (b cr : Bool) :
    ReadsRespects aag l (RecvTop aag b cr) (handleRecv b cr : SMonad DetExt Unit) := by
  rw [handleRecv_eq]
  refine ReadsRespects.bind_nd aag l (Pa := fun th σ => RecvTop aag b cr σ ∧ th = σ.curThread)
    (fun s t hI hA hs ht => NdSim.gets hI.curThread) (fun s hs a ha => ⟨hs, (Prod.mk.inj ha).1⟩) (fun th => ?_)
  refine ReadsRespects.bind_nd aag l (Pa := fun cptr σ => BodyPre aag b cr th cptr σ ∧ ∀ f, FhOk aag th f σ) (fun s t hI hA hs ht => ?_)
    (fun s hs cptr hc => ?_) (fun cptr => ?_)
  · have hown : aag.objAbs th = aag.subject := by rw [hs.2]; exact hs.1.1.own
    obtain ⟨x, hx0⟩ := hs.1.1.curTcb
    have hx : s.kheap th = some (.tcb x) := by rw [hs.2]; exact hx0
    exact NdSim.liftM _ (ndSim_getReg hI hA hown hx cap_register)
  · obtain ⟨x, hx0⟩ := hs.1.1.curTcb
    have hx : s.kheap th = some (.tcb x) := by rw [hs.2]; exact hx0
    obtain ⟨⟨v, s1⟩, hv, hp⟩ := bind_mem hc
    rw [Fl4ProofsA64.P3.asUser_getRegister_eqAD hx] at hv
    have ev : (v, s1) = (x.tcbArch.tcbContext.userRegs cap_register, s) := hv
    have ep : (cptr, s) = (dataToCptr v, s1) := hp
    obtain ⟨ev1, ev2⟩ := Prod.mk.inj ev
    obtain ⟨ep1, -⟩ := Prod.mk.inj ep
    refine ⟨⟨hs.1.1, hs.2.symm, fun cap hcap => ?_⟩, fun f => by rw [hs.2]; exact hs.1.2.2 f⟩
    have key := hs.1.2.1 x hx0 cap
    rw [← hs.2] at key
    rw [ep1, ev1] at hcap
    exact key hcap
  · intro s t hI hA hs ht x hx y hy
    have hown : aag.objAbs th = aag.subject := by rw [← hs.1.2.1]; exact hs.1.1.own
    exact catch_rr aag l (P := fun σ => ∀ f, FhOk aag th f σ) hI hA hs.2 ht.2 (recvBody_runRel aag l b cr hI hA hs.1 ht.1)
      (fun e s' t' hI' hA' hs' ht' x hx y hy => ⟨rfl, hf_rr aag l th e hown hI' hA' (hs' e) (ht' e) x hx y hy⟩) x hx y hy

end

end Fl4ProofsA64.P4
