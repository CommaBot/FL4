/-
P3 (aarch64, A64-P3-IPC gen 13): **`receive_ipc`'s send-queue branch refines l4v `receive_ipc`'s `SendEP` arm**
(`Z = Unit`; x86 `P3/EpRecvSend` `receive_ipc_send_gen`, `P3/EpRecvX` `receive_ipc_cfInactive_gen`): FL4's
`receive_from_sender` dequeues the head sender (`ep_dequeue_raw`), reads its badge and flags words (the `BlockedOnSend`
payload, `TcbRelE.send`), transfers the message (gen 10's `do_ipc_transfer_anyA`, a faulted or non-faulted sender,
both buffers), runs the sporadic unblock of the sender while it is still blocked (`SchedOpsEA.unblockSporadic`, gen 13),
then either sets it running and switches to it (`SchedOpsEA.switchTo`, gen 13) or, for a call or a faulted sender
without a reply push, sets it `Inactive` (`NoBlockE`'s branch 3).

* Spec: **`specRecvSendA`** (l4v `receive_ipc`'s `SendEP q` arm after the notification check, verbatim, so the
  `receive_ipc` prefix (gen 14) reduces to it), `flags_grantA` / `flags_grantReplyA` / `flags_callA` (x86 `flags_grant`
  / `flags_call`), **`recvSend_runA`** (x86 `receiveIpc_send_eq`: the arm is `possible_switch_to sender` after the sender
  runs) and **`recvSend_inactA`** (x86 `receiveIpc_cfInactive_eq` / `receiveIpc_sendCallInactive_eq`: the sender becomes
  `Inactive`, one outcome).
* FL4: **`recv_run_tailA`** (the non-call arm after the fault word: `set_thread_state sender Running`, `NoBlockE`
  branch 2 by `inClassR` of `BlockedOnSend` without fault, then `SchedOpsEA.switchTo`, a separate declaration) and
  **`receive_from_senderA`**.

Hypotheses (case selectors / placement, no named premise): the transfer's (`PlaceA` / `StateRelA` / `SlotsValidA` /
`BufCover` / `hoff` / `hu`, gen 9–10), `hcase` (`do_ipc_transfer_anyA`'s, on the sender's payload), the receiver not
blocked on send (`hnb`), the reply argument (`optRef rv = rep`), and the branch selector `hbr`: a non-call sender without
fault on the current core (`hon`, `switchTo`'s local-core precondition), or a call / faulted sender without a reply
push (no grant and no grant-reply, or no reply object). Not covered: `reply_push` (the grant + reply arm, with
`can_donate` read from the sender's SC word), an MCS contract (ruling Q3).
-/
import Fl4ProofsA64.P3.EpSendRecvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

theorem flags_grantA (d : Fl4SpecA64.SenderPayload) :
    ((flagsOf d &&& endpoint.FLAG_GRANT) != 0#u64) = d.senderCanGrant := by
  unfold flagsOf endpoint.FLAG_GRANT
  cases d.senderCanGrant <;> cases d.senderCanGrantReply <;> cases d.senderIsCall <;> decide

theorem flags_grantReplyA (d : Fl4SpecA64.SenderPayload) :
    ((flagsOf d &&& endpoint.FLAG_GRANT_REPLY) != 0#u64) = d.senderCanGrantReply := by
  unfold flagsOf endpoint.FLAG_GRANT_REPLY
  cases d.senderCanGrant <;> cases d.senderCanGrantReply <;> cases d.senderIsCall <;> decide

theorem flags_callA (d : Fl4SpecA64.SenderPayload) :
    ((flagsOf d &&& endpoint.FLAG_CALL) != 0#u64) = d.senderIsCall := by
  unfold flagsOf endpoint.FLAG_CALL
  cases d.senderCanGrant <;> cases d.senderCanGrantReply <;> cases d.senderIsCall <;> decide

/-! ## The spec side -/

section Spec
open Fl4SpecA64 Fl4Spec
open Classical

/-- **l4v `receive_ipc`'s `SendEP q` arm** (`Ipc_A.receive_ipc`, after the bound-notification check), verbatim. -/
def specRecvSendA (thread epptr : ObjRef) (reply : Option ObjRef) (q : List ObjRef) : SMonad Unit Unit := do
  NonDet.assert (q ≠ [])
  let sender ← pure (the q.head?)
  tcbEpDequeue sender epptr
  let senderState ← getThreadState sender
  let data ← match senderState with
    | .blockedOnSend _ref data => pure data
    | _ => NonDet.fail
  doIpcTransfer sender (some epptr)
    data.senderBadge data.senderCanGrant
    thread
  let scPtr ← getTcbObjRef Tcb.tcbSchedContext sender
  ifSporadicCurScAssertRefillUnblockCheck scPtr
  let fault ← threadGet Tcb.tcbFault sender
  if data.senderIsCall ∨ fault ≠ none
  then
    if (data.senderCanGrant ∨ data.senderCanGrantReply) ∧ reply ≠ none
    then do
      let senderSc ← getTcbObjRef Tcb.tcbSchedContext sender
      let donate ← pure (decide (senderSc ≠ none ∧ ¬(fault.elim false isTimeoutFault = true)))
      replyPush sender thread (the reply) donate
    else setThreadState sender .inactive
  else do
    setThreadState sender .running
    possibleSwitchTo sender

/-- **The arm for a non-call sender without fault** (x86 `receiveIpc_send_eq`): from the transfer's and the sporadic
check's single outcomes, the sender runs, then `possible_switch_to`. -/
theorem recvSend_runA {σ : State Unit} {t e sd : ObjRef} {q : List ObjRef} (rep : Option ObjRef)
    (hk : σ.kheap e = some (.endpoint (.sendEP (sd :: q)))) {xs : Tcb} (hks : σ.kheap sd = some (.tcb xs))
    (hse : sd ≠ e) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    {σ2 σ3 : State Unit}
    (hT : doIpcTransfer (Z := Unit) sd (some e) dd.senderBadge dd.senderCanGrant t
      (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd))) = ({((), σ2)}, False))
    (hks2 : σ2.kheap sd = some (.tcb xs))
    (hA : ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) xs.tcbSchedContext σ2 = ({((), σ3)}, False))
    {xs3 : Tcb} (hks3 : σ3.kheap sd = some (.tcb xs3)) (hcall : dd.senderIsCall = false)
    (hf3 : xs3.tcbFault = none) :
    specRecvSendA t e rep (sd :: q) σ =
      possibleSwitchTo sd (stsAct (updK σ3 sd (.tcb { xs3 with tcbState := .running })) sd) := by
  have hks1 : (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd))).kheap sd = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne hse, hks]
  unfold specRecvSendA
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind']
  rw [show the (sd :: q).head? = sd from rfl, nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])),
    nd_bind_one (getThreadState_eq hks1), hst]
  dsimp only
  rw [nd_pure_bind', nd_bind_one hT, nd_bind_one (getTcbObjRef_eq _ hks2), nd_bind_one hA,
    nd_bind_one (threadGet_eq _ hks3), if_neg (by rw [hcall, hf3]; simp), nd_bind_one (setThreadState_eq _ hks3)]

/-- **The arm for a call or a faulted sender without a reply push** (x86 `receiveIpc_cfInactive_eq`): the sender
becomes `Inactive`, one outcome. -/
theorem recvSend_inactA {σ : State Unit} {t e sd : ObjRef} {q : List ObjRef} (rep : Option ObjRef)
    (hk : σ.kheap e = some (.endpoint (.sendEP (sd :: q)))) {xs : Tcb} (hks : σ.kheap sd = some (.tcb xs))
    (hse : sd ≠ e) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    {σ2 σ3 : State Unit}
    (hT : doIpcTransfer (Z := Unit) sd (some e) dd.senderBadge dd.senderCanGrant t
      (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd))) = ({((), σ2)}, False))
    (hks2 : σ2.kheap sd = some (.tcb xs))
    (hA : ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) xs.tcbSchedContext σ2 = ({((), σ3)}, False))
    {xs3 : Tcb} (hks3 : σ3.kheap sd = some (.tcb xs3))
    (hcf : dd.senderIsCall = true ∨ xs3.tcbFault ≠ none)
    (hnp : (dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) ∨ rep = none) :
    specRecvSendA t e rep (sd :: q) σ =
      ({((), stsAct (updK σ3 sd (.tcb { xs3 with tcbState := .inactive })) sd)}, False) := by
  have hks1 : (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd))).kheap sd = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne hse, hks]
  have hn : ¬ ((dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none) := by
    rintro ⟨h1, h2⟩
    rcases hnp with ⟨h3, h4⟩ | h3
    · rw [h3, h4] at h1; simp at h1
    · exact h2 h3
  unfold specRecvSendA
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind']
  rw [show the (sd :: q).head? = sd from rfl, nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])),
    nd_bind_one (getThreadState_eq hks1), hst]
  dsimp only
  rw [nd_pure_bind', nd_bind_one hT, nd_bind_one (getTcbObjRef_eq _ hks2), nd_bind_one hA,
    nd_bind_one (threadGet_eq _ hks3), if_pos hcf, if_neg hn, setThreadState_eq _ hks3]

end Spec

/-! ## FL4 -/

section Fl4
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- **The non-call arm of `receive_from_sender`** after the fault word (a separate declaration): the sender (blocked on
send, no fault, so in `inClassR`: `NoBlockE`'s branch 2) runs, then `SchedOpsEA.switchTo` (local core by `coreKeep`,
in no scheduler queue by `SchedOpsEA.notQueued` before and `NotQueued.sts`). -/
theorem recv_run_tailA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (a : A) {s s3 : S}
    {σ σ3 : Fl4SpecA64.State Unit} (hSR : SR s σ) {sd : U64} (hsT : sd ∈ T) (hon : L.mem s (affA sd) = L.cpu s)
    {xs3 : Fl4SpecA64.Tcb} (hR3 : EpStateRel T E R Bf (L.mem s3) σ3) (hS3 : SR s3 σ3)
    (hks3 : σ3.kheap (specPtr sd) = some (.tcb xs3)) {e' : Fl4SpecA64.ObjRef} {dd : Fl4SpecA64.SenderPayload}
    (hst3 : xs3.tcbState = .blockedOnSend e' dd) (hf3 : xs3.tcbFault = none)
    (hq3 : ∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr sd ∉ z.epQueue)
    {σb : Fl4SpecA64.State Unit} {sb : S} (hpre : FpA st T E R Bf Wr σb sb s3) (hzb : SSzA σb σ3) :
    (do
      let s4 ← sched.set_thread_state st s3 sd sched.TS_RUNNING
      let s5 ← sched.possible_switch_to st s4 sd
      ok (s5, a)) ⦃ r => r.2 = a ∧
      ¬ (Fl4SpecA64.possibleSwitchTo (Z := Unit) (specPtr sd)
        (stsAct (updK σ3 (specPtr sd) (.tcb { xs3 with tcbState := .running })) (specPtr sd))).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.possibleSwitchTo (Z := Unit) (specPtr sd)
        (stsAct (updK σ3 (specPtr sd) (.tcb { xs3 with tcbState := .running })) (specPtr sd))).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σb sb r.1 ⦄ := by
  have hnr : Fl4SpecA64.runnable xs3.tcbState = false := by rw [hst3]; rfl
  have hcls : inClassR xs3.tcbState xs3.tcbFault :=
    Or.inr (Or.inr (Or.inl ⟨e', dd, hst3, fun b h => by rw [hf3] at h; cases h⟩))
  refine WP.spec_bind (set_thread_state_relF hO hF hP s3 σ3 hR3 hS3 hsT hks3 hq3 .running (by decide)
    sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl)
    (NoBlockE.updT hks3 _ (Or.inr (Or.inl ⟨rfl, (by rw [hst3]; exact fun h => by cases h), Or.inl hcls⟩)))) ?_
  rintro s4 ⟨hR4, hS4, hfp4⟩
  obtain ⟨hk4, hq4, -, -⟩ := sts_facts hks3 hq3 .running
  have hcore := (hO.coreKeep _ _ _ _ hSR hS4).onCore hsT hon
  have hnq : NotQueued (stsAct (updK σ3 (specPtr sd) (.tcb { xs3 with tcbState := .running })) (specPtr sd))
      (specPtr sd) := (hO.notQueued _ _ sd xs3 hS3 hks3 hnr).sts _ _ _
  refine WP.spec_bind (WP.spec_and (hO.switchTo s4 _ sd _ hR4 hS4 hsT hk4 rfl hq4 hcore hnq)
    (hF.switchTo s4 _ sd _ hR4 hS4 hsT hk4 rfl hq4 hcore hnq)) ?_
  rintro s5 ⟨⟨hnf, σ', hm, hf, hv, hS5⟩, hw⟩
  rw [WP.spec_ok]
  exact ⟨rfl, hnf, σ', hm, hR4.frame hP hf hv, hS5,
    FpA.trans hF (FpA.trans hF hpre hzb hfp4) (hzb.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)))
      (FpA.of_wr hw)⟩

open Fl4SpecA64 in
/-- The receive-from-sender program after the sender's sporadic check. -/
def recvSendAfterCheckA (s3 : S) (a : A) (t sd rv : U64) (dd : SenderPayload) : Result (S × A) := do
  let ftype ← obj.Tcb.fault_type st sd s3
  let inactive := do
    let s4 ← sched.set_thread_state st s3 sd sched.TS_INACTIVE
    ok (s4, a)
  let push := do
    let sc ← obj.Tcb.sc st sd s3
    let donate ← if sc != 0#u64 then ok (ftype != fl4_abi.consts.fault.Timeout) else ok false
    ipc.reply_push st ar s3 a sd t rv donate
  let withReply := if rv != 0#u64 then push else inactive
  let callTail := if dd.senderCanGrant then withReply else
    if dd.senderCanGrantReply then withReply else inactive
  if dd.senderIsCall then callTail
  else if ftype != fl4_abi.consts.fault.NullFault then callTail
  else
    let s4 ← sched.set_thread_state st s3 sd sched.TS_RUNNING
    let s5 ← sched.possible_switch_to st s4 sd
    ok (s5, a)

open Fl4SpecA64 in
/-- The receive-from-sender program after transfer, beginning with the sender's sporadic check. -/
def recvSendAfterTransferA (s2 : S) (a : A) (t sd rv : U64) (dd : SenderPayload) : Result (S × A) := do
  let s3 ← endpoint.unblock_sporadic st s2 sd
  recvSendAfterCheckA (st := st) (ar := ar) s3 a t sd rv dd

open Fl4SpecA64 in
/-- Share the dequeue and transfer with the endpoint reply-push proof. -/
theorem receive_from_senderContA (hO : SchedOpsEA st T E R Bf SR)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (rv : U64)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xs.tcbFault = some f ∧ FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f)
    {Post : S × A → Prop}
    (hFinish : ∀ {s2 : S} {σ2 : State Unit} {dd : SenderPayload},
      sd ∈ T → t ≠ sd → specPtr sd ≠ specPtr e →
      xs.tcbState = .blockedOnSend (specPtr e) dd →
      EpStateRel T E R Bf (L.mem s2) σ2 → SR s2 σ2 →
      WritesIn st s s2 (EWrite T E R Bf) → EpStep σ σ2 →
      σ2.kheap (specPtr sd) = some (.tcb xs) →
      (∀ e' ∈ E, ∀ z, σ2.kheap (specPtr e') = some (.endpoint z) → specPtr sd ∉ z.epQueue) →
      (doIpcTransfer (Z := Unit) (specPtr sd) (some (specPtr e)) dd.senderBadge dd.senderCanGrant (specPtr t)
        (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))) =
        ({((), σ2)}, False)) →
      recvSendAfterTransferA (st := st) (ar := ar) s2 a t sd rv dd ⦃ Post ⦄) :
    endpoint.receive_from_sender st ar s a t e rv ⦃ Post ⦄ := by
  obtain ⟨-, xs0, hxs0, hq, hQ, hB⟩ := hR.at_ep he hk
  obtain ⟨sd', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
  simp only [List.map_cons, List.cons.injEq] at hq
  obtain ⟨hd', hq'⟩ := hq
  have hdd : sd = sd' := specPtr_inj hd'
  subst hdd
  have hsT : sd ∈ T := hQ.mem sd (by simp)
  have hsa := hP.tcb sd hsT
  have hxs := hR.at_tcb hsT hks
  have hxt := hR.at_tcb ht hkt
  have hs4 : (L.mem s (stA sd)).val = 4 := (hB sd (by simp)).1
  have hsb : L.mem s (tBlockA sd) = e := (hB sd (by simp)).2
  obtain ⟨e', dd, hstd⟩ := tsCode_four (hxs.st.symm.trans hs4)
  have he' : e' = specPtr e := by
    have := hxs.blk e' (by rw [hstd]; rfl); rw [hsb] at this; exact this.symm
  subst he'
  obtain ⟨hbadge, hflags⟩ := hxs.send _ _ hstd
  have hts : t ≠ sd := by intro h; subst h; exact hnb (hxt.st.symm.trans hs4)
  have hse : specPtr sd ≠ specPtr e := kheap_ne hks hk (fun _ h1 h2 => by subst h1; cases h2)
  have hte : specPtr t ≠ specPtr e := kheap_ne hkt hk (fun _ h1 h2 => by subst h1; cases h2)
  have hts' : specPtr t ≠ specPtr sd := fun h => hts (specPtr_inj h)
  -- FL4: the queue's head and the dequeue
  unfold endpoint.receive_from_sender
  step with endpoint.get_queue.spec as ⟨q0, hq0⟩
  have hhead : q0.head = sd := by rw [hq0, epQ_eq]; exact hQ.head
  rw [hhead]
  have hd : specPtr sd ∈ (Endpoint.sendEP (specPtr sd :: q)).epQueue := by simp [Endpoint.epQueue]
  refine WP.spec_bind (ep_dequeue_raw hP s σ hR he hk hd) ?_
  rintro s1 ⟨-, hR1, hW1, hE1, hA1⟩
  have hS1 := hO.stable _ _ _ _ hSR hW1 hE1 (NoBlockE.updO _ _ fun _ h => by cases h)
  have hkt1 : (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))).kheap (specPtr t) =
      some (.tcb xt) := by rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hks1 : (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))).kheap (specPtr sd) =
      some (.tcb xs) := by rw [updK_kheap, Function.update_of_ne hse, hks]
  -- the sender's payload words
  have hbw : L.mem s1 (tBadgeA sd) = L.mem s (tBadgeA sd) := hA1 _ (a_badge hsa).1 ⟨sd, hsT, (a_badge hsa).2⟩
  have hfw : L.mem s1 (tFlagsA sd) = L.mem s (tFlagsA sd) := hA1 _ (a_flags hsa).1 ⟨sd, hsT, (a_flags hsa).2⟩
  step with obj.Tcb.block_badge.spec as ⟨bdg, hbdg⟩
  step with obj.Tcb.block_flags.spec as ⟨fl, hfl⟩
  simp only [lift, bind_ok]
  have hg : (fl &&& endpoint.FLAG_GRANT != 0#u64) = dd.senderCanGrant := by
    rw [hfl, hfw, hflags]; exact flags_grantA dd
  have hgr : (fl &&& endpoint.FLAG_GRANT_REPLY != 0#u64) = dd.senderCanGrantReply := by
    rw [hfl, hfw, hflags]; exact flags_grantReplyA dd
  have hc : (fl &&& endpoint.FLAG_CALL != 0#u64) = dd.senderIsCall := by
    rw [hfl, hfw, hflags]; exact flags_callA dd
  have hbb : bdg.bv = dd.senderBadge := by rw [hbdg, hbw]; exact hbadge
  rw [hg, hgr, hc]
  -- the transfer's placement at the dequeued state
  have hmem : ∀ y, IsSlotA th y → L.mem s1 y = L.mem s y ∧
      L.mem s1 (core.num.U64.wrapping_add y 8#u64) = L.mem s (core.num.U64.wrapping_add y 8#u64) := by
    intro y hy
    have hal : Aligned y := by have := (IsSlotA.al32 hPl hy).1; unfold Aligned; omega
    exact ⟨hW1.2.2 y hal (hoff y hy).1, hW1.2.2 _ (wa_al hal (by simp)) (hoff y hy).2⟩
  have hSt1 := hSt.updEpA hPl hmem hk (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))
  have hV1 : SlotsValidA th (L.mem s1) := slotsValid_xferA hV hmem
  have hC1 : BufCover st T Bf s1 (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))) :=
    BufCover.ewA hP hC hW1 fun u _ x hx => by
      have hne : specPtr u ≠ specPtr e := fun h => by
        rw [h, updK_kheap, Function.update_self] at hx; cases hx
      rwa [updK_kheap, Function.update_of_ne hne] at hx
  have hu1 : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))) :=
    fun rp hrp k hk' => inUserFrame_updK hk (fun _ h => by cases h) _ (hu rp hrp k hk')
  -- the transfer
  refine WP.spec_bind (do_ipc_transfer_anyA hO hP hPl s1 a _ hR1 hS1 hSt1 hV1 hC1 (hNative.ewA hP hW1) hsT ht (Ne.symm hts) hsh hth hks1
    hkt1 hu1 hoff e bdg dd.senderCanGrant
    ((hcase _ _ hstd).imp id fun ⟨f, hf, hok⟩ => ⟨f, hf, FaultOKA.ewA hP hW1 hsT hok⟩) (some (specPtr e))) ?_
  rintro s2 ⟨σ2, hT, hpost⟩
  obtain ⟨hR2, hS2, -, hW2, hE2, hfr2, x2, hkt2, -⟩ := hpost
  rw [hbb] at hT
  have hks2 : σ2.kheap (specPtr sd) = some (.tcb xs) := by rw [hfr2 _ (Ne.symm hts'), hks1]
  have hk1e : (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))).kheap (specPtr e) =
      some (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))) := by rw [updK_kheap, Function.update_self]
  have hsb1 : L.mem s1 (tBlockA sd) = e := by rw [hA1 _ (a_blk hsa).1 ⟨sd, hsT, (a_blk hsa).2⟩, hsb]
  have hq1 := dequeued_not_queued hR1 he hsb1 hk1e
    (epDeq_not_mem (z := .sendEP (specPtr sd :: q)) (xs := sd :: xs') (by rw [hq']; rfl) hQ.nodup sd)
  have hq2 : ∀ e'' ∈ E, ∀ z, σ2.kheap (specPtr e'') = some (.endpoint z) → specPtr sd ∉ z.epQueue := by
    intro e'' he'' z hz
    have hne : specPtr e'' ≠ specPtr t := by intro h; rw [h, hkt2] at hz; cases hz
    exact hq1 e'' he'' z (by rwa [hfr2 _ hne] at hz)
  exact hFinish hsT hts hse hstd hR2 hS2 (WritesIn.ew hW1 hW2) (hE1.trans hE2) hks2 hq2 hT

open Fl4SpecA64 in
/-- **`receive_from_sender` refines l4v `receive_ipc`'s `SendEP` arm** (x86 `receive_ipc_send_gen` /
`receive_ipc_cfInactive_gen`): one spec outcome related (`EpStateRel ∧ SR`), the spec not failing. Both IPC buffers and
a faulted or non-faulted sender (`hcase`); branches (`hbr`, case selectors): a non-call sender without fault on the
current core runs; a call or faulted sender without a reply push becomes `Inactive`. -/
theorem receive_from_senderA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (rv : U64) {rep : Option ObjRef} (hrv : optRef rv = rep)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xs.tcbFault = some f ∧ FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f)
    (hbr : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = false ∧ xs.tcbFault = none ∧ L.mem s (affA sd) = L.cpu s) ∨
      ((dd.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧
        ((dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) ∨ rep = none))) :
    endpoint.receive_from_sender st ar s a t e rv ⦃ r => r.2 = a ∧
      ¬ (specRecvSendA (specPtr t) (specPtr e) rep (specPtr sd :: q) σ).2 ∧
      ∃ σ', ((), σ') ∈ (specRecvSendA (specPtr t) (specPtr e) rep (specPtr sd :: q) σ).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  refine receive_from_senderContA hO hP hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb
    he hk hsh hks hu rv hcase ?_
  intro s2 σ2 dd hsT hts hse hstd hR2 hS2 hWf hE hks2 hq2 hT
  unfold recvSendAfterTransferA recvSendAfterCheckA
  -- the sporadic unblock of the sender, still blocked
  have hnr : runnable xs.tcbState = false := by rw [hstd]; rfl
  have hnq2 := hO.notQueued _ _ sd xs hS2 hks2 hnr
  refine WP.spec_bind (WP.spec_and (hO.unblockSporadic s2 σ2 sd xs hR2 hS2 hsT hks2 hnr hnq2)
    (hF.unblockSporadic s2 σ2 sd xs hR2 hS2 hsT hks2 hnr hnq2)) ?_
  rintro s3 ⟨⟨σ3, hA, hf3, hv3, hS3⟩, hw3⟩
  have hz3 : SSzA σ σ3 := (ssz_of_epStep hE).trans (hF.unblockSz _ _ _ hA)
  have hpre3 : FpA st T E R Bf Wr σ s s3 := FpA.trans hF (FpA.of_ew hWf) (ssz_of_epStep hE) (FpA.of_wr hw3)
  have hR3 := hR2.frame hP hf3 hv3
  obtain ⟨xs3, hks3, hs3st, -, -, hs3f, -⟩ := hv3.2.2.1 _ _ hks2
  have hq3 : ∀ e'' ∈ E, ∀ z, σ3.kheap (specPtr e'') = some (.endpoint z) → specPtr sd ∉ z.epQueue := by
    intro e'' he'' z hz
    obtain ⟨z2, hz2, -⟩ := hR2.ep e'' he''
    rw [hv3.1 _ _ hz2] at hz
    injection hz with hz; injection hz with hz; subst hz
    exact hq2 e'' he'' z2 hz2
  have hxs3 := hR3.at_tcb hsT hks3
  have hst3 : xs3.tcbState = .blockedOnSend (specPtr e) dd := hs3st.trans hstd
  step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  rcases hbr _ _ hstd with ⟨hcall, hfs, hon⟩ | ⟨hcf, hnp⟩
  · -- a non-call sender without fault runs
    have hf3' : xs3.tcbFault = none := hs3f.trans hfs
    have hft0 : ft = fl4_abi.consts.fault.NullFault := by
      rw [hft, hxs3.fault0.2 hf3']; unfold fl4_abi.consts.fault.NullFault; rfl
    simp only [hcall, hft0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [recvSend_runA rep hk hks hse hstd hT hks2 hA hks3 hcall hf3']
    exact recv_run_tailA hO hF hP a hSR hsT hon hR3 hS3 hks3 hst3 hf3' hq3 hpre3 hz3
  · -- a call or a faulted sender without a reply push becomes inactive
    have hcf3 : dd.senderIsCall = true ∨ xs3.tcbFault ≠ none := hcf.imp id fun h => by rw [hs3f]; exact h
    rw [recvSend_inactA rep hk hks hse hstd hT hks2 hA hks3 hcf3 hnp]
    have hI := set_thread_state_relF hO hF hP s3 σ3 hR3 hS3 hsT hks3 hq3 .inactive (by decide) sched.TS_INACTIVE
      (by unfold sched.TS_INACTIVE; rfl)
      (NoBlockE.updT hks3 _ (Or.inr (Or.inr ⟨rfl, (by rw [hst3]; rfl), (by rw [hst3]; exact fun h => by cases h)⟩)))
    have htail : (do
        let s4 ← sched.set_thread_state st s3 sd sched.TS_INACTIVE
        ok (s4, a)) ⦃ r => r.2 = a ∧
        ¬ (({((), stsAct (updK σ3 (specPtr sd) (.tcb { xs3 with tcbState := .inactive })) (specPtr sd))}, False) :
          Set (Unit × State Unit) × Prop).2 ∧
        ∃ σ', ((), σ') ∈ (({((), stsAct (updK σ3 (specPtr sd) (.tcb { xs3 with tcbState := .inactive }))
          (specPtr sd))}, False) : Set (Unit × State Unit) × Prop).1 ∧
          EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ :=
      WP.spec_bind hI fun s4 h4 => by
        rw [WP.spec_ok]
        obtain ⟨h4a, h4b, h4c⟩ := h4
        exact ⟨rfl, not_false, _, Set.mem_singleton _, h4a, h4b, FpA.trans hF hpre3 hz3 h4c⟩
    have hrv0 : rep = none → rv = 0#u64 := fun h => optRef_none (hrv.trans h)
    cases hcl : dd.senderIsCall with
    | true =>
      simp only [↓reduceIte]
      rcases hnp with ⟨hg0, hgr0⟩ | hrn
      · simp only [hg0, hgr0, Bool.false_eq_true, ↓reduceIte]
        exact htail
      · simp only [hrv0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ite_self]
        exact htail
    | false =>
      have hfn : xs3.tcbFault ≠ none := hcf3.resolve_left (by rw [hcl]; simp)
      have hb1 : (ft != fl4_abi.consts.fault.NullFault) = true := by
        rw [bne_iff_ne, hft]
        intro h
        apply hfn
        apply hxs3.fault0.1
        rw [h]; unfold fl4_abi.consts.fault.NullFault; rfl
      simp only [Bool.false_eq_true, hb1, ↓reduceIte]
      rcases hnp with ⟨hg0, hgr0⟩ | hrn
      · simp only [hg0, hgr0, Bool.false_eq_true, ↓reduceIte]
        exact htail
      · simp only [hrv0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ite_self]
        exact htail

end Fl4

end

end Fl4ProofsA64.P3.Endp
