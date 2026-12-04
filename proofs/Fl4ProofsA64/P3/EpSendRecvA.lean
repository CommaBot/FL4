/-
P3 (aarch64, A64-P3-IPC gen 11): **`send_ipc` to an endpoint with a waiting receiver refines l4v `send_ipc`**
(`Z = Unit`) for a non-call send without SC donation from a sender without a fault (x86 `P3/EpSend`'s
`send_ipc_recv_gen`, `P3/EpTail`'s `specWakeTailE`): the receiver is dequeued (`ep_dequeue_raw`), the message
transferred (gen 10's `do_ipc_transfer_anyA`, both buffers, at the dequeued state), its reply object (if any) unlinked
(`reply_unlink_rel`), it is set running (`set_thread_state_rel`, the `stsAct` split), then the scheduler tail.

* Spec: `specSendTailA` (the tail after the receiver runs; x86 `specWakeTailE`), **`test_eq_assertA`**
  (`if_sporadic_cur_sc_test_refill_unblock_check` = its `assert` twin: both are `when (guard ∧ sc ≠ cur)`), hence
  `specSendTailA_eq` (= `specRestartTail`), **`sendIpc_recv_runA`** (x86 `sendIpc_recv_eq`: l4v `send_ipc` from the
  transfer's and the unlink's single outcomes).
* (gen 12, ruling Q1) `RunTailOpA` is gone: the receiver's tail uses the widened `SchedOpsEA.restartTail`
  (`Running ∨ Restart`; FL4's tail is `rustRestartTail`, the spec's `specRestartTail` by `specSendTailA_eq`).
* (gen 12) **`sendIpc_recv_blockA`** (x86 `sendIpc_callInactive_eq`: a call / faulted sender without a reply push
  becomes `Inactive`), `SchedKeepA` (queues, idle thread, scheduler action kept or choose-new), `SndRunA` (the
  sender's scheduler facts), `runnable_codeA`, `FaultOKA.ewA`, `not_queued_codeA`.
* The transfer's placement at the dequeued state: `not_ew_offA` (a TCB word outside the written offsets is no
  endpoint write), `ibSame_ewA`, `lookup_ipc_buffer_sameA` (P1's `lookup_ipc_buffer_same` for both buffers),
  **`BufCover.ewA`**, **`StateRelA.updEpA`** (an endpoint written, the slot words kept).
* FL4: `SendMidA` (the state after the reply unlink), **`send_recv_replyA`** (the reply word read against the
  receiver's `BlockedOnReceive` reply, the unlink if any; the receiver keeps `inClassR` or gains `RelIfBound` from
  `SchedOpsEA.rd` before the unlink, so `Running` is `NoBlockE`'s branch 2), **`send_tail_fromA`** (from the `stsAct`
  state `set_thread_state dest Running` leaves: `SchedOpsEA.restartTail`), (gen 12) **`set_thread_state_blockA`**
  (`SchedOpsEA.block`), **`send_block_tailA`**, and **`send_ipc_recvA`** (gen 11's `send_ipc_recv_runA`, replaced:
  both branches, `hcase` / `hbr`).

Hypotheses (case selectors / placement, no named premise): `EPlaced`, `PlaceA` / `StateRelA` / `SlotsValidA` /
`BufCover` / `hoff` / `hu` (the transfer's, gen 9–10), `hcaps` (no extra caps), the sender not blocked on a receive
(`hnb`) and without fault (`hft`), `do_call = false`, `can_donate = false` (FL4 reads the receiver's SC word, which
`EpStateRel` does not relate), `RepOKA` of the receiver (gen 6), the receiver on the current core (`hon`, gen 7).
(gen 12) The call / faulted-sender branch without a reply push (`hbr`'s second arm: no grant, or the receiver without
a reply object; the sender's `SndRunA`) is covered. Not covered: `reply_push` and the donation branch
(`schedContextDonate`), MCS contracts.
-/
import Fl4ProofsA64.P3.EpFaultXferA
import Fl4ProofsA64.P3.EpCancelIpcA
import Fl4ProofsA64.P3.EpFootHelpA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

/-! ## The spec side -/

section Spec
open Fl4SpecA64 Fl4Spec

/-- The spec's tail of `send_ipc` after the receiver runs (x86 `specWakeTailE`). -/
def specSendTailA (d : ObjRef) : SMonad Unit Unit := do
  let destSc ← getTcbObjRef Tcb.tcbSchedContext d
  ifSporadicCurScTestRefillUnblockCheck destSc
  possibleSwitchTo d

/-- `if_sporadic_cur_sc_test_refill_unblock_check` is its `assert` twin: both run the unblock check when the SC is
sporadic and not the current one. -/
theorem test_eq_assertA (o : Option ObjRef) :
    ifSporadicCurScTestRefillUnblockCheck (Z := Unit) o = ifSporadicCurScAssertRefillUnblockCheck o := by
  cases o with
  | none => rfl
  | some p =>
    unfold ifSporadicCurScTestRefillUnblockCheck ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck
    simp only [NonDet.maybeM]
    congr 1; funext sc; congr 1; funext cur; congr 1; funext g
    unfold NonDet.when
    by_cases hg : g <;> by_cases hc : p = cur <;> simp [hg, hc]

theorem specSendTailA_eq (d : ObjRef) : specSendTailA d = specRestartTail d := by
  unfold specSendTailA specRestartTail
  simp only [test_eq_assertA]

theorem nd_when_false_bindA {σ' β : Type} {P : Prop} [Decidable P] (h : ¬ P) (m : NonDet σ' Unit)
    (f : Unit → NonDet σ' β) (s : σ') : (NonDet.when P m >>= f) s = f () s := by
  unfold NonDet.when; rw [if_neg h]; exact nd_pure_bind' () f s

/-- **The spec's `send_ipc` to a waiting receiver** `d` (non-call, no donation, the sender without a fault), from the
transfer's and the reply unlink's single outcomes (x86 `sendIpc_recv_eq`). -/
theorem sendIpc_recv_runA {σ : State Unit} {t e d : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    (hde : d ≠ e) {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload}
    (hst : xd.tcbState = .blockedOnReceive e' rep dd) (blk : Bool) (badge : Badge) (g gr : Bool)
    {σ2 σ3 : State Unit}
    (hT : doIpcTransfer (Z := Unit) t (some e) badge g d (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))) =
      ({((), σ2)}, False))
    (hU : NonDet.maybeM (replyUnlinkTcb (Z := Unit) d) rep σ2 = ({((), σ3)}, False))
    {xt3 x3 : Tcb} (hkt3 : σ3.kheap t = some (.tcb xt3)) (hf3 : xt3.tcbFault = none)
    (hkd3 : σ3.kheap d = some (.tcb x3)) :
    sendIpc (Z := Unit) blk false badge g gr false t e σ =
      specSendTailA d (stsAct (updK σ3 d (.tcb { x3 with tcbState := .running })) d) := by
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hde, hkd]
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases blk <;> dsimp only <;>
  · rw [nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])), nd_bind_one (getThreadState_eq hkd1), hst]
    dsimp only
    rw [nd_pure_bind', nd_bind_one hT, nd_bind_one hU, nd_bind_one (getTcbObjRef_eq _ hkd3),
      nd_bind_one (threadGet_eq _ hkt3), hf3]
    simp only [Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, ↓reduceIte, false_and]
    rw [nd_when_false_bindA (by simp), nd_bind_one (setThreadState_eq _ hkd3)]
    rfl

/-- (gen 12) **The spec's `send_ipc` to a waiting receiver `d` for a call or a faulted sender without a reply push**
(x86 `sendIpc_callInactive_eq`): the sender becomes `Inactive`, then the receiver runs. -/
theorem sendIpc_recv_blockA {σ : State Unit} {t e d : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    (hde : d ≠ e) {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload}
    (hst : xd.tcbState = .blockedOnReceive e' rep dd) (blk call : Bool) (badge : Badge) (g gr cd : Bool)
    {σ2 σ3 : State Unit}
    (hT : doIpcTransfer (Z := Unit) t (some e) badge g d (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))) =
      ({((), σ2)}, False))
    (hU : NonDet.maybeM (replyUnlinkTcb (Z := Unit) d) rep σ2 = ({((), σ3)}, False))
    {xt3 x3 : Tcb} (hkt3 : σ3.kheap t = some (.tcb xt3)) (hkd3 : σ3.kheap d = some (.tcb x3)) (htd : t ≠ d)
    (hcf : call = true ∨ xt3.tcbFault ≠ none) (hnp : (g = false ∧ gr = false) ∨ rep = none) :
    sendIpc (Z := Unit) blk call badge g gr cd t e σ =
      specSendTailA d (stsAct (updK (stsAct (updK σ3 t (.tcb { xt3 with tcbState := .inactive })) t) d
        (.tcb { x3 with tcbState := .running })) d) := by
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hde, hkd]
  have hkd4 : (stsAct (updK σ3 t (.tcb { xt3 with tcbState := .inactive })) t).kheap d = some (.tcb x3) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne (Ne.symm htd), hkd3]
  have hn : ¬ ((g = true ∨ gr = true) ∧ rep ≠ none) := by
    rintro ⟨h1, h2⟩
    rcases hnp with ⟨rfl, rfl⟩ | rfl
    · simp at h1
    · exact h2 rfl
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases blk <;> dsimp only <;>
  · rw [nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])), nd_bind_one (getThreadState_eq hkd1), hst]
    dsimp only
    rw [nd_pure_bind', nd_bind_one hT, nd_bind_one hU, nd_bind_one (getTcbObjRef_eq _ hkd3),
      nd_bind_one (threadGet_eq _ hkt3), if_pos hcf, if_neg hn, nd_bind_one (setThreadState_eq _ hkt3),
      nd_bind_one (setThreadState_eq _ hkd4)]
    rfl

/-- (gen 12) **What the IPC steps keep of the scheduler state**: the ready and release queues, the idle thread, and
the scheduler action (or it becomes choose-new, `set_thread_state_act`). -/
def SchedKeepA (σ σ' : State Unit) : Prop :=
  σ'.readyQueues = σ.readyQueues ∧ σ'.releaseQueue = σ.releaseQueue ∧ σ'.idleThread = σ.idleThread ∧
    (σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread)

theorem SchedKeepA.refl (σ : State Unit) : SchedKeepA σ σ := ⟨rfl, rfl, rfl, Or.inl rfl⟩

theorem SchedKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : SchedKeepA σ1 σ2) (h2 : SchedKeepA σ2 σ3) :
    SchedKeepA σ1 σ3 := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  refine ⟨a2.trans a1, b2.trans b1, c2.trans c1, ?_⟩
  rcases d2 with d2 | d2
  · rw [d2]; exact d1
  · exact Or.inr d2

theorem SchedKeepA.upd (σ : State Unit) (p : ObjRef) (o : KernelObject) : SchedKeepA σ (updK σ p o) :=
  ⟨rfl, rfl, rfl, Or.inl rfl⟩

theorem SchedKeepA.sts (σ : State Unit) (t : ObjRef) : SchedKeepA σ (stsAct σ t) := by
  refine ⟨stsAct_readyQueues σ t, stsAct_releaseQueue σ t, stsAct_idleThread σ t, ?_⟩
  unfold stsAct
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem SchedKeepA.step {σ σ' : State Unit} (h : EpStep σ σ') : SchedKeepA σ σ' :=
  have e := h.2.1
  ⟨by have := congrArg AbstractState.readyQueues e; exact this,
    by have := congrArg AbstractState.releaseQueue e; exact this,
    by have := congrArg AbstractState.idleThread e; exact this,
    Or.inl (by have := congrArg AbstractState.schedulerAction e; exact this)⟩

/-- (gen 12) **The scheduler facts of a running sender** (case selectors at the current thread, as `P3/NtfnBlockA`'s
`hRun` / `hNQ` / `hsane` / `hnidle`): runnable, in no scheduler queue, not the switch target, not idle. -/
def SndRunA (σ : State Unit) (t : ObjRef) (x : Tcb) : Prop :=
  runnable x.tcbState = true ∧ NotQueued σ t ∧ (∀ u, σ.schedulerAction = .switchThread u → u ≠ t) ∧
    t ≠ σ.idleThread

theorem SndRunA.keep {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (h : SndRunA σ t x) (hk : SchedKeepA σ σ') :
    SndRunA σ' t x := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := hk
  refine ⟨h1, ⟨by rw [k1]; exact h2, by rw [k2]; exact h3⟩, fun u hu => ?_, by rw [k3]; exact h5⟩
  rcases k4 with k4 | k4 <;> rw [k4] at hu
  · exact h4 u hu
  · cases hu

theorem runnable_codeA {ts : ThreadState} (h : runnable ts = true) : tsCode ts ≠ 3 ∧ tsCode ts ≠ 4 := by
  rcases ts with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [runnable, tsCode] at h ⊢

end Spec

/-! ## The transfer's placement after the dequeue -/

section Place
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- A TCB word at an offset the endpoint code does not write is no endpoint write. -/
theorem not_ew_offA (hP : EPlaced T E R Bf) {t K : U64} (ht : t ∈ T) (hK : K.val < 4096)
    (hw : ¬ TWOffN K.val) (h1 : K.val ≠ 3496) (h2 : K.val ≠ 3504) :
    ¬ EWrite T E R Bf (core.num.U64.wrapping_add t K) := by
  have hv : (core.num.U64.wrapping_add t K).val = t.val + K.val := tw_val (hP.tcb t ht) hK
  rintro (⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨y, hy, h | h⟩ | h)
  · have := hP.et e he t ht; omega
  · have := hP.rt r hr t ht; omega
  · by_cases hyt : y = t
    · subst hyt
      obtain ⟨-, h2'⟩ := h
      rw [hv, show y.val + K.val - y.val = K.val by omega] at h2'
      exact hw h2'
    · have := tcb_disj hP ht hy hyt
      obtain ⟨h1', h2'⟩ := h
      unfold TWOffN at h2'; omega
  · by_cases hyt : y = t
    · subst hyt; unfold TL at h; omega
    · have := tcb_disj hP ht hy hyt; unfold TL at h; omega
  · have := hP.bt _ h t ht; omega

/-- The words FL4's buffer lookup reads are no endpoint writes. -/
theorem ibSame_ewA (hP : EPlaced T E R Bf) {s s' : S} (hW : WritesIn st s s' (EWrite T E R Bf)) {t : U64}
    (ht : t ∈ T) : IbSame (L := L) s s' t := by
  have hta := hP.tcb t ht
  refine ⟨hW.2.2 _ (field_aligned hta (by simp) (by simp))
      (not_ew_offA hP ht (K := 3512#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp)), ?_, ?_⟩
  · rw [sbWordA_eq]
    exact hW.2.2 _ (field_aligned hta (by simp) (by simp))
      (not_ew_offA hP ht (K := 64#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
  · rw [sbWordA8_eq]
    exact hW.2.2 _ (field_aligned hta (by simp) (by simp))
      (not_ew_offA hP ht (K := 72#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))

/-- Endpoint writes preserve the IPC-buffer cap. -/
theorem BufNativeA.ewA (hP : EPlaced T E R Bf) {s s' : S}
    (hNative : BufNativeA T (L.mem s)) (hW : WritesIn st s s' (EWrite T E R Bf)) :
    BufNativeA T (L.mem s') :=
  hNative.frame fun t ht => (ibSame_ewA hP hW ht).2

/-- P1's `lookup_ipc_buffer_same` for both buffers. -/
theorem lookup_ipc_buffer_sameA {s s' : S} {t : U64} (h : IbSame (L := L) s s' t) (b : Bool) :
    msg.lookup_ipc_buffer st s' b t = msg.lookup_ipc_buffer st s b t := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold msg.lookup_ipc_buffer
  rw [ipc_buffer_word, ipc_buffer_word, h1]
  have hs : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by simp [obj.Tcb.slot, lift, sbWordA]
  rw [hs]; simp only [bind_ok]
  have hc : obj.Slot.cap st (sbWordA t) s' = obj.Slot.cap st (sbWordA t) s := by
    unfold obj.Slot.cap; rw [L.read_pair_eq, L.read_pair_eq, h2, h3]
  rw [hc]

/-- **`BufCover` across endpoint writes** that keep every TCB of the spec. -/
theorem BufCover.ewA (hP : EPlaced T E R Bf) {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (hC : BufCover st T Bf s σ) (hW : WritesIn st s s' (EWrite T E R Bf))
    (hk : ∀ t ∈ T, ∀ x, σ'.kheap (specPtr t) = some (.tcb x) → σ.kheap (specPtr t) = some (.tcb x)) :
    BufCover st T Bf s' σ' := by
  intro t ht x b sb w hx hb hl
  rw [lookup_ipc_buffer_sameA (ibSame_ewA hP hW ht)] at hl
  exact hC t ht x b sb w (hk t ht x hx) hb hl

/-- (gen 12) **`FaultOKA` across endpoint writes** (it reads the sender's flags and SC words, no endpoint write). -/
theorem FaultOKA.ewA (hP : EPlaced T E R Bf) {s s' : S} (hW : WritesIn st s s' (EWrite T E R Bf)) {snd : U64}
    (hs : snd ∈ T) {rbo : Option Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} {f : Fl4SpecA64.Fault}
    (h : FaultOKA (L := L) s snd rbo x f) : FaultOKA (L := L) s' snd rbo x f := by
  have hta := hP.tcb snd hs
  have h1 : L.mem s' (tTflA snd) = L.mem s (tTflA snd) := hW.2.2 _ (field_aligned hta (by simp) (by simp))
    (not_ew_offA hP hs (K := 3456#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
  have h2 : L.mem s' (scA snd) = L.mem s (scA snd) := hW.2.2 _ (field_aligned hta (by simp) (by simp))
    (not_ew_offA hP hs (K := 3464#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
  unfold FaultOKA at h ⊢
  rw [h1, h2]
  exact h

/-- (gen 12) A TCB whose state word is neither blocked-on-receive nor blocked-on-send is in no endpoint queue. -/
theorem not_queued_codeA {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) {t : U64}
    (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hc : tsCode x.tcbState ≠ 3 ∧ tsCode x.tcbState ≠ 4) :
    ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
  intro e he z hz hm
  obtain ⟨xs, -, hq, hb⟩ := (hR.at_ep he hz).queue
  rw [hq, List.mem_map] at hm
  obtain ⟨y, hy, ey⟩ := hm
  have := specPtr_inj ey
  subst this
  have hst := (hR.at_tcb ht hk).st
  rcases (hb y hy).2 with h | h <;> omega

open Fl4SpecA64 in
/-- **`StateRelA` across an endpoint write** (the slot words kept). -/
theorem _root_.Fl4ProofsA64.P3.StateRelA.updEpA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    {mem mem' : U64 → U64} {σ : State Unit} (hR : StateRelA th mem σ)
    (hc : ∀ y, IsSlotA th y → mem' y = mem y ∧
      mem' (core.num.U64.wrapping_add y 8#u64) = mem (core.num.U64.wrapping_add y 8#u64))
    {p : ObjRef} {x : Endpoint} (hk : σ.kheap p = some (.endpoint x)) (x' : Endpoint) :
    StateRelA th mem' (updK σ p (.endpoint x')) := by
  have hR' : StateRelA th mem' σ := hR.congrA fun z hz => by
    obtain ⟨h1, h2⟩ := hc z (slotW_isSlot hPl hz)
    unfold capAtA; rw [h1, h2]
  refine ⟨fun q r hq => ?_, fun t ht => ?_⟩
  · obtain ⟨cs, h1, h2, h3⟩ := hR'.cnode q r hq
    have hne : specPtr q ≠ p := fun e => by rw [e, hk] at h1; cases h1
    exact ⟨cs, by rw [updK_kheap, Function.update_of_ne hne, h1], h2, h3⟩
  · obtain ⟨z, h1, h2⟩ := hR'.tcb t ht
    have hne : specPtr t ≠ p := fun e => by rw [e, hk] at h1; cases h1
    exact ⟨z, by rw [updK_kheap, Function.update_of_ne hne, h1], h2⟩

end Place

/-! ## FL4 -/

section Fl4
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

theorem ok_bind_specA {α β : Type} (x : α) (f : α → Result β) {P : β → Prop} (h : f x ⦃ P ⦄) :
    (do let y ← ok x; f y) ⦃ P ⦄ := by
  simp only [Bind.bind, bind_ok]; exact h

variable (T E R Bf SR) in
/-- The state after the reply unlink of `send_ipc` (`σ2` the spec's state after the transfer): related, the sender
kept, the receiver not runnable, not idle, in `inClassR` or with `RelIfBound`, and in no endpoint queue; (gen 12) the
scheduler state kept (`SchedKeepA`). -/
def SendMidA (t d : U64) (xt : Fl4SpecA64.Tcb) (rep : Option Fl4SpecA64.ObjRef) (σ2 : Fl4SpecA64.State Unit)
    (s3 : S) : Prop :=
  ∃ σ3 x3, EpStateRel T E R Bf (L.mem s3) σ3 ∧ SR s3 σ3 ∧
    Fl4Spec.NonDet.maybeM (Fl4SpecA64.replyUnlinkTcb (Z := Unit) (specPtr d)) rep σ2 = ({((), σ3)}, False) ∧
    σ3.kheap (specPtr t) = some (.tcb xt) ∧ σ3.kheap (specPtr d) = some (.tcb x3) ∧
    Fl4SpecA64.runnable x3.tcbState = false ∧ x3.tcbState ≠ .idleThreadState ∧
    (inClassR x3.tcbState x3.tcbFault ∨ RelIfBound σ3 (specPtr d)) ∧
    (∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue) ∧ SchedKeepA σ2 σ3 ∧
    SSzA σ2 σ3

open Fl4SpecA64 in
/-- **The reply step of `send_ipc`**: FL4's reply word of the receiver against its `BlockedOnReceive` reply, and the
unlink if any (`reply_unlink_rel`, one `stable` step from the dequeued state `(s1, σ1)`). -/
theorem send_recv_replyA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {s1 s2 : S}
    {σ1 σ2 : State Unit} (hS1 : SR s1 σ1) (hR2 : EpStateRel T E R Bf (L.mem s2) σ2) (hS2 : SR s2 σ2)
    (hW2 : WritesIn st s1 s2 (EWrite T E R Bf)) (hE2 : EpStep σ1 σ2) {t d : U64} (hdT : d ∈ T)
    (hfr2 : ∀ p, p ≠ specPtr d → σ2.kheap p = σ1.kheap p) (htd' : specPtr t ≠ specPtr d) {xt xd x2 : Tcb}
    (hkt2 : σ2.kheap (specPtr t) = some (.tcb xt)) (hkd1 : σ1.kheap (specPtr d) = some (.tcb xd))
    (hkd2 : σ2.kheap (specPtr d) = some (.tcb x2)) {e : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload}
    (hst1 : xd.tcbState = .blockedOnReceive e rep dd) (hst2 : x2.tcbState = .blockedOnReceive e rep dd)
    (hrr : ∀ r, rep = some r → ∃ xr, σ2.kheap r = some (.reply xr) ∧ xr.replyTcb = some (specPtr d))
    (hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (i : U64) (hi : i = L.mem s2 (tReplyA d)) :
    (if (i != 0#u64) = true then ipc.reply_unlink st s2 i d else ok s2) ⦃ s3 =>
      SendMidA (L := L) T E R Bf SR t d xt rep σ2 s3 ∧ FpA st T E R Bf Wr σ2 s2 s3 ⦄ := by
  subst hi
  have hxd2 := hR2.at_tcb hdT hkd2
  obtain ⟨hrw, hrR⟩ := hxd2.recv _ _ _ hst2
  have hO2 : OnlyT σ1 σ2 (specPtr d) := fun q hq x' y' h1 h2 => by
    rw [hfr2 q hq, h1] at h2; injection h2 with h2; injection h2 with h2; exact h2.symm
  have hblk : runnable xd.tcbState = false ∧ xd.tcbState ≠ .idleThreadState := by
    rw [hst1]; exact ⟨rfl, fun h => by cases h⟩
  have hrel2 : RelIfBound σ2 (specPtr d) := hO.rd _ _ _ _ hS2 hkd2 (Or.inr (Or.inr (Or.inr ⟨_, _, _, hst2⟩)))
  cases rep with
  | none =>
    have h0 : L.mem s2 (tReplyA d) = 0#u64 := optRef_none hrw
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨⟨σ2, x2, hR2, hS2, rfl, hkt2, hkd2, (by rw [hst2]; rfl), (by rw [hst2]; exact fun h => by cases h),
      Or.inl (Or.inr (Or.inr (Or.inr ⟨_, _, _, hst2⟩))), hq2, SchedKeepA.refl _, SSzA.refl _⟩, FpA.refl _ _⟩
  | some r =>
    obtain ⟨hw0, hwr⟩ := optRef_some hrw
    have hwR := hrR (by simp)
    have hne0 : (L.mem s2 (tReplyA d) != 0#u64) = true := by simpa using hw0
    simp only [hne0, ↓reduceIte]
    subst hwr
    obtain ⟨xr, hkr, hback⟩ := hrr _ rfl
    have hrt : specPtr (L.mem s2 (tReplyA d)) ≠ specPtr t := kheap_ne hkr hkt2 (fun _ h1 h2 => by subst h1; cases h2)
    have hrd : specPtr (L.mem s2 (tReplyA d)) ≠ specPtr d := kheap_ne hkr hkd2 (fun _ h1 h2 => by subst h1; cases h2)
    refine WP.spec_mono (reply_unlink_relF hO hF hP hS1 hR2 hW2 hE2 hdT hkd1 hkd2 hO2 hblk hq2 hwR hkr) ?_
    rintro s3 ⟨hR3, hS3, hfp⟩
    refine ⟨⟨_, { x2 with tcbState := .inactive }, hR3, hS3, replyUnlinkTcb_eq hkr hback hkd2 hst2, ?_, ?_, rfl,
      (fun h => by cases h), Or.inr ?_, ?_, (SchedKeepA.upd _ _ _).trans ((SchedKeepA.upd _ _ _).trans
        (SchedKeepA.sts _ _)), (ssz_updK_reply _ _ _).trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _))⟩, hfp⟩
    · rw [stsAct_kheap, updK_kheap, Function.update_of_ne htd', updK_kheap, Function.update_of_ne hrt.symm, hkt2]
    · rw [stsAct_kheap, updK_kheap, Function.update_self]
    · refine RelIfBound.keep hrel2 (by rw [stsAct_releaseQueue]; rfl) (by rw [stsAct_curTime]; rfl)
        (fun x' hx' => ?_) (fun q y' n hq' => ?_)
      · rw [stsAct_kheap, updK_kheap, Function.update_self] at hx'
        injection hx' with hx'; injection hx' with hx'; subst hx'; exact ⟨x2, hkd2, rfl⟩
      · rw [stsAct_kheap, updK_kheap, updK_kheap, Function.update_apply, Function.update_apply] at hq'
        split_ifs at hq' <;> first | exact hq' | cases hq'
    · intro e'' he'' z hz
      rw [stsAct_kheap, updK_kheap] at hz
      have hne : specPtr e'' ≠ specPtr d := by intro h; rw [h, Function.update_self] at hz; cases hz
      rw [Function.update_of_ne hne, updK_kheap] at hz
      have hne' : specPtr e'' ≠ specPtr (L.mem s2 (tReplyA d)) := by
        intro h; rw [h, Function.update_self] at hz; cases hz
      rw [Function.update_of_ne hne'] at hz
      exact hq2 e'' he'' z hz

/-- **The tail of `send_ipc`** from the `stsAct` state `set_thread_state dest Running` leaves (a separate
declaration): `SchedOpsEA.restartTail` (gen 12: widened to `Running`), the receiver on the current core (`coreKeep`)
and in no scheduler queue (`SchedOpsEA.notQueued` before, `NotQueued.sts`). -/
theorem send_tail_fromA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf)
    (a : A) {s s3 s5 : S} {σ σ3 : Fl4SpecA64.State Unit} (hSR : SR s σ) {d : U64} (hdT : d ∈ T)
    (hon : L.mem s (affA d) = L.cpu s) {x3 : Fl4SpecA64.Tcb} (hS3 : SR s3 σ3)
    (hkd3 : σ3.kheap (specPtr d) = some (.tcb x3)) (hnr : Fl4SpecA64.runnable x3.tcbState = false)
    (hq3 : ∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (hR5 : EpStateRel T E R Bf (L.mem s5)
      (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d)))
    (hS5 : SR s5 (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d)))
    {σb : Fl4SpecA64.State Unit} {sb : S} (hpre : FpA st T E R Bf Wr σb sb s5)
    (hz : SSzA σb (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d))) :
    (do
      let s6 ← endpoint.unblock_sporadic st s5 d
      let s7 ← sched.possible_switch_to st s6 d
      ok (s7, a)) ⦃ r => r.2 = a ∧
      ¬ (specSendTailA (specPtr d) (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running }))
        (specPtr d))).2 ∧
      ∃ σ', ((), σ') ∈ (specSendTailA (specPtr d) (stsAct (updK σ3 (specPtr d)
        (.tcb { x3 with tcbState := .running })) (specPtr d))).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σb sb r.1 ⦄ := by
  obtain ⟨hk5, hq5, -, -⟩ := sts_facts hkd3 hq3 .running
  have hprog : (do
      let s6 ← endpoint.unblock_sporadic st s5 d
      let s7 ← sched.possible_switch_to st s6 d
      ok (s7, a)) = (rustRestartTail st s5 d >>= fun s7 => ok (s7, a)) := by
    first
      | (simp only [rustRestartTail, bind_assoc]; done)
      | (unfold rustRestartTail; simp only [Std.bind_tc_eq, Std.bind_assoc])
  rw [hprog, specSendTailA_eq]
  have hcore := (hO.coreKeep _ _ _ _ hSR hS5).onCore hdT hon
  have hnq : NotQueued (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d))
      (specPtr d) := (hO.notQueued _ _ d x3 hS3 hkd3 hnr).sts _ _ _
  refine WP.spec_bind (WP.spec_and (hO.restartTail s5 _ d _ hR5 hS5 hdT hk5 (Or.inl rfl) hq5 hcore hnq)
    (hF.restartTail s5 _ d _ hR5 hS5 hdT hk5 (Or.inl rfl) hq5 hcore hnq)) ?_
  rintro s7 ⟨⟨hnf, σ', hm, hf, hv, hS7⟩, hw⟩
  rw [WP.spec_ok]
  exact ⟨rfl, hnf, σ', hm, hR5.frame hP hf hv, hS7, FpA.trans hF hpre hz (FpA.of_wr hw)⟩

/-- (gen 12) **`set_thread_state t ts` blocking a thread** (the sender of a call / faulted send set `Inactive`): the
state word, then `SchedOpsEA.block` (the thread in no scheduler queue, `RelIfBound`, not the switch target, not idle;
only its TCB changes), then `schedule_tcb`. -/
theorem set_thread_state_blockA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hNQ : NotQueued σ (specPtr t)) (hRB : RelIfBound σ (specPtr t))
    (hsane : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr t) (hni : specPtr t ≠ σ.idleThread)
    (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3) (code : U64) (hcode : code.val = tsCode ts) :
    sched.set_thread_state st s t code ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      FpA st T E R Bf Wr σ s s' ⦄ := by
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  subst hs1
  obtain ⟨hR1, hW1, hS1⟩ := write_state_rel hP s σ hR ht hk hq ts hts code hcode
  have hSR1 := hO.block _ _ _ _ t hSR hNQ hRB hsane hni hW1 hS1 fun p x' y' h1 h2 hp => by
    rw [updK_kheap, Function.update_of_ne hp, h1] at h2
    injection h2 with h2; injection h2 with h2; subst h2; exact ⟨rfl, id⟩
  refine WP.spec_mono (WP.spec_and (hO.scheduleTcb _ _ t hR1 hSR1 ht) (hF.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s2 ⟨⟨hf, hS⟩, hw⟩
  exact ⟨hR1.frame hP hf (KView.stsAct' _ _), hS,
    FpA.trans hF (FpA.of_ew hW1) (ssz_updK_tcb σ _ _) (FpA.of_wr hw)⟩

/-- (gen 12) **The tail of `send_ipc` for a call / faulted sender without a reply push** (from the state after the
reply unlink; a separate declaration): the sender `Inactive` (`set_thread_state_blockA`, its scheduler facts
`SndRunA`, `RelIfBound` by `SchedOpsEA.rd`), then the receiver running and `send_tail_fromA`. -/
theorem send_block_tailA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (a : A) {s s3 : S}
    {σ σ3 : Fl4SpecA64.State Unit} (hSR : SR s σ) {t d : U64} (ht : t ∈ T) (hdT : d ∈ T) (htd : t ≠ d)
    (hon : L.mem s (affA d) = L.cpu s) {xt x3 : Fl4SpecA64.Tcb} (hR3 : EpStateRel T E R Bf (L.mem s3) σ3)
    (hS3 : SR s3 σ3) (hkt3 : σ3.kheap (specPtr t) = some (.tcb xt)) (hsr : SndRunA σ3 (specPtr t) xt)
    (hkd3 : σ3.kheap (specPtr d) = some (.tcb x3)) (hnr3 : Fl4SpecA64.runnable x3.tcbState = false)
    (hni3 : x3.tcbState ≠ .idleThreadState) (hcls3 : inClassR x3.tcbState x3.tcbFault ∨ RelIfBound σ3 (specPtr d))
    (hq3 : ∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    {σ4 : Fl4SpecA64.State Unit}
    (h4 : σ4 = stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t))
    {σb : Fl4SpecA64.State Unit} {sb : S} (hpre : FpA st T E R Bf Wr σb sb s3) (hzb : SSzA σb σ3) :
    (do
      let (s4, a1) ← (do
        let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
        ok (s5, a))
      let s5 ← sched.set_thread_state st s4 d sched.TS_RUNNING
      let s6 ← endpoint.unblock_sporadic st s5 d
      let s7 ← sched.possible_switch_to st s6 d
      ok (s7, a1)) ⦃ r => r.2 = a ∧
      ¬ (specSendTailA (specPtr d) (stsAct (updK σ4 (specPtr d) (.tcb { x3 with tcbState := .running }))
        (specPtr d))).2 ∧
      ∃ σ', ((), σ') ∈ (specSendTailA (specPtr d) (stsAct (updK σ4 (specPtr d)
        (.tcb { x3 with tcbState := .running })) (specPtr d))).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σb sb r.1 ⦄ := by
  subst h4
  obtain ⟨hrun, hNQ, hsane, hni⟩ := hsr
  have hqt := not_queued_codeA hR3 ht hkt3 (runnable_codeA hrun)
  have hRB : RelIfBound σ3 (specPtr t) := hO.rd _ _ _ _ hS3 hkt3 (Or.inl hrun)
  have hdt' : specPtr d ≠ specPtr t := fun h => htd (specPtr_inj h).symm
  have hA : (do
      let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
      ok (s5, a)) ⦃ r => r.2 = a ∧ EpStateRel T E R Bf (L.mem r.1)
        (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)) ∧
        SR r.1 (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)) ∧
        FpA st T E R Bf Wr σ3 s3 r.1 ⦄ :=
    WP.spec_bind (set_thread_state_blockA hO hF hP s3 σ3 hR3 hS3 ht hkt3 hqt hNQ hRB hsane hni
      .inactive (by decide) sched.TS_INACTIVE (by unfold sched.TS_INACTIVE; rfl))
      fun s5 h5 => by rw [WP.spec_ok]; exact ⟨rfl, h5⟩
  refine WP.spec_bind hA ?_
  rintro ⟨s4, a1⟩ ⟨ha1, hR4, hS4, hfp4⟩
  dsimp only at ha1 hR4 hS4 hfp4 ⊢
  subst ha1
  have hk4 : (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)).kheap (specPtr d) =
      some (.tcb x3) := by rw [stsAct_kheap, updK_kheap, Function.update_of_ne hdt', hkd3]
  have hq4 : ∀ e ∈ E, ∀ z, (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive }))
      (specPtr t)).kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e he z hz
    rw [stsAct_kheap, updK_kheap] at hz
    by_cases hne : specPtr e = specPtr t
    · rw [hne, Function.update_self] at hz; cases hz
    · rw [Function.update_of_ne hne] at hz; exact hq3 e he z hz
  have hcls4 : inClassR x3.tcbState x3.tcbFault ∨ RelIfBound (stsAct (updK σ3 (specPtr t)
      (.tcb { xt with tcbState := .inactive })) (specPtr t)) (specPtr d) :=
    hcls3.imp id fun h => RelIfBound.keep h (by rw [stsAct_releaseQueue]; rfl) (by rw [stsAct_curTime]; rfl)
    (fun x' hx' => ⟨x', by rwa [stsAct_kheap, updK_kheap, Function.update_of_ne hdt'] at hx', rfl⟩)
    (fun q y n hq' => by
      rw [stsAct_kheap, updK_kheap, Function.update_apply] at hq'
      split_ifs at hq' <;> first | exact hq' | cases hq')
  refine WP.spec_bind (set_thread_state_relF hO hF hP s4 _ hR4 hS4 hdT hk4 hq4 .running (by decide)
    sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) (NoBlockE.updT hk4 _ (Or.inr (Or.inl ⟨rfl, hni3, hcls4⟩)))) ?_
  rintro s5 ⟨hR5, hS5, hfp5⟩
  have hz4 : SSzA σb (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)) :=
    hzb.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _))
  exact send_tail_fromA hO hF hP a1 hSR hdT hon hS4 hk4 hnr3 hq4 hR5 hS5
    (FpA.trans hF (FpA.trans hF hpre hzb hfp4) hz4 hfp5)
    (hz4.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)))

/-- The send-to-receiver program after unlinking the receiver's reply. -/
def sendRecvAfterUnlinkA (s3 : S) (a : A) (t d i : U64) (call g gr cd : Bool) : Result (S × A) := do
  let (s4, a1) ←
    if call
    then
      if i != 0#u64
      then
        if g
        then
          ipc.reply_push st ar s3 a t
            d i cd
        else
          if gr
          then
            ipc.reply_push st ar s3 a t
              d i cd
          else
            do
            let s5 ←
              sched.set_thread_state st s3 t
                sched.TS_INACTIVE
            ok (s5, a)
      else
        do
        let s5 ←
          sched.set_thread_state st s3 t
            sched.TS_INACTIVE
        ok (s5, a)
    else
      do
      let i1 ← obj.Tcb.fault_type st t s3
      if i1 != fl4_abi.consts.fault.NullFault
      then
        if i != 0#u64
        then
          if g
          then
            ipc.reply_push st ar s3 a t
              d i cd
          else
            if gr
            then
              ipc.reply_push st ar s3 a t
                d i cd
            else
              let s5 ←
                sched.set_thread_state st s3 t
                  sched.TS_INACTIVE
              ok (s5, a)
        else
          let s5 ←
            sched.set_thread_state st s3 t
              sched.TS_INACTIVE
          ok (s5, a)
      else
        if cd
        then
          let i2 ← obj.Tcb.sc st d s3
          if i2 = 0#u64
          then
            let i3 ← obj.Tcb.sc st t s3
            schedcontext.donate st ar s3 a i3
              d
          else ok (s3, a)
        else ok (s3, a)
  let s5 ←
    sched.set_thread_state st s4 d sched.TS_RUNNING
  let s6 ← endpoint.unblock_sporadic st s5 d
  let s7 ← sched.possible_switch_to st s6 d
  ok (s7, a1)
/-- The send-to-receiver program after the IPC transfer, beginning with the reply unlink. -/
def sendRecvAfterTransferA (s2 : S) (a : A) (t d : U64) (call g gr cd : Bool) : Result (S × A) := do
  let i ← obj.Tcb.reply_obj st d s2
  let s3 ←
    if i != 0#u64
    then ipc.reply_unlink st s2 i d
    else ok s2
  sendRecvAfterUnlinkA (st := st) (ar := ar) s3 a t d i call g gr cd

variable (st T Bf) in
/-- What the dequeue and the IPC transfer of a send to the waiting receiver `d` may write: `e`'s two words, the `Ep`
links of the threads blocked on `e` (at the entry state `s`), `d`'s registers and the IPC buffers. -/
def RecvFpA (s : S) (e d b : U64) : Prop :=
  EW e b ∨ (∃ w ∈ T, L.mem s (tBlockA w) = e ∧ TL w b) ∨ RcvRegA d b ∨ BufW Bf b

open Fl4SpecA64 in
/-- Share the dequeue, transfer and reply-word setup with the endpoint reply-push proof. -/
theorem send_ipc_recvContA (hO : SchedOpsEA st T E R Bf SR)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 3)
    {e d : U64} (he : e ∈ E) {q : List ObjRef} (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hdh : th d = some .tcb) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d))
    (badge : U64) (g gr : Bool) (blk call cd : Bool)
    (hcase : (xt.tcbFault = none ∧ (g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xt.tcbFault = some f ∧ FaultOKA (L := L) s t (ipcBufOfA true xd) xt f)
    {Post : S × A → Prop}
    (hFinish : ∀ {s1 s2 : S} {σ2 : State Unit} {x2 : Tcb} {rep : Option ObjRef} {dd : ReceiverPayload},
      let σ1 := updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))
      d ∈ T → t ≠ d → specPtr d ≠ specPtr e →
      SR s1 σ1 → EpStateRel T E R Bf (L.mem s2) σ2 → SR s2 σ2 →
      WritesIn st s s2 (EWrite T E R Bf) → EpStep σ σ2 →
      WritesIn st s1 s2 (EWrite T E R Bf) → EpStep σ1 σ2 →
      (∀ p, p ≠ specPtr d → σ2.kheap p = σ1.kheap p) →
      σ2.kheap (specPtr t) = some (.tcb xt) → σ1.kheap (specPtr d) = some (.tcb xd) →
      σ2.kheap (specPtr d) = some (.tcb x2) →
      xd.tcbState = .blockedOnReceive (specPtr e) rep dd →
      x2.tcbState = .blockedOnReceive (specPtr e) rep dd →
      (∀ r, rep = some r → ∃ xr, σ2.kheap r = some (.reply xr) ∧ xr.replyTcb = some (specPtr d)) →
      (∀ e' ∈ E, ∀ z, σ2.kheap (specPtr e') = some (.endpoint z) → specPtr d ∉ z.epQueue) →
      (doIpcTransfer (Z := Unit) (specPtr t) (some (specPtr e)) badge.bv g (specPtr d) σ1 =
        ({((), σ2)}, False)) →
      WritesIn st s s2 (RecvFpA st T Bf s e d) →
      sendRecvAfterTransferA (st := st) (ar := ar) s2 a t d call g gr cd ⦃ Post ⦄) :
    endpoint.send_ipc st ar s a blk call badge g gr cd t e ⦃ Post ⦄ := by
  obtain ⟨hst2, xs, hxs0, hq, hQ, hB⟩ := hR.at_ep he hk
  obtain ⟨d', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
  simp only [List.map_cons, List.cons.injEq] at hq
  obtain ⟨hd', hq'⟩ := hq
  have hdd : d = d' := specPtr_inj hd'
  subst hdd
  have hdT : d ∈ T := hQ.mem d (by simp)
  have hda := hP.tcb d hdT
  have hxd := hR.at_tcb hdT hkd
  have hxt := hR.at_tcb ht hkt
  have hd3 : (L.mem s (stA d)).val = 3 := (hB d (by simp)).1
  have hdb : L.mem s (tBlockA d) = e := (hB d (by simp)).2
  obtain ⟨e', rep, dd, hstd⟩ := tsCode_three (hxd.st.symm.trans hd3)
  have he' : e' = specPtr e := by
    have := hxd.blk e' (by rw [hstd]; rfl); rw [hdb] at this; exact this.symm
  subst he'
  have htd : t ≠ d := by intro h; subst h; exact hnb (hxt.st.symm.trans hd3)
  have hde : specPtr d ≠ specPtr e := kheap_ne hkd hk (fun _ h1 h2 => by subst h1; cases h2)
  have hte : specPtr t ≠ specPtr e := kheap_ne hkt hk (fun _ h1 h2 => by subst h1; cases h2)
  have htd' : specPtr t ≠ specPtr d := fun h => htd (specPtr_inj h)
  -- FL4: the endpoint's state and queue
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨st0, hst0⟩
  rw [epState_eq, hst2] at hst0
  subst hst0
  rw [if_neg (by rw [ep_state_vals.1]; decide), if_neg (by rw [ep_state_vals.2.1]; decide)]
  step with endpoint.get_queue.spec as ⟨q0, hq0⟩
  have hhead : q0.head = d := by rw [hq0, epQ_eq]; exact hQ.head
  rw [hhead]
  -- the dequeue
  have hd : specPtr d ∈ (Endpoint.recvEP (specPtr d :: q)).epQueue := by simp [Endpoint.epQueue]
  refine WP.spec_bind (WP.spec_and (ep_dequeue_raw hP s σ hR he hk hd)
    (ep_dequeue_full hP s he d (d :: xs') hQ (by simp))) ?_
  rintro s1 ⟨⟨-, hR1, hW1, hE1, hA1⟩, -, -, hQA, -⟩
  have hS1 := hO.stable _ _ _ _ hSR hW1 hE1 (NoBlockE.updO _ _ fun _ h => by cases h)
  have hkt1 : (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))).kheap (specPtr t) =
      some (.tcb xt) := by rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hkd1 : (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))).kheap (specPtr d) =
      some (.tcb xd) := by rw [updK_kheap, Function.update_of_ne hde, hkd]
  -- the transfer's placement at the dequeued state
  have hmem : ∀ y, IsSlotA th y → L.mem s1 y = L.mem s y ∧
      L.mem s1 (core.num.U64.wrapping_add y 8#u64) = L.mem s (core.num.U64.wrapping_add y 8#u64) := by
    intro y hy
    have hal : Aligned y := by have := (IsSlotA.al32 hPl hy).1; unfold Aligned; omega
    exact ⟨hW1.2.2 y hal (hoff y hy).1, hW1.2.2 _ (wa_al hal (by simp)) (hoff y hy).2⟩
  have hSt1 := hSt.updEpA hPl hmem hk (epDeq (.recvEP (specPtr d :: q)) (specPtr d))
  have hV1 : SlotsValidA th (L.mem s1) := slotsValid_xferA hV hmem
  have hC1 : BufCover st T Bf s1 (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) :=
    BufCover.ewA hP hC hW1 fun u _ x hx => by
      have hne : specPtr u ≠ specPtr e := fun h => by
        rw [h, updK_kheap, Function.update_self] at hx; cases hx
      rwa [updK_kheap, Function.update_of_ne hne] at hx
  have hu1 : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) :=
    fun rp hrp k hk' => inUserFrame_updK hk (fun _ h => by cases h) _ (hu rp hrp k hk')
  -- the transfer
  refine WP.spec_bind (do_ipc_transfer_anyA hO hP hPl s1 a _ hR1 hS1 hSt1 hV1 hC1 (hNative.ewA hP hW1) ht hdT htd hth hdh hkt1 hkd1
    hu1 hoff e badge g (hcase.imp id fun ⟨f, hf, hok⟩ => ⟨f, hf, FaultOKA.ewA hP hW1 ht hok⟩)
    (some (specPtr e))) ?_
  rintro s2 ⟨σ2, hT, hpost⟩
  obtain ⟨hR2, hS2, hag2, hW2, hE2, hfr2, x2, hkd2, hx2⟩ := hpost
  have hfp : WritesIn st s s2 (RecvFpA st T Bf s e d) :=
    ⟨hW2.1.trans hW1.1, hW2.2.1.trans hW1.2.1, fun b hb hn =>
      (hag2 b hb ⟨fun h => hn (Or.inr (Or.inr (Or.inl h))), fun h => hn (Or.inr (Or.inr (Or.inr h)))⟩).trans
        (hQA b hb ⟨fun h => hn (Or.inl h), fun ⟨w, hw, hl⟩ =>
          hn (Or.inr (Or.inl ⟨w, hQ.mem w hw, (hB w hw).2, hl⟩))⟩)⟩
  have hkt2 : σ2.kheap (specPtr t) = some (.tcb xt) := by rw [hfr2 _ htd', hkt1]
  have hst2' : x2.tcbState = .blockedOnReceive (specPtr e) rep dd := by rw [hx2]; exact hstd
  have hk1e : (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))).kheap (specPtr e) =
      some (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d))) := by rw [updK_kheap, Function.update_self]
  have hdb1 : L.mem s1 (tBlockA d) = e := by rw [hA1 _ (a_blk hda).1 ⟨d, hdT, (a_blk hda).2⟩, hdb]
  have hq1 := dequeued_not_queued hR1 he hdb1 hk1e
    (epDeq_not_mem (z := .recvEP (specPtr d :: q)) (xs := d :: xs') (by rw [hq']; rfl) hQ.nodup d)
  have hq2 : ∀ e'' ∈ E, ∀ z, σ2.kheap (specPtr e'') = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e'' he'' z hz
    have hne : specPtr e'' ≠ specPtr d := by intro h; rw [h, hkd2] at hz; cases hz
    exact hq1 e'' he'' z (by rwa [hfr2 _ hne] at hz)
  have hrr : ∀ r, rep = some r → ∃ xr, σ2.kheap r = some (.reply xr) ∧ xr.replyTcb = some (specPtr d) := by
    intro r hr
    obtain ⟨xr, hkr, hb⟩ := hrep xd hkd _ _ _ (by rw [hstd, hr])
    have hre : r ≠ specPtr e := fun h => by rw [h, hk] at hkr; cases hkr
    have hrd : r ≠ specPtr d := fun h => by rw [h, hkd] at hkr; cases hkr
    exact ⟨xr, by rw [hfr2 _ hrd, updK_kheap, Function.update_of_ne hre, hkr], hb⟩
  exact hFinish hdT htd hde hS1 hR2 hS2 (WritesIn.ew hW1 hW2) (hE1.trans hE2)
    hW2 hE2 hfr2 hkt2 hkd1 hkd2 hstd hst2' hrr hq2 hT hfp

open Fl4SpecA64 in
/-- **`send_ipc` to a waiting receiver refines l4v `send_ipc`** (x86 `send_ipc_recv_gen`): one spec outcome related
(`EpStateRel ∧ SR`), the spec not failing. Both IPC buffers (gen 10's `do_ipc_transfer_anyA`, a faulted or a
non-faulted sender, `hcase`), a receiver with or without a reply object. Branches (`hbr`, case selectors): (gen 11) a
non-call send without donation from a sender without a fault; (gen 12) a call or a faulted sender without a reply push
(no grant, or the receiver without a reply object): the sender becomes `Inactive` (its scheduler facts `SndRunA` at
the entry state). -/
theorem send_ipc_recvA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 3)
    {e d : U64} (he : e ∈ E) {q : List ObjRef} (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hdh : th d = some .tcb) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (badge : U64) (g gr : Bool) (blk call cd : Bool)
    (hcase : (xt.tcbFault = none ∧ (g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xt.tcbFault = some f ∧ FaultOKA (L := L) s t (ipcBufOfA true xd) xt f)
    (hbr : (call = false ∧ xt.tcbFault = none ∧ cd = false) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧
        ((g = false ∧ gr = false) ∨ ∀ e' r dd, xd.tcbState ≠ .blockedOnReceive e' (some r) dd) ∧
        SndRunA σ (specPtr t) xt)) :
    endpoint.send_ipc st ar s a blk call badge g gr cd t e ⦃ r => r.2 = a ∧
      ¬ (sendIpc (Z := Unit) blk call badge.bv g gr cd (specPtr t) (specPtr e) σ).2 ∧
      ∃ σ', ((), σ') ∈ (sendIpc (Z := Unit) blk call badge.bv g gr cd (specPtr t) (specPtr e) σ).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  refine send_ipc_recvContA hO hP hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb
    he hk hdh hkd hu hrep badge g gr blk call cd hcase ?_
  intro s1 s2 σ2 x2 rep dd σ1 hdT htd hde hS1 hR2 hS2 hWf hE hW2 hE2 hfr2 hkt2 hkd1 hkd2 hstd hst2' hrr hq2 hT _
  have htd' : specPtr t ≠ specPtr d := fun h => htd (specPtr_inj h)
  have hK2 := SchedKeepA.step hE
  unfold sendRecvAfterTransferA sendRecvAfterUnlinkA
  -- the reply word and the unlink
  step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
  have hi0 : rep = none → i = 0#u64 := fun h => by
    rw [hi]; exact optRef_none (((hR2.at_tcb hdT hkd2).recv _ _ _ hst2').1.trans h)
  refine WP.spec_bind (send_recv_replyA hO hF hP hS1 hR2 hS2 hW2 hE2 hdT hfr2 htd' hkt2 hkd1 hkd2 hstd hst2' hrr hq2 i hi)
    ?_
  rintro s3 ⟨⟨σ3, x3, hR3, hS3, hU, hkt3, hkd3, hnr3, hni3, hcls3, hq3, hK3, hz3⟩, hfp3⟩
  have hzσ3 : SSzA σ σ3 := (ssz_of_epStep hE).trans hz3
  have hpre3 := FpA.trans hF (FpA.of_ew hWf) (ssz_of_epStep hE) hfp3
  have hxt3 := hR3.at_tcb ht hkt3
  rcases hbr with ⟨rfl, hft, rfl⟩ | ⟨hcf, hnp, hsr⟩
  · -- no call, the sender without fault, no donation
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
    have hf0 : i1 = fl4_abi.consts.fault.NullFault := by
      rw [hi1, hxt3.fault0.2 hft]; unfold fl4_abi.consts.fault.NullFault; rfl
    simp only [hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply ok_bind_specA
    -- the receiver runs
    refine WP.spec_bind (set_thread_state_relF hO hF hP s3 σ3 hR3 hS3 hdT hkd3 hq3 .running (by decide)
      sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) (NoBlockE.updT hkd3 _ (Or.inr (Or.inl ⟨rfl, hni3, hcls3⟩))))
      ?_
    rintro s5 ⟨hR5, hS5, hfp5⟩
    rw [sendIpc_recv_runA hk hkd hde hstd blk badge.bv g gr hT hU hkt3 hft hkd3]
    exact send_tail_fromA hO hF hP a hSR hdT hon hS3 hkd3 hnr3 hq3 hR5 hS5 (FpA.trans hF hpre3 hzσ3 hfp5)
      (hzσ3.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)))
  · -- a call or a faulted sender, no reply push: the sender becomes inactive
    have hsr3 := hsr.keep (hK2.trans hK3)
    have hnp' : (g = false ∧ gr = false) ∨ rep = none := hnp.imp id fun h => by
      cases rep with
      | none => rfl
      | some r => exact absurd hstd (h _ r dd)
    rw [sendIpc_recv_blockA hk hkd hde hstd blk call badge.bv g gr cd hT hU hkt3 hkd3 htd' hcf hnp']
    have htail := send_block_tailA hO hF hP a hSR ht hdT htd hon hR3 hS3 hkt3 hsr3 hkd3 hnr3 hni3 hcls3 hq3 rfl hpre3 hzσ3
    cases call with
    | true =>
      simp only [↓reduceIte]
      rcases hnp' with ⟨rfl, rfl⟩ | hrn
      · simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
        exact htail
      · simp only [hi0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact htail
    | false =>
      have hfn : xt.tcbFault ≠ none := hcf.resolve_left (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
      have hb1 : (i1 != fl4_abi.consts.fault.NullFault) = true := by
        rw [bne_iff_ne, hi1]
        intro h
        apply hfn
        apply hxt3.fault0.1
        rw [h]; unfold fl4_abi.consts.fault.NullFault; rfl
      simp only [hb1, ↓reduceIte]
      rcases hnp' with ⟨rfl, rfl⟩ | hrn
      · simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
        exact htail
      · simp only [hi0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact htail

end Fl4

end

end Fl4ProofsA64.P3.Endp
