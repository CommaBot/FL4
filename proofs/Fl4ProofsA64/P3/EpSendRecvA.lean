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
* **`RunTailOpA`** (composition op, one field `runTail`): `Endp.SchedOpsEA.restartTail` verbatim for a receiver that
  is `Running` instead of `Restart` (FL4's tail is the same `rustRestartTail`; the spec's is `specRestartTail` by
  `specSendTailA_eq`). Defined here so that `SchedOpsEA` keeps its ruled shape; MCS discharges it with the
  `restartTail` proof (neither tail reads the thread state).
* The transfer's placement at the dequeued state: `not_ew_offA` (a TCB word outside the written offsets is no
  endpoint write), `ibSame_ewA`, `lookup_ipc_buffer_sameA` (P1's `lookup_ipc_buffer_same` for both buffers),
  **`BufCover.ewA`**, **`StateRelA.updEpA`** (an endpoint written, the slot words kept).
* FL4: `SendMidA` (the state after the reply unlink), **`send_recv_replyA`** (the reply word read against the
  receiver's `BlockedOnReceive` reply, the unlink if any; the receiver keeps `inClassR` or gains `RelIfBound` from
  `SchedOpsEA.rd` before the unlink, so `Running` is `NoBlockE`'s branch 2), **`send_tail_fromA`** (from the `stsAct`
  state `set_thread_state dest Running` leaves: `RunTailOpA.runTail`), **`send_ipc_recv_runA`**.

Hypotheses (case selectors / placement, no named premise): `EPlaced`, `PlaceA` / `StateRelA` / `SlotsValidA` /
`BufCover` / `hoff` / `hu` (the transfer's, gen 9–10), `hcaps` (no extra caps), the sender not blocked on a receive
(`hnb`) and without fault (`hft`), `do_call = false`, `can_donate = false` (FL4 reads the receiver's SC word, which
`EpStateRel` does not relate), `RepOKA` of the receiver (gen 6), the receiver on the current core (`hon`, gen 7).
Not covered (gen 12): the call / faulted-sender branch (`reply_push` or `Inactive`: the sender blocks, which no
`SchedOpsEA` law allows) and the donation branch (`schedContextDonate`).
-/
import Fl4ProofsA64.P3.EpFaultXferA
import Fl4ProofsA64.P3.EpCancelIpcA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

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

end Spec

/-! ## The tail contract -/

section Hyps
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **The tail of a receiver set running** (composition op; `SchedOpsEA.restartTail` verbatim with `Running` for
`Restart`): FL4's `endpoint::unblock_sporadic` then `possible_switch_to` against the spec's sporadic check then
`possible_switch_to`, for a running TCB in no endpoint queue and no scheduler queue, on the current core. MCS
discharges it as `restartTail`. -/
structure RunTailOpA (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop) :
    Prop where
  runTail : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running →
    (∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) →
    L.mem s (affA t) = L.cpu s → NotQueued σ (specPtr t) →
    TailRefE st T E R Bf SR s σ (rustRestartTail st s t) (specRestartTail (specPtr t))

end Hyps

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

theorem ok_bind_specA {α β : Type} (x : α) (f : α → Result β) {P : β → Prop} (h : f x ⦃ P ⦄) :
    (do let y ← ok x; f y) ⦃ P ⦄ := by
  simp only [Bind.bind, bind_ok]; exact h

variable (T E R Bf SR) in
/-- The state after the reply unlink of `send_ipc` (`σ2` the spec's state after the transfer): related, the sender
kept, the receiver not runnable, not idle, in `inClassR` or with `RelIfBound`, and in no endpoint queue. -/
def SendMidA (t d : U64) (xt : Fl4SpecA64.Tcb) (rep : Option Fl4SpecA64.ObjRef) (σ2 : Fl4SpecA64.State Unit)
    (s3 : S) : Prop :=
  ∃ σ3 x3, EpStateRel T E R Bf (L.mem s3) σ3 ∧ SR s3 σ3 ∧
    Fl4Spec.NonDet.maybeM (Fl4SpecA64.replyUnlinkTcb (Z := Unit) (specPtr d)) rep σ2 = ({((), σ3)}, False) ∧
    σ3.kheap (specPtr t) = some (.tcb xt) ∧ σ3.kheap (specPtr d) = some (.tcb x3) ∧
    Fl4SpecA64.runnable x3.tcbState = false ∧ x3.tcbState ≠ .idleThreadState ∧
    (inClassR x3.tcbState x3.tcbFault ∨ RelIfBound σ3 (specPtr d)) ∧
    (∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)

open Fl4SpecA64 in
/-- **The reply step of `send_ipc`**: FL4's reply word of the receiver against its `BlockedOnReceive` reply, and the
unlink if any (`reply_unlink_rel`, one `stable` step from the dequeued state `(s1, σ1)`). -/
theorem send_recv_replyA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {s1 s2 : S}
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
      SendMidA (L := L) T E R Bf SR t d xt rep σ2 s3 ⦄ := by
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
    exact ⟨σ2, x2, hR2, hS2, rfl, hkt2, hkd2, (by rw [hst2]; rfl), (by rw [hst2]; exact fun h => by cases h),
      Or.inl (Or.inr (Or.inr (Or.inr ⟨_, _, _, hst2⟩))), hq2⟩
  | some r =>
    obtain ⟨hw0, hwr⟩ := optRef_some hrw
    have hwR := hrR (by simp)
    have hne0 : (L.mem s2 (tReplyA d) != 0#u64) = true := by simpa using hw0
    simp only [hne0, ↓reduceIte]
    subst hwr
    obtain ⟨xr, hkr, hback⟩ := hrr _ rfl
    have hrt : specPtr (L.mem s2 (tReplyA d)) ≠ specPtr t := kheap_ne hkr hkt2 (fun _ h1 h2 => by subst h1; cases h2)
    have hrd : specPtr (L.mem s2 (tReplyA d)) ≠ specPtr d := kheap_ne hkr hkd2 (fun _ h1 h2 => by subst h1; cases h2)
    refine WP.spec_mono (reply_unlink_rel hO hP hS1 hR2 hW2 hE2 hdT hkd1 hkd2 hO2 hblk hq2 hwR hkr) ?_
    rintro s3 ⟨hR3, hS3⟩
    refine ⟨_, { x2 with tcbState := .inactive }, hR3, hS3, replyUnlinkTcb_eq hkr hback hkd2 hst2, ?_, ?_, rfl,
      (fun h => by cases h), Or.inr ?_, ?_⟩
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
declaration): `RunTailOpA.runTail`, the receiver on the current core (`coreKeep`) and in no scheduler queue
(`SchedOpsEA.notQueued` before, `NotQueued.sts`). -/
theorem send_tail_fromA (hO : SchedOpsEA st T E R Bf SR) (hRT : RunTailOpA st T E R Bf SR) (hP : EPlaced T E R Bf)
    (a : A) {s s3 s5 : S} {σ σ3 : Fl4SpecA64.State Unit} (hSR : SR s σ) {d : U64} (hdT : d ∈ T)
    (hon : L.mem s (affA d) = L.cpu s) {x3 : Fl4SpecA64.Tcb} (hS3 : SR s3 σ3)
    (hkd3 : σ3.kheap (specPtr d) = some (.tcb x3)) (hnr : Fl4SpecA64.runnable x3.tcbState = false)
    (hq3 : ∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (hR5 : EpStateRel T E R Bf (L.mem s5)
      (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d)))
    (hS5 : SR s5 (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d))) :
    (do
      let s6 ← endpoint.unblock_sporadic st s5 d
      let s7 ← sched.possible_switch_to st s6 d
      ok (s7, a)) ⦃ r => r.2 = a ∧
      ¬ (specSendTailA (specPtr d) (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running }))
        (specPtr d))).2 ∧
      ∃ σ', ((), σ') ∈ (specSendTailA (specPtr d) (stsAct (updK σ3 (specPtr d)
        (.tcb { x3 with tcbState := .running })) (specPtr d))).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  obtain ⟨hk5, hq5, -, -⟩ := sts_facts hkd3 hq3 .running
  have hprog : (do
      let s6 ← endpoint.unblock_sporadic st s5 d
      let s7 ← sched.possible_switch_to st s6 d
      ok (s7, a)) = (rustRestartTail st s5 d >>= fun s7 => ok (s7, a)) := by
    first
      | (simp only [rustRestartTail, bind_assoc]; done)
      | (unfold rustRestartTail; simp only [Std.bind_tc_eq, Std.bind_assoc])
  rw [hprog, specSendTailA_eq]
  refine WP.spec_bind (hRT.runTail s5 _ d _ hR5 hS5 hdT hk5 rfl hq5 ((hO.coreKeep _ _ _ _ hSR hS5).onCore hdT hon)
    ((hO.notQueued _ _ d x3 hS3 hkd3 hnr).sts _ _ _)) ?_
  rintro s7 ⟨hnf, σ', hm, hf, hv, hS7⟩
  rw [WP.spec_ok]
  exact ⟨rfl, hnf, σ', hm, hR5.frame hP hf hv, hS7⟩

open Fl4SpecA64 in
/-- **`send_ipc` to a waiting receiver refines l4v `send_ipc`** (x86 `send_ipc_recv_gen`), for a non-call send
without donation from a sender without a fault: one spec outcome related (`EpStateRel ∧ SR`), the spec not failing.
Both IPC buffers (gen 10's `do_ipc_transfer_anyA`), a receiver with or without a reply object. -/
theorem send_ipc_recv_runA (hO : SchedOpsEA st T E R Bf SR) (hRT : RunTailOpA st T E R Bf SR)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 3) (hft : xt.tcbFault = none)
    {e d : U64} (he : e ∈ E) {q : List ObjRef} (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hdh : th d = some .tcb) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (badge : U64) (g gr : Bool)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (blk : Bool) :
    endpoint.send_ipc st ar s a blk false badge g gr false t e ⦃ r => r.2 = a ∧
      ¬ (sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ).2 ∧
      ∃ σ', ((), σ') ∈ (sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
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
  refine WP.spec_bind (ep_dequeue_raw hP s σ hR he hk hd) ?_
  rintro s1 ⟨-, hR1, hW1, hE1, hA1⟩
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
  refine WP.spec_bind (do_ipc_transfer_anyA hO hP hPl s1 a _ hR1 hS1 hSt1 hV1 hC1 ht hdT htd hth hdh hkt1 hkd1
    hu1 hoff e badge g (Or.inl ⟨hft, hcaps⟩) (some (specPtr e))) ?_
  rintro s2 ⟨σ2, hT, hpost⟩
  obtain ⟨hR2, hS2, -, hW2, hE2, hfr2, x2, hkd2, hx2⟩ := hpost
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
  -- the reply word and the unlink
  step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
  refine WP.spec_bind (send_recv_replyA hO hP hS1 hR2 hS2 hW2 hE2 hdT hfr2 htd' hkt2 hkd1 hkd2 hstd hst2' hrr hq2 i hi)
    ?_
  rintro s3 ⟨σ3, x3, hR3, hS3, hU, hkt3, hkd3, hnr3, hni3, hcls3, hq3⟩
  -- no call, the sender without fault, no donation
  have hxt3 := hR3.at_tcb ht hkt3
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
  have hf0 : i1 = fl4_abi.consts.fault.NullFault := by
    rw [hi1, hxt3.fault0.2 hft]; unfold fl4_abi.consts.fault.NullFault; rfl
  simp only [hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply ok_bind_specA
  -- the receiver runs
  refine WP.spec_bind (set_thread_state_rel hO hP s3 σ3 hR3 hS3 hdT hkd3 hq3 .running (by decide)
    sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) (NoBlockE.updT hkd3 _ (Or.inr (Or.inl ⟨rfl, hni3, hcls3⟩)))) ?_
  rintro s5 ⟨hR5, hS5⟩
  rw [sendIpc_recv_runA hk hkd hde hstd blk badge.bv g gr hT hU hkt3 hft hkd3]
  exact send_tail_fromA hO hRT hP a hSR hdT hon hS3 hkd3 hnr3 hq3 hR5 hS5

end Fl4

end

end Fl4ProofsA64.P3.Endp
