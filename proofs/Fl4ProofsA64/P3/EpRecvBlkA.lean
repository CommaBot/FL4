/-
P3 (aarch64, A64-P3-IPC gen 13): **`receive_ipc`'s blocking paths refine l4v `receive_ipc_blocked`** (`Z = Unit`;
x86 `P3/EpRecv` `receive_ipc_block` / `receive_ipc_poll`): FL4's `wait_for_sender` on an idle endpoint or one with
waiting receivers.

* **`block_recv_writesA`** (the three TCB words of a blocking receive: state, block object, reply object) and
  **`block_recv_relA`**: they relate to the spec's TCB `BlockedOnReceive e reply ⦇receiverCanGrant := false⦈`
  (`TcbRelE.restateA`, the reply word against `reply` by `optRef`), `SR` kept by `SchedOpsEA.block` (the receiver, the
  current thread, blocks: `SndRunA`, `RelIfBound` by `SchedOpsEA.rd`);
* **`recv_append_fromA`**: `ep_append_relA` with `isRecv = true` from any later related state where the endpoint,
  the priorities and the receiver's state / block words are the entry's or the written ones (sortedness carried by
  `sorted_transferA`);
* **`wait_for_sender_blockA`**: the three words, `schedule_tcb` ↔ `set_thread_state_act`, the reply object's TCB word
  if any (`set_reply_obj_ref reply_tcb_update r (Some t)`, one `SchedOpsEA.stable` step), then `ep_append`: one spec
  outcome of `receive_ipc_blocked True`, related;
* **`wait_for_sender_pollA`**: a polling receive writes the badge register 0 (`do_nbrecv_failed_transfer`,
  `write_reg_rel`, one `stable` step).

Case selectors / placement (no named premise): `EPlaced`, `SndRunA` (the receiver is the running thread), `CanBlockA
true` (the endpoint is idle or has receivers), `hsort` (P1 `PrioSorted`), the reply argument (`optRef rv = reply`,
`rv ∈ R` if any).
-/
import Fl4ProofsA64.P3.EpSendBlkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- The payload of a blocking receive (`receive_ipc_blocked`: `⦇receiverCanGrant = False⦈`). -/
abbrev rcvPl0A : Fl4SpecA64.ReceiverPayload := { receiverCanGrant := false }

/-- The three writes of a blocking receive. -/
theorem block_recv_writesA (hP : EPlaced T E R Bf) (s : S) {t : U64} (ht : t ∈ T) (e rv : U64) :
    let s3 := L.wr (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_RECV) (tBlockA t) e) (tReplyA t) rv
    Agree (L.mem s) (L.mem s3) (fun b => b.val ≠ t.val + 3328 ∧ b.val ≠ t.val + 3336 ∧ b.val ≠ t.val + 3360) ∧
      L.mem s3 (stA t) = sched.TS_BLOCKED_ON_RECV ∧ L.mem s3 (tBlockA t) = e ∧ L.mem s3 (tReplyA t) = rv ∧
      WritesIn st s s3 (EWrite T E R Bf) := by
  intro s3
  have hta := hP.tcb t ht
  have a1 := (a_st hta).1; have a2 := (a_blk hta).1; have a3 := (a_reply hta).1
  have v1 := val_st hta; have v2 := val_blk hta; have v3 := val_reply hta
  have g1 := agree_wr2A (L := L) (s := s) (v := sched.TS_BLOCKED_ON_RECV) (w := e) a1 a2
  have g2 := agree_wr (L := L) (s := L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_RECV) (tBlockA t) e) (v := rv) a3
  refine ⟨(g1.mono fun b hb => ?_).trans (g2.mono fun b hb => ?_), ?_, ?_, ?_, ?_⟩
  · rw [v1, v2]; omega
  · rw [v3]; omega
  · show L.mem (L.wr (L.wr (L.wr s _ _) _ _) _ _) _ = _
    rw [L.mem_wr_ne a3 a1 (by omega), L.mem_wr_ne a2 a1 (by omega), L.mem_wr_same a1]
  · show L.mem (L.wr (L.wr (L.wr s _ _) _ _) _ _) _ = _
    rw [L.mem_wr_ne a3 a2 (by omega), L.mem_wr_same a2]
  · exact L.mem_wr_same a3
  · refine ((wr_ewrite (E := E) (R := R) (Bf := Bf) ht (twf_ofA 3328 v1 (by unfold TWOffN; omega)) a1 s _).trans
      ((wr_ewrite (E := E) (R := R) (Bf := Bf) ht (twf_ofA 3336 v2 (by unfold TWOffN; omega)) a2 _ _).trans
      (wr_ewrite (E := E) (R := R) (Bf := Bf) ht (twf_ofA 3360 v3 (by unfold TWOffN; omega)) a3 _ _))).mono
      fun b hb => ?_
    rcases hb with hb | hb | hb <;> exact hb

/-- The blocking receive's three TCB words: related to the spec's TCB `BlockedOnReceive e rep rp`, and `SR` kept by
`SchedOpsEA.block` (the receiver, the current thread, blocks; `RelIfBound` by `SchedOpsEA.rd`). -/
theorem block_recv_relA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsr : SndRunA σ (specPtr t) xt) (e rv : U64) {rep : Option Fl4SpecA64.ObjRef} (hrv : optRef rv = rep)
    (hrR : rep ≠ none → rv ∈ R) (rp : Fl4SpecA64.ReceiverPayload) :
    EpStateRel T E R Bf (L.mem (L.wr (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_RECV) (tBlockA t) e) (tReplyA t) rv))
      (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) rep rp })) ∧
    SR (L.wr (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_RECV) (tBlockA t) e) (tReplyA t) rv)
      (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) rep rp })) := by
  have hxt := hR.at_tcb ht hkt
  have hta := hP.tcb t ht
  obtain ⟨hrun, hNQ, hsane, hni⟩ := hsr
  have hq := not_queued_codeA hR ht hkt (runnable_codeA hrun)
  have hRB : RelIfBound σ (specPtr t) := hO.rd _ _ _ _ hSR hkt (Or.inl hrun)
  obtain ⟨hA3, r1, r2, r3, hW3⟩ := block_recv_writesA (L := L) (E := E) (R := R) (Bf := Bf) hP s ht e rv
  have v1 := val_st hta; have v2 := val_blk hta; have v3 := val_reply hta
  refine ⟨?_, hO.block _ _ _ _ t hSR hNQ hRB hsane hni hW3 (EpStep.tcb hkt _ xt.tcbArch)
    fun p x' y' h1 h2 hp => ?_⟩
  · refine hR.upd_tcb hP ht _ (hA3.mono fun b hb => ?_) (Or.inl hq) ?_
    · have n1 : b.val ≠ (stA t).val := fun h => hb.2 (TF.of_val (a_st hta).2 h)
      have n2 : b.val ≠ (tBlockA t).val := fun h => hb.2 (TF.of_val (a_blk hta).2 h)
      have n3 : b.val ≠ (tReplyA t).val := fun h => hb.2 (TF.of_val (a_reply hta).2 h)
      omega
    refine hxt.restateA hta (hA3.mono fun b hb => ?_) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_
    · have := hb.2; omega
    · rw [r1]; unfold sched.TS_BLOCKED_ON_RECV; rfl
    · intro e' h
      simp only [Fl4SpecA64.epBlocked, Option.some.injEq] at h
      subst h; rw [r2]
    · intro e' d'' h; cases h
    · intro e' r d'' h
      simp only [Fl4SpecA64.ThreadState.blockedOnReceive.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨by rw [r3, hrv], fun h => by rw [r3]; exact hrR h⟩
    · intro r h; cases h
  · rw [updK_kheap, Function.update_of_ne hp, h1] at h2
    injection h2 with h2; injection h2 with h2; subst h2; exact ⟨rfl, id⟩

/-- **`ep_append` of a blocking receiver** from a later related state (`ep_append_relA` with `isRecv = true`; the
queue's sortedness carried from the entry state by `sorted_transferA`). -/
theorem recv_append_fromA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {s s5 : S}
    {σ σ5 : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T) {e : U64}
    (he : e ∈ E) {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x)) (hc : CanBlockA true x)
    (htq : specPtr t ∉ x.epQueue)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → PrioSorted (fun y => L.mem s (prioA y)) xs)
    (hR5 : EpStateRel T E R Bf (L.mem s5) σ5) (hS5 : SR s5 σ5) {x5 : Fl4SpecA64.Tcb}
    (hkt5 : σ5.kheap (specPtr t) = some (.tcb x5)) (hk5 : σ5.kheap (specPtr e) = some (.endpoint x))
    (hpr : ∀ y ∈ T, L.mem s5 (prioA y) = L.mem s (prioA y)) (hst : L.mem s5 (stA t) = sched.TS_BLOCKED_ON_RECV)
    (hb : L.mem s5 (tBlockA t) = e) :
    endpoint.ep_append st s5 e t obj.EP_RECV ⦃ s' =>
      ∃ σ', Fl4SpecA64.tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) true σ5 = ({((), σ')}, False) ∧
        EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ WritesIn st s5 s' (EWrite T E R Bf) ⦄ :=
  ep_append_relA hO hP s5 σ5 hR5 hS5 ht hkt5 he hk5 true hc htq
    (by rw [hst]; unfold sched.TS_BLOCKED_ON_RECV; rfl) hb
    (sorted_transferA hP.tcb (hR.at_ep he hk) (hR5.at_ep he hk5) hpr hsort)

/-- **Blocking receive** on an idle endpoint or one with waiting receivers (x86 `receive_ipc_block`): the three TCB
words (`block_recv_relA`), `schedule_tcb`, the reply object's TCB word if any, then `recv_append_fromA`; one outcome
of l4v `receive_ipc_blocked True`. -/
theorem wait_for_sender_blockA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsr : SndRunA σ (specPtr t) xt)
    {e : U64} (he : e ∈ E) {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA true x)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → PrioSorted (fun y => L.mem s (prioA y)) xs)
    (rv : U64) {rep : Option Fl4SpecA64.ObjRef} (hrv : optRef rv = rep) (hrR : rep ≠ none → rv ∈ R) :
    endpoint.wait_for_sender st s t e true rv ⦃ s' => ∃ σ',
      Fl4SpecA64.receiveIpcBlocked (Z := Unit) true (specPtr t) (specPtr e) rep σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ FpA st T E R Bf Wr σ s s' ⦄ := by
  have hta := hP.tcb t ht
  have htq : specPtr t ∉ x.epQueue := not_queued_codeA hR ht hkt (runnable_codeA hsr.1) e he x hk
  have hnt : specPtr e ≠ specPtr t := kheap_ne hk hkt (fun _ h1 h2 => by subst h1; cases h2)
  unfold endpoint.wait_for_sender
  simp only [↓reduceIte]
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  step with obj.Tcb.set_block_obj.spec as ⟨s2, hs2⟩
  step with obj.Tcb.set_reply_obj.spec as ⟨s3, hs3⟩
  subst hs1 hs2 hs3
  obtain ⟨hA3, r1, r2, -, hW3⟩ := block_recv_writesA (L := L) (E := E) (R := R) (Bf := Bf) hP s ht e rv
  obtain ⟨hR1, hSR1⟩ := block_recv_relA hO hP s σ hR hSR ht hkt hsr e rv hrv hrR rcvPl0A
  refine WP.spec_bind (WP.spec_and (hO.scheduleTcb _ _ t hR1 hSR1 ht) (hF.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s4 ⟨⟨hf4, hS4⟩, hw4⟩
  have hfp4 : FpA st T E R Bf Wr σ _ s4 :=
    FpA.trans hF (FpA.of_ew hW3) (ssz_updK_tcb σ (specPtr t) _) (FpA.of_wr hw4)
  have hz4 : SSzA σ (stsAct (updK σ (specPtr t)
      (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) rep rcvPl0A })) (specPtr t)) :=
    (ssz_updK_tcb σ (specPtr t) _).trans (ssz_stsAct _ _)
  have hR4 : EpStateRel T E R Bf (L.mem s4)
      (stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) rep rcvPl0A }))
        (specPtr t)) := hR1.frame hP hf4 (KView.stsAct' _ _)
  have hk4 : (stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) rep rcvPl0A }))
      (specPtr t)).kheap (specPtr e) = some (.endpoint x) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hnt, hk]
  have hkt4 : (stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) rep rcvPl0A }))
      (specPtr t)).kheap (specPtr t) =
        some (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) rep rcvPl0A }) := by
    rw [stsAct_kheap, updK_kheap, Function.update_self]
  have hpr4 : ∀ y ∈ T, L.mem s4 (prioA y) = L.mem s (prioA y) := by
    intro y hy
    have hya := hP.tcb y hy
    rw [hf4 _ (a_prio hya).1 (Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl (a_prio hya).2⟩)))]
    refine hA3 _ (a_prio hya).1 ?_
    have := val_prio hya
    by_cases eyt : y = t
    · subst eyt; omega
    · have := tcb_disj hP ht hy eyt; omega
  have hst4 : L.mem s4 (stA t) = sched.TS_BLOCKED_ON_RECV := by
    rw [hf4 _ (a_st hta).1 (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (a_st hta).2⟩))), r1]
  have hb4 : L.mem s4 (tBlockA t) = e := by
    rw [hf4 _ (a_blk hta).1 (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (a_blk hta).2⟩))), r2]
  cases rep with
  | none =>
    have h0 : rv = 0#u64 := optRef_none hrv
    subst h0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hspec : Fl4SpecA64.receiveIpcBlocked (Z := Unit) true (specPtr t) (specPtr e) none σ =
        Fl4SpecA64.tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) true (stsAct (updK σ (specPtr t)
          (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) none rcvPl0A }))
          (specPtr t)) := by
      unfold Fl4SpecA64.receiveIpcBlocked
      simp only [↓reduceIte]
      rw [nd_bind_one (setThreadState_eq _ hkt)]
      exact nd_pure_bind' () (fun _ => Fl4SpecA64.tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) true) _
    refine WP.spec_mono (recv_append_fromA hO hP hR ht he hk hc htq hsort hR4 hS4 hkt4 hk4 hpr4 hst4 hb4) ?_
    rintro s' ⟨σ', h1, h2, h3, hW6⟩
    exact ⟨σ', hspec.trans h1, h2, h3, FpA.trans hF hfp4 hz4 (FpA.of_ew hW6)⟩
  | some r =>
    obtain ⟨hw0, hwr⟩ := optRef_some hrv
    subst hwr
    have hrR' := hrR (by simp)
    have hne : (rv != 0#u64) = true := by simpa using hw0
    simp only [hne, ↓reduceIte]
    have hB : (do
        let s6 ← obj.Reply.set_tcb st rv s4 t
        ok (s6, t)) ⦃ r => r = (L.wr s4 (rTcbA rv) t, t) ⦄ :=
      WP.spec_bind (obj.Reply.set_tcb.spec s4 rv t) fun s6 h6 => by rw [WP.spec_ok, h6]
    refine WP.spec_bind hB ?_
    rintro ⟨s5, t5⟩ h5
    simp only [Prod.mk.injEq] at h5
    obtain ⟨rfl, ht5⟩ := h5
    subst t5
    have hal := (a_rtcb hP hrR').1
    have hag := agree_wr (L := L) (s := s4) (v := t) hal
    obtain ⟨xr, hkr4, -⟩ := hR4.reply rv hrR'
    have htne : t ≠ 0#u64 := fun h => hta.ne0 (by rw [h]; rfl)
    have hR5 := hR4.upd_reply hP hrR' { xr with replyTcb := some (specPtr t) }
      (hag.mono fun b hb => by rw [rTcbA_val]; exact hb.2) (by rw [rd_wr_eq hal, optRef_ne htne])
    have hW5 : WritesIn st s4 (L.wr s4 (rTcbA rv) t) (EWrite T E R Bf) :=
      (writesIn_wr hal).mono fun b hb => by subst hb; exact Or.inr (Or.inl ⟨rv, hrR', rTcbA_val rv⟩)
    have hS5 := hO.stable _ _ _ _ hS4 hW5 (EpStep.reply hkr4 (some (specPtr t)))
      (NoBlockE.updO _ _ fun _ h => by cases h)
    have hrt' : specPtr rv ≠ specPtr t := kheap_ne hkr4 hkt4 (fun _ h1 h2 => by subst h1; cases h2)
    have hre' : specPtr rv ≠ specPtr e := kheap_ne hkr4 hk4 (fun _ h1 h2 => by subst h1; cases h2)
    have hspec : Fl4SpecA64.receiveIpcBlocked (Z := Unit) true (specPtr t) (specPtr e) (some (specPtr rv)) σ =
        Fl4SpecA64.tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) true (updK (stsAct (updK σ (specPtr t)
          (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A }))
          (specPtr t)) (specPtr rv) (.reply { xr with replyTcb := some (specPtr t) })) := by
      unfold Fl4SpecA64.receiveIpcBlocked
      simp only [↓reduceIte]
      rw [nd_bind_one (setThreadState_eq _ hkt)]
      exact nd_bind_one (setReplyTcb_eq (some (specPtr t)) hkr4)
        (fun _ => Fl4SpecA64.tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) true)
    refine WP.spec_mono (recv_append_fromA hO hP hR ht he hk hc htq hsort hR5 hS5
      (x5 := { xt with tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A }) ?_ ?_ ?_ ?_ ?_) ?_
    · rw [updK_kheap, Function.update_of_ne hrt'.symm]; exact hkt4
    · rw [updK_kheap, Function.update_of_ne hre'.symm]; exact hk4
    · intro y hy
      have hya := hP.tcb y hy
      rw [hag _ (a_prio hya).1 (by
        beta_reduce; try rw [rTcbA_val]
        rw [val_prio hya]; have := hP.rt rv hrR' y hy; omega)]
      exact hpr4 y hy
    · rw [hag _ (a_st hta).1 (by
        beta_reduce; try rw [rTcbA_val]
        rw [val_st hta]; have := hP.rt rv hrR' t ht; omega)]
      exact hst4
    · rw [hag _ (a_blk hta).1 (by
        beta_reduce; try rw [rTcbA_val]
        rw [val_blk hta]; have := hP.rt rv hrR' t ht; omega)]
      exact hb4
    · rintro s' ⟨σ', h1, h2, h3, hW6⟩
      have hfp5 := FpA.trans hF hfp4 hz4 (FpA.of_ew (σ := stsAct (updK σ (specPtr t) (.tcb { xt with
        tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A })) (specPtr t)) hW5)
      have hz5 := hz4.trans (ssz_updK_reply (stsAct (updK σ (specPtr t) (.tcb { xt with
        tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A })) (specPtr t)) (specPtr rv)
        { xr with replyTcb := some (specPtr t) })
      exact ⟨σ', hspec.trans h1, h2, h3, FpA.trans hF hfp5 hz5 (FpA.of_ew (σ := updK (stsAct (updK σ (specPtr t)
        (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A })) (specPtr t))
        (specPtr rv) (.reply { xr with replyTcb := some (specPtr t) })) hW6)⟩

/-- **Polling receive** on an idle endpoint or one with waiting receivers (x86 `receive_ipc_poll`): the badge register
becomes 0 (`do_nbrecv_failed_transfer`), one outcome. -/
theorem wait_for_sender_pollA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (e rv : U64) (rep : Option Fl4SpecA64.ObjRef) :
    endpoint.wait_for_sender st s t e false rv ⦃ s' => ∃ σ',
      Fl4SpecA64.receiveIpcBlocked (Z := Unit) false (specPtr t) (specPtr e) rep σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ FpA st T E R Bf Wr σ s s' ⦄ := by
  unfold endpoint.wait_for_sender
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_mono (obj.Tcb.set_reg.spec s t _ _) ?_
  rintro s1 rfl
  rw [← regIdxA_badge]
  obtain ⟨hR1, hW1, hE1⟩ := write_reg_rel hP s σ hR ht hkt Fl4SpecA64.badge_register 0#u64
  refine ⟨_, ?_, hR1, hO.stable _ _ _ _ hSR hW1 hE1 (NoBlockE.tcbK hkt _ rfl rfl), FpA.of_ew hW1⟩
  unfold Fl4SpecA64.receiveIpcBlocked Fl4SpecA64.doNbrecvFailedTransfer
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [nd_bind_one (asUser_setRegister_eq _ _ hkt)]
  rfl

end

end

end Fl4ProofsA64.P3.Endp
