/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **`send_ipc` of the timeout fault of a sender with an SC to a waiting
receiver** (`EpFaultXferA.FaultOKA` excludes it: the transfer also writes the sender's SC, `update_consumed`).

* `reply_push_noDonate_fpA`: the non-donating `reply_push` with its spec outcome and write set.
* **`send_ipc_recv_tmoA`**: a non-call send of a sender with a timeout fault and an SC: the reply object is pushed
  (grant or grant-reply and a waiting reply object) or the sender becomes `Inactive`; the receiver runs. The write set
  is `DonFpA` (the SC's words are in `MWrA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.EpFaultTmoA
import Fl4ProofsA64.P3.EpReplyPushA
import Fl4ProofsA64.P3.IpcScSendPushA
import Fl4ProofsA64.P3.IpcScEndpointPushSpecA
import Fl4ProofsA64.P3.IpcScEndpointPushProgramA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop} {Wr : State Unit → S → U64 → Prop}

/-- Non-donating `reply_push`: the spec outcome, the relations and the write set. -/
theorem reply_push_noDonate_fpA (O : SchedOpsEA st T E R Bf SR) (F : SchedFootEA st T E R Bf SR Wr)
    (P : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t d r : U64} (ht : t ∈ T) (hd : d ∈ T) (hr : r ∈ R) {x : Tcb} {xr : Reply}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr t)) (hRB : RelIfBound σ (specPtr t))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr t) (hIdle : specPtr t ≠ σ.idleThread) :
    ipc.reply_push st ar s a t d r false ⦃ out => out.2 = a ∧ ∃ σ',
      σ' = stsAct (updK (updK σ (specPtr r) (.reply { xr with replyTcb := some (specPtr t) })) (specPtr t)
        (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t) ∧
      replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) false σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem out.1) σ' ∧ SR out.1 σ' ∧
      WritesIn st s out.1 (fun b => b = rTcbA r ∨ b = stA t ∨ b = tReplyA t ∨ Wr σ s b) ⦄ := by
  obtain ⟨xd, hkd, _⟩ := hR.tcb d hd
  have htr := kheap_ne hk hkr (by intro o e f; rw [← e] at f; cases f)
  let σ1 := updK σ (specPtr r) (.reply { xr with replyTcb := some (specPtr t) })
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb x) := by
    simp [σ1, htr, hk]
  have hEp1 : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz
    by_cases h : specPtr e = specPtr r
    · simp [σ1, h] at hz
    · exact hEp e he z (by simpa [σ1, h] using hz)
  have hRB1 : RelIfBound σ1 (specPtr t) :=
    RelIfBound.keep hRB rfl rfl (fun x' hx => by rw [hkt1] at hx; cases hx; exact ⟨x, hk, rfl⟩)
      (fun p y n hy => by
        by_cases e : p = specPtr r
        · simp [σ1, e] at hy
        · simpa [σ1, e] using hy)
  have hsp : replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) false σ =
      ({((), stsAct (updK σ1 (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t))},
        False) := by
    unfold replyPush
    rw [nd_bind_one (getTcbObjRef_eq _ hk), nd_bind_one (getTcbObjRef_eq _ hkd),
      nd_bind_one (setReplyTcb_eq _ hkr), nd_bind_one (setThreadState_eq _ hkt1)]
    simp [Fl4Spec.NonDet.when, Fl4Spec.NonDet.pure, σ1]
  unfold ipc.reply_push
  refine WP.spec_bind (obj.Tcb.sc.spec (L := L) s t) ?_
  rintro sc _
  have haR := a_rtcb P hr
  have hW1 : WritesIn st s (L.wr s (rTcbA r) t) (fun b => b = rTcbA r) := writesIn_wr haR.1
  have hl : obj.Reply.set_tcb st r s t ⦃ s1 => s1 = L.wr s (rTcbA r) t ∧
      EpStateRel T E R Bf (L.mem s1) σ1 ∧ SR s1 σ1 ⦄ :=
    WP.spec_mono (WP.spec_and (obj.Reply.set_tcb.spec (L := L) s r t) (linkReplyA O.to0 P hR hSR ht hr hkr))
      fun _ h => ⟨h.1, h.2⟩
  refine WP.spec_bind hl ?_
  rintro s1 ⟨hs1, hR1, hS1⟩
  have hz1 : SSzA σ σ1 := ssz_updK_reply _ _ _
  have hk1 : L.ksb s1 = L.ksb s := by rw [hs1]; exact hW1.1
  have hw1 : WritesIn st s s1 (fun b => b = rTcbA r) := by rw [hs1]; exact hW1
  -- the caller blocks on the reply
  have htA := P.tcb t ht
  have hs := a_st htA
  have hra := a_reply htA
  have vs := val_st htA
  have vr := val_reply htA
  have hb : sched.set_blocked_on_reply st s1 t r ⦃ s2 =>
      EpStateRel T E R Bf (L.mem s2)
        (stsAct (updK σ1 (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t)) ∧
      SR s2 (stsAct (updK σ1 (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t)) ∧
      WritesIn st s1 s2 (fun b => b = stA t ∨ b = tReplyA t ∨ Wr σ1 s1 b) ⦄ := by
    unfold sched.set_blocked_on_reply
    refine WP.spec_bind (obj.Tcb.set_state.spec (L := L) s1 t _) ?_
    rintro s2 rfl
    refine WP.spec_bind (obj.Tcb.set_reply_obj.wr (L := L) _ t r) ?_
    rintro s3 rfl
    obtain ⟨hAgree, hFields, hst, hrep, hW⟩ := blockOnReplyWrites (st := st) P (s := s1) (r := r) ht
    have hwn : WritesIn st s1 (L.wr (L.wr s1 (stA t) sched.TS_BLOCKED_ON_REPLY) (tReplyA t) r)
        (fun b => b = stA t ∨ b = tReplyA t) :=
      (WritesIn.trans (st := st) (writesIn_wr (st := st) (s := s1) (v := sched.TS_BLOCKED_ON_REPLY) hs.1)
        (writesIn_wr (st := st) (v := r) hra.1)).mono fun _ h => h
    let y : Tcb := { x with tcbState := .blockedOnReply (specPtr r) }
    have hX : TcbRelE R (L.mem (L.wr (L.wr s1 (stA t) sched.TS_BLOCKED_ON_REPLY) (tReplyA t) r)) t y := by
      refine (hR1.at_tcb ht hkt1).restateA (P.tcb t ht) hFields rfl rfl rfl rfl hst ?_ ?_ ?_ ?_
      · intro e h
        cases h
      · intro e d h
        cases h
      · intro e r d h
        cases h
      · intro r' h
        cases h
        rw [hrep]
    have hRel := hR1.upd_tcb P ht y hAgree (Or.inl hEp1) hX
    have hS := O.block _ _ _ _ t hS1 hQ hRB1 hAct hIdle hW (EpStep.tcb hkt1 y.tcbState x.tcbArch)
      (fun p x' y' h0 h1 hp => by
        rw [updK_kheap, Function.update_of_ne hp, h0] at h1
        cases h1
        exact ⟨rfl, id⟩)
    refine WP.spec_mono (WP.spec_and (O.scheduleTcb _ _ _ hRel hS ht) (F.scheduleTcb _ _ _ hRel hS ht)) ?_
    rintro s4 ⟨⟨hf, hnew⟩, hw⟩
    refine ⟨hRel.frame P hf (KView.stsAct' _ _), hnew,
      (WritesIn.trans (st := st) hwn hw).mono fun b h => ?_⟩
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (F.back (ssz_updK_tcb σ1 _ _) hwn.1 h))
  refine WP.spec_bind hb ?_
  rintro s2 ⟨hR2, hS2, hw2⟩
  have hw02 : WritesIn st s s2 (fun b => b = rTcbA r ∨ b = stA t ∨ b = tReplyA t ∨ Wr σ s b) :=
    (WritesIn.trans (st := st) hw1 hw2).mono fun b h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (F.back hz1 hk1 h)))
  have done : ∀ out : S × A, out = (s2, a) → out.2 = a ∧ ∃ σ',
      σ' = stsAct (updK σ1 (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t) ∧
      replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) false σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem out.1) σ' ∧ SR out.1 σ' ∧
      WritesIn st s out.1 (fun b => b = rTcbA r ∨ b = stA t ∨ b = tReplyA t ∨ Wr σ s b) := by
    rintro _ rfl
    exact ⟨rfl, _, rfl, hsp, hR2, hS2, hw02⟩
  refine WP.spec_bind (obj.Sc.is_null.spec sc) ?_
  rintro b hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_bind (obj.Tcb.sc.spec (L := L) s2 d) ?_
    rintro dsc _
    split_ifs <;> exact (WP.spec_ok _).2 (done _ rfl)
  · exact (WP.spec_ok _).2 (done _ rfl)

section tmo
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N : Set U64} {NotIdle : U64 → Prop}

set_option maxHeartbeats 1000000 in
/-- **The timeout fault send to a waiting receiver** (module docstring).

Case selectors: `hf` / `hsc0` (a timeout fault and an SC), `hni` (the SC is not an idle SC), `hon` (the receiver is
on the current core). -/
theorem send_ipc_recv_tmoA {s : S} {σ : State Unit} (a : A)
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hVld : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    (hTO : TimeoutScOpA st ar Z.T E R Bf (IpcSchedRelA st Z m κ) NotIdle)
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hRun : SndRunA σ (specPtr t) xt)
    {e d : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (badge : U64) (g gr blk : Bool) {bd : Word} (hf : xt.tcbFault = some (.timeout bd))
    (hni : NotIdle t) (hsc0 : L.mem s (scA t) ≠ 0#u64)
    (hsc : xt.tcbSchedContext = some (specPtr (L.mem s (scA t)))) {y : SchedContext} {n : Nat}
    (hky : σ.kheap (specPtr (L.mem s (scA t))) = some (.schedContext y n)) :
    endpoint.send_ipc st ar s a blk false badge g gr false t e ⦃ out => out.2 = a ∧
      ¬ (sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ).2 ∧
      ∃ σ', ((), σ') ∈ (sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ).1 ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        WritesIn st s out.1 (DonFpA st Z m R Bf σ s t e d) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hSR : IpcSchedRelA st Z m κ s σ := ⟨Z.Q, Z.R, H⟩
  have hnb : tsCode xt.tcbState ≠ 3 := (runnable_codeA hRun.1).1
  have hth := (H.thT t).2 ht
  have hdh := (H.thT d).2 hd
  obtain ⟨hst2, xs, hxs0, hq, hQ, hB⟩ := HE.at_ep he hk
  obtain ⟨d', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
  simp only [List.map_cons, List.cons.injEq] at hq
  obtain ⟨hd', hq'⟩ := hq
  have hdd : d = d' := specPtr_inj hd'
  subst hdd
  have hda := PE.tcb d hd
  have hxd := HE.at_tcb hd hkd
  have hxt := HE.at_tcb ht hkt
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
  have hdw : specPtr d ≠ specPtr (L.mem s (scA t)) := fun h => by rw [h, hky] at hkd; cases hkd
  have htw : specPtr t ≠ specPtr (L.mem s (scA t)) := fun h => by rw [h, hky] at hkt; cases hkt
  have hwe : specPtr (L.mem s (scA t)) ≠ specPtr e := fun h => by rw [h, hk] at hky; cases hky
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨st0, hst0⟩
  rw [epState_eq, hst2] at hst0
  subst hst0
  rw [if_neg (by rw [ep_state_vals.1]; decide), if_neg (by rw [ep_state_vals.2.1]; decide)]
  step with endpoint.get_queue.spec as ⟨q0, hq0⟩
  have hhead : q0.head = d := by rw [hq0, epQ_eq]; exact hQ.head
  rw [hhead]
  -- the dequeue
  have hdq : specPtr d ∈ (Endpoint.recvEP (specPtr d :: q)).epQueue := by simp [Endpoint.epQueue]
  refine WP.spec_bind (WP.spec_and (ep_dequeue_raw PE s σ HE he hk hdq)
    (ep_dequeue_full PE s he d (d :: xs') hQ (by simp))) ?_
  rintro s1 ⟨⟨-, hR1, hW1, hE1, hA1⟩, -, -, hQA, -⟩
  have hS1 := O.stable _ _ _ _ hSR hW1 hE1 (NoBlockE.updO _ _ fun _ h => by cases h)
  set σ1 := updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d))) with hσ1
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb xt) := by rw [hσ1, updK_kheap, Function.update_of_ne hte, hkt]
  have hkd1 : σ1.kheap (specPtr d) = some (.tcb xd) := by rw [hσ1, updK_kheap, Function.update_of_ne hde, hkd]
  have hky1 : σ1.kheap (specPtr (L.mem s (scA t))) = some (.schedContext y n) := by
    rw [hσ1, updK_kheap, Function.update_of_ne hwe, hky]
  have hsc1 : L.mem s1 (scA t) = L.mem s (scA t) :=
    hW1.2.2 _ (field_aligned (PE.tcb t ht) (by simp) (by simp))
      (not_ew_offA PE ht (K := 3464#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
  have hmem : ∀ z, IsSlotA Z.th z → L.mem s1 z = L.mem s z ∧
      L.mem s1 (core.num.U64.wrapping_add z 8#u64) = L.mem s (core.num.U64.wrapping_add z 8#u64) := by
    intro z hz
    have hal : Aligned z := by have := (IsSlotA.al32 hPl hz).1; unfold Aligned; omega
    exact ⟨hW1.2.2 z hal (hoff z hz).1, hW1.2.2 _ (wa_al hal (by simp)) (hoff z hz).2⟩
  have hSt1 := hSt.updEpA hPl hmem hk (epDeq (.recvEP (specPtr d :: q)) (specPtr d))
  have hC1 : BufCover st Z.T Bf s1 σ1 :=
    BufCover.ewA PE hC hW1 fun u _ x hx => by
      have hne : specPtr u ≠ specPtr e := fun h => by
        rw [h, hσ1, updK_kheap, Function.update_self] at hx; cases hx
      rwa [hσ1, updK_kheap, Function.update_of_ne hne] at hx
  have hu1 : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ1 :=
    fun rp hrp k hk' => inUserFrame_updK hk (fun _ h => by cases h) _ (hu rp hrp k hk')
  -- the transfer
  have hfr1 := (hR1.at_tcb ht hkt1).faultR
  unfold FaultRel at hfr1
  rw [hf] at hfr1
  have htr : ipc.do_ipc_transfer st ar s1 a t e badge g d ⦃ s2 => ∃ σ2,
      doIpcTransfer (Z := Unit) (specPtr t) (some (specPtr e)) badge.bv g (specPtr d) σ1 = ({((), σ2)}, False) ∧
      EpStateRel Z.T E R Bf (L.mem s2) σ2 ∧ IpcSchedRelA st Z m κ s2 σ2 ∧
      (∃ s0, FootEq Z.T E R Bf (L.mem s1) (L.mem s0) ∧ WritesIn st s0 s2 (EWrite Z.T E R Bf) ∧
        WritesIn st s1 s0 (fun b => (L.mem s1 (scA t)).val ≤ b.val ∧
          b.val < (L.mem s1 (scA t)).val + 2 ^ (n + minSchedContextBits)) ∧
        Agree (L.mem s0) (L.mem s2) (fun b => ¬ RcvRegA d b ∧ ¬ BufW Bf b)) ∧
      (σ2.readyQueues = σ1.readyQueues ∧ σ2.releaseQueue = σ1.releaseQueue ∧ σ2.idleThread = σ1.idleThread ∧
        σ2.schedulerAction = σ1.schedulerAction) ∧
      (∃ y', σ2.kheap (specPtr (L.mem s1 (scA t))) = some (.schedContext y' n)) ∧
      (∀ p, p ≠ specPtr d → p ≠ specPtr (L.mem s1 (scA t)) → σ2.kheap p = σ1.kheap p) ∧
      ∃ x', σ2.kheap (specPtr d) = some (.tcb x') ∧ x' = { xd with tcbArch := x'.tcbArch } ⦄ := by
    have hspec : doIpcTransfer (Z := Unit) (specPtr t) (some (specPtr e)) badge.bv g (specPtr d) σ1 =
        doFaultTransfer (Z := Unit) badge.bv (specPtr t) (specPtr d) (ipcBufOfA true xd) σ1 := by
      unfold doIpcTransfer
      rw [nd_bind_one (lookupIpcBuffer_eqA hkd1 true), nd_bind_one (threadGet_eq _ hkt1), hf]
    unfold ipc.do_ipc_transfer
    refine WP.spec_bind (lookup_buf_full s1 σ1 hSt1 hdh hd hkd1 hC1 (hNative.ewA PE hW1) true) ?_
    rintro rbw ⟨hrw0, hrwB⟩
    step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
    have hft0 : ¬ ft = fl4_abi.consts.fault.NullFault := by
      intro h
      have : L.mem s1 (tFaultA t) = 0#u64 := by rw [← hft, h]; unfold fl4_abi.consts.fault.NullFault; rfl
      rw [(hR1.at_tcb ht hkt1).fault0.1 this] at hf; cases hf
    rw [if_neg hft0]
    refine WP.spec_mono (do_fault_transfer_timeoutScA hTO O.to0 PE s1 a σ1 hR1 hS1 ht hd htd hkt1 hkd1 hf
      (by rw [hsc1]; exact hsc) hni (by rw [hsc1]; exact hsc0) (by rw [hsc1]; exact hky1)
      (buf_caseA hrw0 hrwB) badge) ?_
    rintro s2 ⟨σ2, h1, b1, b2, ⟨s0, c1, c2, c3, c4⟩, ⟨q1, q2, q3, q4⟩, b5, b6, b7⟩
    exact ⟨σ2, hspec.trans h1, b1, b2, ⟨s0, c1, c2, c3, c4⟩, q1, q2, q3, q4, b5, b6, b7⟩
  refine WP.spec_bind htr ?_
  rintro s2 ⟨σ2, hT, hR2, hS2, ⟨s0, -, hW2, hWsc, hAg⟩, ⟨hq1', hq2', hq3', hq4'⟩, ⟨y', hky2⟩, hfr2, x2, hkd2, hx2⟩
  rw [hsc1] at hky2 hfr2 hWsc
  have hscF : ∀ b : U64, (L.mem s (scA t)).val ≤ b.val ∧
      b.val < (L.mem s (scA t)).val + 2 ^ (n + minSchedContextBits) → MWrA (st := st) Z m σ s b := by
    intro b hb
    have hname : scNameA m (L.mem s (scA t)) = specPtr (L.mem s (scA t)) := by
      have h := (schedTcbScA H ht hkt).symm.trans hsc
      rw [optScA, if_neg hsc0] at h
      exact Option.some.inj h
    exact Or.inl ⟨_, H.rest.scMem t ht hsc0, y, n, by rw [hname]; exact hky, hb⟩
  have hfp : WritesIn st s s2 (DonFpA st Z m R Bf σ s t e d) := by
    refine ⟨hW2.1.trans (hWsc.1.trans hW1.1), hW2.2.1.trans (hWsc.2.1.trans hW1.2.1), fun b hb hn => ?_⟩
    have a1 : L.mem s2 b = L.mem s0 b := hAg b hb
      ⟨fun h => hn (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))),
        fun h => hn (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h)))))⟩
    have a2 : L.mem s0 b = L.mem s1 b := hWsc.2.2 b hb fun h => hn (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (hscF b h))))))
    have a3 : L.mem s1 b = L.mem s b := hQA b hb ⟨fun h => hn (Or.inl (Or.inl (Or.inl h))),
      fun ⟨w, hw, hl⟩ => hn (Or.inl (Or.inl (Or.inr (Or.inl ⟨w, hQ.mem w hw, (hB w hw).2, hl⟩))))⟩
    exact a1.trans (a2.trans a3)
  have hkt2 : σ2.kheap (specPtr t) = some (.tcb xt) := by rw [hfr2 _ htd' htw, hkt1]
  have hst2' : x2.tcbState = .blockedOnReceive (specPtr e) rep dd := by rw [hx2]; exact hstd
  have hdb1 : L.mem s1 (tBlockA d) = e := by rw [hA1 _ (a_blk hda).1 ⟨d, hd, (a_blk hda).2⟩, hdb]
  have hk1e : σ1.kheap (specPtr e) = some (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d))) := by
    rw [hσ1, updK_kheap, Function.update_self]
  have hq1 := dequeued_not_queued hR1 he hdb1 hk1e
    (epDeq_not_mem (z := .recvEP (specPtr d :: q)) (xs := d :: xs') (by rw [hq']; rfl) hQ.nodup d)
  have hq2 : ∀ e'' ∈ E, ∀ z, σ2.kheap (specPtr e'') = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e'' he'' z hz
    have hne : specPtr e'' ≠ specPtr d := by intro h; rw [h, hkd2] at hz; cases hz
    have hnw : specPtr e'' ≠ specPtr (L.mem s (scA t)) := by intro h; rw [h, hky2] at hz; cases hz
    exact hq1 e'' he'' z (by rwa [hfr2 _ hne hnw] at hz)
  have hrr : ∀ r, rep = some r → ∃ xr, σ2.kheap r = some (.reply xr) ∧ xr.replyTcb = some (specPtr d) := by
    intro r hr
    obtain ⟨xr, hkr, hb⟩ := hrep xd hkd _ _ _ (by rw [hstd, hr])
    have hre : r ≠ specPtr e := fun h => by rw [h, hk] at hkr; cases hkr
    have hrd : r ≠ specPtr d := fun h => by rw [h, hkd] at hkr; cases hkr
    have hrw : r ≠ specPtr (L.mem s (scA t)) := fun h => by rw [h, hky] at hkr; cases hkr
    exact ⟨xr, by rw [hfr2 _ hrd hrw, hσ1, updK_kheap, Function.update_of_ne hre, hkr], hb⟩
  have hK2 : SchedKeepA σ σ2 :=
    ⟨hq1'.trans rfl, hq2'.trans rfl, hq3'.trans rfl, Or.inl (hq4'.trans rfl)⟩
  have hz2 : SSzA σ σ2 := by
    intro p z k hz
    by_cases hpw : p = specPtr (L.mem s (scA t))
    · rw [hpw, hky2] at hz
      cases hz
      exact ⟨y, by rw [hpw]; exact hky⟩
    have hpd : p ≠ specPtr d := fun h => by rw [h, hkd2] at hz; cases hz
    rw [hfr2 p hpd hpw, hσ1, updK_kheap, Function.update_apply] at hz
    split_ifs at hz
    · cases hz
    · exact ⟨z, hz⟩
  -- the reply word and the unlink
  change sendRecvAfterTransferA (st := st) (ar := ar) s2 a t d false g gr false ⦃ _ ⦄
  unfold sendRecvAfterTransferA
  step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
  have hi0 : rep = none → i = 0#u64 := fun h => by
    rw [hi]; exact optRef_none (((hR2.at_tcb hd hkd2).recv _ _ _ hst2').1.trans h)
  refine WP.spec_bind (WP.spec_and
    (send_recv_replyA O.to0 F.to0 PE hS2 hR2 hS2 (WritesIn.refl _ _) (EpStep.refl _) hd (fun _ _ => rfl) htd' hkt2 hkd2 hkd2
      hst2' hst2' hrr hq2 i hi)
    (send_recv_reply_fpA O.to0 F.to0 PE hS2 hR2 (WritesIn.refl _ _) (EpStep.refl _) hd (fun _ _ => rfl) htd' hkd2 hkd2
      hst2' hst2' hrr hq2 i hi)) ?_
  rintro s3 ⟨⟨⟨σ3, x3, hR3, hS3, hU, hkt3, hkd3, hnr3, hni3, hcls3, hq3, hK3, hz3⟩, -⟩, hw3⟩
  have hzσ3 : SSzA σ σ3 := hz2.trans hz3
  have hw03 : WritesIn st s s3 (DonFpA st Z m R Bf σ s t e d) :=
    (WritesIn.trans (st := st) hfp hw3).mono fun b h => by
      rcases h with h | h | h | h
      · exact h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz2 hfp.1 h)))))
  have hRun3 := hRun.keep (hK2.trans hK3)
  have hf0 : L.mem s3 (tFaultA t) ≠ fl4_abi.consts.fault.NullFault := by
    intro h
    unfold fl4_abi.consts.fault.NullFault at h
    rw [(hR3.at_tcb ht hkt3).fault0.1 h] at hf; cases hf
  have hfne : xt.tcbFault ≠ none := by rw [hf]; simp
  by_cases hpush : (g = true ∨ gr = true) ∧ rep ≠ none
  · -- the reply push
    obtain ⟨hg, hrep0⟩ := hpush
    obtain ⟨r0, hr0⟩ := Option.ne_none_iff_exists'.1 hrep0
    subst hr0
    obtain ⟨hrw, hrR⟩ := (hR2.at_tcb hd hkd2).recv _ _ _ hst2'
    obtain ⟨hi00, hr0eq⟩ := optRef_some hrw
    have hiR : i ∈ R := by rw [hi]; exact hrR (by simp)
    have hr0i : r0 = specPtr i := by rw [hi]; exact hr0eq.symm
    subst hr0i
    have hine : i ≠ 0#u64 := by rw [hi]; exact hi00
    obtain ⟨xr, hkr, hback⟩ := hrr _ rfl
    have hUe := replyUnlinkTcb_eq hkr hback hkd2 hst2'
    have hU' : replyUnlinkTcb (Z := Unit) (specPtr d) (specPtr i) σ2 = ({((), σ3)}, False) := hU
    have e3 := (nd_one_injA (hU'.symm.trans hUe)).2
    have hir : specPtr i ≠ specPtr t := kheap_ne hkr hkt2 (fun _ h1 h2 => by subst h1; cases h2)
    have hid : specPtr i ≠ specPtr d := kheap_ne hkr hkd2 (fun _ h1 h2 => by subst h1; cases h2)
    have hkr3 : σ3.kheap (specPtr i) = some (.reply { xr with replyTcb := none }) := by
      rw [e3, stsAct_kheap, updK_kheap, Function.update_of_ne hid, updK_kheap, Function.update_self]
    have hx3 : x3.tcbState = .inactive := by
      have h := hkd3
      rw [e3, stsAct_kheap, updK_kheap, Function.update_self] at h
      cases h
      rfl
    have hRelD : RelIfBound σ3 (specPtr d) := hcls3.resolve_left fun h => by
      rw [hx3] at h
      rcases h with h | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · cases h
      all_goals cases h
    rw [sendRecvSelectedPushA s3 a t d i false g gr false hine hg (Or.inr hf0)]
    have hEp := not_queued_codeA hR3 ht hkt3 (runnable_codeA hRun3.1)
    have hRB : RelIfBound σ3 (specPtr t) := O.rd _ _ _ _ hS3 hkt3 (Or.inl hRun3.1)
    refine WP.spec_bind (reply_push_noDonate_fpA O F PE s3 a σ3 hR3 hS3 ht hd hiR hkt3 hkr3 hEp hRun3.2.1 hRB
      hRun3.2.2.1 hRun3.2.2.2) ?_
    rintro ⟨s4, a4⟩ ⟨ha4, σ4, e4, hp, hR4, hS4, hw4⟩
    dsimp only at ha4 hR4 hS4 hw4 ⊢
    subst a4
    have hdt : specPtr d ≠ specPtr t := htd'.symm
    have hk4 : σ4.kheap (specPtr d) = some (.tcb x3) := by
      rw [e4, stsAct_kheap, updK_kheap, Function.update_of_ne hdt, updK_kheap, Function.update_of_ne hid.symm, hkd3]
    have hq4 : ∀ e ∈ E, ∀ z, σ4.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue := by
      intro e'' he'' z hz
      rw [e4, stsAct_kheap, updK_kheap, Function.update_apply] at hz
      split_ifs at hz
      · cases hz
      rw [updK_kheap, Function.update_apply] at hz
      split_ifs at hz
      · cases hz
      exact hq3 e'' he'' z hz
    have hRel4 : RelIfBound σ4 (specPtr d) := by
      refine RelIfBound.keep hRelD (by rw [e4, stsAct_releaseQueue]; rfl) (by rw [e4, stsAct_curTime]; rfl)
        (fun x' hx' => ⟨x', by rwa [hk4, ← hkd3] at hx', rfl⟩) (fun p z k hz => ?_)
      rw [e4, stsAct_kheap, updK_kheap, Function.update_apply] at hz
      split_ifs at hz
      · cases hz
      rw [updK_kheap, Function.update_apply] at hz
      split_ifs at hz
      · cases hz
      exact hz
    have hz4 : SSzA σ σ4 := by
      refine hzσ3.trans ?_
      rw [e4]
      exact (ssz_updK_reply _ _ _).trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _))
    have hnI : x3.tcbState ≠ .idleThreadState := by rw [hx3]; decide
    have hnr4 : runnable x3.tcbState = false := by rw [hx3]; rfl
    have hNB := NoBlockE.updT hk4 { x3 with tcbState := .running } (Or.inr (Or.inl ⟨rfl, hnI, Or.inr hRel4⟩))
    have hon4 : L.mem s4 (affA d) = L.cpu s4 := by
      obtain ⟨Q4, R4, H4⟩ := hS4
      rw [H.aff_eq H4 hd hd, H.cpu_eq H4, hon]
    unfold wakeAfterReplyPushA
    refine WP.spec_bind (WP.spec_and
      (set_thread_state_relF O F PE s4 σ4 hR4 hS4 hd hk4 hq4 .running (by decide) sched.TS_RUNNING
        (by unfold sched.TS_RUNNING; rfl) hNB)
      (set_thread_state_fpA O.to0 F.to0 PE hS4 s4 σ4 hR4 (WritesIn.refl _ _) (EpStep.refl _) hd hk4 hq4 .running
        (by decide) sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)) ?_
    rintro s5 ⟨⟨hR5, hS5, -⟩, hw5⟩
    have hz5 : SSzA σ (stsAct (updK σ4 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d)) :=
      hz4.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _))
    refine WP.spec_mono (WP.spec_and
      (send_tail_fromA O F PE a hSR hd hon hS4 hk4 hnr4 hq4 hR5 hS5 (FpA.refl _ _) hz5)
      (send_tail_fpA O F a hSR hd hon hS4 hk4 hnr4 hq4 hR5 hS5)) ?_
    rintro out ⟨⟨ha, hnf, σ', hm, hR', hS', -⟩, hw6⟩
    have spec : sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ =
        specSendTailA (specPtr d) (stsAct (updK σ4 (specPtr d) (.tcb { x3 with tcbState := .running }))
          (specPtr d)) := by
      rw [sendIpc_recv_pushSpecA hk hkd hde hstd blk false badge.bv g gr false hT hU' hkt3 hkd3 (Or.inr hfne) hg,
        nd_bind_one hp, nd_bind_one (setThreadState_eq _ hk4)]
    refine ⟨ha, by rw [spec]; exact hnf, σ', by rw [spec]; exact hm, hR', hS', ?_⟩
    have w4 : WritesIn st s s4 (DonFpA st Z m R Bf σ s t e d) :=
      (WritesIn.trans (st := st) hw03 hw4).mono fun b h => by
        rcases h with h | h | h | h | h
        · exact h
        · refine Or.inr (Or.inl ⟨i, hiR, ?_⟩)
          rw [h, Endp.rTcbA_val]
          omega
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨trivial, h⟩)))
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hzσ3 hw03.1 h)))))
    have w5 : WritesIn st s s5 (DonFpA st Z m R Bf σ s t e d) :=
      (WritesIn.trans (st := st) w4 hw5).mono fun b h => by
        rcases h with h | h | h
        · exact h
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz4 w4.1 h)))))
    exact (WritesIn.trans (st := st) w5 hw6).mono fun b h => h.elim id fun h =>
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz5 w5.1 h)))))
  · -- no push: the sender becomes inactive
    have hnp' : (g = false ∧ gr = false) ∨ rep = none := by
      by_cases hr : rep = none
      · exact Or.inr hr
      · refine Or.inl ?_
        cases g with
        | true => exact absurd ⟨Or.inl rfl, hr⟩ hpush
        | false =>
          cases gr with
          | true => exact absurd ⟨Or.inr rfl, hr⟩ hpush
          | false => exact ⟨rfl, rfl⟩
    have spec := sendIpc_recv_blockA hk hkd hde hstd blk false badge.bv g gr false hT hU hkt3 hkd3 htd'
      (Or.inr hfne) hnp'
    have htail : (do
        let (s4, a1) ← (do
          let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
          ok (s5, a))
        let s5 ← sched.set_thread_state st s4 d sched.TS_RUNNING
        let s6 ← endpoint.unblock_sporadic st s5 d
        let s7 ← sched.possible_switch_to st s6 d
        ok (s7, a1)) ⦃ out => out.2 = a ∧
        ¬ (sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ).2 ∧
        ∃ σ', ((), σ') ∈ (sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ).1 ∧
          EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
          WritesIn st s out.1 (DonFpA st Z m R Bf σ s t e d) ⦄ := by
      rw [spec]
      refine WP.spec_mono (WP.spec_and
        (send_block_tailA O F PE a hSR ht hd htd hon hR3 hS3 hkt3 hRun3 hkd3 hnr3 hni3 hcls3 hq3 rfl
          (FpA.refl _ s3) hzσ3)
        (send_block_tail_fpA O F PE a hSR ht hd htd hon hR3 hS3 hkt3 hRun3 hkd3 hnr3 hni3 hcls3 hq3)) ?_
      rintro out ⟨⟨ha, hnf, σ', hm, hR', hS', -⟩, hw⟩
      refine ⟨ha, hnf, σ', hm, hR', hS', (WritesIn.trans (st := st) hw03 hw).mono fun b h => ?_⟩
      rcases h with h | h | h | h
      · exact h
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨trivial, h⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hzσ3 hw03.1 h)))))
    unfold sendRecvAfterUnlinkA
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
    have hb1 : (i1 != fl4_abi.consts.fault.NullFault) = true := by rw [bne_iff_ne, hi1]; exact hf0
    simp only [hb1, ↓reduceIte]
    rcases hnp' with ⟨rfl, rfl⟩ | hrn
    · simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
      exact htail
    · simp only [hi0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact htail

end tmo

end

end Fl4ProofsA64.P3.Endp
