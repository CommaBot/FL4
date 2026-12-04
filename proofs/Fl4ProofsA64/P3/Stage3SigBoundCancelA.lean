/-
P3 (aarch64, A64-P3 Stage 3, Lift 2a): **`cancel_ipc` of a receiver without a reply object**, at the footprint, spec and
record levels (the first half of `send_signal` on an idle notification whose bound thread is receive-blocked).

* `cancel_ipc_recvNRF`: the twin of `Endp.cancel_ipc_recvF` for `reply = none`.
* `cancelRecvNR_specA`, `cancelIpc_recvNR_blkA`: the spec side.
* `JStage3TA.cancelRecvNR_recA`: the twin of `JStage3TA.replyRecv_recA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.ReplyHookRecvA
import Fl4ProofsA64.P3.DelSuspendSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section Fl4
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
variable {Z : XSetsA} {m : McState} {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}

/-- **The footprint of `cancel_ipc` of a receiver without a reply object**. -/
theorem cancel_ipc_recvNRF (hCT : Z.T = T)
    (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR (fun σ s => MWrA (st := st) Z m σ s))
    (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) {e : U64} (he : e ∈ E) {z : Endpoint}
    (hkz : σ.kheap (specPtr e) = some (.endpoint z)) (hq : specPtr t ∈ z.epQueue) (hbe : L.mem s (tBlockA t) = e)
    {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive (specPtr e) none d)
    {Q : Set U64} (htQ : t ∈ Q) (hQs : ∀ w ∈ T, L.mem s (tBlockA w) = e → w ∈ Q) :
    ipc.cancel_ipc st ar s a t ⦃ out => WritesIn st s out.1
      (fun b => b = tFaultA t ∨ EpSigWA R Q e b ∨ MWrA (st := st) Z m σ s b) ⦄ := by
  have hta := hP.tcb t ht
  have hx := hRE.at_tcb ht hk
  obtain ⟨hR1, hW1, hS1, hag⟩ := clear_fault_rel hP s σ hRE ht hk
  have vf := val_fault hta
  have hb1 : L.mem (L.wr s (tFaultA t) 0#u64) (tBlockA t) = e :=
    (hag _ (a_blk hta).1 (by dsimp only; rw [val_blk hta, vf]; omega)).trans hbe
  have wF : WritesIn st s (L.wr s (tFaultA t) 0#u64) (fun b => b = tFaultA t) := writesIn_wr (a_fault hta).1
  unfold ipc.cancel_ipc faults.clear_fault
  step with obj.Tcb.set_fault_type.spec as ⟨s1, hs1⟩
  have e1 : s1 = L.wr s (tFaultA t) 0#u64 := by rw [hs1]; unfold fl4_abi.consts.fault.NullFault; rfl
  subst e1
  step with obj.Tcb.state.spec as ⟨w, hw⟩
  have hw' : w.val = tsCode x.tcbState := by
    rw [hw, hag _ (a_st hta).1 (by dsimp only; rw [val_st hta, vf]; omega)]; exact hx.st
  have hwR : w = sched.TS_BLOCKED_ON_RECV :=
    UScalar.eq_of_val_eq (by rw [hw', hs, tsVals.2.2.1]; rfl)
  have hSR4 : sched.TS_BLOCKED_ON_RECV ≠ sched.TS_BLOCKED_ON_SEND := by rw [tsVals.2.2.1, tsVals.2.2.2.1]; decide
  rw [if_neg (by rw [hwR]; exact hSR4), if_pos hwR]
  -- the state after the fault clear
  have hte : specPtr e ≠ specPtr t := by intro h; rw [h, hk] at hkz; cases hkz
  have hk1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr t) =
      some (.tcb { x with tcbFault := none }) := by rw [updK_kheap, Function.update_self]
  have hkz1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr e) = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne hte, hkz]
  have hSR1 : SR (L.wr s (tFaultA t) 0#u64) (updK σ (specPtr t) (.tcb { x with tcbFault := none })) :=
    hO.stable _ _ _ _ hSR hW1 hS1 (NoBlockE.updT hk _ (Or.inl ⟨rfl, fun _ =>
      Or.inr (Or.inr (Or.inr ⟨_, _, _, hs⟩))⟩))
  have z1 : SSzA σ (updK σ (specPtr t) (.tcb { x with tcbFault := none })) := ssz_updK_tcb _ _ _
  unfold epArmProg at *
  have hep : obj.Tcb.block_obj st t (L.wr s (tFaultA t) 0#u64) ⦃ i => i = e ⦄ := by
    step with obj.Tcb.block_obj.spec as ⟨i, hi⟩
    exact hi.trans hb1
  refine WP.spec_bind hep ?_
  rintro i rfl
  obtain ⟨xs, hQr, hxs, hB⟩ := (hR1.at_ep he hkz1).queue
  have htx : t ∈ xs := by
    have hq' := hq
    rw [hxs, List.mem_map] at hq'
    obtain ⟨y, hy, ey⟩ := hq'
    rw [← specPtr_inj ey]; exact hy
  have hxsQ : ∀ v ∈ xs, v ∈ Q := fun v hv => by
    have vT := hQr.mem v hv
    have va := hP.tcb v vT
    refine hQs v vT ?_
    rw [← (hB v hv).1]
    by_cases ev : v = t
    · rw [ev]; exact (hag _ (a_blk hta).1 (by dsimp only; rw [val_blk hta, vf]; omega)).symm
    · refine (hag _ (a_blk va).1 ?_).symm
      have := tcb_disj hP ht vT ev
      dsimp only; rw [val_blk va, vf]; omega
  refine WP.spec_bind (WP.spec_and (ep_dequeue_rel hO hP _ _ hR1 hSR1 he hkz1 hq)
    (ep_dequeue_sigE hP _ he t xs hQr htx (Q := Q) hxsQ)) ?_
  rintro s2 ⟨⟨-, hR2, hSR2, hA2⟩, w2⟩
  have z2 : SSzA σ (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr i)
      (.endpoint (epDeq z (specPtr t)))) := z1.trans (ssz_of_epStep (EpStep.ep hkz1))
  have hkd : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr i)
      (.endpoint (epDeq z (specPtr t)))).kheap (specPtr t) = some (.tcb { x with tcbFault := none }) := by
    rw [updK_kheap, Function.update_of_ne hte.symm, hk1]
  have hkyd : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr i)
      (.endpoint (epDeq z (specPtr t)))).kheap (specPtr i) = some (.endpoint (epDeq z (specPtr t))) := by
    rw [updK_kheap, Function.update_self]
  have hb2 : L.mem s2 (tBlockA t) = i := (hA2 _ (a_blk hta).1 ⟨t, ht, (a_blk hta).2⟩).trans hb1
  have hq2 := dequeued_not_queued hR2 he hb2 hkyd (epDeq_not_mem hxs hQr.nodup t)
  have hrec := (hR2.at_tcb ht hkd).recv (specPtr i) none d hs
  have hrep : obj.Tcb.reply_obj st t s2 ⦃ v => v = 0#u64 ⦄ := by
    step with obj.Tcb.reply_obj.spec as ⟨v, hv⟩
    have hv' : v = L.mem s2 (tReplyA t) := hv
    have h1 := hrec.1
    rw [← hv'] at h1
    by_contra v0
    rw [optRef_ne v0] at h1
    cases h1
  simp only [hwR, ↓reduceIte, Std.bind_assoc]
  refine WP.spec_bind hrep ?_
  rintro v rfl
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
  obtain ⟨hk4, hq4, -, -⟩ := sts_facts hkd hq2 .inactive
  have hblk : runnable x.tcbState = false := by rw [hs]; rfl
  refine WP.spec_bind (set_thread_state_sigE hO hF hP hSR2 _ _ hR2 (WritesIn.refl _ _) (EpStep.refl _) ht hkd hq2
    .inactive (by decide) sched.TS_INACTIVE (by unfold sched.TS_INACTIVE; rfl)
    (NoBlockE.updT hkd _ (Or.inr (Or.inr ⟨rfl, hblk, fun h => by rw [hs] at h; cases h⟩))) (Q := Q) (e := i) htQ) ?_
  rintro s3 ⟨-, -, w3⟩
  rw [WP.spec_ok]
  have k2 : L.ksb s2 = L.ksb s := w2.1.trans wF.1
  refine (WritesIn.trans (st := st) wF (WritesIn.trans (st := st) w2 w3)).mono fun b h => ?_
  rcases h with h | h | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (mwr_back (st := st) rfl rfl z2 k2 h))

end Fl4

/-- **The spec side of `cancel_ipc` of a receiver without a reply object**. -/
theorem cancelRecvNR_specA {σ : State Unit} {t e : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {z : Endpoint} (hkz : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) {d : ReceiverPayload}
    (hs : x.tcbState = .blockedOnReceive e none d) :
    ∃ σ', cancelIpc (Z := Unit) t σ = ({((), σ')}, False) ∧
      EpSpecKeepA (updK σ t (.tcb { x with tcbFault := none })) σ' ∧
      (∀ q, q ≠ t → q ≠ e → σ'.kheap q = σ.kheap q) ∧
      σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧ σ'.curSc = σ.curSc := by
  have het : e ≠ t := by intro h; rw [h, hk] at hkz; cases hkz
  let σ1 := updK σ t (.tcb { x with tcbFault := none })
  have hkz1 : σ1.kheap e = some (.endpoint z) := by
    simp only [σ1, updK_kheap, Function.update_of_ne het]; exact hkz
  have hdq := tcbEpDequeue_eq (Z := Unit) hkz1 hq
  let σ2 := updK σ1 e (.endpoint (epDeq z t))
  have hk2 : σ2.kheap t = some (.tcb { x with tcbFault := none }) := by
    simp only [σ2, σ1, updK_kheap, Function.update_of_ne het.symm, Function.update_self]
  have hnn : (∀ n, x.tcbState ≠ .blockedOnNotification n) ∧ ∀ r, x.tcbState ≠ .blockedOnReply r :=
    ⟨(fun n h => by rw [hs] at h; cases h), (fun n h => by rw [hs] at h; cases h)⟩
  refine ⟨_, cancelIpc_blocked hk none (Or.inr ⟨e, d, hs⟩) (bci_none (by rw [hs]; rfl) hdq hk2), ?_,
    fun q q1 q2 => by
      simp only [σ2, σ1, stsAct_kheap, updK_kheap, Function.update_of_ne q1, Function.update_of_ne q2],
    by unfold stsAct; split_ifs <;> rfl, by unfold stsAct; split_ifs <;> rfl, by unfold stsAct; split_ifs <;> rfl⟩
  have k1 : EpSpecKeepA σ1 σ2 := EpSpecKeepA.of_upd hkz1 (o' := .endpoint (epDeq z t)) ⟨_, rfl⟩
  exact k1.trans (epk_sts hk2 hnn (Or.inr rfl))

/-- The blocked-queue monotonicity of that cancel. -/
theorem cancelIpc_recvNR_blkA {σ σ' : State Unit} {t e : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {z : Endpoint} (hkz : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) {d : ReceiverPayload}
    (hs : x.tcbState = .blockedOnReceive e none d)
    (h : ((), σ') ∈ (cancelIpc (Z := Unit) t σ).1) :
    BlkMonoA e σ σ' ∧ ∀ u ∈ z.epQueue,
      NoBA σ' u ∨ ∃ z', σ'.kheap e = some (.endpoint z') ∧ u ∈ z'.epQueue := by
  have het : e ≠ t := fun c => by rw [c, hk] at hkz; cases hkz
  have hkz1 : (updK σ t (.tcb { x with tcbFault := none })).kheap e = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne het]; exact hkz
  have hf : BlkMonoA e σ (updK σ t (.tcb { x with tcbFault := none })) :=
    BlkMonoA.updA hk (fun y h => by cases h; exact ⟨_, rfl, Or.inl rfl⟩) (fun _ h => by cases h)
      (fun _ h => by cases h)
  have hdq := tcbEpDequeue_eq (Z := Unit) hkz1 hq
  have hmono := tcbEpDequeue_blkA t e (updK σ t (.tcb { x with tcbFault := none }))
    ((), updK (updK σ t (.tcb { x with tcbFault := none })) e (.endpoint (epDeq z t)))
    (by rw [hdq]; exact rfl)
  unfold cancelIpc at h
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)] at h
  generalize hσ1 : updK σ t (.tcb { x with tcbFault := none }) = σ1 at h hdq hf hmono
  rw [hs] at h
  dsimp only at h
  unfold blockedCancelIpc at h
  obtain ⟨y1, hy1, h⟩ := mem_bindA.1 h
  have e1 : y1 = (e, σ1) := hy1
  subst e1
  obtain ⟨y2, hy2, h⟩ := mem_bindA.1 h
  rw [hdq] at hy2
  have e2 : y2 = ((), updK σ1 e (.endpoint (epDeq z t))) := hy2
  subst e2
  dsimp only at h
  try rw [nd_pure_bind'] at h
  have k2 := setThreadState_blkA e t noBlk_inactiveA _ _ h
  have kt := setThreadState_blkA t t noBlk_inactiveA _ _ h
  refine ⟨(hf.trans hmono).trans k2, fun u hu => ?_⟩
  by_cases c : u = t
  · subst c
    obtain ⟨y, hy, ey⟩ := setThreadState_memA h
    exact Or.inl ⟨y, hy, ey ▸ noBlk_inactiveA⟩
  · refine Or.inr ⟨epDeq z t, kt.ep e _ het (by rw [updK_kheap, Function.update_self]), ?_⟩
    rw [epDeq_queue]
    unfold removeAll
    exact List.mem_filter.2 ⟨hu, decide_eq_true (Ne.symm c)⟩

end

end Fl4ProofsA64.P3.Endp
