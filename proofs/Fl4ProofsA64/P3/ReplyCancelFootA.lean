/-
P3 (AArch64, delete hooks W3 Reply): **`cancel_ipc` of a receiver holding a reply object**, with a precise footprint and
the spec side's keeps.

* `cancel_ipc_recvF`: the writes are the thread's fault word, the endpoint finaliser's words (`EpSigWA`) and the
  scheduler words (`Wr`). `cancel_ipc_footA` is too coarse for the delete loop's record (it lists the buffer words).
* `cancelRecv_specA`: the spec's single outcome, as `EpSpecKeepA` after the fault clear, and the loop invariants.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelEpLoopA
import Fl4ProofsA64.P3.CancelIpcKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section Fl4
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
variable {Z : XSetsA} {m : McState} {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}

/-- **The footprint of `cancel_ipc` of a receiver** (module docstring). -/
theorem cancel_ipc_recvF (hCT : Z.T = T)
    (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR (fun σ s => MWrA (st := st) Z m σ s))
    (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) {e r : U64} (he : e ∈ E) {z : Endpoint}
    (hkz : σ.kheap (specPtr e) = some (.endpoint z)) (hq : specPtr t ∈ z.epQueue) (hbe : L.mem s (tBlockA t) = e)
    (hr : r ∈ R) {xr : Reply} (hkr : σ.kheap (specPtr r) = some (.reply xr))
    {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive (specPtr e) (some (specPtr r)) d)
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
  have hrt : specPtr r ≠ specPtr t := by intro h; rw [h, hk] at hkr; cases hkr
  have hre : specPtr r ≠ specPtr e := by intro h; rw [h, hkz] at hkr; cases hkr
  have hk1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr t) =
      some (.tcb { x with tcbFault := none }) := by rw [updK_kheap, Function.update_self]
  have hkz1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr e) = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne hte, hkz]
  have hkr1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr r) = some (.reply xr) := by
    rw [updK_kheap, Function.update_of_ne hrt, hkr]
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
  have hkrd : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr i)
      (.endpoint (epDeq z (specPtr t)))).kheap (specPtr r) = some (.reply xr) := by
    rw [updK_kheap, Function.update_of_ne hre, hkr1]
  have hb2 : L.mem s2 (tBlockA t) = i := (hA2 _ (a_blk hta).1 ⟨t, ht, (a_blk hta).2⟩).trans hb1
  have hq2 := dequeued_not_queued hR2 he hb2 hkyd (epDeq_not_mem hxs hQr.nodup t)
  have hrec := (hR2.at_tcb ht hkd).recv (specPtr i) (some (specPtr r)) d hs
  have hrep : obj.Tcb.reply_obj st t s2 ⦃ v => v = r ⦄ := by
    step with obj.Tcb.reply_obj.spec as ⟨v, hv⟩
    have hv' : v = L.mem s2 (tReplyA t) := hv
    have h1 := hrec.1
    rw [← hv'] at h1
    have v0 : v ≠ 0#u64 := fun e0 => by rw [e0, optRef_zero] at h1; cases h1
    rw [optRef_ne v0] at h1
    exact specPtr_inj (Option.some.inj h1)
  have r0 : r ≠ 0#u64 := fun e0 => (hP.rep r hr).2.1 (by rw [e0]; rfl)
  simp only [hwR, ↓reduceIte, Std.bind_assoc]
  refine WP.spec_bind hrep ?_
  rintro v rfl
  have vn : (v != 0#u64) = true := by simpa using r0
  simp only [vn, ↓reduceIte]
  have hblk : runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState := by
    rw [hs]; exact ⟨rfl, fun h => by cases h⟩
  refine WP.spec_bind (reply_unlink_sigE hO hF hP hSR2 hR2 (WritesIn.refl _ _) (EpStep.refl _) ht hkd hkd
    (OnlyT.refl _ _) hblk hq2 hr hkrd (Q := Q) (e := i) htQ) ?_
  rintro s3 ⟨hR3, hSR3, w3⟩
  have hk3 : (updK (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr i)
      (.endpoint (epDeq z (specPtr t)))) (specPtr v) (.reply { xr with replyTcb := none })).kheap (specPtr t) =
      some (.tcb { x with tcbFault := none }) := by rw [updK_kheap, Function.update_of_ne hrt.symm, hkd]
  obtain ⟨hk4, hq4, -, -⟩ := sts_facts hk3 (notq_updR (E := E) hq2 v { xr with replyTcb := none }) .inactive
  have z3 := z2.trans ((ssz_updK_reply _ (specPtr v) { xr with replyTcb := none }).trans
    ((ssz_updK_tcb _ (specPtr t) { { x with tcbFault := none } with tcbState := .inactive }).trans
      (ssz_stsAct _ (specPtr t))))
  refine WP.spec_bind (set_thread_state_sigE hO hF hP hSR3 _ _ hR3 (WritesIn.refl _ _) (EpStep.refl _) ht hk4 hq4
    .inactive (by decide) sched.TS_INACTIVE (by unfold sched.TS_INACTIVE; rfl)
    (NoBlockE.updT hk4 _ (Or.inl ⟨rfl, fun h => h⟩)) (Q := Q) (e := i) htQ) ?_
  rintro s4 ⟨-, -, w4⟩
  rw [WP.spec_ok]
  have k2 : L.ksb s2 = L.ksb s := w2.1.trans wF.1
  have k3 : L.ksb s3 = L.ksb s := w3.1.trans k2
  refine (WritesIn.trans (st := st) wF (WritesIn.trans (st := st) w2
    (WritesIn.trans (st := st) w3 w4))).mono fun b h => ?_
  rcases h with h | h | (h | h) | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (mwr_back (st := st) rfl rfl z2 k2 h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (mwr_back (st := st) rfl rfl z3 k3 h))

end Fl4

/-- `set_thread_state`'s action step leaves no pending switch. -/
theorem stsAct_noSwA (σ : State Unit) (t : ObjRef) (h : ∀ u, σ.schedulerAction ≠ .switchThread u) :
    ∀ u, (stsAct σ t).schedulerAction ≠ .switchThread u := by
  intro u
  unfold stsAct
  split
  · exact fun e => by cases e
  · exact h u

/-- **The spec side of `cancel_ipc` of a receiver holding a reply object** with the frame of the other objects. -/
theorem cancelRecv_specKA {σ : State Unit} {t e r : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {z : Endpoint} (hkz : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue)
    {xr : Reply} (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t)
    {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e (some r) d) :
    ∃ σ', cancelIpc (Z := Unit) t σ = ({((), σ')}, False) ∧
      EpSpecKeepA (updK σ t (.tcb { x with tcbFault := none })) σ' ∧
      σ'.kheap r = some (.reply { xr with replyTcb := none }) ∧
      (∀ mc n, LoopInvA (updK σ t (.tcb { x with tcbFault := none })) mc n →
        OffCurA (updK σ t (.tcb { x with tcbFault := none })) mc n t → LoopInvA σ' mc n) ∧
      ((∀ u, σ.schedulerAction ≠ .switchThread u) → ∀ u, σ'.schedulerAction ≠ .switchThread u) ∧
      (∀ q, q ≠ t → q ≠ e → q ≠ r → σ'.kheap q = σ.kheap q) ∧
      σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧ σ'.curSc = σ.curSc := by
  have het : e ≠ t := by intro h; rw [h, hk] at hkz; cases hkz
  have hrt : r ≠ t := by intro h; rw [h, hk] at hkr; cases hkr
  have hre : r ≠ e := by intro h; rw [h, hkz] at hkr; cases hkr
  let σ1 := updK σ t (.tcb { x with tcbFault := none })
  have hkz1 : σ1.kheap e = some (.endpoint z) := by
    simp only [σ1, updK_kheap, Function.update_of_ne het]; exact hkz
  have hdq := tcbEpDequeue_eq (Z := Unit) hkz1 hq
  let σ2 := updK σ1 e (.endpoint (epDeq z t))
  have hk2 : σ2.kheap t = some (.tcb { x with tcbFault := none }) := by
    simp only [σ2, σ1, updK_kheap, Function.update_of_ne het.symm, Function.update_self]
  have hkr2 : σ2.kheap r = some (.reply xr) := by
    simp only [σ2, σ1, updK_kheap, Function.update_of_ne hre, Function.update_of_ne hrt]; exact hkr
  have hun := replyUnlinkTcb_eq hkr2 hback hk2 (ep := e) (d := d) (by exact hs)
  let σ3 := updK σ2 r (.reply { xr with replyTcb := none })
  have hk3 : σ3.kheap t = some (.tcb { x with tcbFault := none }) := by
    simp only [σ3, updK_kheap, Function.update_of_ne hrt.symm]; exact hk2
  let x1 : Tcb := { { x with tcbFault := none } with tcbState := .inactive }
  let σ4 := stsAct (updK σ3 t (.tcb x1)) t
  have hk4 : σ4.kheap t = some (.tcb x1) := by simp only [σ4, stsAct_kheap, updK_kheap, Function.update_self]
  have hnn : (∀ n, x.tcbState ≠ .blockedOnNotification n) ∧ ∀ r, x.tcbState ≠ .blockedOnReply r :=
    ⟨(fun n h => by rw [hs] at h; cases h), (fun n h => by rw [hs] at h; cases h)⟩
  refine ⟨_, cancelIpc_blocked hk (some r) (Or.inr ⟨e, d, hs⟩) (bci_reply (by rw [hs]; rfl) hdq hun hk4),
    ?_, ?_, ?_, fun h => stsAct_noSwA (updK σ4 t (.tcb { x1 with tcbState := .inactive })) t
    (stsAct_noSwA (updK σ3 t (.tcb x1)) t h),
    fun q q1 q2 q3 => by
      simp only [σ4, σ3, σ2, σ1, stsAct_kheap, updK_kheap, Function.update_of_ne q1, Function.update_of_ne q2,
        Function.update_of_ne q3],
    by simp only [σ4]; unfold stsAct; split_ifs <;> rfl, by simp only [σ4]; unfold stsAct; split_ifs <;> rfl,
    by simp only [σ4]; unfold stsAct; split_ifs <;> rfl⟩
  · have k1 : EpSpecKeepA σ1 σ2 := EpSpecKeepA.of_upd hkz1 (o' := .endpoint (epDeq z t)) ⟨_, rfl⟩
    have k2 : EpSpecKeepA σ2 σ3 := EpSpecKeepA.of_upd hkr2 (o' := .reply { xr with replyTcb := none }) ⟨_, rfl, rfl⟩
    have k3 : EpSpecKeepA σ3 σ4 := epk_sts hk3 hnn (Or.inr rfl)
    have k4 : EpSpecKeepA σ4 (stsAct (updK σ4 t (.tcb { x1 with tcbState := .inactive })) t) :=
      epk_sts hk4 ⟨(fun n h => by cases h), (fun r h => by cases h)⟩ (Or.inr rfl)
    exact (k1.trans k2).trans (k3.trans k4)
  · rw [stsAct_kheap, updK_kheap, Function.update_of_ne hrt]
    simp only [σ4, stsAct_kheap, updK_kheap, Function.update_of_ne hrt, σ3, Function.update_self]
  · intro mc n h o
    have hblk : runnable x.tcbState = false := by rw [hs]; rfl
    have h2 : LoopInvA σ2 mc n := h.updEp hkz1
    have h3 : LoopInvA σ3 mc n := h2.updReply hkr2
    have o3 : OffCurA σ3 mc n t := (o.updKA _ _).updKA _ _
    have h4 : LoopInvA σ4 mc n := h3.setBlk hk3 (by exact hblk) o3 (Or.inr rfl) (fun e => by cases e)
    have o4 : OffCurA σ4 mc n t := (o3.updKA _ _).stsA _
    exact h4.setBlk hk4 rfl o4 (Or.inr rfl) (fun e => by cases e)

/-- **The spec side of `cancel_ipc` of a receiver holding a reply object** (module docstring). -/
theorem cancelRecv_specA {σ : State Unit} {t e r : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {z : Endpoint} (hkz : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue)
    {xr : Reply} (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t)
    {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e (some r) d) :
    ∃ σ', cancelIpc (Z := Unit) t σ = ({((), σ')}, False) ∧
      EpSpecKeepA (updK σ t (.tcb { x with tcbFault := none })) σ' ∧
      σ'.kheap r = some (.reply { xr with replyTcb := none }) ∧
      (∀ mc n, LoopInvA (updK σ t (.tcb { x with tcbFault := none })) mc n →
        OffCurA (updK σ t (.tcb { x with tcbFault := none })) mc n t → LoopInvA σ' mc n) ∧
      ((∀ u, σ.schedulerAction ≠ .switchThread u) → ∀ u, σ'.schedulerAction ≠ .switchThread u) := by
  obtain ⟨σ', h1, h2, h3, h4, h5, -⟩ := cancelRecv_specKA hk hkz hq hkr hback hs
  exact ⟨σ', h1, h2, h3, h4, h5⟩

end

end Fl4ProofsA64.P3.Endp
