/-
P3 (aarch64, A64-P3-IPC gen 5, ruling item 3): **`cancel_all_signals` refines `Fl4SpecA64.cancelAllSignals`**
(`Z = Unit`; a notification's finalisation) over `NtfnStateRel` and the notification scheduler interface
`SchedHypsA` / `SchedOpsA` (with gen 5's `restartTail` / `reschedule` fields), the spec not failing (x86
`P3/IpcCancelSignals`' loop, on `NtfnStateRel ∧ SR` as gen 4's `cancel_all_rel`). FL4's AArch64
`cancel_all_signals` and its loop are the x86 text.

FL4 walks the notification's queue from its head; each step reads the successor, dequeues the thread
(`ntfn_dequeue`), sets it `Restart` (`set_thread_state`: the state word, then `schedule_tcb`), then runs
`notification::unblock_sporadic` and `possible_switch_to` (`rustRestartTailN`). The spec runs
`remove_and_restart_ntfn_queued_thread` over the queue (`mapM_x`), then `reschedule_required`.

* `rrn_eq` (the spec's step: the restart tail from the state `set_thread_state t Restart` leaves),
  `afterDequeue_obj`, `NInv` (the loop invariant: the queue still to visit, the spec's outcomes from it among the
  whole's, the whole failing only if the rest does), `sig_tail` (the restart tail, a separate declaration at the
  `stsAct` state), `sig_deq` (one step), `sig_loop`, **`cancel_all_signals_rel`**.

Each waiter is blocked on the notification (`BlockedOn`, code 6), so its restart is `NoBlockE`'s runnable branch from
`inClassR`. Hypotheses: `NPlaced`, `n ∈ N`, the interface; no named premise.

(gen 7, ruling item 3) `cancel_all_signals_rel` takes `hon`: every waiter of the notification is on the current core
(`SchedOpsA.restartTail`'s precondition); `NInv` carries it for the threads still to visit, across each step by
`SchedOpsA.coreKeep`.
-/
import Fl4ProofsA64.P3.NtfnWakeA
import Fl4ProofsA64.P3.EpCancelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

section Spec
open Fl4SpecA64

/-- One step of the spec's loop. -/
abbrev rrn (n : U64) (t : ObjRef) : SMonad Unit Unit := removeAndRestartNtfnQueuedThread t (specPtr n)

/-- **The spec's step**: after the dequeue, the restart tail from the state `set_thread_state t Restart` leaves. -/
theorem rrn_eq {σ' σd : State Unit} {t n : ObjRef} {xt : Tcb}
    (hdq : tcbNtfnDequeue (Z := Unit) t n σ' = ({((), σd)}, False)) (hktd : σd.kheap t = some (.tcb xt)) :
    removeAndRestartNtfnQueuedThread (Z := Unit) t n σ' =
      Endp.specRestartTail t (stsAct (updK σd t (.tcb { xt with tcbState := .restart })) t) := by
  unfold removeAndRestartNtfnQueuedThread
  rw [nd_bind_one hdq, nd_bind_one (setThreadState_eq .restart hktd)]
  rfl

/-- The notification after dequeuing the head `t0` of its waiting queue `t0 :: rest'`. -/
theorem afterDequeue_obj {y : Notification} {t0 : U64} {rest' : List U64}
    (hw : y.ntfnObj = .waitingNtfn ((t0 :: rest').map specPtr)) (hnd : (t0 :: rest').Nodup) :
    rest' ≠ [] → (afterDequeue y t0).ntfnObj = .waitingNtfn (rest'.map specPtr) := by
  intro hne
  have hrm : removeAll (specPtr t0) (ntfnQueueOf y) = rest'.map specPtr := by
    show removeAll (specPtr t0) y.ntfnObj.ntfnQueue = _
    rw [hw]
    exact (removeAll_map hnd t0).trans (by rw [List.erase_cons_head])
  show (match removeAll (specPtr t0) (ntfnQueueOf y) with
    | [] => Ntfn.idleNtfn
    | _ => Ntfn.waitingNtfn (removeAll (specPtr t0) (ntfnQueueOf y))) = _
  rw [hrm]
  obtain ⟨h, tl, e⟩ := List.exists_cons_of_ne_nil hne
  subst e
  rfl

end Spec

section Loop
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}

variable (st N T SR) in
/-- The loop's invariant: the queue still to visit `rest` (the notification waiting on it while nonempty), FL4's
cursor at its head, the spec's outcomes from it among the whole loop's, the whole failing only if the rest does;
(gen 7) the threads still to visit on the current core. -/
def NInv (n : U64) (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) (x : S × U64 × U64) : Prop :=
  ∃ σ' y, ∃ rest : List U64, NtfnStateRel N T (L.mem x.1) σ' ∧ SR x.1 σ' ∧
    σ'.kheap (specPtr n) = some (.notification y) ∧
    (rest ≠ [] → y.ntfnObj = .waitingNtfn (rest.map specPtr)) ∧ x.2.1 = rest.headD 0#u64 ∧
    rest.length ≤ x.2.2.val ∧ (∀ t ∈ rest, t ∈ T → L.mem x.1 (affA t) = L.cpu x.1) ∧
    (∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrn n) (rest.map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).1) ∧
    ((Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).2 → (Fl4Spec.NonDet.mapMx (rrn n) (rest.map specPtr) σ').2)

/-- The restart tail of the dequeued head, from the state `set_thread_state t0 Restart` leaves, re-establishing the
invariant (a separate declaration at the `stsAct` state, see `EpCancelA.restart_spine`). -/
theorem sig_tail (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) {n : U64}
    (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) {s2 : S} {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Notification} {rest' : List U64} {t0 nx fuel1 : U64}
    (hky : σ'.kheap (specPtr n) = some (.notification y))
    (hw : y.ntfnObj = .waitingNtfn ((t0 :: rest').map specPtr)) (hnd : (t0 :: rest').Nodup) (ht0T : t0 ∈ T)
    {xt : Fl4SpecA64.Tcb}
    (hktd : (updK σ' (specPtr n) (.notification (afterDequeue y t0))).kheap (specPtr t0) = some (.tcb xt))
    (hq1 : ∀ n' ∈ N, ∀ z, (updK σ' (specPtr n) (.notification (afterDequeue y t0))).kheap (specPtr n') =
      some (.notification z) → specPtr t0 ∉ z.ntfnObj.ntfnQueue)
    (hR2 : NtfnStateRel N T (L.mem s2) (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0)))
    (hS2 : SR s2 (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0)))
    (hdq : Fl4SpecA64.tcbNtfnDequeue (Z := Unit) (specPtr t0) (specPtr n) σ' =
      ({((), updK σ' (specPtr n) (.notification (afterDequeue y t0)))}, False))
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s2 (affA t) = L.cpu s2)
    (hNQ : NotQueued (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0)) (specPtr t0))
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrn n) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rrn n) ((t0 :: rest').map specPtr) σ').2) :
    (do
      let s3 ← notification.unblock_sporadic st s2 t0
      let s4 ← sched.possible_switch_to st s3 t0
      ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        NInv st N T SR n σ0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hte : specPtr t0 ≠ specPtr n := by
    intro h; rw [h, updK_kheap, Function.update_self] at hktd; cases hktd
  have hk2 : (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
      (.tcb { xt with tcbState := .restart })) (specPtr t0)).kheap (specPtr t0) =
      some (.tcb { xt with tcbState := .restart }) := by
    rw [stsAct_kheap, updK_kheap, Function.update_self]
  have hkn2 : (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
      (.tcb { xt with tcbState := .restart })) (specPtr t0)).kheap (specPtr n) =
      some (.notification (afterDequeue y t0)) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hte.symm, updK_kheap, Function.update_self]
  have hq2 : ∀ n' ∈ N, ∀ z, (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
      (.tcb { xt with tcbState := .restart })) (specPtr t0)).kheap (specPtr n') =
      some (.notification z) → specPtr t0 ∉ z.ntfnObj.ntfnQueue := by
    intro n' hn' z hz
    have hne : specPtr n' ≠ specPtr t0 := by intro h; rw [h, hk2] at hz; cases hz
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hne] at hz
    exact hq1 n' hn' z hz
  have hrr : Fl4SpecA64.removeAndRestartNtfnQueuedThread (Z := Unit) (specPtr t0) (specPtr n) σ' = _ :=
    rrn_eq hdq hktd
  have hprog : (do
      let s3 ← notification.unblock_sporadic st s2 t0
      let s4 ← sched.possible_switch_to st s3 t0
      ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) =
      (rustRestartTailN st s2 t0 >>= fun s4 => ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) := by
    first
      | (simp only [rustRestartTailN, bind_assoc]; done)
      | (unfold rustRestartTailN; rw [bind_assoc_eq])
      | (unfold rustRestartTailN; simp only [Std.bind_tc_eq, Std.bind_assoc])
      | rfl
  rw [hprog]
  refine WP.spec_bind (hO.restartTail s2 _ t0 _ hR2 hS2 ht0T hk2 rfl hq2 (hon t0 List.mem_cons_self ht0T) hNQ) ?_
  rintro s4 ⟨hnf, σ'', hres, hf, hv, hS4⟩
  rw [WP.spec_ok]
  refine ⟨_, rfl, ⟨σ'', afterDequeue y t0, rest', hR2.frame hP hf hv, hS4, hv.1 _ _ hkn2,
    afterDequeue_obj hw hnd, hnx, hlen,
    fun t ht hT => (hO.coreKeep _ _ _ _ hS2 hS4).onCore hT (hon t (List.mem_cons_of_mem _ ht) hT),
    fun z hz => hinc z (Endp.mapMx_cons_mem (g := rrn n) (l := rest'.map specPtr) (by (try simp only [rrn]); rw [hrr]; exact hres) z hz),
    fun hw' => Det.detAt_bind_fail ((Det.det_removeAndRestartNtfn _ _).at σ') (by (try simp only [rrn]); rw [hrr]; exact hnf)
      (by (try simp only [rrn]); rw [hrr]; exact hres) (hfail hw')⟩, rfl⟩

/-- **One dequeue-and-restart step of the loop** (FL4's step after the successor read). -/
theorem sig_deq (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) {n : U64}
    (hn : n ∈ N) (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) {s : S} {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Notification} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : NtfnStateRel N T (L.mem s) σ') (hSR : SR s σ') (hky : σ'.kheap (specPtr n) = some (.notification y))
    (hw : y.ntfnObj = .waitingNtfn ((t0 :: rest').map specPtr)) (hst : stOf (L.mem s) n = 1#u64)
    (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) (t0 :: rest'))
    (hB : ∀ z ∈ t0 :: rest', BlockedOn (L.mem s) n z)
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s (affA t) = L.cpu s)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrn n) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rrn n) ((t0 :: rest').map specPtr) σ').2) :
    (do
      let s1 ← notification.ntfn_dequeue st s n t0
      let s2 ← sched.set_thread_state st s1 t0 sched.TS_RESTART
      let s3 ← notification.unblock_sporadic st s2 t0
      let s4 ← sched.possible_switch_to st s3 t0
      ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        NInv st N T SR n σ0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hd : t0 ∈ t0 :: rest' := List.mem_cons_self
  have ht0T : t0 ∈ T := hQ.mem t0 hd
  obtain ⟨xt, hkt, hxt⟩ := hR.tcb t0 ht0T
  obtain ⟨m6, hm6⟩ : ∃ m, xt.tcbState = .blockedOnNotification m := by
    have := hxt.st
    rw [(hB t0 hd).1] at this
    exact tsCode_six' this.symm
  have hmem : specPtr t0 ∈ Fl4SpecA64.ntfnQueueOf y := by
    show specPtr t0 ∈ y.ntfnObj.ntfnQueue
    rw [hw]; simp [Fl4SpecA64.Ntfn.ntfnQueue]
  have hdq : Fl4SpecA64.tcbNtfnDequeue (Z := Unit) (specPtr t0) (specPtr n) σ' =
      ({((), updK σ' (specPtr n) (.notification (afterDequeue y t0)))}, False) := tcbNtfnDequeue_eq hky hmem
  have hte : specPtr t0 ≠ specPtr n := by intro h; rw [h, hky] at hkt; cases hkt
  have hktd : (updK σ' (specPtr n) (.notification (afterDequeue y t0))).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hte, hkt]
  refine WP.spec_bind (ntfn_dequeue_full hP s hn t0 _ hQ hd) ?_
  rintro s1 ⟨h1, h2, h3⟩
  obtain ⟨hR1, hq1⟩ := rel_after_dequeue hR hn hky hw hQ hB hd h1 h2 h3 hst
  have hSR1 : SR s1 (updK σ' (specPtr n) (.notification (afterDequeue y t0))) :=
    hH.stable _ _ _ _ hSR h3.foot (NtfnStep.ntfnK (y := afterDequeue y t0) hky rfl rfl) (Endp.NoBlockE.ntfnK _ _ _)
  refine WP.spec_bind (set_thread_state_ntfn hH hO hP s1 _ hR1 hSR1 ht0T hktd hq1 .restart (fun _ h => by cases h)
    sched.TS_RESTART (by rw [tsVals.2.1]; rfl)
    (Endp.NoBlockE.updT hktd _ (Or.inr (Or.inl ⟨rfl, (by rw [hm6]; exact fun h => by cases h),
      Or.inl (Or.inr (Or.inl ⟨m6, hm6⟩))⟩)))) ?_
  rintro s2 ⟨hR2, hS2⟩
  exact sig_tail hO hP σ0 q0 hky hw hQ.nodup ht0T hktd hq1 hR2 hS2 hdq hnx hlen
    (fun t ht hT => (hO.coreKeep _ _ _ _ hSR hS2).onCore hT (hon t ht hT))
    ((hH.notQueued s1 _ t0 xt hSR1 hktd (by rw [hm6]; rfl)).sts _ _ _) hinc hfail

set_option maxHeartbeats 4000000 in
/-- **The loop of `cancel_all_signals`** on `NtfnStateRel ∧ SR`. -/
theorem sig_loop (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N)
    {n : U64} (hn : n ∈ N) (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) (x0 : S × U64 × U64)
    (h0 : NInv st N T SR n σ0 q0 x0) :
    notification.cancel_all_signals_loop st x0.1 n x0.2.1 x0.2.2 ⦃ s' =>
      ¬ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).2 ∧
      ∃ σf, ((), σf) ∈ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).1 ∧ NtfnStateRel N T (L.mem s') σf ∧ SR s' σf ⦄ := by
  unfold notification.cancel_all_signals_loop
  apply loop.spec_decr_nat (measure := fun x : S × U64 × U64 => x.2.2.val)
    (inv := NInv st N T SR n σ0 q0) _ _ x0 ?_ h0
  rintro ⟨s, t, fuel⟩ ⟨σ', y, rest, hR, hSR, hky, hw, ht, hlen, hon, hinc, hfail⟩
  simp only at hR hSR hky hw ht hlen hon hinc hfail ⊢
  unfold notification.cancel_all_signals_loop.body
  step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
  cases rest with
  | nil =>
    simp only [List.headD_nil] at ht
    subst ht
    simp only [hbn, decide_true, ↓reduceIte, WP.spec_ok]
    exact ⟨fun h => hfail h, σ', hinc _ rfl, hR, hSR⟩
  | cons t0 rest' =>
    simp only [List.headD_cons] at ht
    subst t
    have hw' := hw (List.cons_ne_nil _ _)
    have hobj := (hR.at_ntfn hn hky).obj
    rw [hw'] at hobj
    obtain ⟨hst, xs, -, hxs, hQ, hB⟩ := hobj
    have hxs' : xs = t0 :: rest' :=
      (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hxs).symm
    subst hxs'
    have ht0T : t0 ∈ T := hQ.mem t0 (by simp)
    have ht00 : t0 ≠ 0#u64 := hQ.ne0 hP.tcb t0 (by simp)
    have hf0 : fuel > 0#u64 := by
      simp only [List.length_cons] at hlen
      show (0#u64 : U64).val < fuel.val; simp; omega
    simp only [hbn, ht00, decide_false, Bool.false_eq_true, ↓reduceIte, hf0]
    step as ⟨fuel1, hfuel1⟩
    have hseg := hQ.seg
    rw [show t0 :: rest' = [] ++ t0 :: rest' from rfl, Seg_mid] at hseg
    obtain ⟨-, -, hnext, -⟩ := hseg
    unfold tcbqueue.next_of
    step with tcbqueue.next.spec as ⟨nx, hnx⟩
    try simp only [bind_ok]
    refine WP.spec_mono (sig_deq hH hO hP hn σ0 q0 hR hSR hky hw' hst hQ hB (by rw [hnx, hnext])
      (by rw [hfuel1]; simp only [List.length_cons] at hlen; scalar_tac) hon hinc hfail) ?_
    rintro r ⟨x', rfl, hI, hf⟩
    exact ⟨hI, by rw [hf, hfuel1]; scalar_tac⟩

set_option maxHeartbeats 4000000 in
/-- **`cancel_all_signals` refines `cancel_all_signals`** on `NtfnStateRel ∧ SR`, the spec not failing. -/
theorem cancel_all_signals_rel (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N)
    (s : S) (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    (hon : ∀ z, σ.kheap (specPtr n) = some (.notification z) → ∀ t ∈ T, specPtr t ∈ z.ntfnObj.ntfnQueue →
      L.mem s (affA t) = L.cpu s) :
    notification.cancel_all_signals st s n ⦃ s' => ¬ (Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ).1 ∧
      NtfnStateRel N T (L.mem s') σ' ∧ SR s' σ' ⦄ := by
  obtain ⟨y, hky, hy⟩ := hR.ntfn n hn
  unfold notification.cancel_all_signals
  step with obj.Ntfn.state.spec as ⟨i, hi⟩
  rw [epState_eq] at hi
  cases hw : y.ntfnObj with
  | waitingNtfn q =>
    have hsw : i = obj.NTFN_WAITING := by rw [hi]; exact stOf_waiting hy.obj hw
    have hsp : Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ =
        (Fl4Spec.NonDet.mapMx (rrn n) q >>= fun _ => Fl4SpecA64.rescheduleRequired) σ := by
      unfold Fl4SpecA64.cancelAllSignals
      rw [nd_bind_one (getNotification_eq hky), hw]
    simp only [hsw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hobj := hy.obj
    rw [hw] at hobj
    obtain ⟨-, xs, -, hqx, hQ, -⟩ := hobj
    step with notification.get_queue.spec as ⟨qq, hqq⟩
    have hfuel : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by simp [layout.WALK_FUEL, U64.rMax]
    have hI0 : NInv st N T SR n σ q (s, qq.head, layout.WALK_FUEL) :=
      ⟨σ, y, xs, hR, hSR, hky, fun _ => by rw [hw, hqx], by rw [hqq, epQ_eq, hQ.head],
        by rw [hfuel]; exact Endp.len_le_max xs hQ.nodup (hQ.ne0 hP.tcb),
        fun t ht hT => hon y hky t hT (by rw [hw]; show specPtr t ∈ q; rw [hqx]; exact List.mem_map.2 ⟨t, ht, rfl⟩),
        fun z hz => by rw [hqx]; exact hz, fun h => by rw [← hqx]; exact h⟩
    refine WP.spec_bind (sig_loop hH hO hP hn σ q _ hI0) ?_
    rintro s1 ⟨hnf, σf, hmf, hRf, hSf⟩
    refine WP.spec_mono (hO.reschedule s1 σf hRf hSf) ?_
    rintro s2 ⟨hnr2, σr, hrs, hf2, hv2, hS2⟩
    refine ⟨?_, σr, ?_, hRf.frame hP hf2 hv2, hS2⟩
    · rw [hsp]
      exact fun h => hnr2 (Det.detAt_bind_fail
        ((Det.det_mapMx (fun a => Det.det_removeAndRestartNtfn a _) q).at σ) hnf hmf h)
    rw [hsp]
    exact ⟨((), σf), hmf, hrs⟩
  | idleNtfn =>
    have hsw : i = obj.NTFN_IDLE := by rw [hi]; exact stOf_idle hy.obj hw
    have hsp : Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ = ({((), σ)}, False) := by
      unfold Fl4SpecA64.cancelAllSignals
      rw [nd_bind_one (getNotification_eq hky), hw]
      rfl
    simp only [hsw, ntfn_consts.1, ntfn_consts.2.1, show (0#u64 : U64) ≠ 1#u64 by decide, bne_iff_ne, ne_eq,
      not_false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR⟩
  | activeNtfn b =>
    have hsw : i = obj.NTFN_ACTIVE := by rw [hi]; exact stOf_active hy.obj hw
    have hsp : Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ = ({((), σ)}, False) := by
      unfold Fl4SpecA64.cancelAllSignals
      rw [nd_bind_one (getNotification_eq hky), hw]
      rfl
    simp only [hsw, ntfn_consts.2.1, ntfn_consts.2.2, show (2#u64 : U64) ≠ 1#u64 by decide, bne_iff_ne, ne_eq,
      not_false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR⟩

end Loop

end

end Fl4ProofsA64.P3.Notif
