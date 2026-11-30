/-
P3 (aarch64, A64-P3-IPC gen 4, ruling item 3): **`cancel_all_ipc` refines `Fl4SpecA64.cancelAllIpc`** (`Z = Unit`; an
endpoint's finalisation) over `EpStateRel` and the endpoint scheduler interface `SchedOpsEA`, the spec not failing
(x86 `P3/IpcCancelAllIpc`'s loop, on `EpStateRel ∧ SR` as gen 3's `cancel_badged_rel`). FL4's AArch64
`cancel_all_ipc` and its loop are the x86 text.

FL4 walks the endpoint's queue from its head; each step reads the successor, dequeues the thread (`ep_dequeue`), reads
its state word and, for a receiver, its reply word (unlinking a nonzero one), then restarts it
(`restart_thread_if_no_fault`, EpCancelA's `restart_rel`). The spec runs `remove_and_restart_ep_queued_thread` over the
queue (`mapM_x`), then `reschedule_required`.

* `epDeq_queue`, `tsCode_three`, `rra_eq` (the spec's step on a thread with no reply object: the restart from the
  dequeued state), `AInv` (the loop invariant: the queue still to visit, the spec's outcomes from it among the
  whole's, and the whole failing only if the rest does, as gen 4's `BInv`), `all_tail` (the restart, split at the
  `stsAct` state inside `restart_rel`), `all_deq` (one step), `all_loop`, **`cancel_all_rel`**.

**Case hypothesis** `hrep` (not a named premise): no thread queued on the endpoint holds a reply object (l4v
`reply_object`; vacuous for a send queue and for receivers without a reply). The case of a receiver with a reply
(FL4's `reply_unlink`, the spec's `reply_unlink_tcb`) needs l4v's reply back-pointer (`sym_refs`: the reply's
`reply_tcb` is the receiver) which `EpStateRel` does not carry: open, see the handoff. Other hypotheses: `EPlaced`,
`e ∈ E`, the interface. (gen 5) `blk_of_code`: a queued thread's state is blocked on an endpoint, the `hblk` of
`restart_rel` (`NoBlockE`), passed through `all_deq` / `all_tail`.
-/
import Fl4ProofsA64.P3.EpCancelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section Spec
open Fl4SpecA64 Classical

/-- One step of the spec's loop. -/
abbrev rra (e : U64) (t : ObjRef) : SMonad Unit Unit := removeAndRestartEpQueuedThread t (specPtr e)

theorem epDeq_queue (y : Endpoint) (t : ObjRef) : (epDeq y t).epQueue = removeAll t y.epQueue := by
  unfold epDeq
  split
  · rename_i h; rw [h]; rfl
  · cases y with
    | idleEP => rename_i h; exact absurd rfl h
    | sendEP q => rfl
    | recvEP q => rfl

theorem tsCode_three {ts : ThreadState} (h : tsCode ts = 3) : ∃ e r d, ts = .blockedOnReceive e r d := by
  rcases ts with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [tsCode] at h ⊢

/-- (gen 5) A queued thread's state (code 3 or 4) is blocked on an endpoint: in `inClass`, not runnable. -/
theorem blk_of_code {ts : ThreadState} (h : tsCode ts = 3 ∨ tsCode ts = 4) : inClass ts ∧ runnable ts = false := by
  rcases h with h | h
  · obtain ⟨e, r, d, rfl⟩ := tsCode_three h; exact ⟨Or.inr (Or.inr (Or.inr ⟨e, r, d, rfl⟩)), rfl⟩
  · obtain ⟨e, d, rfl⟩ := tsCode_four h; exact ⟨Or.inr (Or.inr (Or.inl ⟨e, d, rfl⟩)), rfl⟩

/-- **The spec's step on a thread with no reply object**: the restart from the dequeued state. -/
theorem rra_eq {σ' σd : State Unit} {t e : ObjRef} {xt : Tcb}
    (hdq : tcbEpDequeue (Z := Unit) t e σ' = ({((), σd)}, False)) (hktd : σd.kheap t = some (.tcb xt))
    (hrep : replyObject xt.tcbState = none) :
    removeAndRestartEpQueuedThread (Z := Unit) t e σ' = restartThreadIfNoFault t σd := by
  have hro : (if isBlockedOnReceive xt.tcbState then replyObject xt.tcbState else none) = none := by
    split
    · exact hrep
    · rfl
  unfold removeAndRestartEpQueuedThread
  rw [nd_bind_one hdq]
  try dsimp only
  rw [nd_bind_one (getThreadState_eq hktd)]
  try dsimp only
  rw [nd_pure_bind']
  try dsimp only
  rw [hro]
  exact nd_bind_one (show Fl4Spec.NonDet.maybeM (replyUnlinkTcb (Z := Unit) t) none σd = ({((), σd)}, False) from rfl) _

end Spec

section Loop
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {SR : S → Fl4SpecA64.State Unit → Prop}

variable (st T E R Bf SR) in
/-- The loop's invariant: the queue still to visit `rest`, FL4's cursor at its head, no reply object among them, the
spec's outcomes from it among the whole loop's, the whole failing only if the rest does. -/
def AInv (e : U64) (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) (x : S × U64 × U64) : Prop :=
  ∃ σ' y, ∃ rest : List U64, EpStateRel T E R Bf (L.mem x.1) σ' ∧ SR x.1 σ' ∧
    σ'.kheap (specPtr e) = some (.endpoint y) ∧ y.epQueue = rest.map specPtr ∧ x.2.1 = rest.headD 0#u64 ∧
    rest.length ≤ x.2.2.val ∧
    (∀ t ∈ rest, ∀ xt, σ'.kheap (specPtr t) = some (.tcb xt) → Fl4SpecA64.replyObject xt.tcbState = none) ∧
    (∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) (rest.map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1) ∧
    ((Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 → (Fl4Spec.NonDet.mapMx (rra e) (rest.map specPtr) σ').2)

/-- The restart of the dequeued head, re-establishing the invariant (a separate declaration, see `restart_spine`). -/
theorem all_tail (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {e : U64} (he : e ∈ E)
    (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) {s s1 : S} {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Endpoint} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (t0 :: rest').map specPtr) (hnd : (t0 :: rest').Nodup) (ht0T : t0 ∈ T)
    {xt : Fl4SpecA64.Tcb} (hkt : σ'.kheap (specPtr t0) = some (.tcb xt))
    (hblk : inClass xt.tcbState ∧ Fl4SpecA64.runnable xt.tcbState = false)
    (hR1 : EpStateRel T E R Bf (L.mem s1) (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))))
    (hS1 : SR s1 (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))))
    (hb1 : L.mem s1 (tBlockA t0) = e)
    (hdq : Fl4SpecA64.tcbEpDequeue (Z := Unit) (specPtr t0) (specPtr e) σ' =
      ({((), updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0))))}, False))
    (hrep : ∀ t ∈ t0 :: rest', ∀ x, σ'.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.replyObject x.tcbState = none)
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').2) :
    (do
      let s3 ← endpoint.restart_thread_if_no_fault st s1 t0
      ok (ControlFlow.cont (s3, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        AInv st T E R Bf SR e σ0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hte : specPtr t0 ≠ specPtr e := by intro h; rw [h, hky] at hkt; cases hkt
  have hktd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hkyd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr e) =
      some (.endpoint (epDeq y (specPtr t0))) := by rw [updK_kheap, Function.update_self]
  have hrq : (epDeq y (specPtr t0)).epQueue = rest'.map specPtr := by
    rw [epDeq_queue, hq, removeAll_map hnd, List.erase_cons_head]
  have hnq : specPtr t0 ∉ (epDeq y (specPtr t0)).epQueue := by
    rw [hrq, List.mem_map]
    rintro ⟨z, hz, ez⟩
    have : z = t0 := specPtr_inj ez
    subst this
    exact (List.nodup_cons.1 hnd).1 hz
  have hq1 := dequeued_not_queued hR1 he hb1 hkyd hnq
  have hrr : Fl4SpecA64.removeAndRestartEpQueuedThread (Z := Unit) (specPtr t0) (specPtr e) σ' = _ :=
    rra_eq hdq hktd (hrep t0 (by simp) xt hkt)
  refine WP.spec_bind (restart_rel hO hP s1 _ hR1 hS1 ht0T hktd hq1 hblk) ?_
  rintro s2 ⟨hnf, σ'', hres, hR2, hS2, hkeep, hkT⟩
  rw [WP.spec_ok]
  refine ⟨_, rfl, ⟨σ'', epDeq y (specPtr t0), rest', hR2, hS2, hkeep _ _ hkyd, hrq, hnx, hlen, ?_,
    fun z hz => hinc z (mapMx_cons_mem (g := rra e) (l := rest'.map specPtr) (by (try simp only [rra]); rw [hrr]; exact hres) z hz),
    fun hw => Det.detAt_bind_fail ((Det.det_removeAndRestartEp _ _).at σ') (by (try simp only [rra]); rw [hrr]; exact hnf)
      (by (try simp only [rra]); rw [hrr]; exact hres) (hfail hw)⟩, rfl⟩
  intro t ht x hx
  have htt : t ≠ t0 := fun e' => (List.nodup_cons.1 hnd).1 (e' ▸ ht)
  have htT : t ∈ T := (hR.at_ep he hky).blocked (by rw [hq]; exact List.mem_map_of_mem (List.mem_cons_of_mem _ ht)) |>.1
  obtain ⟨z, hz, -⟩ := hR.tcb t htT
  have hne : specPtr t ≠ specPtr e := by intro h; rw [h, hky] at hz; cases hz
  have hzd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr t) = some (.tcb z) := by
    rw [updK_kheap, Function.update_of_ne hne, hz]
  obtain ⟨z', hz', ez⟩ := hkT (specPtr t) z (fun h => htt (specPtr_inj h)) hzd
  rw [hz'] at hx; cases hx
  rw [ez]; exact hrep t (List.mem_cons_of_mem _ ht) z hz

/-- **One dequeue-and-restart step of the loop** (FL4's step after the successor read). -/
theorem all_deq (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {e : U64} (he : e ∈ E)
    (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) {s : S} {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Endpoint} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hSR : SR s σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (t0 :: rest').map specPtr)
    (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) (t0 :: rest')) (ht0T : t0 ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ'.kheap (specPtr t0) = some (.tcb xt)) (hbe : L.mem s (tBlockA t0) = e)
    (hblk : inClass xt.tcbState ∧ Fl4SpecA64.runnable xt.tcbState = false)
    (hrep : ∀ t ∈ t0 :: rest', ∀ x, σ'.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.replyObject x.tcbState = none)
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').2) :
    (do
      let s1 ← endpoint.ep_dequeue st s e t0
      let i ← obj.Tcb.state st t0 s1
      let s2 ←
        if i = sched.TS_BLOCKED_ON_RECV
        then
          do
          let i1 ← obj.Tcb.reply_obj st t0 s1
          if i1 != 0#u64
          then ipc.reply_unlink st s1 i1 t0
          else ok s1
        else ok s1
      let s3 ← endpoint.restart_thread_if_no_fault st s2 t0
      ok (ControlFlow.cont (s3, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        AInv st T E R Bf SR e σ0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hd : specPtr t0 ∈ y.epQueue := by rw [hq]; simp
  refine WP.spec_bind (ep_dequeue_rel hO hP s σ' hR hSR he hky hd) ?_
  rintro s1 ⟨hdq, hR1, hS1, hA1⟩
  have hte : specPtr t0 ≠ specPtr e := by intro h; rw [h, hky] at hkt; cases hkt
  have hktd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hta := hP.tcb t0 ht0T
  have hb1 : L.mem s1 (tBlockA t0) = e := (hA1 _ (a_blk hta).1 ⟨t0, ht0T, (a_blk hta).2⟩).trans hbe
  have hx1 := hR1.at_tcb ht0T hktd
  have hcont := all_tail hO hP he σ0 q0 hR hky hq hQ.nodup ht0T hkt hblk hR1 hS1 hb1 hdq hrep hnx hlen hinc hfail
  step with obj.Tcb.state.spec as ⟨i, hi⟩
  by_cases hr : i = sched.TS_BLOCKED_ON_RECV
  · simp only [hr, ↓reduceIte]
    have h3 : tsCode xt.tcbState = 3 := by
      rw [← hx1.st, ← hi, hr]; unfold sched.TS_BLOCKED_ON_RECV; rfl
    obtain ⟨e', r', d, hst⟩ := tsCode_three h3
    have hr0 : r' = none := by
      have := hrep t0 (by simp) xt hkt; rw [hst] at this; exact this
    have h0 : L.mem s1 (tReplyA t0) = 0#u64 := by
      have := (hx1.recv e' r' d hst).1
      rw [hr0] at this
      unfold optRef at this
      by_contra hc; rw [if_neg hc] at this; cases this
    step with obj.Tcb.reply_obj.spec as ⟨i1, hi1⟩
    rw [hi1, h0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact hcont
  · simp only [hr, ↓reduceIte, bind_ok]
    exact hcont

/-- The loop's cursor at a nonempty queue: a TCB of `T`, not null, with fuel left. -/
theorem cursor_facts (hP : EPlaced T E R Bf) {m : U64 → U64} {q : tcbqueue.Queue} {t0 fuel : U64} {rest' : List U64}
    (hQ : QueueRel m T .Ep q (t0 :: rest')) (hlen : (t0 :: rest').length ≤ fuel.val) :
    t0 ∈ T ∧ t0 ≠ 0#u64 ∧ fuel > 0#u64 := by
  refine ⟨hQ.mem t0 (by simp), hQ.ne0 hP.tcb t0 (by simp), ?_⟩
  simp only [List.length_cons] at hlen
  show (0#u64 : U64).val < fuel.val; simp; omega

set_option maxHeartbeats 4000000 in
/-- **The loop of `cancel_all_ipc`** on `EpStateRel ∧ SR`. -/
theorem all_loop (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf)
    {e : U64} (he : e ∈ E) (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) (x0 : S × U64 × U64)
    (h0 : AInv st T E R Bf SR e σ0 q0 x0) :
    endpoint.cancel_all_ipc_loop st x0.1 e x0.2.1 x0.2.2 ⦃ s' => ¬ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 ∧
      ∃ σf, ((), σf) ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1 ∧ EpStateRel T E R Bf (L.mem s') σf ∧ SR s' σf ⦄ := by
  unfold endpoint.cancel_all_ipc_loop
  apply loop.spec_decr_nat (measure := fun x : S × U64 × U64 => x.2.2.val)
    (inv := AInv st T E R Bf SR e σ0 q0) _ _ x0 ?_ h0
  rintro ⟨s, t, fuel⟩ ⟨σ', y, rest, hR, hSR, hky, hq, ht, hlen, hrep, hinc, hfail⟩
  simp only at hR hSR hky hq ht hlen hrep hinc hfail ⊢
  have hEP := hR.at_ep he hky
  obtain ⟨xs, hQ, hxs, hB⟩ := hEP.queue
  have hxs' : xs = rest := by
    rw [hq] at hxs
    exact (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hxs).symm
  subst hxs'
  unfold endpoint.cancel_all_ipc_loop.body
  step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
  cases xs with
  | nil =>
    simp only [List.headD_nil] at ht
    subst ht
    simp only [hbn, decide_true, ↓reduceIte, WP.spec_ok]
    exact ⟨fun h => hfail h, σ', hinc _ rfl, hR, hSR⟩
  | cons t0 rest' =>
    simp only [List.headD_cons] at ht
    subst t
    obtain ⟨ht0T, ht00, hf0⟩ := cursor_facts hP hQ hlen
    simp only [hbn, ht00, decide_false, Bool.false_eq_true, ↓reduceIte, hf0]
    step as ⟨fuel1, hfuel1⟩
    have hseg := hQ.seg
    rw [show t0 :: rest' = [] ++ t0 :: rest' from rfl, Seg_mid] at hseg
    obtain ⟨-, -, hnext, -⟩ := hseg
    unfold tcbqueue.next_of
    step with tcbqueue.next.spec as ⟨nx, hnx⟩
    try simp only [bind_ok]
    obtain ⟨hbe, hc⟩ := hB t0 (by simp)
    obtain ⟨xt, hkt, hxt⟩ := hR.tcb t0 ht0T
    have hblk := blk_of_code (by rw [← hxt.st]; exact hc)
    refine WP.spec_mono (all_deq hO hP he σ0 q0 hR hSR hky hq hQ ht0T hkt hbe hblk hrep (by rw [hnx, hnext])
      (by rw [hfuel1]; simp only [List.length_cons] at hlen; scalar_tac) hinc hfail) ?_
    rintro r ⟨x', rfl, hI, hf⟩
    exact ⟨hI, by rw [hf, hfuel1]; scalar_tac⟩

set_option maxHeartbeats 4000000 in
/-- **`cancel_all_ipc` refines `cancel_all_ipc`** on `EpStateRel ∧ SR`, the spec not failing, for an endpoint none
of whose queued threads holds a reply object (`hrep`). -/
theorem cancel_all_rel (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf)
    (s : S) (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {e : U64} (he : e ∈ E)
    (hrep : ∀ y, σ.kheap (specPtr e) = some (.endpoint y) → ∀ t ∈ y.epQueue, ∀ x,
      σ.kheap t = some (.tcb x) → Fl4SpecA64.replyObject x.tcbState = none) :
    endpoint.cancel_all_ipc st s e ⦃ s' => ¬ (Fl4SpecA64.cancelAllIpc (Z := Unit) (specPtr e) σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.cancelAllIpc (Z := Unit) (specPtr e) σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ⦄ := by
  obtain ⟨y, hky, hEP⟩ := hR.ep e he
  unfold endpoint.cancel_all_ipc
  step with obj.Ep.state.spec as ⟨i, hi⟩
  rw [epState_eq] at hi
  by_cases hid : y = .idleEP
  · subst hid
    have h0 : i = obj.EP_IDLE := by rw [hi, hEP.1, ep_state_vals.1]
    have hsp : Fl4SpecA64.cancelAllIpc (Z := Unit) (specPtr e) σ = ({((), σ)}, False) := by
      unfold Fl4SpecA64.cancelAllIpc
      rw [nd_bind_one (getEndpoint_eq hky)]
      rfl
    simp only [h0, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR⟩
  have hsp : Fl4SpecA64.cancelAllIpc (Z := Unit) (specPtr e) σ =
      (Fl4Spec.NonDet.mapMx (rra e) y.epQueue >>= fun _ => Fl4SpecA64.rescheduleRequired) σ := by
    unfold Fl4SpecA64.cancelAllIpc
    rw [nd_bind_one (getEndpoint_eq hky)]
    cases y with
    | idleEP => exact absurd rfl hid
    | sendEP q => exact nd_pure_bind' _ _ _
    | recvEP q => exact nd_pure_bind' _ _ _
  have h0 : i ≠ obj.EP_IDLE := by
    rw [hi]
    cases y with
    | idleEP => exact absurd rfl hid
    | sendEP q => rw [hEP.1, ep_state_vals.1]; decide
    | recvEP q => rw [hEP.1, ep_state_vals.1]; decide
  simp only [h0, ↓reduceIte]
  obtain ⟨xs, hQ, hqx, -⟩ := hEP.queue
  step with endpoint.get_queue.spec as ⟨qq, hqq⟩
  have hfuel : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by simp [layout.WALK_FUEL, U64.rMax]
  have hI0 : AInv st T E R Bf SR e σ y.epQueue (s, qq.head, layout.WALK_FUEL) :=
    ⟨σ, y, xs, hR, hSR, hky, hqx, by rw [hqq, epQ_eq, hQ.head], by rw [hfuel]; exact len_le_max xs hQ.nodup (hQ.ne0 hP.tcb),
      fun t ht x hx => hrep y hky _ (by rw [hqx]; exact List.mem_map_of_mem ht) x hx,
      fun z hz => by rw [hqx]; exact hz, fun h => by rw [← hqx]; exact h⟩
  refine WP.spec_bind (all_loop hO hP he σ y.epQueue _ hI0) ?_
  rintro s1 ⟨hnf, σf, hmf, hRf, hSf⟩
  refine WP.spec_mono (hO.reschedule s1 σf hRf hSf) ?_
  rintro s2 ⟨hnr2, σr, hrs, hf2, hv2, hS2⟩
  refine ⟨?_, σr, ?_, hRf.frame hP hf2 hv2, hS2⟩
  · rw [hsp]
    exact fun h => hnr2 (Det.detAt_bind_fail
      ((Det.det_mapMx (fun a => Det.det_removeAndRestartEp a _) y.epQueue).at σ) hnf hmf h)
  rw [hsp]
  exact ⟨((), σf), hmf, hrs⟩

end Loop

end

end Fl4ProofsA64.P3.Endp
