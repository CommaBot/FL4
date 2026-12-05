/-
P3 (aarch64, A64-P3-IPC gen 4, ruling item 3): **`cancel_all_ipc` refines `Fl4SpecA64.cancelAllIpc`** (`Z = Unit`; an
endpoint's finalisation) over `EpStateRel` and the endpoint scheduler interface `SchedOpsEA`, the spec not failing
(x86 `P3/IpcCancelAllIpc`'s loop, on `EpStateRel ∧ SR` as gen 3's `cancel_badged_rel`). FL4's AArch64
`cancel_all_ipc` and its loop are the x86 text.

FL4 walks the endpoint's queue from its head; each step reads the successor, dequeues the thread (`ep_dequeue`), reads
its state word and, for a receiver, its reply word (unlinking a nonzero one), then restarts it
(`restart_thread_if_no_fault`, EpCancelA's `restart_rel`). The spec runs `remove_and_restart_ep_queued_thread` over the
queue (`mapM_x`), then `reschedule_required`.

* `rra_of` / `rra_eq` / `rra_reply` (the spec's step from the dequeued state: the reply unlink if any, then the
  restart), `AInv` (the loop invariant: the queue still to visit, each with `RepOKA`, the spec's outcomes from it among
  the whole's, and the whole failing only if the rest does, as gen 4's `BInv`), `all_tail` (the restart from the
  state the dequeue / unlink left, split at the `stsAct` state inside `restart_relO`), `unlink_ok` / `all_reply` (the
  receiver with a reply object), `all_deq` (one step), `all_loop`, **`cancel_all_rel`**.

(gen 6, ruling (a)) **Receivers holding a reply object.** FL4's `reply_unlink` (EpCancelIpcA's `reply_unlink_rel`)
against the spec's `reply_unlink_tcb`, then `restart_thread_if_no_fault` of the now `Inactive` thread: its
`Inactive → Restart` is `NoBlockE`'s branch 2 from `RelIfBound`, which `SchedOpsEA.rd` gives at the dequeued state
(the receiver still `BlockedOnReceive`, in `inClassR`) and `RelIfBound.keep` carries across the reply word and the
state word (`unlink_ok`; EpCancelA's `RestartOK`). `KeepO` (now also: replies not pointing to the restarted thread
keep their TCB) carries `RepOKA` of the threads still queued.

**Case hypothesis** `hrep` (gen 6: replaces gen 4's "no reply object"; not a named premise): every thread queued on
the endpoint has `RepOKA` (l4v `sym_refs` for `reply_tcb`, the same spec-level fact as `cancel_ipc_queued`'s). Other
hypotheses: `EPlaced`, `e ∈ E`, the interface. `blk_of_code`: a queued thread's state is blocked on an endpoint.
(gen 7, ruling item 3) `cancel_all_rel` takes `hon` (every queued thread on the current core, `SchedOpsEA.restartTail`'s
precondition); `AInv` carries it for the threads still to visit (`SchedOpsEA.coreKeep` across each step).
-/
import Fl4ProofsA64.P3.EpCancelIpcA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section Spec
open Fl4SpecA64 Classical

/-- One step of the spec's loop. -/
abbrev rra (e : U64) (t : ObjRef) : SMonad Unit Unit := removeAndRestartEpQueuedThread t (specPtr e)

/-- (gen 5) A queued thread's state (code 3 or 4) is blocked on an endpoint: in `inClass`, not runnable. -/
theorem blk_of_code {ts : ThreadState} (h : tsCode ts = 3 ∨ tsCode ts = 4) : inClass ts ∧ runnable ts = false := by
  rcases h with h | h
  · obtain ⟨e, r, d, rfl⟩ := tsCode_three h; exact ⟨Or.inr (Or.inr (Or.inr ⟨e, r, d, rfl⟩)), rfl⟩
  · obtain ⟨e, d, rfl⟩ := tsCode_four h; exact ⟨Or.inr (Or.inr (Or.inl ⟨e, d, rfl⟩)), rfl⟩

/-- The spec's step from the dequeued state: the reply unlink (if any), then the restart. -/
theorem rra_of {σ' σd σ4 : State Unit} {t e : ObjRef} {xt : Tcb} {ro : Option ObjRef}
    (hdq : tcbEpDequeue (Z := Unit) t e σ' = ({((), σd)}, False)) (hktd : σd.kheap t = some (.tcb xt))
    (hro : (if isBlockedOnReceive xt.tcbState then replyObject xt.tcbState else none) = ro)
    (hun : Fl4Spec.NonDet.maybeM (replyUnlinkTcb (Z := Unit) t) ro σd = ({((), σ4)}, False)) :
    removeAndRestartEpQueuedThread (Z := Unit) t e σ' = restartThreadIfNoFault t σ4 := by
  unfold removeAndRestartEpQueuedThread
  rw [nd_bind_one hdq]
  try dsimp only
  rw [nd_bind_one (getThreadState_eq hktd)]
  try dsimp only
  rw [nd_pure_bind']
  try dsimp only
  rw [hro]
  exact nd_bind_one hun _

/-- **The spec's step on a thread with no reply object**: the restart from the dequeued state. -/
theorem rra_eq {σ' σd : State Unit} {t e : ObjRef} {xt : Tcb}
    (hdq : tcbEpDequeue (Z := Unit) t e σ' = ({((), σd)}, False)) (hktd : σd.kheap t = some (.tcb xt))
    (hrep : replyObject xt.tcbState = none) :
    removeAndRestartEpQueuedThread (Z := Unit) t e σ' = restartThreadIfNoFault t σd :=
  rra_of hdq hktd (by split; exact hrep; rfl) rfl

/-- (gen 6) **The spec's step on a receiver with a reply object** (`reply_unlink_tcb`, then the restart). -/
theorem rra_reply {σ' σd σ4 : State Unit} {t e r : ObjRef} {xt : Tcb}
    (hdq : tcbEpDequeue (Z := Unit) t e σ' = ({((), σd)}, False)) (hktd : σd.kheap t = some (.tcb xt))
    {ep : ObjRef} {d : ReceiverPayload} (hst : xt.tcbState = .blockedOnReceive ep (some r) d)
    (hun : replyUnlinkTcb (Z := Unit) t r σd = ({((), σ4)}, False)) :
    removeAndRestartEpQueuedThread (Z := Unit) t e σ' = restartThreadIfNoFault t σ4 :=
  rra_of (ro := some r) hdq hktd (by rw [if_pos ⟨ep, some r, d, hst⟩, hst]; try rfl)
    (show Fl4Spec.NonDet.maybeM (replyUnlinkTcb (Z := Unit) t) (some r) σd = _ from hun)

/-- (gen 6) Unlinking the reply that points to `t` keeps the other TCBs and replies. -/
theorem KeepO.updR {σ : State Unit} {q : ObjRef} {xr : Reply} (hq : σ.kheap q = some (.reply xr)) {t : ObjRef}
    (hb : xr.replyTcb = some t) (o : Reply) : KeepO σ (updK σ q (.reply o)) t := by
  refine ⟨fun p x _ hx => ⟨x, ?_, rfl⟩, fun p x hx hn => ⟨x, ?_, rfl⟩⟩
  · have hpq : p ≠ q := fun e => by rw [e, hq] at hx; cases hx
    rw [updK_kheap, Function.update_of_ne hpq, hx]
  · have hpq : p ≠ q := fun e => by
      rw [e, hq] at hx; injection hx with hx; injection hx with hx; exact hn (hx ▸ hb)
    rw [updK_kheap, Function.update_of_ne hpq, hx]

end Spec

section Loop
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {SR : S → Fl4SpecA64.State Unit → Prop}

variable (st T E R Bf SR) in
/-- The loop's invariant: the queue still to visit `rest`, FL4's cursor at its head, (gen 6) each of them with
`RepOKA`, the spec's outcomes from it among the whole loop's, the whole failing only if the rest does; (gen 7) the
threads still to visit on the current core. -/
def AInv (e : U64) (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) (x : S × U64 × U64) : Prop :=
  ∃ σ' y, ∃ rest : List U64, EpStateRel T E R Bf (L.mem x.1) σ' ∧ SR x.1 σ' ∧
    σ'.kheap (specPtr e) = some (.endpoint y) ∧ y.epQueue = rest.map specPtr ∧ x.2.1 = rest.headD 0#u64 ∧
    rest.length ≤ x.2.2.val ∧ (∀ t ∈ rest, RepOKA σ' (specPtr t)) ∧
    (∀ t ∈ rest, t ∈ T → L.mem x.1 (affA t) = L.cpu x.1) ∧
    (∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) (rest.map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1) ∧
    ((Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 → (Fl4Spec.NonDet.mapMx (rra e) (rest.map specPtr) σ').2)

/-- The restart of the dequeued head from the state `σr` the dequeue (and the reply unlink) left, re-establishing the
invariant (a separate declaration, see `restart_spine`; gen 6: from any such `σr` with `RestartOK`). -/
theorem all_tail (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {e : U64} (he : e ∈ E)
    (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) {s s1 : S} {σ' σr : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Endpoint} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (t0 :: rest').map specPtr) (hnd : (t0 :: rest').Nodup) (ht0T : t0 ∈ T)
    (hRr : EpStateRel T E R Bf (L.mem s1) σr) (hSr : SR s1 σr) {xr : Fl4SpecA64.Tcb}
    (hktr : σr.kheap (specPtr t0) = some (.tcb xr)) (hok : RestartOK σr (specPtr t0) xr)
    (hqr : ∀ e' ∈ E, ∀ z, σr.kheap (specPtr e') = some (.endpoint z) → specPtr t0 ∉ z.epQueue)
    (hkyr : σr.kheap (specPtr e) = some (.endpoint (epDeq y (specPtr t0)))) (hkTr : KeepO σ' σr (specPtr t0))
    (hrr : Fl4SpecA64.removeAndRestartEpQueuedThread (Z := Unit) (specPtr t0) (specPtr e) σ' =
      Fl4SpecA64.restartThreadIfNoFault (specPtr t0) σr)
    (hrep : ∀ t ∈ t0 :: rest', RepOKA σ' (specPtr t))
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s1 (affA t) = L.cpu s1)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').2) :
    (do
      let s3 ← endpoint.restart_thread_if_no_fault st s1 t0
      ok (ControlFlow.cont (s3, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        AInv st T E R Bf SR e σ0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hrq : (epDeq y (specPtr t0)).epQueue = rest'.map specPtr := by
    rw [epDeq_queue, hq, removeAll_map hnd, List.erase_cons_head]
  refine WP.spec_bind (restart_relO hO hP s1 σr hRr hSr ht0T hktr hqr hok (hon t0 List.mem_cons_self ht0T)) ?_
  rintro s2 ⟨hnf, σ'', hres, hR2, hS2, hkeep, hkT⟩
  rw [WP.spec_ok]
  refine ⟨_, rfl, ⟨σ'', epDeq y (specPtr t0), rest', hR2, hS2, hkeep _ _ hkyr, hrq, hnx, hlen, ?_,
    fun t ht hT => (hO.coreKeep _ _ _ _ hSr hS2).onCore hT (hon t (List.mem_cons_of_mem _ ht) hT),
    fun z hz => hinc z (mapMx_cons_mem (g := rra e) (l := rest'.map specPtr)
      (by simp only [rra]; rw [hrr]; exact hres) z hz),
    fun hw => Det.detAt_bind_fail ((Det.det_removeAndRestartEp _ _).at σ')
      (by rw [hrr]; exact hnf)
      (by rw [hrr]; exact hres) (hfail hw)⟩, rfl⟩
  intro t ht
  have htt : t ≠ t0 := fun e' => (List.nodup_cons.1 hnd).1 (e' ▸ ht)
  have htT : t ∈ T := (hR.at_ep he hky).blocked (by rw [hq]; exact List.mem_map_of_mem (List.mem_cons_of_mem _ ht)) |>.1
  obtain ⟨z, hz, -⟩ := hR.tcb t htT
  exact (hrep t (List.mem_cons_of_mem _ ht)).of_keepO (hkTr.trans hkT) (fun h => htt (specPtr_inj h)) hz

/-- (gen 6, ruling (a)) After `reply_unlink_tcb` the receiver (now `Inactive`) still has `RelIfBound` (the SCs, its
SC pointer, the release queue and the time are unchanged), so its restart has `RestartOK`. -/
theorem unlink_ok {σd : Fl4SpecA64.State Unit} {t i : U64} {xt : Fl4SpecA64.Tcb} {xr : Fl4SpecA64.Reply}
    (hktd : σd.kheap (specPtr t) = some (.tcb xt)) (hrel : RelIfBound σd (specPtr t)) :
    RestartOK (stsAct (updK (updK σd (specPtr i) (.reply { xr with replyTcb := none })) (specPtr t)
      (.tcb { xt with tcbState := .inactive })) (specPtr t)) (specPtr t) { xt with tcbState := .inactive } := by
  refine ⟨rfl, (fun h => by cases h), fun _ => Or.inr ?_⟩
  refine RelIfBound.keep hrel (by rw [stsAct_releaseQueue]; rfl) (by rw [stsAct_curTime]; rfl) (fun x' hx' => ?_)
    (fun q y' n hq' => ?_)
  · rw [stsAct_kheap, updK_kheap, Function.update_self] at hx'
    injection hx' with hx'; injection hx' with hx'; subst hx'; exact ⟨xt, hktd, rfl⟩
  · rw [stsAct_kheap, updK_kheap, updK_kheap, Function.update_apply, Function.update_apply] at hq'
    split_ifs at hq' <;> first | exact hq' | cases hq'

/-- (gen 6, ruling (a)) **The restart of a receiver after `reply_unlink`**, from the `stsAct` state the unlink leaves
(a separate declaration): `SchedOpsEA.rd` before the unlink (the receiver in `inClassR`) gives `RelIfBound`, carried
across the reply word and the state word (`RelIfBound.keep`), so `Inactive → Restart` is `NoBlockE`'s branch 2. -/
theorem all_reply (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {e : U64} (he : e ∈ E)
    (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) {s s3 : S} {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Endpoint} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (t0 :: rest').map specPtr) (hnd : (t0 :: rest').Nodup) (ht0T : t0 ∈ T)
    {xt : Fl4SpecA64.Tcb} (hkt : σ'.kheap (specPtr t0) = some (.tcb xt)) {ep : Fl4SpecA64.ObjRef}
    {d : Fl4SpecA64.ReceiverPayload} {i : U64} (hst : xt.tcbState = .blockedOnReceive ep (some (specPtr i)) d)
    {xr : Fl4SpecA64.Reply} (hkr : σ'.kheap (specPtr i) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t0))
    (hdq : Fl4SpecA64.tcbEpDequeue (Z := Unit) (specPtr t0) (specPtr e) σ' =
      ({((), updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0))))}, False))
    (hrel : RelIfBound (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) (specPtr t0))
    (hq1 : ∀ e' ∈ E, ∀ z, (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr e') =
      some (.endpoint z) → specPtr t0 ∉ z.epQueue)
    (hR3 : EpStateRel T E R Bf (L.mem s3) (stsAct (updK (updK (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0))))
      (specPtr i) (.reply { xr with replyTcb := none })) (specPtr t0) (.tcb { xt with tcbState := .inactive })) (specPtr t0)))
    (hS3 : SR s3 (stsAct (updK (updK (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0))))
      (specPtr i) (.reply { xr with replyTcb := none })) (specPtr t0) (.tcb { xt with tcbState := .inactive })) (specPtr t0)))
    (hrep : ∀ t ∈ t0 :: rest', RepOKA σ' (specPtr t))
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s3 (affA t) = L.cpu s3)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').2) :
    (do
      let s4 ← endpoint.restart_thread_if_no_fault st s3 t0
      ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        AInv st T E R Bf SR e σ0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hte : specPtr t0 ≠ specPtr e := by intro h; rw [h, hky] at hkt; cases hkt
  have hie : specPtr i ≠ specPtr e := by intro h; rw [h, hky] at hkr; cases hkr
  have hit : specPtr i ≠ specPtr t0 := by intro h; rw [h, hkt] at hkr; cases hkr
  have hktd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hkrd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr i) = some (.reply xr) := by
    rw [updK_kheap, Function.update_of_ne hie, hkr]
  have hk3 : (updK (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) (specPtr i)
      (.reply { xr with replyTcb := none })).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hit.symm, hktd]
  obtain ⟨hk4, hq4, hkeep4, hkT4⟩ := sts_facts hk3 (notq_updR (E := E) hq1 i { xr with replyTcb := none }) .inactive
  exact all_tail hO hP he σ0 q0 hR hky hq hnd ht0T hR3 hS3 hk4 (unlink_ok (i := i) (xr := xr) hktd hrel) hq4
    (hkeep4 _ _ (by rw [updK_kheap, Function.update_of_ne hie.symm, updK_kheap, Function.update_self]))
    (((KeepO.updE hky _ _).trans (KeepO.updR hkrd hback _)).trans hkT4)
    (rra_reply hdq hktd hst (replyUnlinkTcb_eq hkrd hback hktd hst)) hrep hnx hlen hon hinc hfail

/-- **One dequeue-and-restart step of the loop** (FL4's step after the successor read; gen 6: a receiver holding a
reply object too, `RepOKA`). -/
theorem all_deq (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {e : U64} (he : e ∈ E)
    (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) {s : S} {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Endpoint} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hSR : SR s σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (t0 :: rest').map specPtr)
    (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) (t0 :: rest')) (ht0T : t0 ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ'.kheap (specPtr t0) = some (.tcb xt)) (hbe : L.mem s (tBlockA t0) = e)
    (hc : tsCode xt.tcbState = 3 ∨ tsCode xt.tcbState = 4)
    (hrep : ∀ t ∈ t0 :: rest', RepOKA σ' (specPtr t))
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s (affA t) = L.cpu s)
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
  have hkyd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr e) =
      some (.endpoint (epDeq y (specPtr t0))) := by rw [updK_kheap, Function.update_self]
  have hta := hP.tcb t0 ht0T
  have hb1 : L.mem s1 (tBlockA t0) = e := (hA1 _ (a_blk hta).1 ⟨t0, ht0T, (a_blk hta).2⟩).trans hbe
  have hx1 := hR1.at_tcb ht0T hktd
  have hq1 := dequeued_not_queued hR1 he hb1 hkyd (epDeq_not_mem hq hQ.nodup t0)
  have hblk := blk_of_code hc
  have hcont := fun (hro : Fl4SpecA64.replyObject xt.tcbState = none) =>
    all_tail hO hP he σ0 q0 hR hky hq hQ.nodup ht0T hR1 hS1 hktd (RestartOK.of_blk hblk) hq1 hkyd
      (KeepO.updE hky _ _) (rra_eq hdq hktd hro) hrep hnx hlen
      (fun t ht hT => (hO.coreKeep _ _ _ _ hSR hS1).onCore hT (hon t ht hT)) hinc hfail
  step with obj.Tcb.state.spec as ⟨i, hi⟩
  by_cases hr : i = sched.TS_BLOCKED_ON_RECV
  · simp only [hr, ↓reduceIte]
    have h3 : tsCode xt.tcbState = 3 := by
      rw [← hx1.st, ← hi, hr]; unfold sched.TS_BLOCKED_ON_RECV; rfl
    obtain ⟨e', r', d, hst⟩ := tsCode_three h3
    have hrec := hx1.recv e' r' d hst
    step with obj.Tcb.reply_obj.spec as ⟨i1, hi1⟩
    have hi1' : i1 = L.mem s1 (tReplyA t0) := hi1
    by_cases hi0 : i1 = 0#u64
    · have hro : r' = none := by rw [← hrec.1, ← hi1', hi0, optRef_zero]
      simp only [hi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact hcont (by rw [hst, hro]; rfl)
    · have hro : r' = some (specPtr i1) := by rw [← hrec.1, ← hi1', optRef_ne hi0]
      subst hro
      have hiR : i1 ∈ R := by rw [hi1']; exact hrec.2 (by simp)
      obtain ⟨xr, hkr, hback⟩ := hrep t0 (by simp) xt hkt _ _ d hst
      have hie : specPtr i1 ≠ specPtr e := by intro h; rw [h, hky] at hkr; cases hkr
      have hkr1 : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr i1) = some (.reply xr) := by
        rw [updK_kheap, Function.update_of_ne hie, hkr]
      have hrel := hO.rd _ _ _ _ hS1 hktd (Or.inr (Or.inr (Or.inr ⟨_, _, _, hst⟩)))
      have hnz : (i1 != 0#u64) = true := by simpa using hi0
      simp only [hnz, ↓reduceIte]
      refine WP.spec_bind (reply_unlink_rel hO hP hS1 hR1 (WritesIn.refl _ _) (EpStep.refl _) ht0T hktd hktd
        (OnlyT.refl _ _) ⟨hblk.2, hblk.1.ne_idle hblk.2⟩ hq1 hiR hkr1) ?_
      rintro s3 ⟨hR3, hS3⟩
      exact all_reply hO hP he σ0 q0 hR hky hq hQ.nodup ht0T hkt hst hkr hback hdq hrel hq1 hR3 hS3 hrep hnx hlen
        (fun t ht hT => (hO.coreKeep _ _ _ _ hSR hS3).onCore hT (hon t ht hT)) hinc hfail
  · simp only [hr, ↓reduceIte, bind_ok]
    refine hcont ?_
    rcases hc with h3 | h4
    · exact absurd (UScalar.eq_of_val_eq (by rw [hi, hx1.st, h3]; unfold sched.TS_BLOCKED_ON_RECV; rfl)) hr
    · obtain ⟨e', d, hst⟩ := tsCode_four h4; rw [hst]; rfl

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
  rintro ⟨s, t, fuel⟩ ⟨σ', y, rest, hR, hSR, hky, hq, ht, hlen, hrep, hon, hinc, hfail⟩
  simp only at hR hSR hky hq ht hlen hrep hon hinc hfail ⊢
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
    refine WP.spec_mono (all_deq hO hP he σ0 q0 hR hSR hky hq hQ ht0T hkt hbe (by rw [← hxt.st]; exact hc) hrep (by rw [hnx, hnext])
      (by rw [hfuel1]; simp only [List.length_cons] at hlen; scalar_tac) hon hinc hfail) ?_
    rintro r ⟨x', rfl, hI, hf⟩
    exact ⟨hI, by rw [hf, hfuel1]; scalar_tac⟩

set_option maxHeartbeats 4000000 in
/-- **`cancel_all_ipc` refines `cancel_all_ipc`** on `EpStateRel ∧ SR`, the spec not failing, for an endpoint each of
whose queued threads has `RepOKA` (`hrep`; gen 6: receivers holding a reply object included). -/
theorem cancel_all_rel (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf)
    (s : S) (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {e : U64} (he : e ∈ E)
    (hrep : ∀ y, σ.kheap (specPtr e) = some (.endpoint y) → ∀ t ∈ y.epQueue, RepOKA σ t)
    (hon : ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue →
      L.mem s (affA t) = L.cpu s) :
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
      fun t ht => hrep y hky _ (by rw [hqx]; exact List.mem_map_of_mem ht),
      fun t ht hT => hon y hky t hT (by rw [hqx]; exact List.mem_map_of_mem ht),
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
