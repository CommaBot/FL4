/-
P3 (aarch64, A64-P3-IPC gen 5, ruling item 4): **`cancel_ipc` of a thread queued on an endpoint refines
`Fl4SpecA64.cancelIpc`** (`Z = Unit`) over `EpStateRel` and the endpoint scheduler interface `SchedOpsEA` (x86
`P3/IpcCancel`'s `cancel_ipc_recvI`, extended to the send arm). FL4's AArch64 `cancel_ipc` (ipc.rs) is the x86 text.

FL4 clears the fault word (`clear_fault`), reads the state word, and for a thread blocked on a send / receive reads
its block object, dequeues it (`ep_dequeue`), for a receiver with a reply object unlinks it (`reply_unlink`: the
reply's TCB word, then `set_thread_state Inactive`), then sets it `Inactive` (`set_thread_state`). The spec
(IpcCancel_A `cancel_ipc`) clears `tcb_fault`, then runs `blocked_cancel_ipc` (`tcb_ep_dequeue`, `reply_unlink_tcb`,
`set_thread_state Inactive`).

**One `stable` step (ruling Q4b).** The fault clear, the dequeue (and the reply's TCB word) and the state word are
all written before the first `schedule_tcb`: `SchedOpsEA.stable` is applied once, from the state before the fault
clear to the state after the state word (`set_thread_state_from`), with `NoBlockE`'s branch 3 (`BlockedOnSend` /
`BlockedOnReceive` → `Inactive`; the fault clear of a sender alone is never presented to `stable`). A receiver with a
reply object is set `Inactive` a second time (blocked_cancel_ipc's own `set_thread_state`): branch 1.

* spec: **`RepOKA`** (ruling Q3, x86 `SpecFinOutEp.RepOK`: a receiver's reply object points back to it),
  `replyUnlinkTcb_eq`, `cancelIpc_blocked`, `bci_none`, `bci_reply`, `epDeq_not_mem`;
* FL4: `TcbRelE.with_fault`, `clear_fault_rel` (the fault word, in `EWrite` since gen 5), `OnlyT` (the step changes
  no other TCB, for `NoBlockE.only`), `final_inactive`, `reply_second` / `reply_arm` (split at the `stsAct` state
  `reply_unlink` leaves), `cancel_arm`, **`cancel_ipc_queued`**: for `t ∈ T` queued on `e ∈ E` (the case /
  placement hypotheses `he`, `hkz`, `hq`, as `ep_dequeue_rel`'s) and `RepOKA σ t`,
  `ipc.cancel_ipc st ar s a t ⦃ r => r.2 = a ∧ ∃ σ', cancelIpc (specPtr t) σ = {((), σ')} ∧ EpStateRel … ∧ SR … ⦄`.

(gen 6) `reply_unlink_rel` (`reply_unlink` alone, factored out of `reply_arm`; `P3/EpCancelAllA` uses it, and now
imports this module: `epDeq_queue`, `tsCode_three` moved here), `notq_updR`, `RepOKA.of_keepO`.

Not covered (gen 5): the `BlockedOnNotification` arm (`cancel_signal`, on `NtfnStateRel`; its fault clear is
outside `NWrite` / `NtfnStep`, `SchedHypsA.stable` cannot take it) and the `BlockedOnReply` arm (`reply_remove_tcb`,
the SC reply stack); and the threads in no IPC state (only the fault clear). No named premise.
-/
import Fl4ProofsA64.P3.EpCancelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section Spec
open Fl4SpecA64

/-- (gen 6: moved here from `P3/EpCancelAllA`, which now imports this module.) -/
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

/-- (ruling Q3) **A receiver's reply object points back to it** (l4v `sym_refs` for `reply_tcb`; x86
`SpecFinOutEp.RepOK`): a spec-level fact of the thread `t`. -/
def RepOKA (σ : State Unit) (t : ObjRef) : Prop :=
  ∀ x, σ.kheap t = some (.tcb x) → ∀ ep r d, x.tcbState = .blockedOnReceive ep (some r) d →
    ∃ xr, σ.kheap r = some (.reply xr) ∧ xr.replyTcb = some t

/-- `reply_unlink_tcb t r` of a receiver whose reply points back to it. -/
theorem replyUnlinkTcb_eq {σ : State Unit} {t r : ObjRef} {xr : Reply} {x : Tcb}
    (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t) (hkt : σ.kheap t = some (.tcb x))
    {ep : ObjRef} {d : ReceiverPayload} (hst : x.tcbState = .blockedOnReceive ep (some r) d) :
    replyUnlinkTcb (Z := Unit) t r σ = ({((), stsAct (updK (updK σ r (.reply { xr with replyTcb := none })) t
      (.tcb { x with tcbState := .inactive })) t)}, False) := by
  have hrt : r ≠ t := by intro h; rw [h, hkt] at hkr; cases hkr
  have hkt' : (updK σ r (.reply { xr with replyTcb := none })).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hrt.symm, hkt]
  unfold replyUnlinkTcb
  rw [nd_bind_one (getReply_eq hkr), nd_bind_one (assert_true hback σ), nd_bind_one (getThreadState_eq hkt),
    nd_bind_one (assert_true (Or.inr ⟨ep, d, hst⟩) σ), nd_bind_one (setReplyTcb_eq none hkr)]
  exact setThreadState_eq .inactive hkt'

/-- `cancel_ipc` of a thread blocked on a send or a receive: the fault clear, then `blocked_cancel_ipc`. -/
theorem cancelIpc_blocked {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (ro : Option ObjRef)
    (hcase : (∃ e d, x.tcbState = .blockedOnSend e d ∧ ro = none) ∨ (∃ e d, x.tcbState = .blockedOnReceive e ro d))
    (h : blockedCancelIpc (Z := Unit) x.tcbState t ro (updK σ t (.tcb { x with tcbFault := none })) =
      ({((), σ')}, False)) :
    cancelIpc (Z := Unit) t σ = ({((), σ')}, False) := by
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)]
  rcases hcase with ⟨e, d, hs, rfl⟩ | ⟨e, d, hs⟩ <;> rw [hs] at h ⊢ <;> exact h

/-- `blocked_cancel_ipc` without a reply object. -/
theorem bci_none {σ1 σ2 : State Unit} {t e : ObjRef} {ts : ThreadState} {x1 : Tcb} (hb : epBlocked ts = some e)
    (hdq : tcbEpDequeue (Z := Unit) t e σ1 = ({((), σ2)}, False)) (hk2 : σ2.kheap t = some (.tcb x1)) :
    blockedCancelIpc (Z := Unit) ts t none σ1 =
      ({((), stsAct (updK σ2 t (.tcb { x1 with tcbState := .inactive })) t)}, False) := by
  unfold blockedCancelIpc getBlockingObject
  rw [nd_bind_one (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (epBlocked ts) σ1 = ({(e, σ1)}, False) by rw [hb]; rfl),
    nd_bind_one hdq]
  try dsimp only
  first
    | exact setThreadState_eq _ hk2
    | (rw [nd_pure_bind']; exact setThreadState_eq _ hk2)

/-- `blocked_cancel_ipc` with a reply object. -/
theorem bci_reply {σ1 σ2 σ4 : State Unit} {t e r : ObjRef} {ts : ThreadState} {x4 : Tcb}
    (hb : epBlocked ts = some e) (hdq : tcbEpDequeue (Z := Unit) t e σ1 = ({((), σ2)}, False))
    (hun : replyUnlinkTcb (Z := Unit) t r σ2 = ({((), σ4)}, False)) (hk4 : σ4.kheap t = some (.tcb x4)) :
    blockedCancelIpc (Z := Unit) ts t (some r) σ1 =
      ({((), stsAct (updK σ4 t (.tcb { x4 with tcbState := .inactive })) t)}, False) := by
  unfold blockedCancelIpc getBlockingObject
  rw [nd_bind_one (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (epBlocked ts) σ1 = ({(e, σ1)}, False) by rw [hb]; rfl),
    nd_bind_one hdq]
  try dsimp only
  rw [nd_bind_one hun]
  exact setThreadState_eq _ hk4

/-- The dequeued thread is not in the endpoint's queue after. -/
theorem epDeq_not_mem {z : Endpoint} {xs : List U64} (hq : z.epQueue = xs.map specPtr) (hnd : xs.Nodup) (t : U64) :
    specPtr t ∉ (epDeq z (specPtr t)).epQueue := by
  rw [epDeq_queue, hq, removeAll_map hnd, List.mem_map]
  rintro ⟨y, hy, ey⟩
  have : y = t := specPtr_inj ey
  subst this
  exact hnd.not_mem_erase hy

/-- (gen 5) The step changes no TCB but the one at `p`. -/
def OnlyT (σ σ' : State Unit) (p : ObjRef) : Prop :=
  ∀ q, q ≠ p → ∀ x' y', σ.kheap q = some (.tcb x') → σ'.kheap q = some (.tcb y') → y' = x'

theorem OnlyT.refl (σ : State Unit) (p : ObjRef) : OnlyT σ σ p := fun q _ x' y' h1 h2 => by
  rw [h1] at h2; injection h2 with h2; injection h2 with h2; exact h2.symm

theorem OnlyT.updO {σ σ' : State Unit} {p : ObjRef} (h : OnlyT σ σ' p) (q : ObjRef) {o : KernelObject}
    (ho : ∀ x, o ≠ .tcb x) : OnlyT σ (updK σ' q o) p := by
  intro q' hq' x' y' h1 h2
  by_cases e : q' = q
  · subst e; rw [updK_kheap, Function.update_self] at h2; injection h2 with h2; exact absurd h2 (ho y')
  · rw [updK_kheap, Function.update_of_ne e] at h2; exact h q' hq' x' y' h1 h2

theorem OnlyT.updP {σ σ' : State Unit} {p : ObjRef} (h : OnlyT σ σ' p) (y : Tcb) : OnlyT σ (updK σ' p (.tcb y)) p := by
  intro q' hq' x' y' h1 h2
  rw [updK_kheap, Function.update_of_ne hq'] at h2; exact h q' hq' x' y' h1 h2

/-- (gen 6) `RepOKA` of a thread `p ≠ t` across a step that keeps the other TCBs' states and the replies not
pointing to `t` (`KeepO`). -/
theorem RepOKA.of_keepO {σ σ' : State Unit} {p t : ObjRef} (h : RepOKA σ p) (hk : KeepO σ σ' t) (hpt : p ≠ t)
    {x : Tcb} (hx : σ.kheap p = some (.tcb x)) : RepOKA σ' p := by
  intro x' hx' ep r d hs
  obtain ⟨y, hy, e⟩ := hk.1 p x hpt hx
  rw [hx'] at hy; injection hy with hy; injection hy with hy; subst hy
  obtain ⟨xr, hkr, hb⟩ := h x hx ep r d (e.symm.trans hs)
  obtain ⟨yr, hyr, e2⟩ := hk.2 r xr hkr (by rw [hb]; exact fun h' => hpt (Option.some.inj h'))
  exact ⟨yr, hyr, e2.trans hb⟩

end Spec

section
variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- A related TCB with its fault cleared, from memory that agrees on all of its fields but the fault-type word, which
is 0. -/
theorem TcbRelE.with_fault {m m' : U64 → U64} {t : U64} {x : Fl4SpecA64.Tcb} (ht : TcbAddr t)
    (h : TcbRelE R m t x) (h0 : m' (tFaultA t) = 0#u64)
    (hA : Agree m m' (fun b => TF t b ∧ b.val ≠ (tFaultA t).val)) :
    TcbRelE R m' t { x with tcbFault := none } := by
  have g : ∀ {b}, Aligned b ∧ TF t b → b.val ≠ (tFaultA t).val → m' b = m b := fun hb hne => hA _ hb.1 ⟨hb.2, hne⟩
  have v := val_fault ht
  refine ⟨?_, fun e he => ?_, fun e d he => ?_, fun e r d he => ?_, fun r he => ?_, fun r => ?_, ?_,
    ⟨fun _ => rfl, fun _ => h0⟩, ⟨fun e => (by rw [h0] at e; cases e), fun ⟨b, e⟩ => (by cases e)⟩, ?_, ?_⟩
  · rw [g (a_st ht) (by rw [val_st ht, v]; omega)]; exact h.st
  · rw [g (a_blk ht) (by rw [val_blk ht, v]; omega)]; exact h.blk e he
  · rw [g (a_badge ht) (by rw [val_badge ht, v]; omega), g (a_flags ht) (by rw [val_flags ht, v]; omega)]
    exact h.send e d he
  · rw [g (a_reply ht) (by rw [val_reply ht, v]; omega)]; exact h.recv e r d he
  · rw [g (a_reply ht) (by rw [val_reply ht, v]; omega)]; exact h.reply r he
  · rw [g (a_reg ht r) (by rw [regA_val ht (regIdxA_lt r), v]; have := regIdxA_lt r; omega)]; exact h.regs r
  · rw [g (a_prio ht) (by rw [val_prio ht, v]; omega)]; exact h.prio
  · rw [g (a_bound ht) (by rw [val_bound ht, v]; omega)]; exact h.bound
  · show m' (tFaultA t) = 0#u64
    exact h0

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {SR : S → Fl4SpecA64.State Unit → Prop}

/-- **`clear_fault`** (the fault-type word, in `EWrite` since gen 5): related to the spec's TCB with no fault. -/
theorem clear_fault_rel (hP : EPlaced T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    EpStateRel T E R Bf (L.mem (L.wr s (tFaultA t) 0#u64)) (updK σ (specPtr t) (.tcb { x with tcbFault := none })) ∧
      WritesIn st s (L.wr s (tFaultA t) 0#u64) (EWrite T E R Bf) ∧
      EpStep σ (updK σ (specPtr t) (.tcb { x with tcbFault := none })) ∧
      Agree (L.mem s) (L.mem (L.wr s (tFaultA t) 0#u64)) (fun b => b.val ≠ (tFaultA t).val) := by
  have hta := hP.tcb t ht
  have hx := hR.at_tcb ht hk
  have ha := a_fault hta
  have hag := agree_wr (L := L) (s := s) (v := 0#u64) ha.1
  have vf := val_fault hta
  refine ⟨hR.upd_tcb hP ht _ (hag.mono fun b hb => tf_ne_of hb.2 ha.2)
    (Or.inr ⟨hag _ (a_st hta).1 (by dsimp only; rw [val_st hta, vf]; omega), hag _ (a_blk hta).1 (by dsimp only; rw [val_blk hta, vf]; omega)⟩)
    (hx.with_fault hta (rd_wr_eq ha.1) (hag.mono fun b hb => hb.2)), ?_, EpStep.tcbF hk x.tcbState x.tcbArch none, hag⟩
  refine (writesIn_wr ha.1).mono fun b hb => ?_
  subst hb
  refine Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ⟨ha.2.1, ?_⟩⟩))
  rw [vf]; unfold TWOffN; omega

/-- **The final `set_thread_state t Inactive`** after endpoint writes from `(s0, σ0)` that changed no other TCB, of a
thread that was blocked (not runnable, not idle) at `σ0`: one `stable` step (`NoBlockE` branch 3). -/
theorem final_inactive (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hW0 : WritesIn st s0 s (EWrite T E R Bf)) (hS0 : EpStep σ0 σ)
    {t : U64} (ht : t ∈ T) {x0 x : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr t) = some (.tcb x0))
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (hO0 : OnlyT σ0 σ (specPtr t))
    (hblk : Fl4SpecA64.runnable x0.tcbState = false ∧ x0.tcbState ≠ .idleThreadState)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    sched.set_thread_state st s t sched.TS_INACTIVE ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ⦄ :=
  set_thread_state_from hO hP hSR0 s σ hR hW0 hS0 ht hk hq .inactive (by decide) sched.TS_INACTIVE
    (by unfold sched.TS_INACTIVE; rfl)
    (NoBlockE.only hk0 (by rw [updK_kheap, Function.update_self]) (hO0.updP _) (Or.inr (Or.inr ⟨rfl, hblk⟩)))

/-- The receive arm's second `set_thread_state t Inactive` (blocked_cancel_ipc's own), from the state `reply_unlink`
leaves (a separate declaration at that `stsAct` state). -/
theorem reply_second (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (a : A) {s4 : S}
    {σ3 : Fl4SpecA64.State Unit} {t : U64} (ht : t ∈ T) {x3 : Fl4SpecA64.Tcb}
    (hk3 : σ3.kheap (specPtr t) = some (.tcb x3))
    (hq3 : ∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hR4 : EpStateRel T E R Bf (L.mem s4) (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive }))
      (specPtr t)))
    (hS4 : SR s4 (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive })) (specPtr t))) :
    (do
      let s5 ← sched.set_thread_state st s4 t sched.TS_INACTIVE
      ok (s5, a)) ⦃ r => r.2 = a ∧ EpStateRel T E R Bf (L.mem r.1)
        (stsAct (updK (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive })) (specPtr t)) (specPtr t)
          (.tcb { { x3 with tcbState := .inactive } with tcbState := .inactive })) (specPtr t)) ∧
      SR r.1 (stsAct (updK (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive })) (specPtr t)) (specPtr t)
          (.tcb { { x3 with tcbState := .inactive } with tcbState := .inactive })) (specPtr t)) ⦄ := by
  obtain ⟨hk4, hq4, -, -⟩ := sts_facts hk3 hq3 .inactive
  refine WP.spec_bind (set_thread_state_rel hO hP s4 _ hR4 hS4 ht hk4 hq4 .inactive (by decide) sched.TS_INACTIVE
    (by unfold sched.TS_INACTIVE; rfl) (NoBlockE.updT hk4 _ (Or.inl ⟨rfl, id⟩))) ?_
  rintro s5 ⟨hR5, hS5⟩
  rw [WP.spec_ok]
  exact ⟨rfl, hR5, hS5⟩

/-- (gen 6) Writing a reply keeps a thread out of the endpoint queues. -/
theorem notq_updR {σ : Fl4SpecA64.State Unit} {t : U64}
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) (i : U64)
    (o : Fl4SpecA64.Reply) :
    ∀ e ∈ E, ∀ z, (updK σ (specPtr i) (.reply o)).kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
  intro e he z hz
  have hne : specPtr e ≠ specPtr i := by
    intro h; rw [h, updK_kheap, Function.update_self] at hz; cases hz
  rw [updK_kheap, Function.update_of_ne hne] at hz
  exact hq e he z hz

/-- (gen 6) **`reply_unlink` of a receiver whose reply points back to it**, after endpoint writes from `(s0, σ0)` that
changed no other TCB: the reply's TCB word, then `set_thread_state Inactive` (one `stable` step from `(s0, σ0)`). -/
theorem reply_unlink_rel (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (hR2 : EpStateRel T E R Bf (L.mem s2) σ2) (hW02 : WritesIn st s0 s2 (EWrite T E R Bf)) (hS02 : EpStep σ0 σ2)
    {t : U64} (ht : t ∈ T) {x0 x1 : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr t) = some (.tcb x0))
    (hk2 : σ2.kheap (specPtr t) = some (.tcb x1)) (hO2 : OnlyT σ0 σ2 (specPtr t))
    (hblk : Fl4SpecA64.runnable x0.tcbState = false ∧ x0.tcbState ≠ .idleThreadState)
    (hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    {i : U64} (hiR : i ∈ R) {xr : Fl4SpecA64.Reply} (hkr2 : σ2.kheap (specPtr i) = some (.reply xr)) :
    ipc.reply_unlink st s2 i t ⦃ s3 =>
      EpStateRel T E R Bf (L.mem s3) (stsAct (updK (updK σ2 (specPtr i) (.reply { xr with replyTcb := none }))
        (specPtr t) (.tcb { x1 with tcbState := .inactive })) (specPtr t)) ∧
      SR s3 (stsAct (updK (updK σ2 (specPtr i) (.reply { xr with replyTcb := none }))
        (specPtr t) (.tcb { x1 with tcbState := .inactive })) (specPtr t)) ⦄ := by
  have hit : specPtr i ≠ specPtr t := by intro h; rw [h, hk2] at hkr2; cases hkr2
  have hal := (a_rtcb hP hiR).1
  have hag := agree_wr (L := L) (s := s2) (v := 0#u64) hal
  have hR3 : EpStateRel T E R Bf (L.mem (L.wr s2 (rTcbA i) 0#u64))
      (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })) :=
    hR2.upd_reply hP hiR _ (hag.mono fun b hb => by rw [rTcbA_val]; exact hb.2) (by rw [rd_wr_eq hal, optRef_zero])
  have hW3 : WritesIn st s2 (L.wr s2 (rTcbA i) 0#u64) (EWrite T E R Bf) :=
    (writesIn_wr hal).mono fun b hb => by subst hb; exact Or.inr (Or.inl ⟨i, hiR, rTcbA_val i⟩)
  have hk3 : (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })).kheap (specPtr t) = some (.tcb x1) := by
    rw [updK_kheap, Function.update_of_ne hit.symm, hk2]
  have hq3 := notq_updR (E := E) hq2 i { xr with replyTcb := none }
  unfold ipc.reply_unlink
  step with obj.Reply.set_tcb.spec as ⟨s3, hs3⟩
  subst hs3
  exact final_inactive hO hP hSR0 _ _ hR3 (WritesIn.ew hW02 hW3) (hS02.trans (EpStep.reply hkr2 none))
    ht hk0 hk3 (hO2.updO _ fun _ h => by cases h) hblk hq3

/-- The receive arm with a reply object, after the dequeue: `reply_unlink` (`reply_unlink_rel`), then the second
`set_thread_state Inactive`. -/
theorem reply_arm (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (a : A) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (hR2 : EpStateRel T E R Bf (L.mem s2) σ2) (hW02 : WritesIn st s0 s2 (EWrite T E R Bf)) (hS02 : EpStep σ0 σ2)
    {t : U64} (ht : t ∈ T) {x0 x1 : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr t) = some (.tcb x0))
    (hk2 : σ2.kheap (specPtr t) = some (.tcb x1)) (hO2 : OnlyT σ0 σ2 (specPtr t))
    (hblk : Fl4SpecA64.runnable x0.tcbState = false ∧ x0.tcbState ≠ .idleThreadState)
    (hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    {i : U64} (hiR : i ∈ R) {xr : Fl4SpecA64.Reply} (hkr2 : σ2.kheap (specPtr i) = some (.reply xr))
    (hback : xr.replyTcb = some (specPtr t)) {ep : Fl4SpecA64.ObjRef} {d : Fl4SpecA64.ReceiverPayload}
    (hst1 : x1.tcbState = .blockedOnReceive ep (some (specPtr i)) d) :
    (do
      let s3 ← ipc.reply_unlink st s2 i t
      let s4 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
      ok (s4, a)) ⦃ r => r.2 = a ∧ ∃ σ4 x4,
        Fl4SpecA64.replyUnlinkTcb (Z := Unit) (specPtr t) (specPtr i) σ2 = ({((), σ4)}, False) ∧
        σ4.kheap (specPtr t) = some (.tcb x4) ∧
        EpStateRel T E R Bf (L.mem r.1) (stsAct (updK σ4 (specPtr t) (.tcb { x4 with tcbState := .inactive })) (specPtr t)) ∧
        SR r.1 (stsAct (updK σ4 (specPtr t) (.tcb { x4 with tcbState := .inactive })) (specPtr t)) ⦄ := by
  have hit : specPtr i ≠ specPtr t := by intro h; rw [h, hk2] at hkr2; cases hkr2
  have hk3 : (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })).kheap (specPtr t) = some (.tcb x1) := by
    rw [updK_kheap, Function.update_of_ne hit.symm, hk2]
  have hq3 := notq_updR (E := E) hq2 i { xr with replyTcb := none }
  refine WP.spec_bind (reply_unlink_rel hO hP hSR0 hR2 hW02 hS02 ht hk0 hk2 hO2 hblk hq2 hiR hkr2) ?_
  rintro s4 ⟨hR4, hS4⟩
  refine WP.spec_mono (reply_second hO hP a ht hk3 hq3 hR4 hS4) ?_
  rintro r ⟨h1, h2, h3⟩
  exact ⟨h1, _, _, replyUnlinkTcb_eq hkr2 hback hk2 hst1, by rw [stsAct_kheap, updK_kheap, Function.update_self],
    h2, h3⟩

/-- **The send / receive arm of `cancel_ipc`** after the fault clear and the state read `w`. -/
theorem cancel_arm (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) {e : U64} (he : e ∈ E)
    {z : Fl4SpecA64.Endpoint} (hkz : σ.kheap (specPtr e) = some (.endpoint z)) (hq : specPtr t ∈ z.epQueue)
    (hrep : RepOKA σ (specPtr t))
    (hR1 : EpStateRel T E R Bf (L.mem (L.wr s (tFaultA t) 0#u64)) (updK σ (specPtr t) (.tcb { x with tcbFault := none })))
    (hW1 : WritesIn st s (L.wr s (tFaultA t) 0#u64) (EWrite T E R Bf))
    (hS1 : EpStep σ (updK σ (specPtr t) (.tcb { x with tcbFault := none })))
    (hb1 : L.mem (L.wr s (tFaultA t) 0#u64) (tBlockA t) = e) {w : U64}
    (hcase : (∃ d, x.tcbState = .blockedOnSend (specPtr e) d ∧ w ≠ sched.TS_BLOCKED_ON_RECV) ∨
      (∃ ro d, x.tcbState = .blockedOnReceive (specPtr e) ro d ∧ w = sched.TS_BLOCKED_ON_RECV)) :
    (do
      let ep ← obj.Tcb.block_obj st t (L.wr s (tFaultA t) 0#u64)
      let s2 ← endpoint.ep_dequeue st (L.wr s (tFaultA t) 0#u64) ep t
      let s3 ←
        if w = sched.TS_BLOCKED_ON_RECV
        then
          do
          let i ← obj.Tcb.reply_obj st t s2
          if i != 0#u64
          then ipc.reply_unlink st s2 i t
          else ok s2
        else ok s2
      let s4 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
      ok (s4, a)) ⦃ r => r.2 = a ∧ ∃ σ', Fl4SpecA64.cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hta := hP.tcb t ht
  have hte : specPtr e ≠ specPtr t := by intro h; rw [h, hk] at hkz; cases hkz
  have hkz1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr e) = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne hte, hkz]
  obtain ⟨xs, hQ, hxs, -⟩ := (hR.at_ep he hkz).queue
  have hblk : Fl4SpecA64.runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState := by
    rcases hcase with ⟨d, hs, -⟩ | ⟨ro, d, hs, -⟩ <;> rw [hs] <;> exact ⟨rfl, fun h => by cases h⟩
  step with obj.Tcb.block_obj.spec as ⟨ep, hep⟩
  have hep' : ep = e := hep.trans hb1
  subst hep'
  refine WP.spec_bind (ep_dequeue_raw hP _ _ hR1 he hkz1 hq) ?_
  rintro s2 ⟨hdq, hR2, hW2, hS2, hA2⟩
  have hk2 : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
      (.endpoint (epDeq z (specPtr t)))).kheap (specPtr t) = some (.tcb { x with tcbFault := none }) := by
    rw [updK_kheap, Function.update_of_ne hte.symm, updK_kheap, Function.update_self]
  have hkz2 : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
      (.endpoint (epDeq z (specPtr t)))).kheap (specPtr ep) = some (.endpoint (epDeq z (specPtr t))) := by
    rw [updK_kheap, Function.update_self]
  have hb2 : L.mem s2 (tBlockA t) = ep := (hA2 _ (a_blk hta).1 ⟨t, ht, (a_blk hta).2⟩).trans hb1
  have hq2 := dequeued_not_queued hR2 he hb2 hkz2 (epDeq_not_mem hxs hQ.nodup t)
  have hO2 : OnlyT σ (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
      (.endpoint (epDeq z (specPtr t)))) (specPtr t) :=
    ((OnlyT.refl σ _).updP _).updO _ fun _ h => by cases h
  have hW02 := WritesIn.ew hW1 hW2
  have hS02 := hS1.trans hS2
  rcases hcase with ⟨d, hs, hwr⟩ | ⟨ro, d, hs, hwr⟩
  · simp only [hwr, ↓reduceIte, bind_ok]
    refine WP.spec_bind (final_inactive hO hP hSR _ _ hR2 hW02 hS02 ht hk hk2 hO2 hblk hq2) ?_
    rintro s4 ⟨hR4, hS4⟩
    rw [WP.spec_ok]
    exact ⟨rfl, _, cancelIpc_blocked hk none (Or.inl ⟨_, d, hs, rfl⟩) (bci_none (by rw [hs]; rfl) hdq hk2), hR4, hS4⟩
  · simp only [hwr, ↓reduceIte]
    have hx2 := hR2.at_tcb ht hk2
    have hrec := hx2.recv (specPtr ep) ro d hs
    step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
    have hi' : i = L.mem s2 (tReplyA t) := hi
    by_cases hi0 : i = 0#u64
    · have hro : ro = none := by rw [← hrec.1, ← hi', hi0, optRef_zero]
      subst hro
      simp only [hi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      refine WP.spec_bind (final_inactive hO hP hSR _ _ hR2 hW02 hS02 ht hk hk2 hO2 hblk hq2) ?_
      rintro s4 ⟨hR4, hS4⟩
      rw [WP.spec_ok]
      exact ⟨rfl, _, cancelIpc_blocked hk none (Or.inr ⟨_, d, hs⟩) (bci_none (by rw [hs]; rfl) hdq hk2), hR4, hS4⟩
    · have hro : ro = some (specPtr i) := by rw [← hrec.1, ← hi', optRef_ne hi0]
      subst hro
      have hiR : i ∈ R := by rw [hi']; exact hrec.2 (by simp)
      obtain ⟨xr, hkr, hback⟩ := hrep x hk _ _ d hs
      have hit : specPtr i ≠ specPtr t := by intro h; rw [h, hk] at hkr; cases hkr
      have hie : specPtr i ≠ specPtr ep := by intro h; rw [h, hkz] at hkr; cases hkr
      have hkr2 : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
          (.endpoint (epDeq z (specPtr t)))).kheap (specPtr i) = some (.reply xr) := by
        rw [updK_kheap, Function.update_of_ne hie, updK_kheap, Function.update_of_ne hit, hkr]
      have hnz : (i != 0#u64) = true := by simpa using hi0
      simp only [hnz, ↓reduceIte]
      refine WP.spec_mono (reply_arm hO hP a hSR hR2 hW02 hS02 ht hk hk2 hO2 hblk hq2 hiR hkr2 hback hs) ?_
      rintro r ⟨h1, σ4, x4, hun, hk4, hR5, hS5⟩
      exact ⟨h1, _, cancelIpc_blocked hk _ (Or.inr ⟨_, d, hs⟩) (bci_reply (by rw [hs]; rfl) hdq hun hk4), hR5, hS5⟩

set_option maxHeartbeats 4000000 in
/-- **`cancel_ipc` of a thread queued on an endpoint refines `cancel_ipc`** (send / receive arms; one spec outcome),
from `RepOKA` for the thread (ruling Q3) and the case / placement hypotheses `he` / `hkz` / `hq`. -/
theorem cancel_ipc_queued (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) {e : U64} (he : e ∈ E)
    {z : Fl4SpecA64.Endpoint} (hkz : σ.kheap (specPtr e) = some (.endpoint z)) (hq : specPtr t ∈ z.epQueue)
    (hrep : RepOKA σ (specPtr t)) :
    ipc.cancel_ipc st ar s a t ⦃ r => r.2 = a ∧ ∃ σ', Fl4SpecA64.cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hta := hP.tcb t ht
  obtain ⟨xs, -, hxs, hB⟩ := (hR.at_ep he hkz).queue
  have htx : t ∈ xs := by
    rw [hxs, List.mem_map] at hq
    obtain ⟨y, hy, ey⟩ := hq
    rw [← specPtr_inj ey]; exact hy
  obtain ⟨hbe, hc⟩ := hB t htx
  have hx := hR.at_tcb ht hk
  obtain ⟨hR1, hW1, hS1, hag⟩ := clear_fault_rel hP s σ hR ht hk
  have vf := val_fault hta
  have hb1 : L.mem (L.wr s (tFaultA t) 0#u64) (tBlockA t) = e :=
    (hag _ (a_blk hta).1 (by dsimp only; rw [val_blk hta, vf]; omega)).trans hbe
  have hblkE : ∀ e', Fl4SpecA64.epBlocked x.tcbState = some e' → e' = specPtr e := fun e' h => by
    rw [← hx.blk e' h, hbe]
  unfold ipc.cancel_ipc faults.clear_fault
  step with obj.Tcb.set_fault_type.spec as ⟨s1, hs1⟩
  have e1 : s1 = L.wr s (tFaultA t) 0#u64 := by rw [hs1]; unfold fl4_abi.consts.fault.NullFault; rfl
  subst e1
  step with obj.Tcb.state.spec as ⟨w, hw⟩
  have hw' : w.val = tsCode x.tcbState := by
    rw [hw, hag _ (a_st hta).1 (by dsimp only; rw [val_st hta, vf]; omega)]; exact hx.st
  rcases hc with h3 | h4
  · obtain ⟨e', ro, d, hs⟩ := tsCode_three (hx.st.symm.trans h3)
    have he' : e' = specPtr e := hblkE e' (by rw [hs]; rfl)
    subst he'
    have hwR : w = sched.TS_BLOCKED_ON_RECV := UScalar.eq_of_val_eq (by rw [hw', hs, tsVals.2.2.1]; rfl)
    have hwS : w ≠ sched.TS_BLOCKED_ON_SEND := by rw [hwR, tsVals.2.2.1, tsVals.2.2.2.1]; decide
    rw [if_neg hwS, if_pos hwR]
    exact cancel_arm hO hP s a σ hR hSR ht hk he hkz hq hrep hR1 hW1 hS1 hb1 (Or.inr ⟨ro, d, hs, hwR⟩)
  · obtain ⟨e', d, hs⟩ := tsCode_four (hx.st.symm.trans h4)
    have he' : e' = specPtr e := hblkE e' (by rw [hs]; rfl)
    subst he'
    have hwS : w = sched.TS_BLOCKED_ON_SEND := UScalar.eq_of_val_eq (by rw [hw', hs, tsVals.2.2.2.1]; rfl)
    have hwR : w ≠ sched.TS_BLOCKED_ON_RECV := by rw [hwS, tsVals.2.2.1, tsVals.2.2.2.1]; decide
    rw [if_pos hwS]
    exact cancel_arm hO hP s a σ hR hSR ht hk he hkz hq hrep hR1 hW1 hS1 hb1 (Or.inl ⟨d, hs, hwR⟩)

end

end

end Fl4ProofsA64.P3.Endp
