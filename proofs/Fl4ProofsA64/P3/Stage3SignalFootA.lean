/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **from the cancel / receive footprints to the Stage-3
write set**.

* `ewrite_stepNA_buf`: an endpoint-code word is a `SchedStepNWA` word or a buffer word `BufW Bf` (the buffer disjunct
  of `EWrite` is the only one `ewrite_stepNA` needs `Bf = ∅` for).
* `cancelWA_stepNA`: the `cancel_ipc` write set (`CancelWA`) is `SchedStepNWA ∨ BufW Bf`, given that the action word is a
  `SchedStepNWA` word (`SchedSRN.act_stepNA`).
* `send_signal_idle_bound_recv_stepNA`: **the idle-bound-receive arm of `send_signal` writes
  `SchedStepNWA ∨ BufW Bf`** (the IRQ arm / `timer.fire` frame of that arm; `Bf` is the caller's buffer set, which the
  cancellation does not touch in fact but whose `EWrite` footprint the proofs keep generic: the consumer
  `JStage3A.of_schedWrX` takes exactly this shape).
* `take_reply`'s cancellation: `take_reply_cancelAF`'s `CancelWA` footprint goes through `cancelWA_stepNA`.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3NtfnIdleFootA
import Fl4ProofsA64.P3.Stage3RecvFootA
import Fl4ProofsA64.P3.Stage3NtfnFootA
import Fl4ProofsA64.P3.Stage3IpcFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {N E R Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {Z : XSetsA} {m : Fl4SpecA64.McState}
  {σ : Fl4SpecA64.State Unit} {s : S}

/-- An endpoint-code word is a Stage-3 scheduler-step word or a buffer word. -/
theorem ewrite_stepNA_buf (hP : TcbPlaced Z.T) {b : U64} (h : EWrite Z.T E R Bf b) :
    SchedStepNWA (st := st) N E R Z m σ s b ∨ BufW Bf b := by
  by_cases hb : BufW Bf b
  · exact Or.inr hb
  · refine Or.inl (ewrite_stepNA hP (b := b) ?_)
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd h hb

/-- The action word of the current core is a Stage-3 scheduler-step word. -/
theorem SchedSRN.act_stepNA {κ : U64 → U64} (H : SchedSRN (st := st) Z m κ s σ) :
    SchedStepNWA (st := st) N E Rp Z m σ s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :=
  Or.inl (Or.inl (Or.inr (Or.inl (H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])))))

/-- **The `cancel_ipc` write set is a Stage-3 write set or a buffer word.** -/
theorem cancelWA_stepNA (hP : TcbPlaced Z.T) {ab b : U64} (hab : SchedStepNWA (st := st) N E R Z m σ s ab)
    (h : CancelWA N Z.T E R Bf ab b) : SchedStepNWA (st := st) N E R Z m σ s b ∨ BufW Bf b := by
  rcases h with h | h | h
  · exact ewrite_stepNA_buf hP h
  · exact Or.inl (nwrite_stepNA hP h)
  · subst h; exact Or.inl hab

/-- **The idle-bound-receive arm of `send_signal` writes `SchedStepNWA ∨ BufW Bf`** (module docstring). -/
theorem send_signal_idle_bound_recv_stepNA {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
    (hP0 : TcbPlaced Z.T) (hH : SchedHypsA st N Z.T SR) (hO : SchedOpsA st ar N Z.T SR DL)
    (hF : SchedFootNA st ar N Z.T SR DL (fun σ s => MWrA (st := st) Z m σ s))
    (hOE : SchedOpsEA st Z.T E R Bf SR) (hP : IPlacedA N Z.T E R Bf) (a : A)
    (hR : NtfnStateRel N Z.T (L.mem s) σ)
    (hRE : EpStateRel Z.T E R Bf (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
    {t : Fl4SpecA64.ObjRef} {tcb : Fl4SpecA64.Tcb} (hb : x.ntfnBoundTcb = some t) (hkt : σ.kheap t = some (.tcb tcb))
    (hrb : Fl4SpecA64.receiveBlocked tcb.tcbState = true)
    (hrep : RepOKA σ t) (heE : L.mem s (tBlockA (L.mem s (nBoundA n))) ∈ E)
    (hz : ∀ e', Fl4SpecA64.epBlocked tcb.tcbState = some e' →
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue) (badge : U64)
    (hon : L.mem s (affA (L.mem s (nBoundA n))) = L.cpu s) (hdl : DL s n)
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (hab : SchedStepNWA (st := st) N E R Z m σ s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    notification.send_signal st ar s a n badge ⦃ r => ¬ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N Z.T (L.mem r.1) σ' ∧
        SR r.1 σ' ∧ WritesIn st s r.1 (fun b => SchedStepNWA (st := st) N E R Z m σ s b ∨ BufW Bf b) ⦄ := by
  refine WP.spec_mono (send_signal_idle_bound_recvF hH hO hF hOE hP s a σ hR hRE hSR hn hk hidle hb hkt hrb hrep heE
    hz badge hon hdl hAct) ?_
  rintro r ⟨h1, σ', h2, h3, h4, hw⟩
  refine ⟨h1, σ', h2, h3, h4, hw.mono fun b hb => ?_⟩
  rcases hb with hb | hb | hb | hb
  · exact ewrite_stepNA_buf hP0 hb
  · exact Or.inl (nwrite_stepNA hP0 hb)
  · exact Or.inl (Or.inl (Or.inl hb))
  · subst hb; exact Or.inl hab


/-- A `SingleRel` outcome writes `SchedStepNWA`. -/
theorem SingleRel.stepN (hP : TcbPlaced Z.T) {spec : Set (Unit × Fl4SpecA64.State Unit) × Prop} {s' : S}
    (h : SingleRel (st := st) N Z.T s σ spec s') :
    WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := by
  obtain ⟨-, -, -, -, w⟩ := h
  exact w.mono fun _ hb => nwrite_stepNA hP hb

/-- **Idle, no bound TCB, with its write set.** -/
theorem send_signal_idle_unbound_stepNA (hP0 : TcbPlaced Z.T) (hP : NPlaced Z.T N) (a : A)
    (hR : NtfnStateRel N Z.T (L.mem s) σ) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
    (hb : x.ntfnBoundTcb = none) (badge : U64) :
    notification.send_signal st ar s a n badge ⦃ r =>
      r.2 = a ∧ SingleRel (st := st) N Z.T s σ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ) r.1 ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ⦄ :=
  WP.spec_mono (send_signal_idle_unbound hP s a σ hR hn hk hidle hb badge) fun r ⟨h1, h2⟩ =>
    ⟨h1, h2, SingleRel.stepN hP0 h2⟩

/-- **Idle, bound TCB not receiving, with its write set.** -/
theorem send_signal_idle_bound_idle_stepNA (hP0 : TcbPlaced Z.T) (hP : NPlaced Z.T N) (a : A)
    (hR : NtfnStateRel N Z.T (L.mem s) σ) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
    {t : Fl4SpecA64.ObjRef} {tcb : Fl4SpecA64.Tcb} (hb : x.ntfnBoundTcb = some t) (hkt : σ.kheap t = some (.tcb tcb))
    (hrb : Fl4SpecA64.receiveBlocked tcb.tcbState = false) (hvm : tcb.tcbState ≠ .ext .runningVM) (badge : U64) :
    notification.send_signal st ar s a n badge ⦃ r =>
      r.2 = a ∧ SingleRel (st := st) N Z.T s σ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ) r.1 ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ⦄ :=
  WP.spec_mono (send_signal_idle_bound_idle hP s a σ hR hn hk hidle hb hkt hrb hvm badge) fun r ⟨h1, h2⟩ =>
    ⟨h1, h2, SingleRel.stepN hP0 h2⟩

/-- **Active, with its write set.** -/
theorem send_signal_active_stepNA (hP0 : TcbPlaced Z.T) (hP : NPlaced Z.T N) (a : A)
    (hR : NtfnStateRel N Z.T (L.mem s) σ) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (badge : U64) :
    notification.send_signal st ar s a n badge ⦃ r =>
      r.2 = a ∧ SingleRel (st := st) N Z.T s σ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ) r.1 ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ⦄ :=
  WP.spec_mono (send_signal_active hP s a σ hR hn hk hact badge) fun r ⟨h1, h2⟩ =>
    ⟨h1, h2, SingleRel.stepN hP0 h2⟩

/-- **Waiting, with its write set** (`send_signal_waitingF`, `FpNA.stepN`). -/
theorem send_signal_waiting_stepNA {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
    (hP0 : TcbPlaced Z.T) (hH : SchedHypsA st N Z.T SR) (hO : SchedOpsA st ar N Z.T SR DL)
    (hF : SchedFootNA st ar N Z.T SR DL (fun σ s => MWrA (st := st) Z m σ s)) (hP : NPlaced Z.T N) (a : A)
    (hR : NtfnStateRel N Z.T (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) {q : List Fl4SpecA64.ObjRef}
    (hw : x.ntfnObj = .waitingNtfn q) (badge : U64)
    (hon : ∀ d ∈ Z.T, specPtr d ∈ q → L.mem s (affA d) = L.cpu s) (hdl : DL s n) :
    notification.send_signal st ar s a n badge ⦃ r => ¬ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N Z.T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ⦄ :=
  WP.spec_mono (send_signal_waitingF hH hO hF hP s a σ hR hSR hn hk hw badge hon hdl)
    fun r ⟨h1, σ', h2, h3, h4, h5⟩ => ⟨h1, σ', h2, h3, h4, FpNA.stepN hP0 h5⟩

end

end

end Fl4ProofsA64.P3.Endp
