/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **the record across `charge_budget … true` taking the
timeout send to a waiting receiver** (`kentryChargeIrqA` / `kentryChargeRestartA`'s `hSend`, waiting-receiver case).

* `JStage3A.j7_stepNUA`: J7 across scheduler / IPC-object writes and buffer words (`hXv7`).
* `JStage3A.ntfnWait_sendXA`: `ntfnWait_sendA` with the timeout sender's fault words.
* `faultTcbStepA`: the fault words are per-step TCB words.
* `SIKXA.headFaultA`, `reschedReprog_sikA`, `reschedReprog_frameA`, `reschedReprog_svA`, `SchedValidA.faultA`,
  `rqDomPrio_faultA`: the spec steps around the send (charge head, fault, `rescheduleRequired` with the timer flag).
* **`JStage3A.chargeSendRecvA`**: `charge_budget_sendFrA` (`P3/ScEntrySendA`) at the record: at the head's state
  `end_timeslice_sendRecvA` (lift 2b's `handle_timeout_recvBA`) with its inputs carried from the record across the
  head; the spec step from the entry state is `SIKXA` (head, fault, `sendIpc_recv_sikFA`, reschedule), the record is
  rebuilt by `JStage3A.of_ipcStepUXA` (`P3/Stage3KEntrySendKeepA`).

Named premises: [P] `hmax`, `htu`, `hconv` (lift 2b's), clock / budget as `chargeNoSendA`, `hCs`, `one`
(`numNodes = 1`: the receiver is on the current core). [J] `hXv7` (the J7 VSpace words are off the IPC buffers: `bufVs` for J7's `Pt`). Case
selectors: the current thread's timeout handler slot holds an endpoint cap (`hslot`, `hsl`, `hcap`, `hgc`) whose
endpoint has a waiting receiver (`he`, `hk`); the send condition (`hns : ¬ NoTimeoutA`). New module.
-/
import Fl4ProofsA64.P3.Stage3SendQA
import Fl4ProofsA64.P3.Stage3KEntrySendKeepA
import Fl4ProofsA64.P3.ScEntrySendA
import Fl4ProofsA64.P3.Stage3TimeoutSenderA
import Fl4ProofsA64.P3.Stage3KEntryChargeA
import Fl4ProofsA64.P3.Stage3SendNarrowA
import Fl4ProofsA64.P3.Stage3SendRecvArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A}
  {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- The fault words are per-step TCB words. -/
theorem faultTcbStepA {T : Set U64} (hP : TcbPlaced T) {t b : U64} (ht : t ∈ T) (h : FaultWA t b) :
    TcbStepWA T b := by
  obtain ⟨K, hK, rfl⟩ := faultWA_eq h
  have hKv : 3376 ≤ K.val ∧ K.val ≤ 3400 := by rcases hK with rfl | rfl | rfl | rfl <;> simp
  have hv := field_val (hP t ht) (show K.val < 4096 by omega)
  have hfit := (hP t ht).fits
  refine ⟨t, ht, by omega, by omega, fun e => ?_, fun e => ?_⟩
  · have e' := congrArg UScalar.val e
    have h1 := field_val (hP t ht) (show (3664#u64 : U64).val < 4096 by decide)
    have h2 : (3664#u64 : U64).val = 3664 := rfl
    omega
  · have e' := congrArg UScalar.val e
    have h1 : (runVcpuA t).val = t.val + (3672#u64 : U64).val :=
      field_val (hP t ht) (show (3672#u64 : U64).val < 4096 by decide)
    have h2 : (3672#u64 : U64).val = 3672 := rfl
    omega

section
variable (J : JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
include J

theorem JStage3A.ntfnWait_sendXA {W : Prop} {t e d tf : U64} (ht : t ∈ Z.T) (htf : tf ∈ Z.T) (he : e ∈ E) (hd : d ∈ Z.T)
    (hdb : L.mem s (Notif.tBlockA d) = e)
    (w : WritesIn st s s' (fun b => (SendFpA st Z.T Rp Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t e d W b ∨
      (∃ r ∈ Rp, r.val ≤ b.val ∧ b.val < r.val + 32) ∨ ∃ u ∈ Z.T, b = tReplyA u) ∨ FaultWA tf b)) :
    NtfnWaitKeepA Z.T N (L.mem s) (L.mem s') := by
  intro y hy hN
  have hP := J.iplaced
  have hya := hP.e.tcb y hy
  have hfy := hya.fits
  have notE : ∀ u ∈ Z.T, L.mem s (Notif.tBlockA u) = e → u ≠ y := fun u _ hu c => by
    subst c
    rw [hu] at hN
    have := hP.ne e hN e he
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s b := by
    intro K b hK hb hal
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have apart : ∀ u ∈ Z.T, u ≠ y → u.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ u.val := fun u hu ne => by
      have := J.sr.place.apart u y .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT y).2 hy) ne
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
    refine w.mem_eq hal ?_
    rintro (((c | ⟨r, hr, c⟩ | ⟨-, c⟩ | c | c) | ⟨r, hr, c⟩ | ⟨u, hu, c⟩) | c)
    · rcases c with c | ⟨u, hu, hub, c⟩ | ⟨r, c⟩ | c
      · have := hP.e.et e he y hy; unfold EW at c; omega
      · have := apart u hu (notE u hu hub)
        have := (hP.e.tcb u hu).fits
        unfold TL at c; omega
      · have hfd := (hP.e.tcb d hd).fits
        have h1 := regIdxA_lt r
        rw [Endp.regA_val (hP.e.tcb d hd) h1] at c
        have := apart d hd (notE d hd hdb)
        omega
      · have := hP.e.bt _ c y hy; omega
    · have h1 := hP.e.rt r hr y hy
      have h2 : b.val = r.val := by rw [c, Endp.rTcbA_val]
      omega
    · have h1 : b.val = t.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb t ht)
      by_cases ety : t = y
      · subst ety; omega
      · have := apart t ht ety; omega
    · have h1 : b.val = d.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb d hd)
      have := apart d hd (notE d hd hdb)
      omega
    · rw [hb] at c
      exact J.tcbWord_offMwrA hy (by omega) (by omega) c
    · have := hP.e.rt r hr y hy
      omega
    · have h1 : b.val = u.val + 3360 := by rw [c]; exact Endp.val_reply (hP.e.tcb u hu)
      by_cases euy : u = y
      · subst euy; omega
      · have := apart u hu euy; omega
    · obtain ⟨K', hK', e'⟩ := faultWA_eq c
      have hK'v : K'.val < 4096 ∧ 3376 ≤ K'.val ∧ K'.val ≤ 3400 := by
        rcases hK' with rfl | rfl | rfl | rfl <;> simp
      have hf := field_val (hP.e.tcb tf htf) hK'v.1
      rw [← e'] at hf
      by_cases ety : tf = y
      · subst ety; omega
      · have := apart tf htf ety; omega
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1

end

/-- **J7 across scheduler / IPC-object writes and buffer words** (`j57_stepNWA`'s J7 with `BufW`): the J7 VSpace words
are off the buffers (`hXv7`, [J] record edit #8's `bufVs` for J7's `Pt`). -/
theorem JStage3A.j7_stepNUA {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b))
    (hXv7 : ∀ Pt Ub, FrUb st Ub OS s → VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      ∀ b, VsR (L.ksb s) Pt b → ¬ BufW Bf b)
    (σ' : Fl4SpecA64.State Unit) : J7A st (J7R2A st ar nA) Z H OS s' σ' m := by
  have kb : L.ksb s' = L.ksb s := w.1
  have osk : OSKeep st OS s s' := fun y hy => by
    have hfit := J.sys.ent.os.fit y hy
    have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := by
      intro o o1 o2
      have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have hal : Aligned (wa y o) := J.sys.ent.os.al hy o1 o2
      have hin : InOS OS (wa y o) := ⟨y, hy, by omega, by omega⟩
      exact w.mem_eq hal (fun h => h.elim (J.os_offStepNA hal hin) (fun hb => J.bufOff.os _ hb hin))
    have e0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
    exact ⟨by have := key 0#u64 (by simp) (by simp); rwa [e0] at this, key 8#u64 (by simp) (by simp),
      key 16#u64 (by simp) (by simp), key 24#u64 (by simp) (by simp)⟩
  refine J7PpKA.keepFr (st := st) _ _ _ _ _ σ σ' _ J.j7 kb osk ?_
  intro Pt Ub fu vr b hb
  refine w.mem_eq (vr.al _ hb) (fun h => h.elim ?_ (hXv7 Pt Ub fu vr b hb))
  by_cases h : AsW (L.ksb s) b
  · obtain ⟨o, o1, o2, -, e⟩ := h
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : b.val = (L.ksb s).val + o.val := by
      rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact J.asid_offStepNA (by omega) (by omega)
  · exact J.vsr_offStepNA vr hb h

end

end

end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

section
variable {i : ObjRef} {M N : ObjRef → Prop} {don : Bool}

/-- **The charge head, the consumed reset and the fault of `t` as one `SIKXA` step.** -/
theorem SIKXA.headFaultA {σ τ : State Unit} {q t : ObjRef} {x y : SchedContext} {n : Nat} {xt : Tcb}
    (hq : σ.kheap q = some (.schedContext x n)) (hkt : σ.kheap t = some (.tcb xt)) (h : ScIpcA i don q x y)
    (hqi : q ≠ idleScPtr)
    (hτ : τ = { updKSc σ q (.schedContext y n) with consumedTime := 0 }) (f : Option Fault) :
    SIKXA i M N don σ (updK τ t (.tcb { xt with tcbFault := f })) := by
  subst hτ
  have htq : t ≠ q := fun e => by rw [e, hq] at hkt; cases hkt
  have rdy : RdyA σ → RdyA (updK { updKSc σ q (.schedContext y n) with consumedTime := 0 } t
      (.tcb { xt with tcbFault := f })) := fun g => ⟨fun z k hz => by
    have e1 : idleScPtr ≠ t := fun e => by
      rw [← e] at hz; simp [updK] at hz
    have e2 : idleScPtr ≠ q := fun e => hqi e.symm
    exact g.1 z k (by simpa [updK, updKSc, e1, e2] using hz), fun hne => (hne rfl).elim⟩
  refine ⟨rfl, fun p => ?_, fun _ _ _ a => Or.inl a, fun _ a => a, Or.inl rfl, rdy⟩
  by_cases e1 : p = t
  · subst e1
    refine Or.inr ⟨xt, { xt with tcbFault := f }, hkt, by simp [updK], rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
      Or.inl rfl, rfl, rfl⟩
  · refine Or.inl ?_
    by_cases e2 : p = q
    · subst e2
      have e : (updK { updKSc σ p (.schedContext y n) with consumedTime := 0 } t
          (.tcb { xt with tcbFault := f })).kheap p = some (.schedContext y n) := by
        simp [updK, updKSc, e1]
      rw [e, hq]
      exact .sc _ _ _ h
    · have e : (updK { updKSc σ q (.schedContext y n) with consumedTime := 0 } t
          (.tcb { xt with tcbFault := f })).kheap p = σ.kheap p := by
        simp [updK, updKSc, e1, e2]
      rw [e]
      exact .same _

/-- `rescheduleRequired` with the timer flag is an `SIKA` step. -/
theorem reschedReprog_sikA {σ τ : State Unit} (h : ((), τ) ∈ (reschedReprogA σ).1) : SIKA i M N don σ τ := by
  unfold reschedReprogA at h
  obtain ⟨⟨u4, σ4⟩, h4, h5⟩ := mem_bindA.1 h
  have e : τ = { σ4 with reprogramTimer := true } :=
    (Prod.mk.inj (show (((), τ) : Unit × State Unit) = ((), { σ4 with reprogramTimer := true }) from h5)).2
  subst e
  exact (rescheduleRequired_sikA σ _ h4).trans ⟨rfl, fun _ => .same _, fun _ _ _ a => Or.inl a, fun _ a => a, Or.inl rfl, id⟩

end

/-- `rescheduleRequired` with the timer flag keeps the scheduler frame. -/
theorem reschedReprog_frameA {σ τ : State Unit} (h : ((), τ) ∈ (reschedReprogA σ).1) : SchedFrameA σ τ := by
  unfold reschedReprogA at h
  obtain ⟨⟨u4, σ4⟩, h4, h5⟩ := mem_bindA.1 h
  obtain ⟨hQ, -⟩ := rescheduleRequired_memA h4
  have e : τ = { σ4 with reprogramTimer := true } :=
    (Prod.mk.inj (show (((), τ) : Unit × State Unit) = ((), { σ4 with reprogramTimer := true }) from h5)).2
  subst e
  have hQ1 : σ4 = { σ with readyQueues := σ4.readyQueues, schedulerAction := σ4.schedulerAction } := hQ.1
  have k : σ4.kheap = σ.kheap := by rw [hQ1]
  have i1 : σ4.interruptStates = σ.interruptStates := by rw [hQ1]
  have i2 : σ4.interruptIrqNode = σ.interruptIrqNode := by rw [hQ1]
  have i3 : σ4.archState = σ.archState := by rw [hQ1]
  have i4 : σ4.cdt = σ.cdt := by rw [hQ1]
  have i5 : σ4.isOriginalCap = σ.isOriginalCap := by rw [hQ1]
  have i6 : σ4.machineState = σ.machineState := by rw [hQ1]
  exact SchedFrameA.of_eq k i1 i2 (by rw [show ({ σ4 with reprogramTimer := true } : State Unit).archState =
    σ4.archState from rfl, i3]) i4 i5 (by rw [show ({ σ4 with reprogramTimer := true } : State Unit).machineState =
    σ4.machineState from rfl, i6]) (by rw [show ({ σ4 with reprogramTimer := true } : State Unit).archState =
    σ4.archState from rfl, i3])

/-- `rescheduleRequired` with the timer flag keeps `SchedValidA`. -/
theorem reschedReprog_svA {σ τ : State Unit} (hv : SchedValidA σ) (h : ((), τ) ∈ (reschedReprogA σ).1) :
    SchedValidA τ := by
  unfold reschedReprogA at h
  obtain ⟨⟨u4, σ4⟩, h4, h5⟩ := mem_bindA.1 h
  have e : τ = { σ4 with reprogramTimer := true } :=
    (Prod.mk.inj (show (((), τ) : Unit × State Unit) = ((), { σ4 with reprogramTimer := true }) from h5)).2
  subst e
  have HF : HT FIA (rescheduleRequired (Z := Unit)) (fun _ σ' => FIA σ') :=
    HT.mono (resched_fia (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)
  have F := HF σ (SchedValidA.toFIA hv) _ h4
  have h4' := SchedValidB.toA F.1 F.2
  exact ⟨h4'.rq, h4'.act, h4'.blk, h4'.rls⟩

/-- `SchedValidA` across a TCB's fault rewritten. -/
theorem SchedValidA.faultA {σ : State Unit} (h : SchedValidA σ) {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (f : Option Fault) : SchedValidA (updK σ p (.tcb { x with tcbFault := f })) := by
  have far : ∀ q, q ≠ p → (updK σ p (.tcb { x with tcbFault := f })).kheap q = σ.kheap q := fun q hq => by
    simp [updK, hq]
  have hp : (updK σ p (.tcb { x with tcbFault := f })).kheap p = some (.tcb { x with tcbFault := f }) := by
    simp [updK]
  have scA : ∀ c, ScActiveAtA σ c → ScActiveAtA (updK σ p (.tcb { x with tcbFault := f })) c := by
    rintro c ⟨y, k, hy, ha⟩
    exact ⟨y, k, by rw [far c (fun e => by rw [e, hk] at hy; cases hy)]; exact hy, ha⟩
  have actT : ∀ u, ActTcbA σ u → ActTcbA (updK σ p (.tcb { x with tcbFault := f })) u := by
    rintro u ⟨x', sc, e1, e2, a⟩
    by_cases e : u = p
    · subst e; rw [hk] at e1; cases e1
      exact ⟨_, sc, hp, e2, scA sc a⟩
    · exact ⟨x', sc, by rw [far u e]; exact e1, e2, scA sc a⟩
  have back : ∀ u x', (updK σ p (.tcb { x with tcbFault := f })).kheap u = some (.tcb x') →
      ∃ x0, σ.kheap u = some (.tcb x0) ∧ x0.tcbState = x'.tcbState ∧ x0.tcbSchedContext = x'.tcbSchedContext := by
    intro u x' hu
    by_cases e : u = p
    · subst e; rw [hp] at hu; cases hu
      exact ⟨x, hk, rfl, rfl⟩
    · rw [far u e] at hu
      exact ⟨x', hu, rfl, rfl⟩
  refine ⟨fun d q u hm => ?_, fun e1 e2 => ?_, fun u x' sc e1 e2 e3 => ?_, fun u hu => ?_⟩
  · obtain ⟨a, nr⟩ := h.rq d q u hm
    exact ⟨actT u a, nr⟩
  · obtain ⟨a, nr⟩ := h.act e1 e2
    exact ⟨actT _ a, nr⟩
  · obtain ⟨x0, h0, s0, c0⟩ := back u x' e1
    exact scA sc (h.blk u x0 sc h0 (s0 ▸ e2) (c0 ▸ e3))
  · exact actT u (h.rls u hu)

/-- `RqDomPrio` across a TCB's fault rewritten. -/
theorem rqDomPrio_faultA {σ : State Unit} (h : RqDomPrio σ) {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (f : Option Fault) : RqDomPrio (updK σ p (.tcb { x with tcbFault := f })) := by
  intro g d q y hy hm
  by_cases e : g = p
  · subst e
    simp [updK] at hy
    subst hy
    exact h g d q x hk hm
  · exact h g d q y (by simpa [updK, e] using hy) hm

end Fl4ProofsA64.P3.Sched

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- **The record across `charge_budget … true` taking the timeout send to a waiting receiver**, free of the
scheduler action (module docstring): the entry facts are replaced by "the current thread is in no ready queue" and A64
P1's post `hP1`; the running-VM test is read off the spec's send condition. -/
theorem JStage3A.chargeSendRecvCoreA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (used : U64)
    (hP1 : sched.charge_budget st ar s a used true ⦃ r => SysL st H Z.Cs OS ia ie r.1 ∧ SymL st H Z.Cs r.1 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ⦄)
    (hXv7 : ∀ Pt Ub, FrUb st Ub OS s → VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      ∀ b, VsR (L.ksb s) Pt b → ¬ BufW Bf b)
    (hns : ¬ NoTimeoutA used.bv σ)
    {xt : Tcb} (hkt : σ.kheap σ.curThread = some (.tcb xt))
    {slot ep hbg : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot) (hsl : IsSlotA Z.th slot)
    (hcap : capA st s slot = .Endpoint ep hbg sd rv g gr)
    (hgc : tcbCnodeMap xt (tcbCnodeIndex 4) = some (.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr)))
    (he : ep ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q)))) :
    sched.charge_budget st ar s a used true ⦃ r => ∃ τ,
      fl4ChargeBudget (Z := Unit) used.bv true σ = ({((), τ)}, False) ∧ r.2 = a ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m r.1 r.2 τ ∧
      τ.curThread = σ.curThread ∧ ∀ x, τ.kheap τ.curThread = some (.tcb x) → runnable x.tcbState = false ⦄ := by
  have E0 := J.yieldQueueA
  have P : EntryBudgetPlaceA st m κ s σ := ⟨J.sinv.mc, (J.sr.scCore _ J.sr.cscC).symm.trans hcore, hni, hnq⟩
  set t := L.curW s with ht_def
  have htZ : t ∈ Z.T := J.sr.curT
  have hσct : σ.curThread = specPtr t := J.sr.sch.curThread
  have hkt0 : σ.kheap (specPtr t) = some (.tcb xt) := hσct ▸ hkt
  -- the send condition after the head
  obtain ⟨σh, hh, hsh, xh, yh', nh', hxh, hyh, hnsa⟩ : ∃ σ1, fl4ChargeHead (Z := Unit) σ.curSc used.bv σ =
      ({((), σ1)}, False) ∧ schedulable σ.curThread { σ1 with consumedTime := 0 } = true ∧
      ∃ x y n, σ1.kheap σ.curThread = some (.tcb x) ∧ σ1.kheap σ.curSc = some (.schedContext y n) ∧
        ¬ NoSendAtA { σ1 with consumedTime := 0 } σ.curThread y x := by
    unfold NoTimeoutA at hns
    push_neg at hns
    exact hns
  unfold NoSendAtA at hnsa
  push_neg at hnsa
  obtain ⟨hper, hvm, -⟩ := hnsa
  have hsch : ∀ σ1, fl4ChargeHead (Z := Unit) σ.curSc used.bv σ = ({((), σ1)}, False) →
      schedulable σ.curThread { σ1 with consumedTime := 0 } = true := fun σ1 h1 => by
    have e : σ1 = σh :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h1.symm.trans hh)))).2
    rw [e]; exact hsh
  -- the receiver
  obtain ⟨-, xs, -, hq', hQ, hB⟩ := J.ep.at_ep he hk
  have hdx : d ∈ xs := by
    have : specPtr d ∈ xs.map specPtr := by rw [← hq']; exact List.mem_cons_self
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy
  have hd : d ∈ Z.T := hQ.mem d hdx
  have hdst : (L.mem s (stA d)).val = 3 := (hB d hdx).1
  have hdb : L.mem s (Notif.tBlockA d) = ep := (hB d hdx).2
  obtain ⟨xd, hkd, rd⟩ := J.ep.tcb d hd
  obtain ⟨e', rep, dd, hstd⟩ := tsCode_three (rd.st.symm.trans hdst)
  have hdth : Z.th d = some .tcb := (J.sr.thT d).2 hd
  have hal := J.bufAlign0A hd hkd true
  obtain ⟨xt', hkt', -, hipc⟩ := I.tcb
  have ext : xt' = xt := KernelObject.tcb.inj (Option.some.inj (hkt'.symm.trans hkt))
  subst xt'
  have hdt : specPtr d ≠ specPtr t := fun e => by
    rw [e, hkt0] at hkd; cases hkd; rw [hstd] at hipc; simp [ipcQueuedThreadState] at hipc
  obtain ⟨x0, n0, hx0⟩ := I.sc
  have hctcs : specPtr t ≠ σ.curSc := fun e => by rw [e, hx0] at hkt0; cases hkt0
  have hdcs : specPtr d ≠ σ.curSc := fun e => by rw [e, hx0] at hkd; cases hkd
  have hepcs : specPtr ep ≠ σ.curSc := fun e => by rw [e, hx0] at hk; cases hk
  have hept : specPtr ep ≠ specPtr t := fun e => by rw [e, hkt0] at hk; cases hk
  let M : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr d
  let Nq : ObjRef → Prop := fun o => o = specPtr d
  let Post : S → State Unit → Prop := fun s3 τ3 =>
    SIKXA σ.idleThread M Nq false σ τ3 ∧ UFrA (BufBytesA (ipcBufOfA true xd)) σ τ3 ∧ SchedValidA τ3 ∧
    StIs (specPtr d) .running τ3 ∧
    (StIs (specPtr t) .inactive τ3 ∨ ∃ r, StIs (specPtr t) (.blockedOnReply r) τ3) ∧
    (∀ p, p ≠ specPtr t → ∀ x, σ.kheap p = some (.tcb x) → ∃ y, τ3.kheap p = some (.tcb y) ∧
      y.tcbFault = x.tcbFault) ∧
    EpStateRel Z.T E Rp Bf (L.mem s3) τ3 ∧
    WritesIn st s s3 (fun b => TmoFpA st Z m Rp Bf σ s t ep d b ∨ FaultWA t b) ∧
    runnable xt.tcbState = true ∧ QSendA σ τ3 ∧ τ3.consumedTime = 0 ∧
    xt.tcbState ≠ .ext .runningVM
  have SEND : ∀ s2 τ (sc : U64) (x : Tcb) (y : SchedContext) (n : Nat), ChargeHeadA st Z m κ used.bv s σ s2 τ →
      sc ∈ Z.C → L.cscW s2 = sc → σ.curSc = scNameA m sc → sc ≠ 0#u64 → L.mem s2 (scA (L.curW s2)) = sc →
      τ.kheap (specPtr (L.curW s2)) = some (.tcb x) → x.tcbSchedContext = some (scNameA m sc) →
      τ.kheap (scNameA m sc) = some (.schedContext y n) →
      sched.end_timeslice st ar s2 a true ⦃ r => r.2 = a ∧ ∃ τ3,
        fl4EndTimeslice (Z := Unit) true τ = ({((), τ3)}, False) ∧
        (∃ Q' R', YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ3) ∧ Post r.1 τ3 ⦄ := by
    intro s2 τ sc x y n CH hsc hcs hσsc sc0 hWordS hkx hBack h2
    obtain ⟨yh, nh, hHead, hτ⟩ := CH.head
    have hct2 : L.curW s2 = t := specPtr_inj (CH.sr.sch.curThread.symm.trans (CH.cur.trans hσct))
    rw [hct2] at hkx hWordS
    have τkh : τ.kheap = Function.update σ.kheap σ.curSc (some (.schedContext yh nh)) := by rw [hτ]; rfl
    have τfar : ∀ p, p ≠ σ.curSc → τ.kheap p = σ.kheap p := fun p hp => by
      rw [τkh, Function.update_of_ne hp]
    have τcsc : τ.kheap σ.curSc = some (.schedContext yh nh) := by rw [τkh, Function.update_self]
    have hkτ : τ.kheap (specPtr t) = some (.tcb xt) := by rw [τfar _ hctcs]; exact hkt0
    have ex : x = xt := KernelObject.tcb.inj (Option.some.inj (hkx.symm.trans hkτ))
    subst x
    rw [← hσsc] at h2
    obtain ⟨ey, en⟩ := KernelObject.schedContext.inj (Option.some.inj (h2.symm.trans τcsc))
    subst y n
    -- the head's state is `σh`
    have eσh : σh = updKSc σ σ.curSc (.schedContext yh nh) :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hh.symm.trans hHead)))).2
    have exh : xh = xt := by
      rw [eσh, updKSc_kheap, Function.update_of_ne (hσct ▸ hctcs), hkt] at hxh
      exact (KernelObject.tcb.inj (Option.some.inj hxh)).symm
    have eyh : yh' = yh := by
      rw [eσh, updKSc_kheap, Function.update_self] at hyh
      exact (KernelObject.schedContext.inj (Option.some.inj hyh)).1.symm
    subst xh yh'
    -- the SC keep at the head
    obtain ⟨z', hz', hrep', hyf', htcb', hrm', hne'⟩ := CH.keep.1 _ x0 n0 hx0
    rw [τcsc] at hz'
    obtain ⟨e1, e2⟩ := KernelObject.schedContext.inj (Option.some.inj hz')
    subst z' n0
    have hact0 : scActive x0 = true := CH.act x0 nh hx0
    have hScIpc : ScIpcA σ.idleThread false σ.curSc x0 yh :=
      ⟨hyf', hrm', hne' hact0, fun _ => ⟨htcb', hrep'⟩, Or.inl htcb', fun _ => hrep'⟩
    -- the current thread
    have hRunS : schedulable (specPtr t) τ = true := by have := CH.run; rwa [CH.cur, hσct] at this
    obtain ⟨-, nrelτ, xr, hxr, hrunr⟩ := schedulable_actA hRunS
    have exr : xr = xt := KernelObject.tcb.inj (Option.some.inj (hxr.symm.trans hkτ))
    subst xr
    have hnI : specPtr t ≠ σ.idleThread := fun e => by
      obtain ⟨xi, hxi, hsi⟩ := J.sinv.idleTcb
      rw [← e, hkt0] at hxi; cases hxi; rw [hsi] at hrunr; cases hrunr
    have hxsc : xt.tcbSchedContext = some σ.curSc := by rw [hσsc]; exact hBack
    obtain ⟨z0, j0, hz0, ho0⟩ := J.sr.inv.back _ _ _ hkt0 hxsc
    obtain ⟨e3, e4⟩ := KernelObject.schedContext.inj (Option.some.inj (hz0.symm.trans hx0))
    subst z0 j0
    have hcsNI : σ.curSc ≠ idleScPtr := fun e => by
      obtain ⟨xi, yi, ki, -, -, hyi, hti⟩ := J.sinv.idleSc
      rw [← e, hx0] at hyi; cases hyi
      exact hnI (Option.some.inj (ho0.symm.trans hti))
    have hname : scNameA m sc = specPtr sc := by
      have h' := hσsc
      unfold scNameA at h' ⊢
      by_cases hi : specPtr sc = m.idleScOf m.curCore
      · rw [if_pos hi] at h'; exact absurd h' hcsNI
      · rw [if_neg hi]
    -- the scheduler frame and the facts at the head's state
    have FR : SchedFrameA σ τ := by
      rw [hτ]
      exact PreO.trans (SchedFrameA.upd_sc (y' := yh) hx0) (SchedFrameA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl)
    have tw2 : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s2 (wa u K) = L.mem s (wa u K) :=
      fun u hu K h1 h2 h3 => CH.frame.wr.mem_eq (field_aligned (J.sr.core.tcbs u hu) h1 h2)
        (tcbNotMWrA J.sr.toSchedSRN hu h1 h3)
    obtain ⟨-, HE2, -, -, -, -⟩ := mcsStepFramesA J.iplaced J.ipcPlace J.sr.toSchedSRN CH.frame FR.2.2
      (fun q' y' k' hy' => by
        obtain ⟨y'', hy'', hr, hyf, -⟩ := CH.keep.1 q' y' k' hy'
        exact ⟨y'', hy'', hr, hyf⟩)
      J.ntfn J.ep J.reply J.mcp J.yieldRel
    have slotK : ∀ y, IsSlotA Z.th y → capAtA (L.mem s2) y = capAtA (L.mem s) y := by
      intro y hy
      obtain ⟨h32, hfit⟩ := IsSlotA.al32 J.sr.place hy
      have al : Aligned y := by unfold Aligned; omega
      have v8 : (wa y 8#u64).val = y.val + 8 := by
        rw [wa_valm]
        have h8 : (8#u64 : U64).val = 8 := by simp
        omega
      have al8 : Aligned (wa y 8#u64) := by unfold Aligned; rw [v8]; omega
      unfold capAtA
      rw [CH.frame.wr.mem_eq al (fun h => J.slot_offStepA hy (le_refl _) (by omega) (Or.inl h)),
        CH.frame.wr.mem_eq al8 (fun h => J.slot_offStepA hy (by omega) (by omega) (Or.inl h))]
    have hSt2 : StateRelA Z.th (L.mem s2) τ := by
      have h := J.j.1.st.congrA (mem' := L.mem s2) fun y hy => slotK y (slotW_isSlot J.sr.place hy)
      refine ⟨fun p r hp => ?_, fun u hu => ?_⟩
      · obtain ⟨cs, h1, h2', h3⟩ := h.cnode p r hp
        have hne : specPtr p ≠ σ.curSc := fun e => by rw [e, hx0] at h1; cases h1
        exact ⟨cs, by rw [τfar _ hne]; exact h1, h2', h3⟩
      · obtain ⟨x1, h1, h2'⟩ := h.tcb u hu
        exact ⟨x1, CH.keep.2 _ _ h1, h2'⟩
    have hV2 : SlotsValidA Z.th (L.mem s2) := fun y hy => by rw [slotK y hy]; exact J.j.1.cv y hy
    have hC2 : BufCover st Z.T Bf s2 τ :=
      BufCover.frameK J.bufCover (fun u hu => by rw [ibWordA_eq]; exact tw2 u hu (3512#u64) (by decide) (by decide) (by decide))
        (fun u hu => by
          show capAtA (L.mem s2) (sbWordA u) = capAtA (L.mem s) (sbWordA u)
          unfold capAtA
          rw [sbWordA8_eq, sbWordA_eq, tw2 u hu (64#u64) (by decide) (by decide) (by decide),
            tw2 u hu (72#u64) (by decide) (by decide) (by decide)])
        (fun u hu => let ⟨x1, hx1, _⟩ := J.ep.tcb u hu; ⟨x1, hx1⟩)
        (fun p x1 hx1 => ⟨x1, CH.keep.2 p x1 hx1, rfl, rfl⟩)
    have hN2 : BufNativeA Z.T (L.mem s2) :=
      J.bufNative.writesIn J.iplaced.e.tcb CH.frame.wr fun u hu K hK =>
        tcbNotMWrA J.sr.toSchedSRN hu (by rcases hK with rfl | rfl <;> decide)
          (by rcases hK with rfl | rfl <;> decide)
    have hkdτ : τ.kheap (specPtr d) = some (.tcb xd) := by rw [τfar _ hdcs]; exact hkd
    have hkτ' : τ.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q))) := by
      rw [τfar _ hepcs]; exact hk
    have hu2 : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) τ := by
      intro rp hrp k hk'
      have h0 := J.bufFrameA hd hkd true rp hrp k hk'
      have h1 := inUserFrame_updK (o' := .schedContext yh nh) hx0 (fun _ h => by cases h) _ h0
      rw [hτ]; exact h1
    have hrep2 : RepOKA τ (specPtr d) := by
      intro x1 hx1 e0 r dd' hst'
      rw [τfar _ hdcs] at hx1
      obtain ⟨xr', hkr, hbk⟩ := J.repOKA hd x1 hx1 e0 r dd' hst'
      exact ⟨xr', by rw [τfar _ (fun e => by rw [e, hx0] at hkr; cases hkr)]; exact hkr, hbk⟩
    have hon2 : L.mem s2 (affA d) = L.cpu s2 := by
      have x1 := hCs _ (CH.sr.core.aff d hd)
      have y1 := hCs _ CH.sr.sch.cpuCs
      exact UScalar.eq_of_val_eq (by omega)
    have hni2 : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c := fun c hc e => by
      obtain ⟨y1, hy1, hs1⟩ := J.sidle.f3 c hc
      rw [← e, hkt0] at hy1; cases hy1; rw [hs1] at hrunr; cases hrunr
    have hSnd : SndRunA τ (specPtr t) xt := by
      refine ⟨hrunr, ⟨fun dm pr hm => ?_, nrelτ⟩, fun u hu => ?_, ?_⟩
      · rw [hτ] at hm
        exact P.notReady dm pr (by rw [hσct]; exact hm)
      · rw [hτ] at hu; exact absurd hu (noSwitch u)
      · rw [hτ]; exact hnI
    have hD2 : DonA τ (specPtr t) xt := by
      intro c hc
      rw [hxsc] at hc
      cases hc
      refine ⟨hcsNI, fun y' k' hy' => ?_⟩
      rw [τcsc] at hy'; cases hy'
      rw [htcb', ho0]
    have H2' : SchedSRB st Z m κ s2 τ (specPtr t) := by rw [← hσct, ← CH.cur]; exact CH.sr
    have hcap2 : obj.Slot.cap st slot s2 = ok (.Endpoint ep hbg sd rv g gr) := by
      rw [capA_eq, show capA st s2 slot = capA st s slot from slotK slot hsl, hcap]
    have hgc2 : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) τ =
        ({(.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr), τ)}, False) := getCap_tcb_eqA hkτ hgc
    refine WP.spec_mono (end_timeslice_sendRecvA (st := st) (ar := ar) (N := N) a J.ipcPlace J.iplaced.e HE2
      J.sr.place hSt2 hV2 hC2 hN2 J.slotOffEwA hmax htu hconv H2' CH.stq CH.mcp CH.yr htZ hsc sc0 hct2 hcs
      (CH.csc.trans hσsc) hname hWordS hkτ hBack hvm hSnd hD2 (by rw [← hσsc]; exact τcsc) hper hslot hcap2 hgc2
      he hkτ' hd hkdτ hu2 hal hrep2 hon2 hni2) ?_
    rintro ⟨s3, a3⟩ ⟨ha3, τ3, het, -, hsi, hQ3, HE3, hw, -⟩
    refine ⟨ha3, τ3, het, hQ3, ?_⟩
    -- the spec steps from the faulted state
    let x1 : Tcb := { xt with tcbFault := some (.timeout yh.scBadge) }
    let σ1 := updK τ (specPtr t) (.tcb x1)
    have hsi' : sendIpc (Z := Unit) true false hbg.bv g gr false (specPtr t) (specPtr ep) σ1 =
        ({((), τ3)}, False) := hsi
    have hmem : ((), τ3) ∈ (sendIpc (Z := Unit) true false hbg.bv g gr false (specPtr t) (specPtr ep) σ1).1 := by
      rw [hsi']; exact Set.mem_singleton _
    have far1 : ∀ p, p ≠ specPtr t → σ1.kheap p = τ.kheap p := fun p hp => by simp [σ1, updK, hp]
    have hkt1 : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [σ1, updK]
    have hk1 : σ1.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q))) := by
      rw [far1 _ hept]; exact hkτ'
    have hkd1 : σ1.kheap (specPtr d) = some (.tcb xd) := by rw [far1 _ hdt]; exact hkdτ
    have hSt1 : StateRelA Z.th (L.mem s2) σ1 := by
      refine ⟨fun p r hp => ?_, fun u hu => ?_⟩
      · obtain ⟨cs, h1, h2', h3⟩ := hSt2.cnode p r hp
        have hne : specPtr p ≠ specPtr t := fun e => by rw [e, hkτ] at h1; cases h1
        exact ⟨cs, by rw [far1 _ hne]; exact h1, h2', h3⟩
      · obtain ⟨x2, h1, h2'⟩ := hSt2.tcb u hu
        by_cases e : specPtr u = specPtr t
        · rw [e] at h1
          have e5 : x2 = xt := KernelObject.tcb.inj (Option.some.inj (h1.symm.trans hkτ))
          subst x2
          exact ⟨x1, by rw [e]; exact hkt1, h2'⟩
        · exact ⟨x2, by rw [far1 _ e]; exact h1, h2'⟩
    have hD1 : DonA σ1 (specPtr t) x1 := fun sc' hs' =>
      ⟨(hD2 sc' hs').1, fun y' k hy' => (hD2 sc' hs').2 y' k (by
        have hne : sc' ≠ specPtr t := fun e => by rw [e, hkt1] at hy'; cases hy'
        rwa [far1 _ hne] at hy')⟩
    have hdI : specPtr d ≠ σ.idleThread := fun e => by
      obtain ⟨xi, hxi, hsi'⟩ := J.sinv.idleTcb
      rw [← e, hkd] at hxi; cases hxi; rw [hstd] at hsi'; cases hsi'
    have K2 : SIKA σ.idleThread M Nq false σ1 τ3 :=
      sendIpc_recv_sikFA (i := σ.idleThread) (M := M) (N := Nq) J.sr.place s2 hSt1 hV2 hdth hk1 hkt1 hkd1 hal
        true false hbg.bv g gr false (Or.inr ⟨_, rfl⟩) (Or.inl rfl) (Or.inr rfl) rfl hnI hdI hD1
        (fun h => by cases h) (fun _ => rfl) _ hmem
    have Qs : QSendA σ τ3 := by
      have Qh : QKeepA σ τ :=
        (QKeepA.upd hx0 (QObjA.ofSc (y := yh) fun h =>
          ⟨by rwa [hrep'] at h, fun a => (scActive_of_maxA hrm').trans a⟩)).trans (QKeepA.of_kheap τkh ⟨by rw [hτ]; rfl, by rw [hτ]; rfl, by rw [hτ]; rfl, by rw [hτ]; rfl⟩)
      have Qf : QKeepA τ σ1 := (QKeepA.upd hkτ (QObjA.ofTcb (y := x1) rfl)).trans (QKeepA.of_kheap rfl ⟨rfl, rfl, rfl, rfl⟩)
      have Q2 : QSendA σ1 τ3 :=
        sendIpc_recv_qsA (i := σ.idleThread) (M := M) (N := Nq) J.sr.place s2 hSt1 hV2 hdth hk1 hkt1 hkd1 hal
          true false hbg.bv g gr false (Or.inr ⟨_, rfl⟩) (Or.inl rfl) (Or.inr rfl) rfl hnI hdI hD1
          (fun h => by cases h) (fun h => by cases h)
          (fun e' r dd h => by
            obtain ⟨xr, k, b⟩ := hrep2 xd hkdτ e' r dd h
            exact ⟨xr, by rw [far1 _ (fun e => by rw [e, hkτ] at k; cases k)]; exact k, by rw [b]; simp⟩) _ hmem
      exact ((Qh.trans Qf).toSend).trans Q2
    have U2 : UFrA (BufBytesA (ipcBufOfA true xd)) σ1 τ3 :=
      sendIpc_recv_ufrFA J.sr.place s2 hSt1 hV2 hdth hk1 hkt1 hkd1 hal true false hbg.bv g gr false
        (Or.inr ⟨_, rfl⟩) _ hmem
    have rdy : IdleRdyA σ → IdleRdyA τ := fun g z k h => by
      have ht : τ.curTime = σ.curTime := by rw [hτ]; rfl
      rw [ht]
      rw [τkh, Function.update_of_ne (Ne.symm hcsNI)] at h
      exact g z k h
    have SH : ChargeShapeA σ τ :=
      ⟨CH.cur, by rw [hτ]; rfl, CH.csc, by rw [hτ]; rfl, ⟨yh, nh, τkh⟩,
        Or.inl ⟨by rw [hτ]; rfl, by rw [hτ]; rfl, by rw [hτ]; rfl⟩, rdy,
        ⟨by rw [hτ]; rfl, by rw [hτ]; rfl, by rw [hτ]; rfl, by rw [hτ]; rfl⟩⟩
    have SV1 : SchedValidA σ1 := Sched.SchedValidA.faultA (J.schedValid.chargeA SH CH.keep FR) hkτ _
    have RQ1 : RqDomPrio σ1 := rqDomPrio_faultA (fun g' d' q'' y' hy' hm =>
      rqDomPrio_of_schedA J.sr g' d' q'' y' (chargeTcbBackA CH.keep FR hy') (by rw [hτ] at hm; exact hm)) hkτ _
    have actT1 : ActTcbA σ1 (specPtr t) :=
      ⟨x1, σ.curSc, hkt1, hxsc, yh, nh, by rw [far1 _ hctcs.symm]; exact τcsc,
        (scActive_of_maxA hrm').trans hact0⟩
    have hbr : (false = false ∧ false = false ∧ x1.tcbFault = none) ∨
        ((false = true ∨ x1.tcbFault ≠ none) ∧ ((g = false ∧ gr = false) ∨ rep = none)) ∨
        ((false = true ∨ x1.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ specPtr t ≠ specPtr d ∧
          ActTcbA σ1 (specPtr t) ∧ (false = true → xd.tcbSchedContext = none)) ∨
        ((false = true ∨ x1.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ false = true ∧
          specPtr t ≠ specPtr d ∧ xd.tcbSchedContext ≠ none ∧ ActTcbA σ1 (specPtr t)) := by
      by_cases hg' : g = true ∨ gr = true
      · by_cases hr : rep = none
        · exact Or.inr (Or.inl ⟨Or.inr (by simp [x1]), Or.inr hr⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (by simp [x1]), hg', hr, hdt.symm, actT1, fun h => by cases h⟩))
      · refine Or.inr (Or.inl ⟨Or.inr (by simp [x1]), Or.inl ?_⟩)
        simp only [not_or, Bool.not_eq_true] at hg'
        exact hg'
    have SV3 : SchedValidA τ3 :=
      sendIpc_recv_schedValidFA J.sr.place s2 hSt1 hV2 hdth hk1 hkt1 hkd1 hal true false hbg.bv g gr false
        (Or.inr ⟨_, rfl⟩) hstd (hbr.imp id (Or.imp id (Or.imp id Or.inl))) SV1 RQ1 _ hmem
    have run3 : StIs (specPtr d) .running τ3 := sendIpc_recv_runningA hk1 true false hbg.bv g gr false _ hmem
    have snd3 := sendIpc_fault_senderA J.sr.place s2 hSt1 hV2 hdth hk1 hkt1 hkd1 hal hstd hdt.symm
      (by simp [x1]) true hbg.bv g gr (Or.inr ⟨_, rfl⟩) _ hmem
    have K13 : SIKXA σ.idleThread M Nq false σ τ3 :=
      (SIKXA.headFaultA hx0 hkt0 hScIpc hcsNI hτ _).transS K2
    have U13 : UFrA (BufBytesA (ipcBufOfA true xd)) σ τ3 :=
      PreO.trans (PreO.trans (UFrA.of_fr FR) (UFrA.of_fr (SchedFrameA.upd_tcb (x' := x1) hkτ ⟨rfl, rfl, rfl⟩))) U2
    have fault3 : ∀ p, p ≠ specPtr t → ∀ x', σ.kheap p = some (.tcb x') → ∃ y', τ3.kheap p = some (.tcb y') ∧
        y'.tcbFault = x'.tcbFault := fun p hp x' hx' => by
      have hpcs : p ≠ σ.curSc := fun e => by rw [e, hx0] at hx'; cases hx'
      obtain ⟨y', hy', g'⟩ := K2.tcbF (show σ1.kheap p = some (.tcb x') by rw [far1 p hp, τfar p hpcs]; exact hx')
      exact ⟨y', hy', g'.fault⟩
    -- the write set from the entry state
    have tmoBack : ∀ b, TmoFpA st Z m Rp Bf τ s2 t ep d b → TmoFpA st Z m Rp Bf σ s t ep d b := by
      intro b h
      rcases h with ((h1 | ⟨w, hw', hb', hl⟩ | h3 | h4) | h5 | h6 | h7 | h8) | h9
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨w, hw',
          (tw2 w hw' (3336#u64) (by decide) (by decide) (by decide)).symm.trans hb', hl⟩)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h4))))
      · exact Or.inl (Or.inr (Or.inl h5))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h6)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl CH.frame.sz CH.frame.wr.1 h8)))))
      · exact Or.inr h9
    have w13 : WritesIn st s s3 (fun b => TmoFpA st Z m Rp Bf σ s t ep d b ∨ FaultWA t b) :=
      (CH.frame.wr.trans hw).mono fun b h => h.elim
        (fun h => Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        (fun h => h.elim Or.inr (fun h => Or.inl (tmoBack b h)))
    exact ⟨K13, U13, SV3, run3, snd3, fault3, HE3, w13, hrunr, Qs, by rw [K2.frame]; simp [σ1, updK, hτ], hvm⟩
  refine WP.spec_mono (WP.spec_and (charge_budget_sendFrA (ar := ar) E0 I Idle P a hag hMin hLimit used hsch
    (Post := Post) SEND) hP1) ?_
  rintro ⟨s4, a4⟩ ⟨⟨ha4, s2, τ, s3, τ3, τ4, Q3, R3, Q4, -, -, H3, hP3, hres, hcb, H4, hk4, -, -, hm4, -, hc43, -, f4⟩,
    sysl, symL, bxi⟩
  dsimp only at ha4 H4 sysl symL bxi f4
  subst ha4
  obtain ⟨K13, U13, SV3, run3, snd3, fault3, HE3, w13, hrunx, Q13, hc3, hnvm⟩ := hP3
  have hmem4 : ((), τ4) ∈ (reschedReprogA τ3).1 := by rw [hres]; exact Set.mem_singleton _
  have Q14 : QSendA σ τ4 :=
    Q13.trans ((show PresR QKeepA reschedReprogA by unfold reschedReprogA; qpres) τ3 _ hmem4).toSend
  have K14 : SIKXA σ.idleThread M Nq false σ τ4 := K13.transS (reschedReprog_sikA hmem4)
  have U14 : UFrA (BufBytesA (ipcBufOfA true xd)) σ τ4 := PreO.trans U13 (UFrA.of_fr (reschedReprog_frameA hmem4))
  have SV4 := reschedReprog_svA SV3 hmem4
  have kb3 : L.ksb s3 = L.ksb s := w13.1
  have w14 : WritesIn st s s4 (fun b => TmoFpA st Z m Rp Bf σ s t ep d b ∨ FaultWA t b) :=
    (w13.trans f4.wr).mono fun b h => h.elim id fun h =>
      Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl U13.2.1 kb3 h))))))
  have w14I : WritesIn st s s4 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ FaultWA t b) :=
    w14.mono fun b h => Or.imp (tmoFpA_splitA J.iplaced.e.tcb htZ he hd) id h
  have w14N : WritesIn st s s4 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    w14I.mono fun b h => Or.elim h
      (fun h => Or.elim h (ewrite_stepNA_buf J.sr.core.tcbs) (fun h => Or.inl (Or.inl (Or.inl h))))
      (fun h => Or.inl (Or.inl (Or.inr (faultTcbStepA J.sr.core.tcbs htZ h))))
  have HE4 : EpStateRel Z.T E Rp Bf (L.mem s4) τ4 := by
    obtain ⟨FE, VIEW⟩ := epFrameOfMcsA H3.sched.toSchedSRN J.ipcPlace f4 (by rw [hm4])
    exact HE3.frame J.iplaced.e FE VIEW
  have wk : NtfnWaitKeepA Z.T N (L.mem s) (L.mem s4) :=
    J.ntfnWait_sendXA (W := True) htZ htZ he hd hdb (w14.mono fun b h => Or.elim h
      (fun h => Or.inl (Or.elim h (fun h => Or.inl h) (fun h => Or.inr (Or.inr ⟨t, htZ, h⟩)))) Or.inr)
  -- the movers
  have hdI : specPtr d ≠ σ.idleThread := fun e => by
    obtain ⟨xi, hxi, hsi'⟩ := J.sinv.idleTcb
    rw [← e, hkd] at hxi; cases hxi; rw [hstd] at hsi'; cases hsi'
  have hnI : specPtr t ≠ σ.idleThread := fun e => by
    obtain ⟨xi, hxi, hsi'⟩ := J.sinv.idleTcb
    rw [← e, hkt0] at hxi; cases hxi; rw [hsi'] at hrunx; cases hrunx
  have notM : ∀ c < fl4A64Platform.numNodes, ¬ M (m.idleThreadOf c) := by
    intro c hc h
    obtain ⟨y1, hy1, hs1⟩ := J.sidle.f3 c hc
    rcases h with h | h
    · rw [h, hkt0] at hy1; cases hy1; rw [hs1] at hrunx; cases hrunx
    · rw [h, hkd] at hy1; cases hy1; rw [hstd] at hs1; cases hs1
  have run4 : ∀ z, τ4.kheap (specPtr d) = some (.tcb z) → z.tcbState = .running := fun z hz =>
    run3 z (by rw [← hk4]; exact hz)
  have afterM : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, τ4.kheap (specPtr u) = some (.tcb x) →
      Fl4SpecA64.epBlocked x.tcbState = none ∧ ∀ p, x.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x hx
    rcases hu with h | h
    · rw [h, hk4] at hx
      rcases snd3 with h3 | ⟨r, h3⟩
      · rw [h3 x hx]; exact ⟨rfl, fun _ h => by cases h⟩
      · rw [h3 x hx]; exact ⟨rfl, fun _ h => by cases h⟩
    · rw [h] at hx
      rw [run4 x hx]; exact ⟨rfl, fun _ h => by cases h⟩
  have hMs : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
      ∀ p, x.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x hx p hp
    rcases hu with h | h
    · rw [h, hkt0] at hx; cases hx; rw [hp] at hrunx; cases hrunx
    · rw [h, hkd] at hx; cases hx; rw [hstd] at hp; cases hp
  have hMq : ∀ y, M y → ∀ dm pr, y ∉ σ.readyQueues dm pr := by
    intro y hy dm pr hm
    rcases hy with rfl | rfl
    · exact P.notReady dm pr (by rw [hσct]; exact hm)
    · obtain ⟨x, hx, hr⟩ := J.sinv.rq dm pr _ hm
      rw [hkd] at hx; cases hx; rw [hstd] at hr; cases hr
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (Fl4ProofsA64.P1.stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h'
    rcases hu with e | e <;> rw [specPtr_inj e] at h'
    · have code := (J.ep.at_tcb htZ hkt0).st
      rw [h'] at code
      have h8 : (sched.TS_RUNNING_VM : U64).val = 8 := by unfold sched.TS_RUNNING_VM; rfl
      rw [h8] at code
      have key : ∀ ts : ThreadState, ts ≠ .ext .runningVM → tsCode ts ≠ 8 := fun ts => by
        cases ts with
        | ext e => cases e; exact fun h => (h rfl).elim
        | _ => intro _ h; simp [tsCode] at h
      exact key _ hnvm code.symm
    · rw [h'] at hdst; revert hdst; unfold sched.TS_RUNNING_VM; decide
  have sinv : SInvXA τ4 m fl4A64Platform.numNodes :=
    K14.sinv J.sinv notM (fun h => h.elim (fun e => hnI e.symm) (fun e => hdI e.symm)) hMq
      (fun y hy => by
        cases hy
        exact ⟨by rw [hσct]; exact hdt, hdI, fun c hc e => notM c hc (Or.inr e), fun z hz => by
          rw [run4 z hz]; rfl⟩)
      (fun y hy => by cases hy; exact ⟨xd, hkd⟩) noSwitch
      (fun y hy hr => by
        rcases hy with rfl | rfl
        · exact I.notRel (by rw [hσct]; exact hr)
        · obtain ⟨x, hx, hrn⟩ := J.sinv.rlsRun _ hr; rw [hkd] at hx; cases hx; rw [hstd] at hrn; cases hrn)
      (Or.inr (hc43.trans hc3)) (J.sidle.rdyA J.sinv)
      (by
        have F3 := K13.faultStA J.sinv.faultSt
          (fun p hp x y hx hy => by
            obtain ⟨y', hy', e⟩ := fault3 p (fun e => hp (Or.inl e)) x hx
            rw [hy] at hy'; cases hy'; exact e)
          (fun p hp y hy hf => by
            rcases hp with rfl | rfl
            · rcases snd3 with h3 | ⟨r, h3⟩
              · rw [h3 y hy]; exact Or.inr (Or.inr rfl)
              · rw [h3 y hy]; exact Or.inr (Or.inl ⟨_, rfl⟩)
            · obtain ⟨y', hy', e⟩ := fault3 _ hdt xd hkd
              rw [hy] at hy'; cases hy'
              exact absurd (e.trans (FaultStOkA.none J.sinv.faultSt hkd (by
                rw [hstd]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h))) hf)
        unfold FaultStOkA at F3 ⊢; rw [hk4]; exact F3)
  have idle : IdleNoFaultA m τ4 := fun c hc => by
    obtain ⟨x, hx, hf⟩ := J.idleNoFault c hc
    obtain ⟨y, hy, e⟩ := fault3 _ (fun e => notM c hc (Or.inl e)) x hx
    exact ⟨y, by rw [hk4]; exact hy, e.trans hf⟩
  have cur4 : τ4.curThread = σ.curThread := by rw [K14.frame]
  have nr4 : ∀ x, τ4.kheap τ4.curThread = some (.tcb x) → runnable x.tcbState = false := by
    intro x hx
    rw [cur4, hσct, hk4] at hx
    rcases snd3 with h3 | ⟨r, h3⟩ <;> rw [h3 x hx] <;> rfl
  refine ⟨τ4, hcb, rfl, ⟨Q4, R3, Z.curOf, Z.curScOf, ?_⟩, cur4, nr4⟩
  exact J.of_ipcStepUXA (Q := Q4) (Rl := R3) (curOf := Z.curOf) (curScOf := Z.curScOf) w14N U14.1 U14.2.1 Q14
    (J.specZero_of_recvBufA hd hkd U14.2.2) (fun _ _ => rfl) bxi sysl symL
    (J.sys.ent.user.ksb w14.1) (J.j7_stepNUA w14N hXv7 τ4) H4.sched HE4
    (J.ntfn_ipcXA (w14I.mono fun _ h => h.imp id Or.inl) htZ K14 HE4 wk hMs (fun u hu hm x hx => (afterM u hu hm x hx).2))
    (J.reply_ipcXA w14I htZ K14) J.deadExt.reply (SIKXA.ipcKeepN K14) idle (J.tw_ipcXA (w14I.mono fun _ h => h.imp id Or.inl) htZ) sinv
    (K14.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.runVcpu_ipcXA (w14I.mono fun _ h => h.imp id Or.inl) htZ K14 HE4 hMv) (J.blkQ_ipcXA K14 HE4 wk afterM) SV4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- **The record across `charge_budget … true` taking the timeout send to a waiting receiver** (module docstring). -/
theorem JStage3A.chargeSendRecvA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s)
    (hXv7 : ∀ Pt Ub, FrUb st Ub OS s → VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      ∀ b, VsR (L.ksb s) Pt b → ¬ BufW Bf b)
    (used : U64) (hns : ¬ NoTimeoutA used.bv σ)
    {xt : Tcb} (hkt : σ.kheap σ.curThread = some (.tcb xt))
    {slot ep hbg : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot) (hsl : IsSlotA Z.th slot)
    (hcap : capA st s slot = .Endpoint ep hbg sd rv g gr)
    (hgc : tcbCnodeMap xt (tcbCnodeIndex 4) = some (.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr)))
    (he : ep ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q)))) :
    sched.charge_budget st ar s a used true ⦃ r => ∃ τ,
      fl4ChargeBudget (Z := Unit) used.bv true σ = ({((), τ)}, False) ∧ r.2 = a ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m r.1 r.2 τ ∧
      τ.curThread = σ.curThread ∧ ∀ x, τ.kheap τ.curThread = some (.tcb x) → runnable x.tcbState = false ⦄ := by
  have P := J.budgetPlaceA hcore hni En.act
  exact J.chargeSendRecvCoreA noSwitch I Idle hcore hni hCs one hag hMin hLimit hmax htu hconv P.notReady used
    (J.chargeP1A hA En used true) hXv7 hns hkt hslot hsl hcap hgc he hk

end

end

end Fl4ProofsA64.P3
