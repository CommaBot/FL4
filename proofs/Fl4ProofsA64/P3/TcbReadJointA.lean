/-
P3 (AArch64): TCB Stage-3 integration, ReadRegisters Call without source suspension.

* **`restartCaller_jointA`**: FL4's `tcb.restart_caller` (the caller's `TS_RESTART` write and
  `schedule_tcb`) refines `setThreadState cur .restart`, keeping `SchedSRA` at the same `Z`,
  `StEqA`, `EpStateRel`, the typed-heap/slot facts, `BufCover` and `BufNativeA`, the current
  thread, and the caller's TCB `{x with tcbState := .restart}`. The writes are the state word
  and the current core's action word, so the IRQ-node region is unchanged.
* **`tcbReadRegisters_callPerformJA`**: `tcbReadRegisters_callPerformA` with the endpoint
  scheduler interface over the merged relation `IpcSchedRelA` (`schedOpsEAOfPlacementA`) in
  place of the TCB line's `O : SchedOpsEA … (SchedSRA st Z m κ)`: the restart/reschedule tails
  of that interface move the queue ghosts, so the instance exists over `IpcSchedRelA`.
* **`tcbReadRegisters_callJointA`**: the two composed from the pre-Restart joint state.

[J] (TCB obligations 1–9, now discharged here from JOIN + MCS): the interface, the placement,
`EpStateRel`/`SchedSRA`/`StEqA`/`StateRelA`/`BufCover`/`BufNativeA` after Restart, the source
distinct from the current thread after Restart, the typed caller. Remaining caller premises:
`hu` (the caller's receive-buffer frames, S3 user-memory relation), `hoff` (slot words off the
endpoint writes, as the Reply producer).
-/
import Fl4ProofsA64.P3.TcbInvokeReadCallPerformA
import Fl4ProofsA64.P3.ReplyXferFactsA
import Fl4ProofsA64.P3.ReplyRunExA
import Fl4ProofsA64.P3.IpcScPushTopA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

private theorem restartStepNbA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) {ts : ThreadState}
    (hr : runnable x.tcbState = true) (hn : runnable ts = true) :
    NoBlockESc σ (updKSc σ p (.tcb { x with tcbState := ts })) := by
  have hh : (updKSc σ p (.tcb { x with tcbState := ts })).kheap p = some (.tcb { x with tcbState := ts }) := by
    simp [updKSc]
  have far : ∀ q, q ≠ p → (updKSc σ p (.tcb { x with tcbState := ts })).kheap q = σ.kheap q :=
    fun q hq => by simp [updKSc, hq]
  intro q y z h1 h2
  by_cases e : q = p
  · subst q
    rw [hk] at h1
    rw [hh] at h2
    cases h1
    cases h2
    have hni : x.tcbState ≠ .idleThreadState := by
      intro e
      rw [e] at hr
      cases hr
    exact Or.inr (Or.inl ⟨hn, hni, Or.inl (Or.inl hr)⟩)
  · rw [far _ e, h1] at h2
    cases h2
    exact Or.inl ⟨rfl, id⟩

private theorem stsActA_kheapRA (σ : State Unit) (p : ObjRef) : (stsActA σ p).kheap = σ.kheap := by
  unfold stsActA
  split <;> rfl

private theorem stsActA_curRA (σ : State Unit) (p : ObjRef) : (stsActA σ p).curThread = σ.curThread := by
  unfold stsActA
  split <;> rfl

private theorem stsActA_memRA (σ : State Unit) (p : ObjRef) :
    (stsActA σ p).machineState.underlyingMemory = σ.machineState.underlyingMemory := by
  unfold stsActA
  split <;> rfl

private theorem runnableNotWaitingRA {ts : ThreadState} (hr : runnable ts = true) :
    Notif.tsCode ts ≠ 3 ∧ Notif.tsCode ts ≠ 4 ∧ Notif.tsCode ts ≠ 6 := by
  cases ts <;> simp [runnable, Notif.tsCode] at hr ⊢

private theorem updK_eqRA (σ : State Unit) (p : ObjRef) (o : KernelObject) :
    Notif.updK σ p o = updKSc σ p o := rfl

private theorem stsAct_eqRA (σ : State Unit) (p : ObjRef) : Notif.stsAct σ p = stsActA σ p := rfl

/-- The scheduler relation after the caller's state word. -/
private theorem restartSchedRA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {x : Tcb} (hx : σ.kheap (specPtr (L.curW s)) = some (.tcb x)) (hr : runnable x.tcbState = true) :
    SchedSRA st Z m κ (L.wr s (stA (L.curW s)) sched.TS_RESTART)
        (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart })) ∧
      StEqA Z.T (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART))
        (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart })) := by
  have ht : L.curW s ∈ Z.T := H.curT
  have hal : Aligned (stA (L.curW s)) := by
    rw [stA_eq]
    exact field_aligned (H.core.tcbs _ ht) (by simp) (by simp)
  have code : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  have w1 : WritesIn st s (L.wr s (stA (L.curW s)) sched.TS_RESTART) (· = stA (L.curW s)) := writesIn_wr hal
  obtain ⟨hS, -, -⟩ := setStateStepExA hx (ts := .restart) rfl H.run H.rd
  refine ⟨H.stable w1 (fun _ e => e ▸ stateOffExA H.toSchedSRN ht) hS (restartStepNbA hx hr rfl), ?_⟩
  intro u hu y hy
  by_cases e : u = L.curW s
  · subst u
    rw [updKSc_kheap, Function.update_self] at hy
    cases hy
    rw [L.mem_wr_same hal]
    exact code
  · have hne : specPtr u ≠ specPtr (L.curW s) := fun eq => e (specPtr_inj eq)
    rw [updKSc_kheap, Function.update_of_ne hne] at hy
    have hne' : stA u ≠ stA (L.curW s) := by
      rw [stA_eq, stA_eq]
      exact field_ne (H.core.tcbs u hu) (H.core.tcbs _ ht) (by simp) (by simp) (fun e' => absurd e' e)
    have ha : Aligned (stA u) := by
      rw [stA_eq]
      exact field_aligned (H.core.tcbs u hu) (by simp) (by simp)
    rw [w1.mem_eq ha hne']
    exact hst u hu y hy

/-- A runnable TCB is in no endpoint queue. -/
private theorem runnableNotQueuedRA {T E R : Set U64} {Bf : Set (U64 × Word)} {m : U64 → U64}
    {σ : State Unit} (HE : EpStateRel T E R Bf m σ) {t : U64} (ht : t ∈ T) {x : Tcb}
    (hx : σ.kheap (specPtr t) = some (.tcb x)) (hr : runnable x.tcbState = true) :
    ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
  obtain ⟨notRecv, notSend, -⟩ := runnableNotWaitingRA hr
  have epTcb := HE.at_tcb ht hx
  intro e he z hz hqm
  obtain ⟨z', hz', rel⟩ := HE.ep e he
  rw [hz] at hz'
  obtain rfl := KernelObject.endpoint.inj (Option.some.inj hz')
  obtain ⟨qs, _, hqs, members⟩ := rel.queue
  rw [hqs, List.mem_map] at hqm
  obtain ⟨u, hu, hEq⟩ := hqm
  have eu : u = t := specPtr_inj hEq
  subst u
  have state := (members t hu).2
  rw [epTcb.st] at state
  exact state.elim notRecv notSend

/-- The IRQ-node slot region is outside the caller's state word and the action word. -/
private theorem restartIrqRA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ)
    (w : WritesIn st s s' (fun b => b = stA (L.curW s) ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    IrqSlotsKeepA (st := st) s s' := by
  have ht : L.curW s ∈ Z.T := H.curT
  have hfit := (H.core.tcbs _ ht).fits
  have hstv : (stA (L.curW s)).val = (L.curW s).val + 3328 := by
    rw [stA_eq, wa_valm]
    have hk : (3328#u64 : U64).val = 3328 := by simp
    omega
  intro b hb hlo hhi
  refine w.mem_eq hb fun h => ?_
  rcases h with rfl | rfl
  · rcases H.tcb_ks ht with h | h
    · omega
    · unfold ksSizeA at h
      omega
  · obtain ⟨n, -, hn, hcs⟩ := H.csN
    have hc := (hcs _).1 H.sch.cpuCs
    rw [nodeAt_valSc (o := layout.node.SCHED_ACTION) H.ksFit (by omega)
      (by simp [layout.node.SCHED_ACTION])] at hhi
    omega

/-- The caller's state word is an endpoint-written TCB field. -/
private theorem restartFootRA {Z : XSetsA} {m : McState} {κ : U64 → U64} {E R : Set U64}
    {Bf : Set (U64 × Word)} {s s' : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    (w : WritesIn st s s' (fun b => b = stA (L.curW s) ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    WritesIn st s s' (ReplyFootW (st := st) Z m σ s E R Bf) := by
  have ht : L.curW s ∈ Z.T := H.curT
  have hfit := (H.core.tcbs _ ht).fits
  have hstv : (stA (L.curW s)).val = (L.curW s).val + 3328 := by
    rw [stA_eq, wa_valm]
    have hk : (3328#u64 : U64).val = 3328 := by simp
    omega
  refine w.mono fun b h => ?_
  rcases h with rfl | rfl
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨_, ht, Or.inl ⟨by omega, by unfold TWOffN; left; omega⟩⟩)))
  · exact Or.inr (Or.inl (swAction H))

/-- **The caller's Restart at the joint state** (module docstring). -/
theorem restartCaller_jointA {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64}
    {Bf : Set (U64 × Word)} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    {x : Tcb} (hx : σ.kheap (specPtr (L.curW s)) = some (.tcb x)) (hr : runnable x.tcbState = true) :
    tcb.restart_caller st s ⦃ s1 => ∃ σ1,
      setThreadState (Z := Unit) (specPtr (L.curW s)) .restart σ = ({((), σ1)}, False) ∧
      SchedSRA st Z m κ s1 σ1 ∧ StEqA Z.T (L.mem s1) σ1 ∧ EpStateRel Z.T E R Bf (L.mem s1) σ1 ∧
      StateRelA Z.th (L.mem s1) σ1 ∧ SlotsValidA Z.th (L.mem s1) ∧ BufCover st Z.T Bf s1 σ1 ∧
      BufNativeA Z.T (L.mem s1) ∧ L.curW s1 = L.curW s ∧
      σ1.kheap (specPtr (L.curW s)) = some (.tcb { x with tcbState := .restart }) ∧
      (∀ q, q ≠ specPtr (L.curW s) → σ1.kheap q = σ.kheap q) ⦄ := by
  have ht : L.curW s ∈ Z.T := H.curT
  have code' : sched.TS_RESTART.val = Notif.tsCode .restart := by rw [ts_vals.2.1]; rfl
  obtain ⟨H1, hst1⟩ := restartSchedRA H hst hx hr
  have hq := runnableNotQueuedRA HE ht hx hr
  obtain ⟨E1, -, -⟩ := write_state_rel PE s σ HE ht hx hq .restart (by decide) sched.TS_RESTART code'
  rw [updK_eqRA] at E1
  unfold tcb.restart_caller sched.set_thread_state
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  rintro t1 ht1
  rw [show t1 = L.curW s from ht1]
  refine WP.spec_bind (obj.Tcb.set_state.spec s (L.curW s) sched.TS_RESTART) ?_
  intro s₂ hs₂
  rw [hs₂]
  refine WP.spec_mono (WP.spec_and (schedule_tcb_refinesA H1 (L.curW s) hst1)
    ((schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P).scheduleTcb _ _ (L.curW s) E1
      ⟨Z.Q, Z.R, H1⟩ ht)) ?_
  rintro s' ⟨⟨w2, H2⟩, FE, -⟩
  have E2 := E1.frame PE FE (Endp.KView.stsAct' _ (specPtr (L.curW s)))
  rw [stsAct_eqRA] at E2
  have hSA : L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART)) layout.node.SCHED_ACTION =
      L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    rw [nodeAt_of_ksb (L.ksb_wr _ _ _), L.cpu_wr]
  have hal : Aligned (stA (L.curW s)) := by
    rw [stA_eq]
    exact field_aligned (H.core.tcbs _ ht) (by simp) (by simp)
  have w : WritesIn st s s' (fun b => b = stA (L.curW s) ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :=
    ((writesIn_wr (v := sched.TS_RESTART) hal).trans w2).mono fun b h => h.elim Or.inl (fun e => Or.inr (e.trans hSA))
  have keep : RemKeepA σ (stsActA (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart }))
      (specPtr (L.curW s))) :=
    (RemKeepA.updTcb (σ' := updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart }))
      (st := .restart) (sc := x.tcbSchedContext) hx rfl rfl).trans
      (RemKeepA.of_kheap (stsActA_memRA _ _) (stsActA_kheapRA _ _))
  have hTcb : ∀ u ∈ Z.T, ∃ x0, σ.kheap (specPtr u) = some (.tcb x0) := fun u hu => by
    obtain ⟨y, hy, -⟩ := HE.tcb u hu
    exact ⟨y, hy⟩
  have X := replyXferFactsA H.toSchedSRN PE P hoff (restartFootRA (E := E) (R := R) (Bf := Bf) H w) keep
    (restartIrqRA H w) hSt hV hC hNative hTcb
  have hcur : L.curW s' = L.curW s :=
    specPtr_inj (H2.sch.curThread.symm.trans ((stsActA_curRA _ _).trans H.sch.curThread))
  refine ⟨_, setThreadState_stsActExA hx _, H2, fun u hu y hy => (E2.at_tcb hu hy).st, E2,
    X.1, X.2.1, X.2.2.1, X.2.2.2, hcur, ?_, ?_⟩
  · rw [stsActA_kheapRA, updKSc_kheap, Function.update_self]
  · intro q hq
    rw [stsActA_kheapRA, updKSc_kheap, Function.update_of_ne hq]

/-- **`tcbReadRegisters_callPerformA` over the merged relation** (module docstring). -/
theorem tcbReadRegisters_callPerformJA
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}
    {th : TypedHeapA} {s sRestart : S} {a : A} {σRestart : State Unit}
    {t flags count : U64} {ctx : tcb.Ctx} {src caller : Tcb} {block donate : Bool}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (hlo : ¬count < 1#u64) (hhi : ¬36#u64 < count) (hself : t ≠ L.curW s)
    (hr : tcb.restart_caller st s = ok sRestart)
    (hcall : ctx.call = true) (hsuspend : (flags &&& 1#u64) = 0#u64)
    (P' : IpcSchedPlacementA Z.th N E R Bf) (P : EPlaced Z.T E R Bf)
    (H : SchedSRA st Z m κ sRestart σRestart)
    (hE : EpStateRel Z.T E R Bf (L.mem sRestart) σRestart)
    (hSt : StateRelA th (L.mem sRestart) σRestart) (hC : BufCover st Z.T Bf sRestart σRestart)
    (hNative : BufNativeA Z.T (L.mem sRestart))
    (ht : t ∈ Z.T) (hne : t ≠ L.curW sRestart) (htc : th (L.curW sRestart) = some .tcb)
    (hsrc : σRestart.kheap (specPtr t) = some (.tcb src))
    (hcaller : σRestart.kheap (specPtr (L.curW sRestart)) = some (.tcb caller))
    (hu : ∀ rp, ipcBufOfA true caller = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) σRestart)
    (hrun : runnable caller.tcbState = true) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σFinal,
        (.ok [], σFinal) ∈ ((fl4PerformInvocation block true donate
          (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σRestart).1 ∧
        IpcSchedRelA st Z m κ r.2.1 σFinal ∧ StEqA Z.T (L.mem r.2.1) σFinal ∧
        WritesIn st sRestart r.2.1 (fun b => SWrA (st := st) Z sRestart b ∨
          EWrite Z.T E R Bf b ∨ b = stA (L.curW sRestart)) ⦄ := by
  have hN : count.val ≤ 36 := by
    have h : ¬ 36 < count.val := hhi
    omega
  rw [tcbReadRegisters_acceptedA hst hlen hf hn hlo hhi hself hr, hcall, hsuspend]
  refine WP.spec_bind (Pₘ := fun r : S × A => r.2 = a ∧ ∃ σFinal,
      (.ok [], σFinal) ∈ ((fl4PerformInvocation block true donate
        (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σRestart).1 ∧
      IpcSchedRelA st Z m κ r.1 σFinal ∧ StEqA Z.T (L.mem r.1) σFinal ∧
      WritesIn st sRestart r.1 (fun b => SWrA (st := st) Z sRestart b ∨
        EWrite Z.T E R Bf b ∨ b = stA (L.curW sRestart))) ?_ ?_
  swap
  · rintro ⟨sFinal, aFinal⟩ ⟨h1, h2⟩
    exact (WP.spec_ok _).2 ⟨rfl, h1, h2⟩
  rw [tcbReadRegisters_callProgramA]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok]
  have hc : L.curW sRestart ∈ Z.T := H.curT
  refine tcbReadRegisters_callReplyKA (schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P') P
    sRestart σRestart hE ⟨Z.Q, Z.R, H⟩ hSt hC hNative ht hc hne htc hsrc hcaller hu hN _ ?_
  rintro sTag ⟨σT, hReply, hET, ⟨Q, R', hST⟩, hWT, ⟨xT, hkT, hxT⟩, hOth⟩
  have hStT : StEqA Z.T (L.mem sTag) σT := fun _ ht' _ hx => (hET.at_tcb ht' hx).st
  have hstate : xT.tcbState = caller.tcbState := by
    have h := congrArg Tcb.tcbState hxT
    exact h
  have hrunT : runnable xT.tcbState = true := by rw [hstate]; exact hrun
  have hv : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
  refine WP.spec_bind (sc_set_runnable_stateA hST hStT hc hkT hrunT (ts := .running) rfl hv) ?_
  rintro sFinal ⟨σFinal, hrunSpec, HFinal, hStateFinal, _, hFrame⟩
  refine (WP.spec_ok _).2 ⟨rfl, σFinal, ?_, ⟨Q, R', HFinal⟩, hStateFinal, ?_⟩
  · have hFinish : fl4FinishTcbReply true (((frame_registers ++ gp_registers).take count.bv.toNat).map
        src.tcbArch.tcbContext.userRegs) σRestart = ({((), σFinal)}, False) := by
      unfold fl4FinishTcbReply
      rw [nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σRestart =
        ({(σRestart.curThread, σRestart)}, False) from rfl)]
      rw [H.sch.curThread]
      rw [nd_bind_oneSc (show (Fl4Spec.NonDet.when true (replyFromKernel (Z := Unit) (specPtr (L.curW sRestart))
        (0, ((frame_registers ++ gp_registers).take count.bv.toNat).map src.tcbArch.tcbContext.userRegs))) σRestart =
        ({((), σT)}, False) from hReply)]
      exact hrunSpec
    unfold fl4PerformInvocation
    rw [run_bind_okD (readRegsSpec_noSuspendA hsrc count.bv), run_bind_okD (run_liftE_stD hFinish)]
    rfl
  · exact (hWT.trans hFrame).mono fun b hb => hb.elim (fun h => Or.inr (Or.inl h))
      (fun h => h.elim (fun h => Or.inl (swr_ksb rfl hWT.1 h)) fun h => Or.inr (Or.inr h))

/-- **ReadRegisters Call without source suspension, from the pre-Restart joint state**
(module docstring). -/
theorem tcbReadRegisters_callJointA
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}
    {s sRestart : S} {a : A} {σ : State Unit}
    {t flags count : U64} {ctx : tcb.Ctx} {src x : Tcb} {block donate : Bool}
    (hst0 : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (hlo : ¬count < 1#u64) (hhi : ¬36#u64 < count) (hself : t ≠ L.curW s)
    (hr : tcb.restart_caller st s = ok sRestart)
    (hcall : ctx.call = true) (hsuspend : (flags &&& 1#u64) = 0#u64)
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (P' : IpcSchedPlacementA Z.th N E R Bf) (P : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (ht : t ∈ Z.T) (hsrc : σ.kheap (specPtr t) = some (.tcb src))
    (hx : σ.kheap (specPtr (L.curW s)) = some (.tcb x)) (hrun : runnable x.tcbState = true)
    (hu : ∀ rp, ipcBufOfA true x = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σRestart σFinal,
        setThreadState (Z := Unit) (specPtr (L.curW s)) .restart σ = ({((), σRestart)}, False) ∧
        (.ok [], σFinal) ∈ ((fl4PerformInvocation block true donate
          (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σRestart).1 ∧
        IpcSchedRelA st Z m κ r.2.1 σFinal ∧ StEqA Z.T (L.mem r.2.1) σFinal ∧
        WritesIn st sRestart r.2.1 (fun b => SWrA (st := st) Z sRestart b ∨
          EWrite Z.T E R Bf b ∨ b = stA (L.curW sRestart)) ⦄ := by
  have hR := restartCaller_jointA H hst P' P HE hoff hSt hV hC hNative hx hrun
  rw [hr, WP.spec_ok] at hR
  obtain ⟨σR, hspec, HR, -, ER, StR, -, CR, NR, hcur, hkc, hfar⟩ := hR
  have hne : t ≠ L.curW sRestart := by rw [hcur]; exact hself
  have hpt : specPtr t ≠ specPtr (L.curW s) := fun e => hself (specPtr_inj e)
  have hsrcR : σR.kheap (specPtr t) = some (.tcb src) := by rw [hfar _ hpt]; exact hsrc
  have hcR : σR.kheap (specPtr (L.curW sRestart)) = some (.tcb { x with tcbState := .restart }) := by
    rw [hcur]; exact hkc
  have huR : ∀ rp, ipcBufOfA true { x with tcbState := .restart } = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) σR := by
    intro rp hrp k hk
    have h := hu rp hrp k hk
    unfold inUserFrame at h ⊢
    obtain ⟨sz, hsz⟩ := h
    refine ⟨sz, ?_⟩
    have hq : (bufAddr rp k &&& ~~~(mask (pageBitsForSize sz))) ≠ specPtr (L.curW s) := by
      intro e
      rw [e, hx] at hsz
      cases hsz
    rw [hfar _ hq]
    exact hsz
  refine WP.spec_mono (tcbReadRegisters_callPerformJA (block := block) (donate := donate) hst0 hlen hf hn
    hlo hhi hself hr hcall hsuspend P' P HR ER StR CR NR ht hne ((HR.thT _).2 HR.curT) hsrcR hcR huR rfl) ?_
  rintro r ⟨h1, h2, σF, hm, hS, hE, hW⟩
  exact ⟨h1, h2, σR, σF, hspec, hm, hS, hE, hW⟩

end
end
end Fl4ProofsA64.P3
