/-
P3 (aarch64, A64-P3 Stage 4, tcbsched): **`set_priority` of the current thread from any record state**.

SetSchedParams on the caller runs `set_priority` on the current thread after the fault-handler deletion and `set_mcp`.

* **`JStage3A.prioCurA`**: from `J` at any record state, for the current thread while runnable and enqueueable
  (`TgtA`: an active SC, outside the release queue): the concrete and spec `set_priority` (dequeue, write, enqueue,
  reschedule), the post state (the target's priority written, `choose_new_thread`, the scalars kept), `BlkOK`, and the
  record at the post state given the P1 facts there (`prioQ_stepA`, as `JSyscallA.setPrioQueuedA`).

Named premises: [P] `hCs`; [S] `h1` (`numNodes = 1`). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioAnyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **`set_priority` of the current thread from any record state** (module docstring). -/
theorem JStage3A.prioCurA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (sact : SActA σ) {t p : U64} (ht : t ∈ Z.T) (hWidth : p.val < 256) (htc : specPtr t = σ.curThread)
    (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hrun : runnable y.tcbState = true) (hT : TgtA (specPtr t) σ)
    (hrel : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) (hsc0 : L.mem s (scA t) ≠ 0#u64)
    (hscA : L.mem s (scA t) ∈ Ac) :
    ∃ s3 σ3, sched.set_priority st s t p = ok s3 ∧
      setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 p.val) σ = ({((), σ3)}, False) ∧
      σ3.kheap = Function.update σ.kheap (specPtr t)
        (some (.tcb { y with tcbPriority := BitVec.ofNat 8 p.val })) ∧
      σ3.schedulerAction = .chooseNewThread ∧ σ3.curTime = σ.curTime ∧
      σ3.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧ σ3.curThread = σ.curThread ∧
      σ3.curSc = σ.curSc ∧ σ3.consumedTime = σ.consumedTime ∧ σ3.releaseQueue = σ.releaseQueue ∧
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 ∧
      (SysL st H Z.Cs OS ia ie s3 → SymL st H Z.Cs s3 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 →
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s3 a σ3 m) := by
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hSt : StEqA Z.T (L.mem s) σ := fun u hu z hz => (J.ep.at_tcb hu hz).st
  have hon : L.mem s (affA t) = L.cpu s := by
    have x := hCs _ (J.sr.core.aff t ht)
    have y := hCs _ J.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hcw : t = L.curW s := specPtr_inj (htc.trans J.sr.sch.curThread)
  have hcq : tsCode y.tcbState ≠ 3 ∧ tsCode y.tcbState ≠ 4 := by
    revert hrun
    cases y.tcbState <;> simp [Notif.tsCode, runnable]
  have hnb : ∀ q, y.tcbState ≠ .blockedOnNotification q := fun q h => by
    rw [h] at hrun; simp [runnable] at hrun
  have hqc1 : specPtr t ∈ σ.readyQueues y.tcbDomain y.tcbPriority ∨ specPtr t = σ.curThread := Or.inr htc
  have hqcC : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 ∨ t = L.curW s := Or.inr hcw
  have L1 : LoopInvA σ m n := ⟨J.sinv, J.sidle, sact⟩
  obtain ⟨sd, ed, σd, d, kd, rd, -, SRd, Fd⟩ := exists_of_specA (dequeue_refines_localA J.sr ht hon)
  have hond := yieldAffKeepA J.sr SRd ht ht hon
  have dm : ((), σd) ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue (specPtr t) σ).1 := by
    rw [d]; exact Set.mem_singleton _
  have hnqd : NoQ (specPtr t) σd :=
    (deqD (specPtr t) (fun _ => True) (fun _ _ _ => trivial) σ
      ⟨Sched.SchedValidA.toFIA J.schedValid, rqDomPrio_of_schedA J.sr, trivial⟩ _ dm).2.2
  have hq0 : (L.mem sd (inqA t) &&& sched.Q_QUEUED) = 0#u64 := SRd.toSchedSRN.qBit0 ht hond hnqd
  have Sd := tcbSchedAction_shapeA tcbSchedDequeue (fun _ _ _ h => Or.inr (List.mem_filter.1 h).1) (specPtr t) dm
  have hyd : σd.kheap (specPtr t) = some (.tcb y) := by rw [congrArg (fun z => z.kheap) Sd.1.1]; exact hy
  have states_d : StEqA Z.T (L.mem sd) σd :=
    hSt.keep (fun u hu => by
        rw [stA_eq]
        exact yieldWordKeepA J.sr.toSchedSRN J.sr.curT (Fd.wr.mono fun _ h => Or.inl h) hu (Or.inl rfl))
      (fun u x hx => ⟨x, by rw [← congrArg (fun z => z.kheap) Sd.1.1]; exact hx, rfl⟩)
  obtain ⟨SR2, S2⟩ := prioStageA SRd states_d ht hyd hq0 hWidth
  have hon2 := yieldAffKeepA SRd SR2 ht ht hond
  have hrunp : ∀ x, (prioStateA σd (specPtr t) y (BitVec.ofNat 8 p.val)).kheap (specPtr t) = some (.tcb x) →
      runnable x.tcbState = true := fun x hx => by
    rw [prioKhA, if_pos rfl] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    exact hrun
  have hnrp : specPtr t ∉ (prioStateA σd (specPtr t) y (BitVec.ofNat 8 p.val)).releaseQueue := by
    show specPtr t ∉ σd.releaseQueue
    rw [rd]; exact hT.2
  obtain ⟨se, ee, σe, e, ke, re, hae, wE, SRe⟩ := exists_of_specA
    (enqueue_refines_localA SR2 t ht hon2 (fun _ => (SR2.relOn ht hon2).2 hnrp) hrunp)
  have FE := MFrA.of_sw (Z := { Z with Q := deqQA (st := st) s t Z.Q }) (m := m) ke
    (wE.mono fun _ h => SR2.toSchedSRN.enq_swr ht h)
  have states_e : StEqA Z.T (L.mem se) σe :=
    S2.keep (fun u hu => by
        rw [stA_eq]
        exact yieldWordKeepA SR2.toSchedSRN SR2.curT (FE.wr.mono fun _ h => Or.inl h) hu (Or.inl rfl))
      (fun u x hx => ⟨x, by rw [ke] at hx; exact hx, rfl⟩)
  obtain ⟨sr, er, σr, Qr, r, kr, rr, wR, SRr⟩ := exists_of_specA (reschedule_required_refinesA SRe states_e)
  have FR := MFrA.of_sw (Z := { Z with Q := enqQA st (L.wr sd (prioA t) p) t (deqQA (st := st) s t Z.Q) }) (m := m)
    kr wR
  have F2 := FE.trans FR rfl rfl
  have em : ((), σe) ∈ (tcbSchedAction (Z := Unit) tcbSchedEnqueue (specPtr t)
      (prioStateA σd (specPtr t) y (BitVec.ofNat 8 p.val))).1 := by rw [e]; exact Set.mem_singleton _
  have rm : ((), σr) ∈ (rescheduleRequired (Z := Unit) σe).1 := by rw [r]; exact Set.mem_singleton _
  have Se := tcbSchedAction_enq_memA (specPtr t) em
  have Rs := rescheduleRequired_memA rm
  have eqd : σd = { σ with readyQueues := σd.readyQueues, schedulerAction := σd.schedulerAction } := Sd.1.1
  have hσe : σe = { prioStateA σd (specPtr t) y (BitVec.ofNat 8 p.val) with
      readyQueues := σe.readyQueues, schedulerAction := σe.schedulerAction } := Se.1.1
  have hσr : σr = { σe with readyQueues := σr.readyQueues, schedulerAction := σr.schedulerAction } := Rs.1.1
  have eqr : σr = { prioStateA σd (specPtr t) y (BitVec.ofNat 8 p.val) with
      readyQueues := σr.readyQueues, schedulerAction := σr.schedulerAction } :=
    hσr.trans (by rw [hσe])
  obtain ⟨LI, sv, -, -⟩ := prioQ_specInvA L1 J.schedValid (rqDomPrio_of_schedA J.sr) hy hrun hT hidles d rfl e r
  have hsp1 : sched.set_priority st s t p = ok sr :=
    setPriority_queuedA (hSt t ht y hy) hrun hqcC ed ee er
  have hSet := setPriority_queuedSpecA (σp := prioStateA σd (specPtr t) y (BitVec.ofNat 8 p.val))
    (BitVec.ofNat 8 p.val) hy hrun hqc1 d (congrArg (fun z => z.kheap) eqd) rfl e r
  have blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac sr := by
    have h := sched.set_priority.blk (st := st) s t p (BXI.blk J.sys.ent.bxi) htT hWidth
      (fun _ => hrel) (fun _ => hsc0) (fun _ => hscA)
    rw [hsp1, WP.spec_ok] at h
    exact h.1
  have kh : σr.kheap = Function.update σ.kheap (specPtr t)
      (some (.tcb { y with tcbPriority := BitVec.ofNat 8 p.val })) := by
    have h := congrArg (fun z => z.kheap) eqr
    simp only [prioStateA, updKSc] at h
    rw [h, kd]
  exact ⟨sr, σr, hsp1, hSet, kh, Rs.2,
    (congrArg (fun z => z.curTime) eqr).trans (congrArg (fun z => z.curTime) eqd),
    (congrArg (fun z => z.machineState.lastMachineTime) eqr).trans
      (congrArg (fun z => z.machineState.lastMachineTime) eqd),
    (congrArg (fun z => z.curThread) eqr).trans (congrArg (fun z => z.curThread) eqd),
    (congrArg (fun z => z.curSc) eqr).trans (congrArg (fun z => z.curSc) eqd),
    (congrArg (fun z => z.consumedTime) eqr).trans (congrArg (fun z => z.consumedTime) eqd),
    (congrArg (fun z => z.releaseQueue) eqr).trans (congrArg (fun z => z.releaseQueue) eqd), blk,
    fun sysl symL userOK j7 => ⟨Qr, Z.R,
      J.prioQ_stepA ht hWidth hy hcq hnb SRd Fd eqd hq0 F2 SRr eqr LI sv (BlkOK.bxi blk) sysl symL userOK j7⟩⟩

end

end

end Fl4ProofsA64.P3
