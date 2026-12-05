/-
P3 (aarch64, A64-P3 Lift 3b labels): **`set_priority` of a non-current thread from any record state**.

SetPriority's arms (`JSyscallA.setPrio*A`) split the target's state at the entry. A label that runs `set_priority` after
other steps (SetSchedParams, after the fault-handler deletion and `set_mcp`) needs the split at its own state.

* **`JStage3A.prioAnyA`**: from `J` at any record state, for a target that is not the current thread and no core's
  idle thread: the concrete and spec `set_priority`, a `DelStepA` body step, `BlkOK`, and the record at the post state
  given the P1 facts there. Cases: queued (`prioQ_stepA`, as `JSyscallA.setPrioQueuedA`), inactive / reply-blocked /
  runnable and not queued (`prioWr_stepA`), endpoint-blocked (`prioEp_stepA`), notification-blocked
  (`prioNtfn_stepA`); the idle-thread state is excluded by `SInvXA.onlyIdle`.

Named premises: [P] `hmb`, `hmax`, `htu` (as `JSyscallA.setPrioEpA`), `hCs`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioQArmA
import Fl4ProofsA64.P3.Stage3TcbPrioPlainA
import Fl4ProofsA64.P3.Stage3TcbPrioEpArmA
import Fl4ProofsA64.P3.Stage3TcbPrioNtfnA
import Fl4ProofsA64.P3.Stage3LiftTcbTimeoutNnA
import Fl4ProofsA64.P3.Stage3SetPrioFrA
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

/-- A step that replaces one TCB and sets `choose_new_thread` (`rescheduleRequired`) is a deletion body step. -/
theorem delStep_ofChooseA {σ σ' : State Unit} {p : ObjRef} {y y' : Tcb} (hy : σ.kheap p = some (.tcb y))
    (hkh : σ'.kheap = Function.update σ.kheap p (some (.tcb y')))
    (hact : σ'.schedulerAction = .chooseNewThread) (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hcur : σ'.curThread = σ.curThread) (hcsc : σ'.curSc = σ.curSc) (hcons : σ'.consumedTime = σ.consumedTime)
    (hrel : σ'.releaseQueue = σ.releaseQueue) (off : CtOffA σ.curThread σ → CtOffA σ.curThread σ')
    (ctSc : CtScKA σ.curThread σ σ') : DelStepA σ σ' where
  cur := hcur
  time := htime
  last := hlast
  csc := hcsc
  cons := hcons
  rel := fun u hu => by rw [hrel] at hu; exact hu
  sc := fun y2 k h => by
    have ne : σ.curSc ≠ p := fun e => by
      rw [hkh, e, Function.update_self] at h; cases h
    rw [hkh, Function.update_of_ne ne] at h
    exact ⟨y2, h, Or.inl ⟨rfl, rfl, rfl⟩⟩
  act := Or.inr hact
  ctSt := fun h => by rw [hact] at h; cases h
  off := off
  ctSc := ctSc

set_option maxHeartbeats 8000000 in
/-- **`set_priority` of a non-current thread from any record state** (module docstring). -/
theorem JStage3A.prioAnyA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hns : ∀ u, σ.schedulerAction ≠ .switchThread u) (sact : SActA σ)
    {t p : U64} (ht : t ∈ Z.T) (hWidth : p.val < 256) (htc : specPtr t ≠ σ.curThread)
    (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t) :
    ∃ s3 σ3, sched.set_priority st s t p = ok s3 ∧
      setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 p.val) σ = ({((), σ3)}, False) ∧ DelStepA σ σ3 ∧
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 ∧
      (SysL st H Z.Cs OS ia ie s3 → SymL st H Z.Cs s3 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 →
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s3 a σ3 m) := by
  obtain ⟨y, hy, -⟩ := J.mcp t ht
  have hSt : StEqA Z.T (L.mem s) σ := fun u hu z hz => (J.ep.at_tcb hu hz).st
  have hon : L.mem s (affA t) = L.cpu s := by
    have x := hCs _ (J.sr.core.aff t ht)
    have y := hCs _ J.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hcurNe : t ≠ L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) := fun e => htc (by
    rw [show L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = L.curW s from rfl] at e
    rw [e, ← J.sr.sch.curThread])
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have blkOf : ∀ s3, sched.set_priority st s t p = ok s3 →
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 := fun s3 e => by
    have h := sched.set_priority.blk (st := st) s t p (BXI.blk J.sys.ent.bxi) htH hWidth
      (fun e => absurd e hcurNe) (fun e => absurd e hcurNe) (fun e => absurd e hcurNe)
    rw [e, WP.spec_ok] at h
    exact h.1
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  by_cases hqd : ∃ d q, specPtr t ∈ σ.readyQueues d q
  · -- queued: dequeue, write, enqueue, reschedule
    have hrun : runnable y.tcbState = true := by
      obtain ⟨d, q, hm⟩ := hqd
      obtain ⟨z, hz, hr⟩ := J.sinv.rq d q _ hm
      rw [hy] at hz; cases hz; exact hr
    have hcq : tsCode y.tcbState ≠ 3 ∧ tsCode y.tcbState ≠ 4 := by
      revert hrun
      cases y.tcbState <;> simp [Notif.tsCode, runnable]
    have hnb : ∀ q, y.tcbState ≠ .blockedOnNotification q := fun q h => by
      rw [h] at hrun; simp [runnable] at hrun
    have hqc1 : specPtr t ∈ σ.readyQueues y.tcbDomain y.tcbPriority ∨ specPtr t = σ.curThread := by
      obtain ⟨d, q, hm⟩ := hqd
      left
      obtain ⟨hd, hq⟩ := rqDomPrio_of_schedA J.sr _ d q y hy hm
      rw [← hd, ← hq]; exact hm
    have hqcC : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 ∨ t = L.curW s := by
      rcases hqc1 with hm | h
      · exact Or.inl (J.sr.qBitNeA ht hon hy hm)
      · exact absurd h htc
    have L1 : LoopInvA σ m n := ⟨J.sinv, J.sidle, sact⟩
    have hT : TgtA (specPtr t) σ := by
      rcases hqc1 with hm | hc'
      · exact J.schedValid.rq _ _ _ hm
      · exact absurd hc' htc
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
    have kh : σr.kheap = Function.update σ.kheap (specPtr t)
        (some (.tcb { y with tcbPriority := BitVec.ofNat 8 p.val })) := by
      have h := congrArg (fun z => z.kheap) eqr
      simp only [prioStateA, updKSc] at h
      rw [h, kd]
    have CK := Sched.setPriority_ckA hSet htc
    have DS : DelStepA σ σr := delStep_ofChooseA hy kh Rs.2
      ((congrArg (fun z => z.curTime) eqr).trans (congrArg (fun z => z.curTime) eqd))
      ((congrArg (fun z => z.machineState.lastMachineTime) eqr).trans
        (congrArg (fun z => z.machineState.lastMachineTime) eqd))
      ((congrArg (fun z => z.curThread) eqr).trans (congrArg (fun z => z.curThread) eqd))
      ((congrArg (fun z => z.curSc) eqr).trans (congrArg (fun z => z.curSc) eqd))
      ((congrArg (fun z => z.consumedTime) eqr).trans (congrArg (fun z => z.consumedTime) eqd))
      ((congrArg (fun z => z.releaseQueue) eqr).trans (congrArg (fun z => z.releaseQueue) eqd)) CK.off CK.ctSc
    refine ⟨sr, σr, hsp1, hSet, DS, blkOf sr hsp1, fun sysl symL userOK j7 => ⟨Qr, Z.R, ?_⟩⟩
    exact J.prioQ_stepA ht hWidth hy hcq hnb SRd Fd eqd hq0 F2 SRr eqr LI sv (BlkOK.bxi (blkOf sr hsp1)) sysl symL
      userOK j7
  · have hnq : ∀ d q, specPtr t ∉ σ.readyQueues d q := fun d q hm => hqd ⟨d, q, hm⟩
    have hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 := J.sr.toSchedSRN.qBit0 ht hon hnq
    have hns' : ∀ u, σ.schedulerAction ≠ .switchThread u := hns
    -- the endpoint- and notification-blocked arms
    have arm : ∀ (s3 : S) (σ3 : State Unit), sched.set_priority st s t p = ok s3 →
        setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 p.val) σ = ({((), σ3)}, False) → Sched.BodyKeepA σ σ3 →
        (BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 →
          SysL st H Z.Cs OS ia ie s3 → SymL st H Z.Cs s3 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 →
          J7A st (J7R2A st ar nA) Z H OS s3 σ3 m →
          ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar nA)) s3 a σ3 m) →
        ∃ s3 σ3, sched.set_priority st s t p = ok s3 ∧
          setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 p.val) σ = ({((), σ3)}, False) ∧ DelStepA σ σ3 ∧
          BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 ∧
          (SysL st H Z.Cs OS ia ie s3 → SymL st H Z.Cs s3 →
            Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 → J7A st (J7R2A st ar nA) Z H OS s3 σ3 m →
            ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
              (J7A st (J7R2A st ar nA)) s3 a σ3 m) :=
      fun s3 σ3 h1 h2 hK hJ => ⟨s3, σ3, h1, h2,
        delStep_ofKeepA hK (Sched.setPriority_ckA h2 htc).off (Sched.setPriority_ckA h2 htc).ctSc, blkOf s3 h1,
        fun sysl symL userOK j7 => hJ (BlkOK.bxi (blkOf s3 h1)) sysl symL userOK j7⟩
    -- the plain arm: one priority word
    have plain : (y.tcbState = .inactive ∨ (∃ r, y.tcbState = .blockedOnReply r) ∨
        (runnable y.tcbState = true ∧ ∀ d q, specPtr t ∉ σ.readyQueues d q)) →
        ∃ s3 σ3, sched.set_priority st s t p = ok s3 ∧
          setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 p.val) σ = ({((), σ3)}, False) ∧ DelStepA σ σ3 ∧
          BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 ∧
          (SysL st H Z.Cs OS ia ie s3 → SymL st H Z.Cs s3 →
            Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 → J7A st (J7R2A st ar nA) Z H OS s3 σ3 m →
            ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
              (J7A st (J7R2A st ar nA)) s3 a σ3 m) := fun hpl => by
      have hcq : tsCode y.tcbState ≠ 3 ∧ tsCode y.tcbState ≠ 4 := by
        rcases hpl with h | ⟨r, h⟩ | ⟨h, -⟩
        · rw [h]; simp [Notif.tsCode]
        · rw [h]; simp [Notif.tsCode]
        · revert h
          cases y.tcbState <;> simp [Notif.tsCode, runnable]
      have hnb : ∀ q, y.tcbState ≠ .blockedOnNotification q := fun q h => by
        rcases hpl with h' | ⟨r, h'⟩ | ⟨h', -⟩
        · rw [h'] at h; cases h
        · rw [h'] at h; cases h
        · rw [h] at h'; cases h'
      have hsp1 : sched.set_priority st s t p = ok (L.wr s (prioA t) p) :=
        setPriority_wordA (hSt t ht y hy) hpl hq0 (fun e => hcurNe e)
      have hS := setPriority_plainA (BitVec.ofNat 8 p.val) hy hpl (fun e => htc e) hnq
      have CK := Sched.setPriority_ckA hS htc
      refine ⟨_, _, hsp1, hS,
        delStep_ofKeepA (BodyKeepA.ofTcbUpd hy rfl) CK.off CK.ctSc, blkOf _ hsp1, fun sysl symL userOK j7 => ⟨Z.Q, Z.R, ?_⟩⟩
      exact J.prioWr_stepA (st := st) ht hWidth hy hq0 hcq hnb (BlkOK.bxi (blkOf _ hsp1)) sysl symL userOK j7
    cases hs : y.tcbState with
    | running => exact plain (Or.inr (Or.inr ⟨by rw [hs]; rfl, hnq⟩))
    | restart => exact plain (Or.inr (Or.inr ⟨by rw [hs]; rfl, hnq⟩))
    | ext e => exact plain (Or.inr (Or.inr ⟨by rw [hs]; cases e; rfl, hnq⟩))
    | inactive => exact plain (Or.inl hs)
    | blockedOnReply r => exact plain (Or.inr (Or.inl ⟨r, hs⟩))
    | idleThreadState =>
      exfalso
      obtain ⟨c, hc', e⟩ := J.sinv.onlyIdle _ _ hy hs
      exact hidles c hc' e.symm
    | blockedOnReceive e r d =>
      obtain ⟨s3, σ3, h1, h2, hK, hJ⟩ := J.prioEp_stepA (st := st) (ar := ar) hc hmb hmax htu hns' ht hWidth hy hq0
        (p := e) (by rw [hs]; rfl)
      exact arm s3 σ3 h1 h2 hK hJ
    | blockedOnSend e d =>
      obtain ⟨s3, σ3, h1, h2, hK, hJ⟩ := J.prioEp_stepA (st := st) (ar := ar) hc hmb hmax htu hns' ht hWidth hy hq0
        (p := e) (by rw [hs]; rfl)
      exact arm s3 σ3 h1 h2 hK hJ
    | blockedOnNotification q =>
      obtain ⟨s3, σ3, h1, h2, hK, hJ⟩ := J.prioNtfn_stepA (st := st) (ar := ar) hc hmb hmax htu hns' ht hWidth hy hq0
        hs
      exact arm s3 σ3 h1 h2 hK hJ

end

end

end Fl4ProofsA64.P3
