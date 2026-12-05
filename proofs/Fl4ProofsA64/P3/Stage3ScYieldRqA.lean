/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **SchedContext YieldTo, the requeue arm, at the record**.

`decode_invocation` on a SchedContext cap with the YieldTo label at a syscall entry (`JSyscallA.scYieldRequeueA`), for
a bound schedulable thread of lower priority than the caller: no previous yielder, `resume` writes nothing,
`yield_switches` dequeues and re-enqueues the target (spec `tcbSchedDequeue`; `tcbSchedEnqueue`), and the caller gets
the consumed time at once (`consumedMidA`). The spec invariants after the requeue go through `LoopInvA.queueE`
(`SInvXA` / `SIdleA` / `SActA`) and `HT.deq` / `HT.enq` (`SchedValidA`).

Named premises:
* [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmax`, `htu`;
* [J] `hbound` (the bound thread's SC is this SC);
* [S] `h1` (`numNodes = 1`), `hyf` (no previous yielder), `hon` (the target is on this core), `hsch` (the target is
  schedulable), `hlt` (its priority is below the caller's).

The decode succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3ScYieldA
import Fl4ProofsA64.P3.Stage3DelSchedValidA
import Fl4ProofsA64.P1.QueueYield
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A ready-queue write by an action that adds at most `t`. -/
theorem tcbSchedAction_shapeA (action : ObjRef → List ObjRef → List ObjRef)
    (hsub : ∀ t q y, y ∈ action t q → y = t ∨ y ∈ q) (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (tcbSchedAction (Z := Unit) action t σ).1) :
    QueueE (fun y => y = t) σ r.2 ∧ r.2.schedulerAction = σ.schedulerAction := by
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, hq', hr⟩ := eqPres_mem hq hr
  have eq : q = σ.readyQueues d pr := by
    unfold getTcbQueue at hq'
    obtain ⟨z, hz, hq'⟩ := mem_bindA.1 hq'
    have ez : z = (σ.readyQueues, σ) := hz
    subst ez
    exact congrArg Prod.fst (show (q, σ) = (σ.readyQueues d pr, σ) from hq')
  obtain ⟨q', hq'', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (action t q, σ) := hq''
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then action t q else σ.readyQueues d' p }) := hr
  rw [er]
  refine ⟨⟨rfl, fun d' p y hy => ?_⟩, rfl⟩
  simp only at hy
  split_ifs at hy with h
  · rcases hsub t q y hy with e | e
    · exact Or.inr e
    · rw [eq] at e; rw [h.1, h.2]; exact Or.inl e
  · exact Or.inl hy

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- `yield_switches` on a schedulable, local, lower-priority bound thread: dequeue, enqueue, return now. -/
theorem yieldSwitches_requeue_concA {s sd se : S} {sc t ct : U64}
    (hT : L.mem s (scTcbA sc) = t) (hs : sched.is_schedulable st s t = ok true)
    (hcore : L.mem s (scCoreA sc) = L.cpu s) (hlt : L.mem s (prioA t) < L.mem s (prioA ct))
    (ed : sched.dequeue st s t = ok sd) (ee : sched.enqueue st sd t = ok se) :
    schedcontext.yield_switches st s sc ct = ok (false, se) := by
  unfold schedcontext.yield_switches
  rw [eq_of_spec_fd (obj.Sc.tcb.spec s sc), bind_ok, hT, hs, bind_ok]
  simp only [↓reduceIte]
  rw [eq_of_spec_fd (obj.Sc.cpu.spec s sc), bind_ok, hcore, L.cur_cpu_eq s, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [eq_of_spec_fd (obj.Tcb.prio.spec s t), bind_ok, eq_of_spec_fd (obj.Tcb.prio.spec s ct), bind_ok]
  simp only [hlt, ↓reduceIte]
  rw [ed, bind_ok, ee, bind_ok]

/-- `yield_to` with no previous yielder, a no-op `resume` and a `yield_switches` that returns now. -/
theorem yieldTo_returnNow_concA {s1 sq : S} {a : A} {sc ct : U64} (call : Bool)
    (hF : L.mem s1 (scYieldFromA sc) = 0#u64) (eres : schedcontext.resume st ar s1 a sc = ok (s1, a))
    (hcur : sched.cur_thread st s1 = ok ct) (hsw : schedcontext.yield_switches st s1 sc ct = ok (false, sq)) :
    schedcontext.yield_to st ar s1 a sc call = (do
      let s3 ← schedcontext.set_consumed st ar sq a sc ct call
      let s4 ← sched.set_thread_state st s3 ct sched.TS_RUNNING
      ok (s4, a)) := by
  have hfrom0 : obj.Sc.yield_from st sc s1 = ok 0#u64 := by
    unfold obj.Sc.yield_from layout.sc.YIELD_FROM
    simp only [lift, bind_ok]
    rw [show wa sc 56#u64 = scYieldFromA sc by unfold scYieldFromA layout.sc.YIELD_FROM; rfl, L.read_eq, hF]
  unfold schedcontext.yield_to
  rw [hfrom0, bind_ok, eq_of_spec_fd (obj.Tcb.is_null.spec _), bind_ok]
  simp only [decide_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  rw [eres, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hcur, bind_ok, hsw, bind_ok]
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- The spec's `yield_to` in the same case: the requeue, then the consumed time at once. -/
theorem yieldTo_returnNow_specA {σ σq σ2 : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat} {d : List Data}
    (hk : σ.kheap p = some (.schedContext y n)) (hf0 : y.scYieldFrom = none)
    (hres : schedContextResume (Z := Unit) p σ = ({((), σ)}, False))
    (esw : yieldSwitchA p σ = ({(true, σq)}, False))
    (hret : returnConsumed (Z := Unit) p σq = ({(d, σ2)}, False)) :
    invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo p) σ = ({(d, σ2)}, False) := by
  change Fl4SpecA64.schedContextYieldTo (Z := Unit) p σ = _
  have assoc {α β γ : Type} (f : SMonad Unit α) (g : α → SMonad Unit β) (k : β → SMonad Unit γ) :
      (f >>= g) >>= k = (f >>= fun x => g x >>= k) := funext (nd_bind_assocSc f g k)
  have eq : schedContextYieldTo (Z := Unit) p = (do
      completeScYielderA p
      schedContextResume p
      let b ← yieldSwitchA p
      if b then returnConsumed p else pure []) := by
    unfold schedContextYieldTo yieldSwitchA completeScYielderA
    simp only [assoc]
  have e0 : completeScYielderA p σ = ({((), σ)}, False) := by
    unfold completeScYielderA
    rw [nd_bind_oneSc (getScYieldFrom_eqA hk), hf0, Fl4Spec.NonDet.when, if_neg (by simp)]
    rfl
  rw [eq, nd_bind_oneSc e0, nd_bind_oneSc hres, nd_bind_oneSc esw]
  exact hret

variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}

/-- The spec's `yieldSwitchA` in the requeue case. -/
theorem yieldSwitch_requeue_specA {σd σq : State Unit} {p t : ObjRef} {y : SchedContext} {n : Nat} {xt xc : Tcb}
    (hk : σ.kheap p = some (.schedContext y n)) (htb : y.scTcb = some t) (hsched : schedulable t σ = true)
    (htK : σ.kheap t = some (.tcb xt)) (hcK : σ.kheap σ.curThread = some (.tcb xc))
    (hlt : xt.tcbPriority < xc.tcbPriority)
    (d : tcbSchedAction (Z := Unit) tcbSchedDequeue t σ = ({((), σd)}, False))
    (e : tcbSchedAction (Z := Unit) tcbSchedEnqueue t σd = ({((), σq)}, False)) :
    yieldSwitchA p σ = ({(true, σq)}, False) := by
  unfold yieldSwitchA
  rw [nd_bind_oneSc (getScTcb_eqSc hk), htb,
    nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl),
    nd_gets_bindSc, hsched]
  simp only [↓reduceIte]
  rw [nd_gets_bindSc, nd_bind_oneSc (threadGet_eqSc _ htK), nd_bind_oneSc (threadGet_eqSc _ hcK), if_pos hlt,
    nd_bind_oneSc d, nd_bind_oneSc e]
  rfl

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **SchedContext YieldTo's requeue arm at a syscall entry** (module docstring). -/
theorem JSyscallA.scYieldRequeueA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf sc sz : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.SchedContextYieldTo)
    (ht0 : L.mem s (scTcbA sc) ≠ 0#u64) (hne : L.mem s (scTcbA sc) ≠ L.curW s)
    (hy : L.mem s (yieldA (L.curW s)) = 0#u64) (hyf : L.mem s (scYieldFromA sc) = 0#u64)
    (hon : L.mem s (affA (L.mem s (scTcbA sc))) = L.cpu s) (hbound : L.mem s (scA (L.mem s (scTcbA sc))) = sc)
    (hprio : ¬ L.mem s (prioA (L.mem s (scTcbA sc))) > L.mem s (mcpA (L.curW s)))
    (hlt : L.mem s (prioA (L.mem s (scTcbA sc))) < L.mem s (prioA (L.curW s)))
    (hsch : ∀ xc, σ.kheap σ.curThread = some (.tcb xc) →
      schedulable (specPtr (L.mem s (scTcbA sc))) (stUpdA σ σ.curThread xc .restart) = true) :
    ∃ xc σ1 σ2 d σ3 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo (specPtr sc)) σ1 = ({(d, σ2)}, False) ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ((), σ3) ∈ ((do
        Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, d))
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s3, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧ Sched.BodyEndA σ σ3 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hH : H sc = some (.sc sz.val) := (T0.capTy slot hslot).2.2.2.1 sc sz hcap
  have hcH : sc ∈ H.scs := ⟨_, hH⟩
  have hc : sc ∈ Z.C := by rw [← J.scs]; exact hcH
  have hci : specPtr sc ≠ m.idleScOf m.curCore := T0.ciSc slot hslot sc sz hcap
  have hname : scNameA m sc = specPtr sc := by unfold scNameA; rw [if_neg hci]
  have hC0 : sc ≠ 0#u64 := by
    obtain ⟨-, -, hX, -, -⟩ := BXI.blk J.sys.ent.bxi
    exact hX.1.sc0 sc hcH
  obtain ⟨t, htd⟩ : ∃ t, t = L.mem s (scTcbA sc) := ⟨_, rfl⟩
  obtain ⟨c0, hc0d⟩ : ∃ c, c = L.curW s := ⟨_, rfl⟩
  rw [← htd] at ht0 hne hprio hon hbound hlt hsch
  rw [← hc0d] at hne hprio hy hst J1 hlt
  have ht : t ∈ Z.T := by
    rw [htd] at ht0 ⊢; rw [← J.tcbs]; exact T0.blkA.2.2.1.2.2.yt.1 sc hcH ht0
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hcZ : c0 ∈ Z.T := by rw [hc0d]; exact J.sr.curT
  have hcH0 : c0 ∈ H.tcbs := by rw [J.tcbs]; exact hcZ
  have hca : TcbAddr c0 := J.sr.core.tcbs _ hcZ
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have hstall : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s, a) := by
    rw [htd]; exact J.scStallA hCs h1 hslot hcap
  obtain ⟨s1, hs1⟩ : ∃ q, q = L.wr s (stA c0) sched.TS_RESTART := ⟨_, rfl⟩
  obtain ⟨σ1, hσ1⟩ : ∃ q, q = stUpdA σ σ.curThread xc .restart := ⟨_, rfl⟩
  rw [← hs1] at hst J1
  rw [← hσ1] at hsp J1
  have sA : Aligned (stA c0) := by rw [stA_eq]; exact field_aligned hca (by simp) (by simp)
  have farT : ∀ u : U64, TcbAddr u → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (u = c0 → K.val ≠ 3328) →
      L.mem s1 (wa u K) = L.mem s (wa u K) := fun u hu K k1 k2 k3 => by
    rw [hs1]
    refine mem_wr_ne' sA (field_aligned hu k1 k2) ?_
    rw [stA_eq]
    exact field_ne (K2 := K) hca hu (by simp) k1 (fun e => by simpa using Ne.symm (k3 e.symm))
  have farS : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s1 (wa t K) = L.mem s (wa t K) :=
    fun K k1 k2 => farT t hta K k1 k2 (fun e => absurd e hne)
  -- the SC's words across the restart
  obtain ⟨y0, n0, hk0, hy0⟩ := J.sr.scr.sc sc hc
  obtain ⟨y1, n1, hk1, hy1⟩ := J1.sr.scr.sc sc hc
  have hkk : σ1.kheap (scNameA m sc) = some (.schedContext y0 n0) := by
    simp only [hσ1, stUpdA, setObjA]
    rw [Function.update_of_ne (fun e => by rw [e, hkc] at hk0; cases hk0)]; exact hk0
  rw [hkk] at hk1
  cases hk1
  have optInj : ∀ u v : U64, optRefS u = optRefS v → u = v := fun u v h => by
    by_cases hu : u = 0#u64 <;> by_cases hv : v = 0#u64
    · exact hu.trans hv.symm
    · rw [hu, optRefS_zero, optRefS_ne hv] at h; cases h
    · rw [hv, optRefS_zero, optRefS_ne hu] at h; cases h
    · rw [optRefS_ne hu, optRefS_ne hv] at h
      exact specPtr_inj (Option.some.inj h)
  have hT1 : L.mem s1 (scTcbA sc) = t := by
    apply optInj
    rw [scTcbA_eqSc, ← hy1.tcb, hy0.tcb, ← scTcbA_eqSc, htd]
  have a56 : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
  have hF1 : L.mem s1 (scYieldFromA sc) = 0#u64 := by
    apply optInj
    rw [a56, ← hy1.yieldFrom, hy0.yieldFrom, ← a56, hyf]
  have hbound1 : L.mem s1 (scA t) = sc := (farS 3464#u64 (by simp) (by simp)).trans hbound
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := yieldAffKeepA J.sr J1.sr ht ht hon
  have states1 : StEqA Z.T (L.mem s1) σ1 := fun u hu y hy => (J1.ep.at_tcb hu hy).st
  have hsched : schedulable (specPtr t) σ1 = true := by rw [hσ1]; exact hsch xc hkc
  have R1 := yield_resume_noopA (ar := ar) J1.sr states1 a hc hC0 ht hon1 hT1 hbound1 (hmb a)
  obtain ⟨⟨s1', a'⟩, eres, ⟨er, hres⟩⟩ := exists_of_specA R1
  cases er
  -- the target is schedulable at the words
  have sdec := schedulable_eqA J1.sr.toSchedSRN ht (J1.sr.relOn ht hon1) states1
  have sw := of_decide_eq_true (sdec.trans hsched)
  have hs : sched.is_schedulable st s1 t = ok true := by rw [is_schedulable_eqA, sdec, hsched]
  have hrunt : Fl4ProofsA64.P1.Runnable (L.mem s1 (stA t)) := sw.1
  have hrel1 : (L.mem s1 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := sw.2.2.2
  obtain ⟨hrunS, hnrS⟩ := schedulable_partsA hsched
  have hcur1 : sched.cur_thread st s1 = ok c0 :=
    (eq_of_spec_fd (sched.cur_thread.spec s1)).trans
      (congrArg ok (specPtr_inj (J1.j.1.sch.curThread.symm.trans
      (show σ1.curThread = specPtr c0 by rw [hσ1, hc0d]; exact J.j.1.sch.curThread))))
  have hcurW1 : L.curW s1 = c0 := specPtr_inj (J1.j.1.sch.curThread.symm.trans
    (show σ1.curThread = specPtr c0 by rw [hσ1, hc0d]; exact J.j.1.sch.curThread))
  -- core and priorities
  have hbx1 := J1.sys.ent.bxi
  have hcore : L.mem s1 (scCoreA sc) = L.cpu s1 := by
    have affS : ScAff st H.tcbs s1 := hbx1.2.2.1.2.2.aff
    have e := affS.core_eq htH (fun h => hC0 (hbound1.symm.trans h))
    rw [hbound1] at e
    exact e.symm.trans hon1
  have ccur : σ1.curThread = specPtr c0 := by rw [hσ1, hc0d]; exact J.j.1.sch.curThread
  obtain ⟨xt, htK, -, -, htp⟩ := J1.sr.rest.prio t ht
  obtain ⟨xc1, hcK, -, -, hcp⟩ := J1.sr.rest.prio c0 hcZ
  have ptS : L.mem s1 (prioA t) = L.mem s (prioA t) := farS 3448#u64 (by simp) (by simp)
  have pcS : L.mem s1 (prioA c0) = L.mem s (prioA c0) := farT c0 hca 3448#u64 (by simp) (by simp) (fun _ => by simp)
  have hlt1 : L.mem s1 (prioA t) < L.mem s1 (prioA c0) := by rw [ptS, pcS]; exact hlt
  have pri : L.mem s1 (prioA t) < L.mem s1 (prioA c0) ↔ xt.tcbPriority < xc1.tcbPriority := by
    rw [UScalar.lt_equiv, BitVec.lt_def, ← htp, ← hcp]
  have hltS : xt.tcbPriority < xc1.tcbPriority := pri.1 hlt1
  -- dequeue and enqueue
  have Q1 := J1.yieldQueueA
  obtain ⟨sd, ed, σd, Qd, d, kd, rd, Hd, Fd⟩ := exists_of_specA (yieldDequeueA Q1 ht hon1)
  have hond : L.mem sd (affA t) = L.cpu sd := yieldAffKeepA Q1.sched Hd.sched ht ht hon1
  have hrund : ∀ x, σd.kheap (specPtr t) = some (.tcb x) → runnable x.tcbState = true := fun x hx =>
    hrunS x (kd ▸ hx)
  have hnrd : specPtr t ∉ σd.releaseQueue := rd.symm ▸ hnrS
  obtain ⟨se, ee, σq, Qq, en, kq, rq, He, Fe⟩ := exists_of_specA (yieldEnqueueA Hd ht hond hrund hnrd)
  have F := Fd.trans Fe rfl rfl
  have hsw := yieldSwitches_requeue_concA (ct := c0) hT1 hs hcore hlt1 ed ee
  have dm : ((), σd) ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue (specPtr t) σ1).1 := by
    rw [d]; exact Set.mem_singleton _
  have em : ((), σq) ∈ (tcbSchedAction (Z := Unit) tcbSchedEnqueue (specPtr t) σd).1 := by
    rw [en]; exact Set.mem_singleton _
  have Sd := tcbSchedAction_shapeA tcbSchedDequeue
    (fun _ _ _ h => Or.inr (List.mem_filter.1 h).1) (specPtr t) dm
  have Se := tcbSchedAction_shapeA tcbSchedEnqueue (fun _ _ _ h => tcbSchedEnqueue_memA h) (specPtr t) em
  have eqσ : σq = { σ1 with readyQueues := σq.readyQueues } := by
    have e1 : σd = { σ1 with readyQueues := σd.readyQueues } := by
      have h := Sd.1.1
      have ha : σd.schedulerAction = σ1.schedulerAction := Sd.2
      rw [ha] at h; exact h
    have e2 : σq = { σd with readyQueues := σq.readyQueues } := by
      have h := Se.1.1
      have ha : σq.schedulerAction = σd.schedulerAction := Se.2
      rw [ha] at h; exact h
    exact e2.trans (by rw [e1])
  -- the spec invariants after the requeue
  have sact1 : SActA σ1 :=
    ⟨fun u h => by rw [hσ1] at h ⊢; exact J.sact.f1 u h,
      ⟨{ xc with tcbState := .restart }, by simp only [hσ1, stUpdA, setObjA, Function.update_self],
        Or.inr (Or.inl rfl)⟩⟩
  have L1 : LoopInvA σ1 m n := ⟨J1.sinv, J1.sidle, sact1⟩
  have tne : specPtr t ≠ σ1.curThread := by rw [ccur]; exact fun e => hne (specPtr_inj e)
  have ok1 : EnqOkA σ1 m n (specPtr t) := by
    refine ⟨tne, fun c hc e => ?_, xt, htK, hrunS xt htK⟩
    obtain ⟨z, hz, hz'⟩ := L1.sidle.f3 c hc
    rw [e, htK] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    have := hrunS xt htK
    rw [hz'] at this
    cases this
  have Ld : LoopInvA σd m n := L1.queueE Sd.1 (fun y p => p ▸ ok1)
    (fun u h => Or.inl (Sd.2.symm.trans h)) (fun h => Sd.2.symm.trans h)
  have hcd : σd.curThread = σ1.curThread := congrArg (fun z => z.curThread) Sd.1.1
  have okd : EnqOkA σd m n (specPtr t) := ⟨hcd.symm ▸ ok1.1, ok1.2.1, by rw [kd]; exact ok1.2.2⟩
  have Lq : LoopInvA σq m n := Ld.queueE Se.1 (fun y p => p ▸ okd)
    (fun u h => Or.inl (Se.2.symm.trans h)) (fun h => Se.2.symm.trans h)
  have tgt : TgtA (specPtr t) σ1 := by
    obtain ⟨a, b, -⟩ := schedulable_actA hsched
    exact ⟨a, b⟩
  have svq : SchedValidA σq := by
    have h2 := HT.deq (specPtr t) (TgtA (specPtr t)) (fun _ f h => h.rq f) σ1 ⟨Sched.SchedValidA.toFIA J1.schedValid, tgt⟩ _ dm
    have h3 := HT.enq (specPtr t) (TgtA (specPtr t)) (fun _ f h => h.rq f) σd
      ⟨h2.1, h2.2, h2.2.1, h2.2.2⟩ _ em
    exact h3.1.1.toA h3.1.2
  -- the concrete invariant and the kept words
  have hs1b := J1.sys.ent.bxi
  have RSc := RS.cur
  have hrmt : L.rmax s1 sc ≠ 0#u64 := by
    have h := sw.2.2.1
    rw [hbound1] at h
    intro e
    rw [e] at h
    exact absurd h (by simp)
  have hAct : sc ∈ Ac := by
    obtain ⟨-, -, -, -, hS⟩ := J1.sys.ent.bxi
    exact (hS.act sc hcH).2 hrmt
  have hcRun : Fl4ProofsA64.P1.Runnable (L.mem s1 (stA c0)) := by
    rw [hs1, L.mem_wr _ _ _ _ sA sA, if_pos rfl]
    exact Or.inr (Or.inl rfl)
  have hsc0' : L.mem s1 (scA c0) = L.mem s (scA c0) := farT c0 hca 3464#u64 (by simp) (by simp) (fun _ => by simp)
  have hiq0' : L.mem s1 (inqA c0) = L.mem s (inqA c0) := farT c0 hca 3592#u64 (by simp) (by simp) (fun _ => by simp)
  have hcsc : L.mem s1 (scA c0) ≠ 0#u64 := by rw [hsc0', hc0d]; exact RSc.2.1
  have hcac : L.mem s1 (scA c0) ∈ Ac := by rw [hsc0', hc0d]; exact RSc.2.2
  have hciq : (L.mem s1 (inqA c0) &&& sched.Q_RELEASE) = 0#u64 := by rw [hiq0', hc0d]; exact RSc.1
  have blkq : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac se := by
    have q := schedcontext.yield_switches.blkY (st := st) s1 sc c0 (BXI.blk J1.sys.ent.bxi) hcH hcH0
      (by rw [hT1]; exact ht0) (by rw [hT1]; exact hne) hcRun hcsc hcac hciq
    rw [hsw, WP.spec_ok] at q
    exact q.1
  have Bd := sched.dequeue.blkY (st := st) s1 t (BXI.blk J1.sys.ent.bxi) htH
  rw [ed, WP.spec_ok] at Bd
  obtain ⟨bkd, -, relK, kw1⟩ := Bd
  have hsct : L.mem sd (scA t) = sc := (kw1 t htH).2.1.trans hbound1
  have Be := sched.enqueue.blkY (st := st) sd t bkd htH ((kw1 t htH).1.symm ▸ hrunt)
    (by rw [hsct]; exact hC0) (by rw [hsct]; exact hAct) (relK hrel1)
  rw [ee, WP.spec_ok] at Be
  obtain ⟨-, kw2⟩ := Be
  have hscq : ∀ u ∈ Z.T, L.mem se (scA u) = L.mem s1 (scA u) := fun u hu => by
    have huH : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
    exact (kw2 u huH).2.1.trans (kw1 u huH).2.1
  have hiqq : L.mem se (inqA c0) = L.mem s1 (inqA c0) :=
    (kw2 c0 hcH0).2.2 (Ne.symm hne) |>.trans ((kw1 c0 hcH0).2.2 (Ne.symm hne))
  -- the reply
  have htSc : obj.Sc.tcb st sc s = ok t := by rw [htd]; exact eq_of_spec_fd (P1.obj.Sc.tcb.spec s sc)
  have hct : sched.cur_thread st s = ok c0 := by rw [hc0d]; exact cur_thread_ok s
  have hyt := yieldTo_returnNow_concA (ar := ar) call hF1 eres hcur1 hsw
  have hprog : ∀ c su, schedcontext.update_consumed st ar se a sc = ok (c, su) →
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        (do let s4 ← vspace.reply1 st su c0 call c; ok (core.result.Result.Ok (), s4, a)) := fun c su hu => by
    rw [hcap, decodeSc_programA, if_neg Bool.false_ne_true, hlbl,
      scDecodeYield_eqA htSc hstall hct ht0 hne hprio hy hst, hyt]
    unfold schedcontext.set_consumed vspace.reply1
    rw [hu, bind_ok]
    cases call <;> simp [Std.bind_assoc] <;> rfl
  have FW : WritesIn st s1 se (MWrA (st := st) Z m σ1 s1) := F.wr
  obtain ⟨c, su, σ2, σ3, s3, hu, hret, hrun, e3, Q, Rl, J2⟩ :=
    J.consumedMidA hA hmax htu hslot hcov hcap hext call hkc (sq := se) (σq := σq) (Q' := Qq)
      He (by rw [← hc0d, ← hs1, ← hσ1]; exact FW) (by rw [← hσ1]; exact eqσ)
      (by rw [← hc0d, ← hs1]; exact hscq) (by rw [← hc0d, ← hs1]; exact hiqq) Lq svq blkq
      (fun c su hu s' h2 σX => by
        rw [← hc0d] at h2
        have hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
            ok (core.result.Result.Ok (), s', a) := by rw [hprog c su hu, h2, bind_ok]
        obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
          (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
          (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
            DecArmS1aC, capFam])
          (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σX m
        exact ⟨sysl, symL, userOK, j7⟩)
  rw [← hc0d] at e3
  have hf0 : y0.scYieldFrom = none := by rw [hy0.yieldFrom, ← a56, hyf, optRefS_zero]
  have htb : y0.scTcb = some (specPtr t) := by rw [hy0.tcb, ← scTcbA_eqSc, ← htd, optRefS_ne ht0]
  have esw := yieldSwitch_requeue_specA (p := scNameA m sc) hkk htb hsched htK (ccur ▸ hcK) hltS d en
  have hst2 : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) := by
    have hkq : σq.kheap = σ1.kheap := by rw [eqσ]
    exact returnConsumed_stateA (σ := σq) (p := scNameA m sc) (hkq ▸ hkk) (x := { xc with tcbState := .restart })
      (by rw [hkq, hσ1]; simp only [stUpdA, setObjA, Function.update_self]) rfl hret
  refine ⟨xc, σ1, σ2, wordsFromTime c.bv, σ3, s3, hkc, hσ1, hsp, ?_, hst2, hrun, ?_, Q, Rl, J2⟩
  · rw [← hname]
    exact yieldTo_returnNow_specA hkk hf0 hres esw hret
  · rw [hprog c su hu, e3, bind_ok]

end

end

end Fl4ProofsA64.P3
