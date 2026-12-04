/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **SchedContext YieldTo, the reply arm, at the record**.

`decode_invocation` on a SchedContext cap with the YieldTo label at a syscall entry (`JSyscallA.scYieldReplyA`), for
a bound thread that is not schedulable: `yield_to` finds no previous yielder, `resume` and `yield_switches` write
nothing, and the caller gets the consumed time at once (`consumedReplyA`).

Named premises:
* [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmax`, `htu`;
* [J] `hbound` (the bound thread's SC is this SC, as in `sc_decode_yield_to_localA`);
* [S] `h1` (`numNodes = 1`), `hyf` (no previous yielder: `complete_yield_to` is not lifted), `hon` (the target is on
  this core), `hns` (the target is not schedulable: the lower-priority requeue and the switching arm are not lifted).

The decode succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3ScConsumedA
import Fl4ProofsA64.P3.ScYieldResumeA
import Fl4ProofsA64.P3.ScYieldSwitchA
import Fl4ProofsA64.P3.ScYieldCompleteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- The YieldTo decode of a bound, other thread whose priority the caller controls. -/
theorem scDecodeYield_eqA {s s1 : S} {a : A} {sc t ct : U64} (ht : obj.Sc.tcb st sc s = ok t)
    (he : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s, a))
    (hcur : sched.cur_thread st s = ok ct) (ht0 : t ≠ 0#u64) (hne : t ≠ ct)
    (hp : ¬ L.mem s (prioA t) > L.mem s (mcpA ct)) (hy : L.mem s (yieldA ct) = 0#u64)
    (hst : sched.set_thread_state st s ct sched.TS_RESTART = ok s1)
    (call : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextYieldTo sc call extra = (do
      let (s3, a2) ← schedcontext.yield_to st ar s1 a sc call
      ok (core.result.Result.Ok (), s3, a2)) := by
  unfold schedcontext.decode
  rw [ht, bind_ok, he, bind_ok]
  simp only [uncurry_apply_pair, hcur, bind_ok]
  have hConsumed : fl4_abi.label.SchedContextYieldTo ≠ fl4_abi.label.SchedContextConsumed := by
    unfold fl4_abi.label.SchedContextYieldTo fl4_abi.label.SchedContextConsumed
    decide
  have hBind : fl4_abi.label.SchedContextYieldTo ≠ fl4_abi.label.SchedContextBind := by
    unfold fl4_abi.label.SchedContextYieldTo fl4_abi.label.SchedContextBind
    decide
  have hObj : fl4_abi.label.SchedContextYieldTo ≠ fl4_abi.label.SchedContextUnbindObject := by
    unfold fl4_abi.label.SchedContextYieldTo fl4_abi.label.SchedContextUnbindObject
    decide
  have hUnb : fl4_abi.label.SchedContextYieldTo ≠ fl4_abi.label.SchedContextUnbind := by
    unfold fl4_abi.label.SchedContextYieldTo fl4_abi.label.SchedContextUnbind
    decide
  simp only [hConsumed, hBind, hObj, hUnb, ↓reduceIte]
  rw [ht, bind_ok, eq_of_spec_fd (obj.Tcb.is_null.spec t), bind_ok, decide_eq_false ht0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have htne : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t ct = ok false := by
    unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq
    simp [hne]
  rw [htne, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eq_of_spec_fd (obj.Tcb.prio.spec s t), bind_ok, obj.Tcb.mcp.specA, bind_ok, if_neg hp,
    eq_of_spec_fd (obj.Tcb.yield_to.spec s ct), bind_ok, hy, hst, bind_ok]
  rfl

/-- `yield_to` with no previous yielder, a no-op `resume` and an unschedulable bound thread. -/
theorem yieldTo_notReady_concA {s1 : S} {a : A} {sc t ct : U64} (call : Bool)
    (hF : L.mem s1 (scYieldFromA sc) = 0#u64) (eres : schedcontext.resume st ar s1 a sc = ok (s1, a))
    (hcur : sched.cur_thread st s1 = ok ct) (hT : L.mem s1 (scTcbA sc) = t)
    (hs : sched.is_schedulable st s1 t = ok false) :
    schedcontext.yield_to st ar s1 a sc call = (do
      let s3 ← schedcontext.set_consumed st ar s1 a sc ct call
      let s4 ← sched.set_thread_state st s3 ct sched.TS_RUNNING
      ok (s4, a)) := by
  have hsw : schedcontext.yield_switches st s1 sc ct = ok (false, s1) := by
    unfold schedcontext.yield_switches
    rw [eq_of_spec_fd (obj.Sc.tcb.spec s1 sc), bind_ok, hT, hs, bind_ok]
    rfl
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

/-- An unschedulable thread, as `is_schedulable` reads it. -/
theorem notReady_isSchedulableA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (hrel : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ↔ specPtr t ∉ σ.releaseQueue)
    (hst : StEqA Z.T (L.mem s) σ) (hns : schedulable (specPtr t) σ = false) :
    sched.is_schedulable st s t = ok false := by
  rw [is_schedulable_eqA, schedulable_eqA H ht hrel hst, hns]

/-- The spec's `yield_to` in the same case: the consumed time at once. -/
theorem yieldTo_notReady_specA {σ σ2 : State Unit} {p t : ObjRef} {y : SchedContext} {n : Nat} {d : List Data}
    (hk : σ.kheap p = some (.schedContext y n)) (hf0 : y.scYieldFrom = none) (htb : y.scTcb = some t)
    (hsched : schedulable t σ = false) (hres : schedContextResume (Z := Unit) p σ = ({((), σ)}, False))
    (hret : returnConsumed (Z := Unit) p σ = ({(d, σ2)}, False)) :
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
  have esw : yieldSwitchA p σ = ({(true, σ)}, False) := by
    unfold yieldSwitchA
    rw [nd_bind_oneSc (getScTcb_eqSc hk), htb,
      nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl),
      nd_gets_bindSc, hsched]
    rfl
  rw [eq, nd_bind_oneSc e0, nd_bind_oneSc hres, nd_bind_oneSc esw]
  exact hret

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **SchedContext YieldTo's reply arm at a syscall entry** (module docstring). -/
theorem JSyscallA.scYieldReplyA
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
    (hprio : ¬ L.mem s (prioA (L.mem s (scTcbA sc))) > L.mem s (mcpA (L.curW s)))
    (hy : L.mem s (yieldA (L.curW s)) = 0#u64) (hyf : L.mem s (scYieldFromA sc) = 0#u64)
    (hon : L.mem s (affA (L.mem s (scTcbA sc))) = L.cpu s) (hbound : L.mem s (scA (L.mem s (scTcbA sc))) = sc)
    (hns : ∀ xc, σ.kheap σ.curThread = some (.tcb xc) →
      schedulable (specPtr (L.mem s (scTcbA sc))) (stUpdA σ σ.curThread xc .restart) = false) :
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
  rw [← htd] at ht0 hne hprio hon hbound hns
  rw [← hc0d] at hne hprio hy hst J1
  have ht : t ∈ Z.T := by
    rw [htd] at ht0 ⊢; rw [← J.tcbs]; exact T0.blkA.2.2.1.2.2.yt.1 sc hcH ht0
  have hcZ : c0 ∈ Z.T := by rw [hc0d]; exact J.sr.curT
  have hca : TcbAddr c0 := J.sr.core.tcbs _ hcZ
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have hstall : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s, a) := by
    rw [htd]; exact J.scStallA hCs h1 hslot hcap
  obtain ⟨s1, hs1⟩ : ∃ q, q = L.wr s (stA c0) sched.TS_RESTART := ⟨_, rfl⟩
  obtain ⟨σ1, hσ1⟩ : ∃ q, q = stUpdA σ σ.curThread xc .restart := ⟨_, rfl⟩
  rw [← hs1] at hst J1
  rw [← hσ1] at hsp J1
  have sA : Aligned (stA c0) := by rw [stA_eq]; exact field_aligned hca (by simp) (by simp)
  have farT : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s1 (wa t K) = L.mem s (wa t K) :=
    fun K k1 k2 => by
    rw [hs1]
    exact mem_wr_ne' sA (field_aligned hta k1 k2)
      (by rw [stA_eq]; exact field_ne (K2 := K) hca hta (by simp) k1 (fun e => absurd e.symm hne))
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
  have hbound1 : L.mem s1 (scA t) = sc := (farT 3464#u64 (by simp) (by simp)).trans hbound
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := yieldAffKeepA J.sr J1.sr ht ht hon
  have states1 : StEqA Z.T (L.mem s1) σ1 := fun u hu y hy => (J1.ep.at_tcb hu hy).st
  have hsched : schedulable (specPtr t) σ1 = false := by rw [hσ1]; exact hns xc hkc
  -- resume, yield_switches
  have R1 := yield_resume_noopA (ar := ar) J1.sr states1 a hc hC0 ht hon1 hT1 hbound1 (hmb a)
  obtain ⟨⟨s1', a'⟩, eres, ⟨er, hres⟩⟩ := exists_of_specA R1
  cases er
  have hs : sched.is_schedulable st s1 t = ok false :=
    notReady_isSchedulableA J1.sr.toSchedSRN ht (J1.sr.relOn ht hon1) states1 hsched
  have hcur1 : sched.cur_thread st s1 = ok c0 :=
    (eq_of_spec_fd (sched.cur_thread.spec s1)).trans
      (congrArg ok (specPtr_inj (J1.j.1.sch.curThread.symm.trans
      (show σ1.curThread = specPtr c0 by rw [hσ1, hc0d]; exact J.j.1.sch.curThread))))
  have hyt := yieldTo_notReady_concA (ar := ar) call hF1 eres hcur1 hT1 hs
  have hprog : ∀ c su, schedcontext.update_consumed st ar s1 a sc = ok (c, su) →
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        (do let s4 ← vspace.reply1 st su c0 call c; ok (core.result.Result.Ok (), s4, a)) := fun c su hu => by
    have htSc : obj.Sc.tcb st sc s = ok t := by rw [htd]; exact eq_of_spec_fd (P1.obj.Sc.tcb.spec s sc)
    have hct : sched.cur_thread st s = ok c0 := by rw [hc0d]; exact cur_thread_ok s
    rw [hcap, decodeSc_programA, if_neg Bool.false_ne_true, hlbl,
      scDecodeYield_eqA htSc hstall hct ht0 hne hprio hy hst, hyt]
    unfold schedcontext.set_consumed vspace.reply1
    rw [hu, bind_ok]
    cases call <;> simp [Std.bind_assoc] <;> rfl
  obtain ⟨xc', σ1', c, su, σ2, σ3, s3, hkc', e1, -, hu, hret, hrun, e3, Q, Rl, J2⟩ :=
    J.consumedReplyA hA hmax htu hslot hcov hcap hext call (fun c su hu s' h2 σX => by
      rw [← hc0d, ← hs1] at hu
      rw [← hc0d] at h2
      have hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
          ok (core.result.Result.Ok (), s', a) := by rw [hprog c su hu, h2, bind_ok]
      obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
        (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
        (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
          DecArmS1aC, capFam])
        (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σX m
      exact ⟨sysl, symL, userOK, j7⟩)
  rw [hkc] at hkc'; cases hkc'
  have e1' : σ1' = σ1 := e1.trans hσ1.symm
  subst σ1'
  rw [← hc0d, ← hs1] at hu
  rw [← hc0d] at e3
  rw [← hσ1] at hret
  have hf0 : y0.scYieldFrom = none := by rw [hy0.yieldFrom, ← a56, hyf, optRefS_zero]
  have htb : y0.scTcb = some (specPtr t) := by rw [hy0.tcb, ← scTcbA_eqSc, ← htd, optRefS_ne ht0]
  have hst2 : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) :=
    returnConsumed_stateA hkk (x := { xc with tcbState := .restart })
      (by rw [hσ1]; simp only [stUpdA, setObjA, Function.update_self]) rfl hret
  refine ⟨xc, σ1, σ2, wordsFromTime c.bv, σ3, s3, hkc, hσ1, hsp, ?_, hst2, hrun, ?_, Q, Rl, J2⟩
  · rw [← hname]
    exact yieldTo_notReady_specA hkk hf0 htb hsched hres hret
  · rw [hprog c su hu, e3, bind_ok]

end

end

end Fl4ProofsA64.P3
