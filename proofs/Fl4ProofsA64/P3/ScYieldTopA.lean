/-
P3 (AArch64): the successful local-target SC YieldTo decoder.
[S] The SC's CORE is the current CPU. [J] The bound TCB's affinity
agrees with that of its SC. Stage 3 projects the equality via P1
ScAff.core_eq from JEntA.sys.ent.bxi.scAff. The nonnull SC placement
and the caller outside the release queue are the existing ObjsOK.sc0
and ScYieldGap entry conditions.
-/
import Fl4ProofsA64.P3.ScYieldBodyA
import Fl4ProofsA64.P3.ScInvokeTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section

private theorem decodeYieldTo_specA {σ : State Unit} {p t ct : ObjRef} {x c : Tcb} {y : SchedContext}
    {n : Nat} {label : Data} (hl : genInvocationType label = .schedContextYieldTo) (caps : List Cap)
    (hk : σ.kheap p = some (.schedContext y n)) (hb : y.scTcb = some t)
    (ht : σ.kheap t = some (.tcb x)) (hc : σ.kheap ct = some (.tcb c)) (hcur : σ.curThread = ct)
    (hne : t ≠ ct) (hprio : ¬ x.tcbPriority > c.tcbMcpriority) (hy : c.tcbYieldTo = none) :
    (decodeSchedContextInvocation (Z := Unit) label p caps).run σ =
      ({(.ok (.invokeSchedContextYieldTo p), σ)}, False) := by
  unfold decodeSchedContextInvocation
  rw [hl]
  unfold decodeSchedContextYieldTo
  rw [run_bind_okA (run_liftEA (getScTcb_eqSc hk)), hb]
  simp only [NonDetE.whenE, reduceCtorEq, not_false_eq_true, ↓reduceIte, ndE_pure_bindA]
  have current : NonDet.gets (fun s : State Unit => s.curThread) σ = ({(ct, σ)}, False) := by
    change ({(σ.curThread, σ)}, False) = _
    rw [hcur]
  rw [run_bind_okA (run_liftEA current)]
  simp only [NonDetE.whenE, Option.some.injEq, hne, ↓reduceIte, ndE_pure_bindA, the_someA]
  rw [run_bind_okA (run_liftEA (threadGet_eqSc _ ht)), run_bind_okA (run_liftEA (threadGet_eqSc _ hc))]
  simp only [NonDetE.whenE, hprio, ↓reduceIte, ndE_pure_bindA]
  rw [run_bind_okA (run_liftEA (threadGet_eqSc _ hc)), hy]
  simp only [NonDetE.whenE, ne_eq, not_true_eq_false, ↓reduceIte, ndE_pure_bindA]
  rfl

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem decodeYieldTo_concA {s s1 : S} {a a1 : A} {sc t ct : U64}
    (ht : obj.Sc.tcb st sc s = ok t)
    (he : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hq : t != 0#u64 → smp.remote_tcb_stall st ar s a t = ok (s, a))
    (ht' : obj.Sc.tcb st sc s1 = ok t) (hcur : sched.cur_thread st s1 = ok ct) (ht0 : t ≠ 0#u64) (hne : t ≠ ct)
    (hp : ¬ L.mem s1 (prioA t) > L.mem s1 (mcpA ct)) (hy : L.mem s1 (yieldA ct) = 0#u64)
    (call : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextYieldTo sc call extra = (do
      let s2 ← sched.set_thread_state st s1 ct sched.TS_RESTART
      let (s3, a2) ← schedcontext.yield_to st ar s2 a1 sc call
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
  rw [ht', bind_ok, eq_of_spec_fd (obj.Tcb.is_null.spec t), bind_ok, decide_eq_false ht0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have htne : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t ct = ok false := by
    unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq
    simp [hne]
  rw [htne, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eq_of_spec_fd (obj.Tcb.prio.spec s1 t), bind_ok, obj.Tcb.mcp.specA, bind_ok, if_neg hp,
    eq_of_spec_fd (obj.Tcb.yield_to.spec s1 ct), bind_ok, hy]
  rfl

private theorem optRefYield_injA {u v : U64} (h : optRefS u = optRefS v) : u = v := by
  by_cases hu : u = 0#u64 <;> by_cases hv : v = 0#u64
  · exact hu.trans hv.symm
  · rw [hu, optRefS_zero, optRefS_ne hv] at h; cases h
  · rw [hv, optRefS_zero, optRefS_ne hu] at h; cases h
  · rw [optRefS_ne hu, optRefS_ne hv] at h
    exact specPtr_inj (Option.some.inj h)

set_option maxHeartbeats 550000 in
/-- Successful SC YieldTo. [S] `hcore` limits the case to a local SC.
[J] `hAff` is the target's SC/TCB affinity equality, projected from
`JEntA.sys.ent.bxi.scAff` at Stage 3. The result carries both new
relations, the two previous-yielder arms, and the aligned write frame. -/
theorem sc_decode_yield_to_localA (hA : P0.ArchTotal ar)
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ)
    {a a1 : A} {sc t ct : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (hct : ct ∈ Z.T) (hne : t ≠ ct)
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    (hcore : L.mem s (scCoreA sc) = L.cpu s) (hAff : L.mem s (affA t) = L.mem s (scCoreA sc))
    (hbound : L.mem s (scA t) = sc)
    (hcurR : specPtr ct ∉ σ.releaseQueue) {x : Tcb}
    (hx : σ.kheap (specPtr ct) = some (.tcb x)) (hr : runnable x.tcbState = true)
    (htSc : obj.Sc.tcb st sc s = ok t)
    (he : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hq : t != 0#u64 → smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hc' : sched.cur_thread st s1 = ok ct) (htSc' : obj.Sc.tcb st sc s1 = ok t)
    (hprio : ¬ L.mem s1 (prioA t) > L.mem s1 (mcpA ct)) (hy : L.mem s1 (yieldA ct) = 0#u64)
    (hmb : sporadic.min_budget ar a1 ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a1 v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (call : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize) {label : Data}
    (hl : genInvocationType label = .schedContextYieldTo) (caps : List Cap) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextYieldTo sc call extra ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a1 ∧ ∃ data σ0 σ1 σ' Q',
      (decodeSchedContextInvocation (Z := Unit) label (scNameA m sc) caps).run σ =
        ({(.ok (.invokeSchedContextYieldTo (scNameA m sc)), σ)}, False) ∧
      setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ0)}, False) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo (scNameA m sc)) σ0 = ({(data, σ1)}, False) ∧
      ((data = [] ∧ σ' = σ1) ∨ ∃ tm, data = wordsFromTime tm ∧
        (do NonDet.when (call = true) (replyFromKernel (specPtr ct) (0, data))
            setThreadState (specPtr ct) .running) σ1 = ({((), σ')}, False)) ∧
      YieldQueueRelA (st := st) {Z with Q := Q'} m κ r.2.1 σ' ∧
      WritesIn st s r.2.1 (fun b => MWrA (st := st) Z m σ s b ∨ b = yieldA ct ∨ b = stA ct ∨
        (call = true ∧ ScConsumedRegsA ct b) ∨
        (let yf := L.mem s (scYieldFromA sc); yf ≠ 0#u64 ∧ (ScConsumedRegsA yf b ∨ b = yieldA yf)))
    ⦄ := by
  obtain ⟨H1, hs1, F0⟩ := sc_stall_entryA hA H.sched H.states he hq
  obtain ⟨-, M1, Y1⟩ := yieldQueueFrameA H.sched H.states H.mcp H.links rfl F0.wr
  have H1' : YieldQueueRelA (st := st) Z m κ s1 σ := ⟨H1, hs1, M1, Y1⟩
  have ht0 := (tcb_ne01Sc (H.sched.core.tcbs t ht)).1
  rw [decodeYieldTo_concA htSc he hq htSc' hc' ht0 hne hprio hy]
  have hcur := ok_inj_ff ((eq_of_spec_fd (sched.cur_thread.spec (L := L) s1)).symm.trans hc')
  have hwT := ok_inj_ff ((eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s1 sc)).symm.trans htSc')
  obtain ⟨y, n, hk, hyR⟩ := H1.scr.sc sc hc
  obtain ⟨xt, hxt, -, -, htP⟩ := H1.rest.prio t ht
  obtain ⟨xm, hxm, hm, -⟩ := M1 ct hct
  rw [hx] at hxm
  cases hxm
  obtain ⟨xy, hxy, hyC⟩ := Y1.tcb ct hct
  rw [hx] at hxy
  cases hxy
  have htb : y.scTcb = some (specPtr t) := by rw [hyR.tcb, ← scTcbA_eqSc, hwT, optRefS_ne ht0]
  have hd : (decodeSchedContextInvocation (Z := Unit) label (scNameA m sc) caps).run σ =
      ({(.ok (.invokeSchedContextYieldTo (scNameA m sc)), σ)}, False) :=
    decodeYieldTo_specA hl caps hk htb hxt hx (H1.sch.curThread.trans (congrArg specPtr hcur))
      (fun e => hne (specPtr_inj e))
      (by rw [GT.gt, BitVec.lt_def, ← htP, ← hm, ← UScalar.lt_equiv]; exact hprio)
      (by rw [hyC, hy]; rfl)
  have hv : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  refine WP.spec_bind (yieldRunnableA H1' hct hx hr rfl hv) ?_
  rintro s2 ⟨σ2, hRestart, H2, hheap, cur2, rel2, sz, w⟩
  let x2 := {x with tcbState := ThreadState.restart}
  have hxc : σ2.kheap (specPtr ct) = some (.tcb x2) := by rw [hheap, updKSc_same]
  have ne : scNameA m sc ≠ specPtr ct := fun e => by rw [e, hx] at hk; cases hk
  have hk2 : σ2.kheap (scNameA m sc) = some (.schedContext y n) := by
    rwa [hheap, updKSc_kheap, Function.update_of_ne ne]
  obtain ⟨y2, n2, hks2, hy2⟩ := H2.sched.scr.sc sc hc
  rw [hk2] at hks2
  cases hks2
  have hT2 : L.mem s2 (scTcbA sc) = t := by
    apply optRefYield_injA
    rw [scTcbA_eqSc, ← hy2.tcb, htb, optRefS_ne ht0]
  have hcur2 : L.curW s2 = ct := specPtr_inj (H2.sched.sch.curThread.symm.trans
    (cur2.trans (H1.sch.curThread.trans (congrArg specPtr hcur))))
  have hcore2 : L.mem s2 (scCoreA sc) = L.cpu s2 := by
    rw [H2.sched.scCore sc hc, ← H.sched.scCore sc hc, hcore, H.sched.cpu_eq H2.sched]
  have hAffTarget : ScAff st ({t} : Set U64) s := by
    intro u hu _
    have e : u = t := by simpa using hu
    subst u
    rw [hbound, hAff]
  have ha := yield_local_target_of_scAffA hAffTarget (by simp : t ∈ ({t} : Set U64)) (hC0 sc hc) hbound hcore
  have hon2 := yieldAffKeepA H.sched H2.sched ht ht ha
  obtain ⟨x0, h0, link0⟩ := H.sched.sch.tcb t ht
  rw [hxt] at h0
  cases h0
  have hkT2 : σ2.kheap (specPtr t) = some (.tcb xt) := by
    rwa [hheap, updKSc_kheap, Function.update_of_ne (fun e => hne (specPtr_inj e))]
  obtain ⟨xt2, hxt2, link2⟩ := H2.sched.sch.tcb t ht
  rw [hkT2] at hxt2
  cases hxt2
  have heq : optScA m (L.mem s2 (scA t)) = some (scNameA m sc) := by
    rw [← link2, link0, hbound]
    simp [optScA, hC0 _ hc, scNameA_eq]
  have hs2 : L.mem s2 (scA t) = sc := by
    by_cases e : L.mem s2 (scA t) = 0#u64
    · simp [optScA, e] at heq
    · simp only [optScA, e, ↓reduceIte] at heq
      exact H2.sched.scp.inj _ (H2.sched.rest.scMem t ht e) _ hc (Option.some.inj heq)
  obtain ⟨z, hz, link⟩ := H2.links.tcb ct hct
  rw [hxc] at hz
  cases hz
  have hyc2 : L.mem s2 (yieldA ct) = 0#u64 := by
    change x.tcbYieldTo = _ at link
    rw [hyC, hy] at link
    by_contra e
    simp [optScA, e] at link
  obtain ⟨y0, n0, hk0, hy0⟩ := H.sched.scr.sc sc hc
  rw [hk] at hk0
  cases hk0
  have sameYF : L.mem s2 (scYieldFromA sc) = L.mem s (scYieldFromA sc) := by
    apply optRefYield_injA
    unfold scYieldFromA layout.sc.YIELD_FROM
    exact hy2.yieldFrom.symm.trans hy0.yieldFrom
  have hBody := yieldBodyA H2 a1 hc ht hct hC0 hne hcore2 hon2 hcur2 hT2 hs2 hyc2
    hxc rfl (rel2.symm ▸ hcurR) call hmb hmax htu
  refine WP.spec_bind hBody ?_
  rintro ⟨s3, a2⟩ ⟨ea, data, σ3, σ', Q', heBody, hret, H', -, w'⟩
  refine (WP.spec_ok _).2 ⟨rfl, ea, data, σ2, σ3, σ', Q', hd, hRestart, heBody, hret, H', ?_⟩
  have w0 := F0.wr.trans w
  exact (w0.trans w').mono fun b e => by
    rcases e with (e | e | e) | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inl (Or.inr (swr_ksb rfl F0.wr.1 e))
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inl (mwr_back rfl rfl sz w0.1 e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rwa [sameYF] at e))))

end

end

end Fl4ProofsA64.P3.Sched
