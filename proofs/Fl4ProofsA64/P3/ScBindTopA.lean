/-
P3 (AArch64): the successful local thread Bind decoder and invocation.
[S] Target TCB and SC on the current core, with the initial target stall
covered by the no-op stall contract. The same-core migration corresponds
to seL4 c98d70ad, src/object/schedcontext.c:320.
[J] A runnable unbound target is absent from every ready queue. The
Stage-3 join supplies the exclusion from JEntA.sys.ent.bxi.2.1 (BoundInv.q).
The notification capability arm is sc_decode_ntfn_invokeA specialized to Bind.
-/
import Fl4ProofsA64.P3.ScBindTcbA
import Fl4ProofsA64.P3.ScInvokeTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section

set_option maxHeartbeats 400000

private theorem bind_getReleasedA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (hne : scActive x = true → x.scRefills ≠ []) :
    getScReleased (Z := Unit) p σ = ({(scReleased σ.curTime x, σ)}, False) := by
  have hr : scActive x = true → readScRefillReady (Z := Unit) p σ = some (refillReady σ.curTime (refillHd x)) := by
    intro ha
    show Option.bind (readRefillHead p σ) (fun h => Option.bind (Lookup.asks (fun s : State Unit => s.curTime) σ)
      (fun ct => Lookup.oreturn (refillReady ct h) σ)) = _
    rw [readRefillHead_eqA hk (hne ha)]; rfl
  have ha : readScActive (Z := Unit) p σ = some (scActive x) := by
    show Option.bind (readSchedContext p σ) (fun sc => Lookup.oreturn (scActive sc) σ) = _
    rw [readSchedContext_eqA hk]; rfl
  have e : readScReleased (Z := Unit) p σ = some (scReleased σ.curTime x) := by
    show Option.bind (readScActive p σ) (fun a => (if a then readScRefillReady p else Lookup.oreturn false) σ) = _
    rw [ha]
    cases h : scActive x
    · simp [scReleased, h, Lookup.oreturn]
    · simp [scReleased, h, hr h]
  simp [getScReleased, NonDet.getsThe, e, NonDet.assertOpt]; rfl

/-- The spec decode of Bind of an unbound thread to an unbound SC. -/
theorem decodeBind_threadA {σ : State Unit} {p u : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (ht : σ.kheap u = some (.tcb x)) (hs : σ.kheap p = some (.schedContext y n))
    (ht0 : x.tcbSchedContext = none) (hs0 : y.scTcb = none)
    (hn : scActive y = true → y.scRefills ≠ [])
    (hb : ipcQueuedThreadState x.tcbState = true → scReleased σ.curTime y = true)
    (rest : List Cap) :
    (decodeSchedContextBind (Z := Unit) p (.threadCap u :: rest)).run σ =
      ({(.ok (.invokeSchedContextBind p (.threadCap u)), σ)}, False) := by
  unfold decodeSchedContextBind
  simp only [List.length_cons, Nat.succ_ne_zero, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA,
    List.head?_cons, the_someA]
  rw [run_bind_okA (run_liftEA (getSchedContext_eqA hs))]
  simp only [hs0, ne_eq, not_true_eq_false, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA]
  unfold getTcbObjRef getThreadState
  rw [run_bind_okA (run_liftEA (threadGet_eqSc Tcb.tcbSchedContext ht))]
  simp only [ht0, ne_eq, not_true_eq_false, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA]
  rw [run_bind_okA (run_liftEA (threadGet_eqSc Tcb.tcbState ht)), run_bind_okA (run_liftEA (bind_getReleasedA hs hn))]
  have hno : ¬ (ipcQueuedThreadState x.tcbState = true ∧ ¬ scReleased σ.curTime y = true) :=
    fun h => h.2 (hb h.1)
  rw [if_neg hno, ndE_pure_bindA]
  rfl

private theorem bind_restart_eqA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) :
    setThreadState (Z := Unit) p .restart σ =
      ({((), stsActA (updKSc σ p (.tcb { x with tcbState := .restart })) p)}, False) := by
  unfold setThreadState
  rw [nd_bind_oneSc (threadSet_eqSc _ hk)]
  unfold setThreadStateAct
  repeat rw [nd_gets_bindSc]
  unfold stsActA NonDet.when
  split <;> rfl

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem bind_isBlockedA {s : S} {t : U64} {ts : ThreadState}
    (hst : (L.mem s (stA t)).val = tsCodeA ts) :
    sched.is_blocked st s t = ok (ipcQueuedThreadState ts) := by
  unfold sched.is_blocked
  rw [eq_of_spec_fd (obj.Tcb.state.spec s t), bind_ok]
  have e : ∀ k : U64, L.mem s (stA t) = k ↔ tsCodeA ts = k.val :=
    fun k => ⟨fun h => h ▸ hst.symm, fun h => UScalar.eq_of_val_eq (hst.trans h)⟩
  have e5 : sched.TS_BLOCKED_ON_REPLY = 5#u64 := by unfold sched.TS_BLOCKED_ON_REPLY; rfl
  obtain ⟨-, -, h3, h4, h6⟩ := ts_vals
  simp only [e, h3, h4, h6, e5]
  cases ts <;> simp [tsCodeA, ipcQueuedThreadState]

theorem bind_scReleasedA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) :
    sporadic.sc_released st s sc = ok (scReleased σ.curTime x) := by
  obtain ⟨y, k, hy, hx⟩ := H.scr.sc sc hc
  rw [hk] at hy; cases hy
  have ha : sporadic.sc_active st s sc = ok (scActive x) := by
    unfold sporadic.sc_active
    rw [eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) s sc), bind_ok]
    congr 1
    apply decide_eq_decide.2
    rw [gt_iff_valSc, hx.max]
    rfl
  unfold sporadic.sc_released
  rw [ha, bind_ok]
  by_cases h : scActive x = true
  · rw [if_pos h, scReleased, h, Bool.true_and]
    have hReady := getScRefillReady_eqA hk (H.inv.ne hk h)
    exact eq_of_spec_fd (WP.spec_mono (ready_refinesA H.scr H.sch.time hc hk h) fun b hb =>
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hReady.symm.trans hb)))).1.symm)
  · have h0 : scActive x = false := (Bool.not_eq_true _) ▸ h
    rw [if_neg h, scReleased, h0, Bool.false_and]

theorem bind_decode_bodyA {s : S} {a : A} {sc ct t : U64}
    {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {b : Bool}
    (hs : obj.Sc.tcb st sc s = ok 0#u64) (hc : sched.cur_thread st s = ok ct)
    (hcap : schedcontext.extra_cap st s extra 0#usize = ok (some (.Thread t)))
    (ht : obj.Tcb.sc st t s = ok 0#u64) (hb : sched.is_blocked st s t = ok b)
    (hr : b = true → sporadic.sc_released st s sc = ok true)
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextBind sc call extra = (do
      let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
      let (s2, a2) ← schedcontext.bind_tcb st ar s1 a sc t
      ok (core.result.Result.Ok (), s2, a2)) := by
  cases b
  · rw [sc_decode_bind_thread_unblocked_eqA hs hc hcap ht hb, hstall, bind_ok]
    rfl
  · unfold schedcontext.decode
    simp (config := { decide := true }) only [fl4_abi.label.SchedContextBind,
      fl4_abi.label.SchedContextConsumed, hs, hc, hcap, ht, hb, hr rfl, hstall, bind_ok,
      uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true]

private theorem bind_inClass_blockedA {x : Tcb}
    (hr : runnable x.tcbState = false) (hc : inClassRSc x.tcbState x.tcbFault) :
    ipcQueuedThreadState x.tcbState = true := by
  rcases hc with h | ⟨u, h⟩ | ⟨e, d, h, -⟩ | ⟨e, r, d, h⟩
  · rw [h] at hr; cases hr
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]; rfl

private theorem bind_decode_finishA {s s1 s2 : S} {a a2 : A} {sc ct t : U64}
    (hR : sched.set_thread_state st s ct sched.TS_RESTART = ok s1)
    (hB : schedcontext.bind_tcb st ar s1 a sc t = ok (s2, a2)) (ha : a2 = a) :
    (do
      let q ← sched.set_thread_state st s ct sched.TS_RESTART
      let (s', a') ← schedcontext.bind_tcb st ar q a sc t
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s', a')) =
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, a) := by
  rw [hR, bind_ok, hB, bind_ok]
  exact congrArg (fun ax => ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, ax)) ha

private theorem bind_postA {α : Type} {r : Result α} {x : α}
    (he : r = ok x) {P : α → Prop} (h : P x) : r ⦃ P ⦄ := by
  rw [he]
  exact (WP.spec_ok x).2 h

-- The equations above expose the concrete steps needed by the composition.
attribute [local irreducible] schedcontext.decode schedcontext.bind_tcb sched.set_thread_state

private theorem bind_after_restartA
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ σ1 : State Unit}
    (H : SchedSRA st Z m κ s σ) (H1 : SchedSRA st Z m κ s1 σ1) (hst1 : StEqA Z.T (L.mem s1) σ1)
    (a : A) (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    {sc t ct : U64} (ht : t ∈ Z.T) (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64)
    {x xc : Tcb} {y : SchedContext} {n : Nat}
    (hkt : σ.kheap (specPtr t) = some (.tcb x)) (hkc : σ.kheap (specPtr ct) = some (.tcb xc))
    (hk : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (hxn : x.tcbSchedContext = none) (hyn : y.scTcb = none) (hr : runnable xc.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hcpu : L.mem s (scCoreA sc) = L.cpu s)
    (hni : NotIdleScA m (scNameA m sc))
    (hnq : runnable x.tcbState = true → ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hb : ipcQueuedThreadState x.tcbState = true → scReleased σ.curTime y = true)
    (hR : setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ1)}, False))
    (hh : σ1.kheap = (updKSc σ (specPtr ct) (.tcb { xc with tcbState := .restart })).kheap)
    (w1 : WritesIn st s s1 (fun b => SWrA (st := st) Z s b ∨ b = stA ct)) :
    ∃ s2 σ' Q' R', schedcontext.bind_tcb st ar s1 a sc t = ok (s2, a) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextBind (scNameA m sc) (.threadCap (specPtr t))) σ1 =
        ({([], σ')}, False) ∧ SchedSRA st { Z with Q := Q', R := R' } m κ s2 σ' ∧
      WritesIn st s s2 (fun b => MWrA (st := st) Z m σ s b ∨ b = stA ct) := by
  let p := scNameA m sc
  let u := specPtr t
  let c := specPtr ct
  have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1
    (congrArg Prod.fst (hR.symm.trans (bind_restart_eqA hkc))))).2
  have hqr : σ1.readyQueues = σ.readyQueues := by
    rw [e]
    unfold stsActA
    split <;> rfl
  have htr : σ1.curTime = σ.curTime := by
    rw [e]
    unfold stsActA
    split <;> rfl
  have hne : p ≠ c := fun he => by rw [show scNameA m sc = specPtr ct from he, hkc] at hk; cases hk
  have hks1 : σ1.kheap p = some (.schedContext y n) := by
    rw [hh, updKSc_kheap, Function.update_of_ne hne]
    exact hk
  let x1 : Tcb := if u = c then { x with tcbState := .restart } else x
  have hx1 : σ1.kheap u = some (.tcb x1) ∧ x1.tcbSchedContext = none ∧
      (runnable x1.tcbState = true → runnable x.tcbState = true) ∧
      (ipcQueuedThreadState x1.tcbState = true → ipcQueuedThreadState x.tcbState = true) := by
    by_cases eu : u = c
    · have hu : specPtr t = specPtr ct := eu
      have eq : x = xc := KernelObject.tcb.inj
        (Option.some.inj ((show σ.kheap (specPtr ct) = some (.tcb x) from hu ▸ hkt).symm.trans hkc))
      have hv : x1 = { x with tcbState := .restart } := if_pos eu
      have hk' : σ1.kheap u = some (.tcb { x with tcbState := .restart }) := by
        change σ1.kheap (specPtr t) = _
        rw [hu, hh, updKSc_kheap, Function.update_self, eq]
      rw [hv]
      exact ⟨hk', hxn, fun _ => by rwa [eq], fun h => Bool.noConfusion h⟩
    · have hv : x1 = x := if_neg eu
      have hk' : σ1.kheap u = some (.tcb x) := by
        rw [hh, updKSc_kheap, Function.update_of_ne eu]
        exact hkt
      rw [hv]
      exact ⟨hk', hxn, id, id⟩
  obtain ⟨hkT, hxn1, hRun, hBlock⟩ := hx1
  have hword : L.mem s1 (scA t) = 0#u64 := by
    obtain ⟨z, hz, hopt⟩ := H1.sch.tcb t ht
    rw [hkT] at hz; cases hz
    unfold optScA at hopt
    by_contra hh'
    rw [if_neg hh', hxn1] at hopt
    cases hopt
  have hscWord : L.mem s1 (scTcbA sc) = 0#u64 := by
    obtain ⟨z, k, hz, hzR⟩ := H1.scr.sc sc hc
    rw [hks1] at hz; cases hz
    have he := hzR.tcb
    rw [hyn, ← scTcbA_eqSc] at he
    by_contra hnon
    rw [optRefS_ne hnon] at he
    cases he
  have hnq1 : runnable x1.tcbState = true → ∀ d q, u ∉ σ1.readyQueues d q := by
    intro h d q
    rw [hqr]
    exact hnq (hRun h) d q
  have hb1 : runnable x1.tcbState = false → inClassRSc x1.tcbState x1.tcbFault →
      scActive y = true → refillReady σ1.curTime (refillHd y) = true := by
    intro h c' a'
    have e := hb (hBlock (bind_inClass_blockedA h c'))
    rw [scReleased, a', Bool.true_and] at e
    rw [htr]
    exact e
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := by rw [H.aff_eq H1 ht ht, H.cpu_eq H1]; exact hon
  have hcpu1 : L.mem s1 (scCoreA sc) = L.cpu s1 := by
    rw [H1.scCore sc hc, ← H.scCore sc hc, H.cpu_eq H1]; exact hcpu
  have sz : SSzA σ σ1 := by
    intro q z k hq
    rw [hh, updKSc_kheap] at hq
    by_cases eq : q = c
    · rw [eq, Function.update_self] at hq
      cases hq
    · rw [Function.update_of_ne eq] at hq
      exact ⟨z, hq⟩
  have hBind := @sc_bind_tcb_localA S A st ar L Z m κ s1 σ1 H1 hst1 a hmb t sc ht hc h0
    hword hscWord hon1 hcpu1 hni x1 y n hkT hks1 hnq1 hb1
  obtain ⟨r, hStepB, hP⟩ := spec_ex_fd hBind
  rcases r with ⟨s2, a2⟩
  rcases hP with ⟨ea, σ', Q', R', hI, HF, F2⟩
  have hInvoke : invokeSchedContext (Z := Unit) (.invokeSchedContextBind p (.threadCap u)) σ1 =
      ({([], σ')}, False) := by
    change (do schedContextBindTcb (Z := Unit) p u; pure ([] : List Data)) σ1 = _
    rw [nd_bind_oneSc hI]
    rfl
  have hw : WritesIn st s s2 (fun b => MWrA (st := st) Z m σ s b ∨ b = stA ct) := by
    have w : WritesIn st s1 s2 (MWrA (st := st) Z m σ1 s1) := F2.wr
    refine (w1.trans w).mono ?_
    intro b hb'
    rcases hb' with (hs | ht') | he
    · exact Or.inl (Or.inr hs)
    · exact Or.inr ht'
    · exact Or.inl (mwr_back (Z := Z) (Z' := Z) rfl rfl sz w1.1 he)
  exact ⟨s2, σ', Q', R', hStepB.trans (congrArg (fun ax => ok (s2, ax)) ea), hInvoke, HF, hw⟩

/-- Successful same-core [S] thread Bind through its concrete and abstract decoders.
[J] The ready-queue exclusion for the runnable unbound target comes from
`BoundInv.q` at the Stage-3 join. The blocked target's release condition
expresses the successful decoder check. -/
theorem sc_decode_bind_thread_localA
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (a : A) (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    {sc t ct : U64} (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64) (ht : t ∈ Z.T) (hct : ct ∈ Z.T)
    {x xc : Tcb} {y : SchedContext} {n : Nat}
    (hkt : σ.kheap (specPtr t) = some (.tcb x)) (hkc : σ.kheap (specPtr ct) = some (.tcb xc))
    (hk : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (hr : runnable xc.tcbState = true)
    (hsc0 : L.mem s (scTcbA sc) = 0#u64) (ht0 : L.mem s (scA t) = 0#u64)
    (hon : L.mem s (affA t) = L.cpu s) (hcpu : L.mem s (scCoreA sc) = L.cpu s)
    (hni : NotIdleScA m (scNameA m sc))
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hnq : runnable x.tcbState = true → ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hb : ipcQueuedThreadState x.tcbState = true → scReleased σ.curTime y = true)
    (hcur : sched.cur_thread st s = ok ct)
    {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hcap : schedcontext.extra_cap st s extra 0#usize = ok (some (.Thread t)))
    {label : Data} (hl : genInvocationType label = .schedContextBind) (rest : List Cap) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextBind sc call extra ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σ1 σ' Q' R',
        (decodeSchedContextInvocation (Z := Unit) label (scNameA m sc) (.threadCap (specPtr t) :: rest)).run σ =
          ({(.ok (.invokeSchedContextBind (scNameA m sc) (.threadCap (specPtr t))), σ)}, False) ∧
        setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ1)}, False) ∧
        invokeSchedContext (Z := Unit) (.invokeSchedContextBind (scNameA m sc) (.threadCap (specPtr t))) σ1 =
          ({([], σ')}, False) ∧
        SchedSRA st { Z with Q := Q', R := R' } m κ r.2.1 σ' ∧
        WritesIn st s r.2.1 (fun b => MWrA (st := st) Z m σ s b ∨ b = stA ct) ⦄ := by
  let p := scNameA m sc
  let u := specPtr t
  let c := specPtr ct
  obtain ⟨x0, hx0, hxo⟩ := H.sch.tcb t ht
  rw [hkt] at hx0; cases hx0
  have hxn : x.tcbSchedContext = none := by rw [hxo, ht0, optScA, if_pos rfl]
  obtain ⟨y0, k0, hky, hy⟩ := H.scr.sc sc hc
  rw [hk] at hky; cases hky
  have hyn : y.scTcb = none := by rw [hy.tcb, ← scTcbA_eqSc, hsc0, optRefS_zero]
  have hd := decodeBind_threadA hkt hk hxn hyn (H.inv.ne hk) hb rest
  have hrc : ipcQueuedThreadState x.tcbState = true → sporadic.sc_released st s sc = ok true :=
    fun e => (bind_scReleasedA H.toSchedSRN hc hk).trans (congrArg ok (hb e))
  have hD := bind_decode_bodyA (call := call) ((eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s sc)).trans (congrArg ok hsc0))
    hcur hcap ((eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)).trans (congrArg ok ht0))
    (bind_isBlockedA (hst t ht x hkt)) hrc hstall
  have hv : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  obtain ⟨s1, hStepR, σ1, hR, H1, hst1, hh, w1⟩ :=
    spec_ex_fd (sc_set_runnable_stateA H hst hct hkc hr (ts := .restart) rfl hv)
  obtain ⟨s2, σ', Q', R', hStepB, hInvoke, HF, hw⟩ :=
    bind_after_restartA H H1 hst1 a hmb ht hc h0 hkt hkc hk hxn hyn hr hon hcpu hni hnq hb hR hh w1
  have hStep : schedcontext.decode st ar s a fl4_abi.label.SchedContextBind sc call extra =
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, a) :=
    hD.trans (bind_decode_finishA hStepR hStepB rfl)
  have hDecode : (decodeSchedContextInvocation (Z := Unit) label p (.threadCap u :: rest)).run σ =
      ({(.ok (.invokeSchedContextBind p (.threadCap u)), σ)}, False) := by
    unfold decodeSchedContextInvocation
    rw [hl]
    exact hd
  exact bind_postA hStep ⟨rfl, rfl, σ1, σ', Q', R', hDecode, hR, hInvoke, HF, hw⟩

end

end

end Fl4ProofsA64.P3.Sched
