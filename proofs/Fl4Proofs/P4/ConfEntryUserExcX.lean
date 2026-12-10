/-
P4 (DESIGN.md §9), x86_64 confidentiality **W13 Slot 2, Stage 2b: the user-exception entry at the root-thread pair** (`ConfEntryUserExcX`, over `ConfEntryFinIdleX`; prefix `cewu_`).

`fl4CallKernel true (.userLevelFault w1 w2)` at the pair `σ1` / `σ1h` (`σ1h` differs only in the idle TCB's register file): the event stage is
`updateTimeStamp; checkBudgetRestart; handleFault root (.userException ..)`. The root TCB's fault handler is `Null`, so `handleFault` ends with `handleNoFault`:
the root TCB `inactive`, the action `chooseNewThread` (`cewu_hf`, exact outcome). The state is then `cewf_B` and `cewf_call` (`ConfEntryFinIdleX`) runs
`fl4Awaken; schedule; activateThread` in lockstep to the idle thread.
* `cewu_E`: the entry invariant (`cewx4_K`, reprogram flag, `domainTime ≠ 0`, empty ready queues, the root and idle TCBs); `cewu_E_R`: it passes to the `R`-partner.
* `cewu_event`: the event stage is `Rl cewu_P (cewf_B)`; `cewu_closed`: every pair of outcomes is `ReadsEquivX` and `AffectsEquivX` for `aagWX`.
* **`witPair_userExc_closed_x`**: two different Rust stores (`w1 ≠ w1h`), both runs of `handle_user_exception 0 0` return `ok`, each ends at a spec outcome
  (`EvOut`, `RJ`), and every pair of outputs is `ReadsEquivX ∧ AffectsEquivX` (`aagWX`, `lo`).
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4` (as `witPair_closed_x`), and the clock premise `hSuf` (after the clock read the root budget is
sufficient; `timeOracle` is an `opaque` constant, so it is a property of the oracle). No IRQ-oracle premise (the machine state is `initMachineState`, no line is read),
no [J]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntryFinIdleRtX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- **The entry invariant** (module docstring). -/
structure cewu_E (s : State Z) : Prop where
  K : cewx4_K s
  dt : s.domainTime ≠ 0
  rqs : ∀ prio, s.readyQueues s.curDomain prio = []
  idle : s.idleThread = idT.bv
  cur : s.curThread = rT.bv
  itcb : ∃ tc, s.kheap idT.bv = some (.tcb tc) ∧ tc.tcbVtable = .nullCap ∧ tc.tcbYieldTo = none ∧ tc.tcbState = .idleThreadState ∧
    tc.tcbSchedContext = some idleScPtr
  csc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)
  ne : idleScPtr ≠ s.curSc
  root : ∃ tc, s.kheap rT.bv = some (.tcb tc) ∧ tc.tcbFaultHandler = .nullCap

theorem cewu_E_R {s t : State Z} (h : cewx2_R s t) (hE : cewu_E s) : cewu_E t := by
  have hR := h
  have hK := cewx4_K_R h hE.K
  obtain ⟨a, r, rfl⟩ := h
  refine ⟨hK, hE.dt, hE.rqs, hE.idle, hE.cur, ?_, ?_, hE.ne, ?_⟩
  · obtain ⟨tc, hk, h1, h2, h3, h4⟩ := hE.itcb
    obtain ⟨tc', ht, e1, e2, e3, e4⟩ := cewf_idle_R hR hk
    exact ⟨tc', ht, e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4⟩
  · obtain ⟨sc, n, hk⟩ := hE.csc
    exact ⟨sc, n, (cewx2_kh_ntcb hR (p := s.curSc) (fun tc h => by rw [hk] at h; cases h)).trans hk⟩
  · obtain ⟨tc, hk, h1⟩ := hE.root
    obtain ⟨tc', ht, he⟩ := cewx2_kh_tcb hR hk
    exact ⟨tc', ht, (congrArg Tcb.tcbFaultHandler he).trans h1⟩

/-! ### The clock read keeps everything but the machine state, the clock and the consumed time -/

theorem cewu_ts_out (hnd : numDomains = 1) (s : State Z) :
    ∀ x ∈ (updateTimeStamp s).1, ∃ ms c k, x.2 = { s with machineState := ms, curTime := c, consumedTime := k } := by
  intro x hx
  unfold updateTimeStamp at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain ⟨y2, hy2, hx⟩ := hx
  obtain ⟨ms', hm, hy2'⟩ := cewx2_dmo_mem hy2
  obtain ⟨y3, hy3, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy3
  obtain ⟨y4, hy4, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy4
  obtain ⟨y5, hy5, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy5
  have hc : ¬ (numDomains > 1) := by rw [hnd]; decide
  simp only [NonDet.when, if_neg hc] at hx
  obtain ⟨y6, hy6, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy6
  obtain rfl := Set.mem_singleton_iff.1 hx
  exact ⟨ms', _, _, by rw [hy2']⟩

theorem cewu_E_ts (hnd : numDomains = 1) {s : State Z} (hE : cewu_E s) : ∀ x ∈ (updateTimeStamp s).1, cewu_E x.2 := by
  intro x hx
  obtain ⟨ms, c, k, e⟩ := cewu_ts_out hnd s x hx
  rw [e]
  obtain ⟨K1, K2, K3, K4, tc, K5, K6, K7⟩ := hE.K
  exact ⟨⟨K1, K2, K3, K4, tc, K5, K6, K7⟩, hE.dt, hE.rqs, hE.idle, hE.cur, hE.itcb, hE.csc, hE.ne, hE.root⟩

/-! ### The event stage -/

/-- The entry state: the invariant and a sufficient budget after the clock read. -/
def cewu_P (s : State Z) : Prop := cewu_E s ∧ ∀ x ∈ (updateTimeStamp s).1, cewx4_Suf x.2

theorem cewu_stepA (hnd : numDomains = 1) :
    Rl cewu_P (fun _ s => cewu_E s ∧ cewx4_Suf s) (updateTimeStamp : SMonad Z Unit) :=
  fun s t hR hP x hx y hy =>
    let ⟨e, hR', _⟩ := cewxc_updateTimeStamp s t hR trivial x hx y hy
    ⟨e, hR', cewu_E_ts hnd hP.1 x hx, hP.2 x hx⟩

theorem cewu_stepB (hnd : numDomains = 1) :
    Rl (fun s => cewu_E s ∧ cewx4_Suf s) (fun a s => a = true ∧ cewu_E s) (checkBudget : SMonad Z Bool) := by
  intro s t hR hp x hx y hy
  rw [cewx4_chk_eq hp.2] at hx
  rw [cewx4_chk_eq (cewx4_Suf_R hR hp.2)] at hy
  obtain rfl := Set.mem_singleton_iff.1 hx
  obtain rfl := Set.mem_singleton_iff.1 hy
  have e1 : isCurDomainExpired s = false := by simp [isCurDomainExpired, hnd]
  have e2 : isCurDomainExpired t = false := by simp [isCurDomainExpired, hnd]
  exact ⟨by simp [e1, e2], hR, by simp [e1], hp.1⟩

theorem cewu_stepBR (hnd : numDomains = 1) :
    Rl (fun s => cewu_E s ∧ cewx4_Suf s) (fun a s => a = true ∧ cewu_E s) (checkBudgetRestart : SMonad Z Bool) := by
  unfold checkBudgetRestart
  refine Rl.bind (cewu_stepB hnd) fun result => ?_
  refine Rl.bind (Q := fun a s => a = s.curThread ∧ result = true ∧ cewu_E s)
    (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨rfl, hp⟩)) fun cur => ?_
  refine Rl.bind (Q := fun _ s => result = true ∧ cewu_E s)
    (cewf_threadGet (P := fun s => cur = s.curThread ∧ result = true ∧ cewu_E s) _ (fun _ _ => rfl) cur
      (fun s tc hp hk => hp.2)) fun st => ?_
  refine Rl.bind (Q := fun _ s => result = true ∧ cewu_E s) ?_ fun _ => ?_
  · cases result
    · exact Rl.vac (fun s hp => by cases hp.1)
    · unfold NonDet.when
      rw [if_neg (by simp)]
      exact Rl.pure () (fun s hp => hp)
  · exact Rl.pure _ (fun s hp => hp)

/-! ### `handleFault` at the `Null` handler (exact outcome) -/

theorem cewu_assert {c : Prop} (hc : c) (s : State Z) : Outs (NonDet.assert c : SMonad Z Unit) s {((), s)} := by
  intro x
  constructor
  · rintro ⟨-, rfl⟩; exact Set.mem_singleton _
  · intro h; exact ⟨hc, h⟩

theorem cewu_setObject {s : State Z} {p : ObjRef} {o o' : KernelObject} (h : s.kheap p = some o') (ha : aType o' = aType o) :
    Outs (setObject p o : SMonad Z Unit) s {((), {s with kheap := Function.update s.kheap p (some o)})} := by
  unfold setObject
  refine Outs.bind1 (m := getObject p) (a := o') (s' := s) (cewf_getsThe (by simp [readObject, h])) ?_
  refine Outs.bind1 (cewu_assert ha s) ?_
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  exact fun x => Iff.rfl

theorem cewu_threadSet {s : State Z} {p : ObjRef} {T : Tcb} (h : s.kheap p = some (.tcb T)) (f : Tcb → Tcb) :
    Outs (threadSet f p : SMonad Z Unit) s {((), {s with kheap := Function.update s.kheap p (some (.tcb (f T)))})} := by
  unfold threadSet
  have hg : getTcb (Z := Z) p s = some T := by simp [getTcb, readObject, h]
  exact Outs.bind1 (m := NonDet.getsThe (getTcb p)) (a := T) (s' := s) (cewf_getsThe hg) (cewu_setObject h rfl)

theorem cewu_schedFalse {s : State Z} {p : ObjRef} {T : Tcb} (hk : s.kheap p = some (.tcb T)) (hr : runnable T.tcbState = false) :
    schedulable p s = false := by
  unfold schedulable
  simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4Spec.tcbOf, hk, hr]

/-- The root TCB after `handleNoFault`, and the state after `handleFault`. -/
def cewu_post (T : Tcb) (s : State Z) : State Z :=
  { s with kheap := Function.update s.kheap s.curThread (some (.tcb { T with tcbState := .inactive })), schedulerAction := .chooseNewThread }

theorem cewu_hf {t : State Z} {T : Tcb} (hk : t.kheap t.curThread = some (.tcb T)) (hc3 : T.tcbFaultHandler = .nullCap)
    (hact : t.schedulerAction = .resumeCurThread) (f : Fault) :
    Outs (handleFault t.curThread f : SMonad Z Unit) t {((), cewu_post T t)} := by
  unfold handleFault
  refine Outs.bind1 (Outs.pure' _ _) ?_
  have e : tcbCnodeMap T (tcbCnodeIndex 3) = some .nullCap := by
    rw [← hc3]
    simp (config := {decide := true}) [tcbCnodeMap, Function.update_apply]
  have hcap : Outs (getCap (getTcbFaultHandlerPtr t.curThread) : SMonad Z Cap) t {(.nullCap, t)} :=
    cewf_getCap (p := t.curThread) (i := tcbCnodeIndex 3) hk e
  refine Outs.bind1 hcap ?_
  refine Outs.bind1 (cewf_threadGetO hk _) ?_
  refine Outs.bind1 (m := sendFaultIpc t.curThread Cap.nullCap f _) (a := false) (s' := t) (Outs.pure' _ _) ?_
  have hfin : Outs (NonDet.unless false (handleNoFault t.curThread) : SMonad Z Unit) t {((), cewu_post T t)} := by
    unfold NonDet.unless handleNoFault setThreadState
    rw [if_neg (by simp)]
    have ht := cewu_threadSet (s := t) (p := t.curThread) hk (fun tcb => { tcb with tcbState := .inactive })
    refine Outs.bind1 ht ?_
    unfold setThreadStateAct
    refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) _) ?_
    refine Outs.bind1 (Outs.gets' (fun s : State Z => s.schedulerAction) _) ?_
    refine Outs.bind1 (Outs.gets' (schedulable t.curThread) _) ?_
    have hsch : schedulable t.curThread
        ({t with kheap := Function.update t.kheap t.curThread (some (.tcb { T with tcbState := .inactive }))} : State Z) = false :=
      cewu_schedFalse (T := { T with tcbState := .inactive }) (by simp) (by simp [runnable])
    unfold NonDet.when
    rw [if_pos ⟨rfl, hact, fun hh => Bool.false_ne_true (hsch.symm.trans hh)⟩]
    exact fun x => Iff.rfl
  refine Outs.bind1 hfin ?_
  exact Outs.pure' _ _

/-! ### The root TCB is the same in both worlds, the post states are `R`-related -/

theorem cewu_arch_upd_ne {a : ArchTcb} {kh : KHeap} {p : ObjRef} {o : KernelObject} (hp : p ≠ idT.bv) :
    cewx2_arch a (Function.update kh p (some o)) = Function.update (cewx2_arch a kh) p (some o) := by
  unfold cewx2_arch
  have e : Function.update kh p (some o) idT.bv = kh idT.bv := Function.update_of_ne (Ne.symm hp) _ _
  rw [e]
  cases hk : kh idT.bv with
  | none => rfl
  | some ko =>
    cases ko with
    | tcb tc => exact Function.update_comm (Ne.symm hp) _ _ _ |>.symm
    | _ => rfl

theorem cewu_post_R {s t : State Z} (h : cewx2_R s t) (hp : s.curThread ≠ idT.bv) (T : Tcb) :
    cewx2_R (cewu_post T s) (cewu_post T t) := by
  obtain ⟨a, r, rfl⟩ := h
  refine ⟨a, r, ?_⟩
  show cewu_post T (cewx2_Ψ a r s) = cewx2_Ψ a r (cewu_post T s)
  unfold cewu_post cewx2_Ψ
  simp only [cewu_arch_upd_ne hp]

theorem cewu_kh_ne {s t : State Z} (h : cewx2_R s t) {p : ObjRef} (hp : p ≠ idT.bv) : t.kheap p = s.kheap p := by
  obtain ⟨a, r, rfl⟩ := h
  show cewx2_arch a s.kheap p = s.kheap p
  by_cases hT : ∃ tc, s.kheap idT.bv = some (.tcb tc)
  · obtain ⟨tc, h1⟩ := hT
    rw [cewx2_arch_tcb h1, Function.update_of_ne hp]
  · rw [cewx2_arch_id (fun tc h => hT ⟨tc, h⟩)]

theorem cewu_B_post {s : State Z} {T : Tcb} (hE : cewu_E s) (hk : s.kheap s.curThread = some (.tcb T)) :
    cewf_B (cewu_post T s) := by
  have hne : s.curThread ≠ idT.bv := by rw [hE.cur]; decide
  refine ⟨rfl, hE.K.2.1, hE.K.2.2.1, ?_, hE.dt, hE.rqs, ?_, hE.idle, ?_, ?_, hE.ne⟩
  · intro q tc hq
    by_cases e : q = s.curThread
    · have h1 : (cewu_post T s).kheap q = some (.tcb { T with tcbState := .inactive }) := by
        rw [e]
        show Function.update _ _ _ _ = _
        exact Function.update_self ..
      rw [h1] at hq
      have := KernelObject.tcb.inj (Option.some.inj hq)
      subst this
      exact hE.K.2.2.2.1 q T (by rw [e]; exact hk)
    · have h1 : (cewu_post T s).kheap q = s.kheap q := by
        show Function.update _ _ _ _ = _
        exact Function.update_of_ne e _ _
      rw [h1] at hq
      exact hE.K.2.2.2.1 q tc hq
  · exact cewu_schedFalse (T := { T with tcbState := .inactive }) (by
      show Function.update _ _ _ _ = _
      exact Function.update_self ..) (by simp [runnable])
  · obtain ⟨tc, hk', h1, h2, h3, h4⟩ := hE.itcb
    refine ⟨tc, ?_, h1, h2, h3, h4⟩
    show Function.update _ _ _ _ = _
    rw [Function.update_of_ne (Ne.symm hne)]; exact hk'
  · obtain ⟨sc, n, hk'⟩ := hE.csc
    refine ⟨sc, n, ?_⟩
    have hn : s.curSc ≠ s.curThread := fun e => by rw [e, hk] at hk'; cases hk'
    show Function.update _ _ _ s.curSc = _
    rw [Function.update_of_ne hn]; exact hk'

theorem cewu_stepHF (ct : ObjRef) (f : Fault) :
    Rl (fun s => ct = s.curThread ∧ cewu_E s) (fun _ s => cewf_B s) (handleFault ct f : SMonad Z Unit) := by
  intro s t hR0 ⟨e, hE⟩ x hx y hy
  subst e
  have hne : s.curThread ≠ idT.bv := by rw [hE.cur]; decide
  obtain ⟨T, hk, hc3⟩ := hE.root
  have hk' : s.kheap s.curThread = some (.tcb T) := by rw [hE.cur]; exact hk
  have hR := hR0
  obtain ⟨a, r, rfl⟩ := hR0
  have hkt : (cewx2_Ψ a r s).kheap (cewx2_Ψ a r s).curThread = some (.tcb T) := by
    have := cewu_kh_ne hR hne
    exact this.trans hk'
  obtain rfl := Set.mem_singleton_iff.1 ((cewu_hf hk' hc3 hE.K.1 f x).1 hx)
  obtain rfl := Set.mem_singleton_iff.1 ((cewu_hf hkt hc3 hE.K.1 f y).1 hy)
  exact ⟨rfl, cewu_post_R hR hne T, cewu_B_post hE hk'⟩

/-- The event stage's body (`handleEvent (.userLevelFault ..)` without the lift). -/
theorem cewu_event_body (hnd : numDomains = 1) (f : Fault) :
    Rl cewu_P (fun _ s => cewf_B s)
      (updateTimeStamp >>= fun _ => checkBudgetRestart >>= fun restart =>
        NonDet.when (restart = true) (NonDet.gets (fun s : State Z => s.curThread) >>= fun thread => handleFault thread f) : SMonad Z Unit) := by
  refine Rl.bind (cewu_stepA hnd) fun _ => ?_
  refine Rl.bind (Q := fun a s => a = true ∧ cewu_E s) (cewu_stepBR hnd) fun restart => ?_
  cases restart
  · exact Rl.vac (fun s hp => by cases hp.1)
  · unfold NonDet.when
    rw [if_pos rfl]
    refine Rl.bind (Q := fun a s => a = s.curThread ∧ cewu_E s)
      (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨rfl, hp.2⟩)) fun thread => ?_
    exact cewu_stepHF thread f

theorem cewu_event (hnd : numDomains = 1) (w1 w2 : Word) :
    Rl cewu_P (fun _ s => cewf_B s)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Z) true (.userLevelFault w1 w2))
        (fun _ => withoutPreemption preemptionPath))) :=
  Rl.mono (cewx4_runLift (cewu_event_body hnd (.userException (w1 &&& mask 32) (w2 &&& mask 28)))) (fun s h => h)
    (fun a s h => by obtain ⟨-, -, h⟩ := h; exact h)

end

/-- **Two-run confidentiality of the user-exception entry at the spec level** (`Unit` outcomes, `aagWX`). -/
theorem cewu_closed (hnd : numDomains = 1) {w1 w2 : Word} {s t : State Unit} (hR : cewx2_R s t) (hP : cewu_P s) (x : DetExt) :
    ∀ a ∈ ((fl4CallKernel true (.userLevelFault w1 w2) : SMonad Unit Unit) s).1,
      ∀ b ∈ ((fl4CallKernel true (.userLevelFault w1 w2) : SMonad Unit Unit) t).1,
      ReadsEquivX aagWX (liftX a.2 x) (liftX b.2 x) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 x) (liftX b.2 x) :=
  cewr_pair_conf hnd (cewu_event hnd w1 w2) hR hP x

/-! ## The witness pair -/

theorem cewu_R : cewx2_R JBootQ.σ1 σ1h := by
  refine ⟨(setReg idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)).tcbArch,
    JBootQ.σ1.machineState.machineStateRest, ?_⟩
  unfold cewx2_Ψ
  rw [cewx2_arch_tcb σ1_idleTcb]
  rfl

theorem cewu_E_σ1 : cewu_E JBootQ.σ1 :=
  ⟨⟨rfl, rfl, rfl, fun q tc h => cewx1_cw.bd q tc h, rootTcbV, kh1_rT, rfl, rfl⟩, by decide, fun prio => σ1_rq _ prio,
    σ1_idle.trans idT_bv.symm, σ1_cur, ⟨idleTcbV, σ1_idleTcb, rfl, rfl, rfl, rfl⟩,
    ⟨rootScV, 0, by rw [σ1_curSc]; exact kh1_rS⟩, by rw [σ1_curSc]; decide, ⟨rootTcbV, kh1_rT, rfl⟩⟩

/-- **FL4's second closed three-label, 0-`[J]` Rust-level two-run non-interference theorem for x86_64** (module docstring): two different Rust stores
(`w1 ≠ w1h`) run `handle_user_exception 0 0` and both return `ok`; each ends at a spec outcome of `fl4CallKernel true (.userLevelFault 0 0)`
(`EvOut`), and any such pair of outputs is `ReadsEquivX` and `AffectsEquivX` for `aagWX`. -/
theorem witPair_userExc_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ x ∈ (updateTimeStamp JBootQ.σ1).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_user_exception wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState 0#u64 0#u64 = ok r₁ ∧
      syscall.handle_user_exception wst JBoot.warI1 w1h σ1h.machineState 0#u64 0#u64 = ok r₂ ∧
      EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) JBootQ.σ1 σ₁' ∧ EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) σ1h σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 := by
  obtain ⟨⟨r₁, σ₁', hr₁, ho₁, hj₁⟩, ⟨r₂, σ₂', hr₂, ho₂, hj₂⟩, hne, -⟩ := w1_two_runs O hFpu hFW hCfg
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨hR, hA⟩ := cewu_closed hnd cewu_R ⟨cewu_E_σ1, hSuf⟩ xExt ((), σ₁') ho₁ ((), σ₂') ho₂
  exact ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, ho₁, ho₂, hj₁, hj₂, hR, hA, hne⟩

end

end Fl4Proofs.P4
