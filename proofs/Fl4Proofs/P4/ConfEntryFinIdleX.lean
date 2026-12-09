/-
P4 (DESIGN.md §9), x86_64 confidentiality **W13 Slot 2, Stage 2a: the finish from a blocked current thread** (`ConfEntryFinIdleX`, over `ConfEntryWitIrqX6`; prefix `cewf_`).

The fault entries of the root-thread witness (`.userLevelFault`, `.vmFaultEvent`, `.unknownSyscall`) end with the root thread `inactive` and the scheduler
action `chooseNewThread`; `fl4CallKernel` then runs `fl4Awaken; schedule; activateThread`, which dispatches to the idle thread. This module is the reusable
lockstep (`Rl`) skeleton of that finish for two `cewx2_R`-related worlds (dual of A64 `ConfEntryFinIdleA`):
* `cewf_B s`: the facts that decide every step (action `chooseNewThread`, empty release queue and ready queues, reprogram flag set, no bound notification,
  no FPU owner, `domainTime ≠ 0`, the current thread not schedulable, the idle TCB with a `Null` VSpace cap, no yield partner and the idle state).
* `cewf_setVmRoot`: `setVmRoot` of the idle thread (`Null` VSpace cap → the global root): one outcome, `cewf_cr3 s`.
* `cewf_finish`: `fl4Awaken; schedule; activateThread` is `Rl cewf_B (FPU owner stays none)`; `cewf_fin_conf` is the `Unit` two-run corollary for
  `ReadsEquivX` / `AffectsEquivX` of `aagWX`.
Named premises: none (`numDomains = 1` is a hypothesis). No [J]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntryWitIrqX6

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- **The facts the finish from a blocked thread needs** (module docstring). -/
structure cewf_B (s : State Z) : Prop where
  act : s.schedulerAction = .chooseNewThread
  rq : s.releaseQueue = []
  rt : s.reprogramTimer = true
  fpu : s.archState.x64CurrentFpuOwner = none
  nb : ∀ q tc, s.kheap q = some (.tcb tc) → tc.tcbBoundNotification = none
  dt : s.domainTime ≠ 0
  rqs : ∀ prio, s.readyQueues s.curDomain prio = []
  nsch : schedulable s.curThread s = false
  idle : s.idleThread = idT.bv
  itcb : ∃ tc, s.kheap idT.bv = some (.tcb tc) ∧ tc.tcbVtable = .nullCap ∧ tc.tcbYieldTo = none ∧ tc.tcbState = .idleThreadState

/-- The facts about the idle TCB and the FPU that survive the switch. -/
structure cewf_D (s : State Z) : Prop where
  fpu : s.archState.x64CurrentFpuOwner = none
  itcb : ∃ tc, s.kheap idT.bv = some (.tcb tc) ∧ tc.tcbYieldTo = none ∧ tc.tcbState = .idleThreadState

/-- The state once the idle thread is current. -/
structure cewf_C (s : State Z) : Prop where
  D : cewf_D s
  cur : s.curThread = idT.bv

theorem cewf_nb_R {s t : State Z} (h : cewx2_R s t) (a4 : ∀ q tc, s.kheap q = some (.tcb tc) → tc.tcbBoundNotification = none) :
    ∀ q tc, t.kheap q = some (.tcb tc) → tc.tcbBoundNotification = none := by
  intro q tc' hq
  rcases cewx4_kh_cases h q with he | ⟨tc0, tc1, h0, h1, he⟩
  · exact a4 q tc' (by rw [← he]; exact hq)
  · have e : tc' = tc1 := KernelObject.tcb.inj (Option.some.inj (hq.symm.trans h1))
    rw [e]
    have h4 := a4 q tc0 h0
    rw [← he] at h4
    exact h4

theorem cewf_idle_R {s t : State Z} (h : cewx2_R s t) {tc : Tcb} (hk : s.kheap idT.bv = some (.tcb tc)) :
    ∃ tc', t.kheap idT.bv = some (.tcb tc') ∧ tc'.tcbVtable = tc.tcbVtable ∧ tc'.tcbYieldTo = tc.tcbYieldTo ∧ tc'.tcbState = tc.tcbState := by
  obtain ⟨tc', ht, he⟩ := cewx2_kh_tcb h hk
  have e1 := congrArg Tcb.tcbVtable he
  have e2 := congrArg Tcb.tcbYieldTo he
  have e3 := congrArg Tcb.tcbState he
  exact ⟨tc', ht, e1, e2, e3⟩

theorem cewf_B_R {s t : State Z} (h : cewx2_R s t) (hB : cewf_B s) : cewf_B t := by
  have hR := h
  obtain ⟨a, r, rfl⟩ := h
  refine ⟨hB.act, hB.rq, hB.rt, hB.fpu, cewf_nb_R hR hB.nb, hB.dt, hB.rqs, ?_, hB.idle, ?_⟩
  · show schedulable s.curThread (cewx2_Ψ a r s) = false
    rw [← cewx4_sched hR]; exact hB.nsch
  · obtain ⟨tc, hk, h1, h2, h3⟩ := hB.itcb
    obtain ⟨tc', ht, e1, e2, e3⟩ := cewf_idle_R hR hk
    exact ⟨tc', ht, e1.trans h1, e2.trans h2, e3.trans h3⟩

theorem cewf_D_R {s t : State Z} (h : cewx2_R s t) (hC : cewf_D s) : cewf_D t := by
  have hR := h
  obtain ⟨a, r, rfl⟩ := h
  refine ⟨hC.fpu, ?_⟩
  obtain ⟨tc, hk, h2, h3⟩ := hC.itcb
  obtain ⟨tc', ht, -, e2, e3⟩ := cewf_idle_R hR hk
  exact ⟨tc', ht, e2.trans h2, e3.trans h3⟩

theorem cewf_C_R {s t : State Z} (h : cewx2_R s t) (hC : cewf_C s) : cewf_C t := by
  obtain ⟨a, r, rfl⟩ := id h
  exact ⟨cewf_D_R h hC.D, hC.cur⟩

theorem cewf_C_F {s s' : State Z} (h : cewf_C s) (hf : cewx3_F s s') : cewf_C s' := by
  obtain ⟨c, -, -, tcbs, arch⟩ := hf
  obtain ⟨tc, hk, h2, h3⟩ := h.D.itcb
  exact ⟨⟨by rw [arch]; exact h.D.fpu, tc, (tcbs _ _).2 hk, h2, h3⟩, by rw [c]; exact h.cur⟩

/-- A lockstep, frame-preserving program keeps `cewf_C`. -/
theorem cewf_Rl_C {m : SMonad Z Unit} (hr : Rlt m) (hp : Pr m) : Rl cewf_C (fun _ s => cewf_C s) m :=
  fun s t hR hC x hx y hy =>
    let ⟨e, hR', _⟩ := hr s t hR trivial x hx y hy
    ⟨e, hR', cewf_C_F hC (hp s x hx)⟩

/-! ### `fl4Awaken`, `awaken`, `checkDomainTime` -/

theorem cewf_awaken_fires {s : State Z} (hrt : s.reprogramTimer = true)
    (hnb : ∀ q tc, s.kheap q = some (.tcb tc) → tc.tcbBoundNotification = none) : ∀ x ∈ (fl4Awaken s).1, x = ((), s) := by
  intro x hx
  have key : ∀ t, fl4TimerFires s t → t = s := by
    intro t ht
    induction ht with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      obtain ⟨σ1, h1, rfl⟩ := hstep
      rcases h1 with rfl | ⟨t, tc, n, b, hk, hb, -⟩
      · rw [← hrt]
      · rw [hnb t tc hk] at hb; cases hb
  exact Prod.ext (Subsingleton.elim _ _) (key x.2 hx)

theorem cewf_stepD : Rl cewf_B (fun _ s => cewf_B s) (fl4Awaken : SMonad Z Unit) := by
  intro s t hR hB x hx y hy
  have hBt := cewf_B_R hR hB
  obtain rfl := cewf_awaken_fires hB.rt hB.nb x hx
  obtain rfl := cewf_awaken_fires hBt.rt hBt.nb y hy
  exact ⟨rfl, hR, hB⟩

theorem cewf_stepAw : Rl cewf_B (fun _ s => cewf_B s) (awaken : SMonad Z Unit) := by
  intro s t hR hB x hx y hy
  have hBt := cewf_B_R hR hB
  obtain rfl := cewx4_awaken_out hB.rq x hx
  obtain rfl := cewx4_awaken_out hBt.rq y hy
  exact ⟨rfl, hR, hB⟩

theorem cewf_stepCdt (hnd : numDomains = 1) : Rl cewf_B (fun _ s => cewf_B s) (checkDomainTime : SMonad Z Unit) := by
  intro s t hR hB x hx y hy
  obtain rfl := Set.mem_singleton_iff.1 ((outs_checkDomainTime (s := s) hnd x).1 hx)
  obtain rfl := Set.mem_singleton_iff.1 ((outs_checkDomainTime (s := t) hnd y).1 hy)
  exact ⟨rfl, hR, hB⟩

/-! ### `setVmRoot` of the idle thread -/

theorem Outs.modify' (g : State Z → State Z) (s : State Z) : Outs (NonDet.modify g : SMonad Z Unit) s {((), g s)} := fun _ => Iff.rfl

theorem cewf_getsThe {α : Type} {f : State Z → Option α} {s : State Z} {a : α} (h : f s = some a) :
    Outs (NonDet.getsThe f : SMonad Z α) s {(a, s)} := by
  intro x
  unfold NonDet.getsThe
  rw [h]
  exact Iff.rfl

/-- The state after `setVmRoot` fell back to the global root. -/
def cewf_cr3 (s : State Z) : State Z :=
  { s with archState := { s.archState with x64CurrentCr3 := makeCr3 (addrFromKPPtr s.archState.x64GlobalPml4) 0 } }

theorem cewf_getCap {s : State Z} {p : ObjRef} {tc : Tcb} {i : CnodeIndex} {c : Cap} (hk : s.kheap p = some (.tcb tc))
    (hc : tcbCnodeMap tc i = some c) : Outs (getCap (p, i) : SMonad Z Cap) s {(c, s)} := by
  unfold getCap
  refine Outs.bind1 (m := getObject p) (a := KernelObject.tcb tc) (s' := s) (cewf_getsThe (by simp [readObject, hk])) ?_
  show Outs ((pure (tcbCnodeMap tc) : SMonad Z _) >>= fun caps => NonDet.assertOpt (caps i)) s _
  refine Outs.bind1 (Outs.pure' _ _) ?_
  rw [hc]
  intro x
  exact Iff.rfl

theorem cewf_setVmRoot {s : State Z} {tc : Tcb} (hk : s.kheap idT.bv = some (.tcb tc)) (hv : tc.tcbVtable = .nullCap) :
    Outs (setVmRoot idT.bv : SMonad Z Unit) s {((), cewf_cr3 s)} := by
  unfold setVmRoot
  refine Outs.bind1 (Outs.pure' _ _) ?_
  have e : tcbCnodeMap tc (tcbCnodeIndex 1) = some .nullCap := by
    rw [← hv]
    simp (config := {decide := true}) [tcbCnodeMap, Function.update_apply]
  have hc : Outs (getCap (idT.bv, tcbCnodeIndex 1) : SMonad Z Cap) s {(.nullCap, s)} := cewf_getCap hk e
  refine Outs.bind1 hc ?_
  show Outs (NonDetE.catch (NonDetE.throwError _) _) s _
  unfold NonDetE.catch
  refine Outs.bind1 (m := ExceptT.run (NonDetE.throwError _)) (a := Except.error _) (s' := s) (fun x => Iff.rfl) ?_
  refine Outs.bind1 (Outs.gets' _ _) ?_
  exact Outs.modify' _ _


/-! ### `switchToIdleThread`, `scheduleChooseNewThread`, `schedule` -/

theorem cewf_gets_R {α : Type} (f : State Z → α) (hf : ∀ a r (s : State Z), f (cewx2_Ψ a r s) = f s) :
    ∀ s t : State Z, cewx2_R s t → f s = f t := fun s t ⟨a, r, h⟩ => by subst h; exact (hf a r s).symm

theorem cewf_stepVm : Rl (fun s => cewf_B s ∧ True) (fun _ s => cewf_D s) (setVmRoot idT.bv : SMonad Z Unit) := by
  intro s t hR hB0 x hx y hy
  have hB := hB0.1
  obtain ⟨tc, hk, hv, h2, h3⟩ := hB.itcb
  obtain ⟨tc', ht, e1, -, -⟩ := cewf_idle_R hR hk
  obtain rfl := Set.mem_singleton_iff.1 ((cewf_setVmRoot hk hv x).1 hx)
  obtain rfl := Set.mem_singleton_iff.1 ((cewf_setVmRoot ht (e1.trans hv) y).1 hy)
  obtain ⟨a, r, rfl⟩ := hR
  exact ⟨rfl, ⟨a, r, rfl⟩, ⟨hB.fpu, tc, hk, h2, h3⟩⟩

theorem cewf_stepIdle : Rl cewf_B (fun _ s => cewf_C s) (switchToIdleThread : SMonad Z Unit) := by
  unfold switchToIdleThread
  refine Rl.bind (Q := fun a s => a = idT.bv ∧ cewf_B s)
    (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨hp.idle, hp⟩)) fun th => ?_
  refine Rl.bind (Q := fun _ s => th = idT.bv ∧ cewf_D s) ?_ fun _ => ?_
  · unfold archSwitchToIdleThread
    refine Rl.bind (Q := fun a s => a = idT.bv ∧ cewf_B s ∧ th = idT.bv)
      (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨hp.2.idle, hp.2, hp.1⟩)) fun th' => ?_
    intro s t hR ⟨e, hB, e2⟩ x hx y hy
    subst e
    obtain ⟨e1, hR', hD⟩ := cewf_stepVm s t hR ⟨hB, trivial⟩ x hx y hy
    exact ⟨e1, hR', e2, hD⟩
  · exact Rl.modify (fun s : State Z => { s with curThread := th }) (fun s t ⟨a, r, h⟩ => by subst h; exact ⟨a, r, rfl⟩)
      (fun s hp => ⟨⟨hp.2.fpu, hp.2.itcb⟩, hp.1⟩)

theorem cewf_stepChoose : Rl cewf_B (fun _ s => cewf_C s) (scheduleChooseNewThread : SMonad Z Unit) := by
  unfold scheduleChooseNewThread
  refine Rl.bind (Q := fun a s => a = s.domainTime ∧ cewf_B s)
    (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨rfl, hp⟩)) fun dt => ?_
  refine Rl.bind (Q := fun _ s => cewf_B s) ?_ fun _ => ?_
  · by_cases h0 : dt = 0
    · exact Rl.vac (fun s hp => hp.2.dt (hp.1.symm.trans h0))
    · unfold NonDet.when
      rw [if_neg h0]
      exact Rl.pure () (fun s hp => hp.2)
  · refine Rl.bind (Q := fun _ s => cewf_C s) ?_ fun _ => ?_
    · unfold chooseThread
      refine Rl.bind (Q := fun a s => a = s.curDomain ∧ cewf_B s)
        (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨rfl, hp⟩)) fun d => ?_
      refine Rl.bind (Q := fun a s => (∀ prio, a prio = []) ∧ cewf_B s)
        (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨fun prio => by
          show s.readyQueues d prio = []
          rw [hp.1]; exact hp.2.rqs prio, hp.2⟩)) fun queues => ?_
      by_cases hq : ∀ prio, queues prio = []
      · rw [if_pos hq]
        exact Rl.mono cewf_stepIdle (fun s hp => hp.2) (fun _ _ h => h)
      · exact Rl.vac (fun s hp => hq hp.1)
    · exact Rl.modify (fun es : State Z => { es with schedulerAction := .resumeCurThread }) (fun s t ⟨a, r, h⟩ => by subst h; exact ⟨a, r, rfl⟩)
        (fun s hp => ⟨⟨hp.D.fpu, hp.D.itcb⟩, hp.cur⟩)

theorem cewf_stepE (hnd : numDomains = 1) : Rl cewf_B (fun _ s => cewf_C s) (schedule : SMonad Z Unit) := by
  unfold schedule
  refine Rl.bind cewf_stepAw fun _ => ?_
  refine Rl.bind (cewf_stepCdt hnd) fun _ => ?_
  refine Rl.bind (Q := fun a s => a = s.curThread ∧ cewf_B s)
    (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨rfl, hp⟩)) fun ct => ?_
  refine Rl.bind (Q := fun a s => a = false ∧ cewf_B s)
    (Rl.gets _ (fun s t hR => cewx4_sched hR ct) (fun s hp => ⟨by rw [hp.1]; exact hp.2.nsch, hp.2⟩)) fun cs => ?_
  refine Rl.bind (Q := fun a s => a = .chooseNewThread ∧ cs = false ∧ cewf_B s)
    (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨hp.2.act, hp.1, hp.2⟩)) fun action => ?_
  cases action with
  | resumeCurThread => exact Rl.vac (fun s hp => by cases hp.1)
  | switchThread c => exact Rl.vac (fun s hp => by cases hp.1)
  | chooseNewThread =>
    refine Rl.bind (Q := fun _ s => cewf_B s) ?_ fun _ => ?_
    swap
    · exact Rl.bind (Q := fun _ s => cewf_C s) cewf_stepChoose fun _ => cewf_Rl_C cewxc_scAndTimer cewx3_scAndTimer
    cases cs
    · unfold NonDet.when
      rw [if_neg (by simp)]
      exact Rl.pure () (fun s hp => hp.2.2)
    · exact Rl.vac (fun s hp => by cases hp.2.1)

/-! ### `activateThread` at the idle thread, and the whole finish -/

theorem cewf_threadGet {α : Type} (f : Tcb → α) (hf : ∀ tc a, f { tc with tcbArch := a } = f tc) (p : ObjRef)
    {P : State Z → Prop} {Q : α → State Z → Prop} (hQ : ∀ s tc, P s → s.kheap p = some (.tcb tc) → Q (f tc) s) :
    Rl P Q (threadGet f p : SMonad Z α) := by
  rintro s t hR hP x hx y hy
  obtain ⟨tc, hk, hx2⟩ := cewx2_threadGet_mem hx
  obtain ⟨tc', hk', hy2⟩ := cewx2_threadGet_mem hy
  obtain ⟨tc'', ht, he⟩ := cewx2_kh_tcb hR hk
  rw [hk'] at ht
  have e := KernelObject.tcb.inj (Option.some.inj ht)
  subst e hx2 hy2
  refine ⟨?_, hR, hQ s tc hP hk⟩
  show f tc = f tc'
  rw [← he]; exact hf tc' _

theorem cewf_C_thread {s : State Z} (hC : cewf_C s) {tc : Tcb} (hk : s.kheap s.curThread = some (.tcb tc)) :
    tc.tcbYieldTo = none ∧ tc.tcbState = .idleThreadState := by
  obtain ⟨tc0, hk0, hy, hs⟩ := hC.D.itcb
  rw [hC.cur] at hk
  rw [hk] at hk0
  have := KernelObject.tcb.inj (Option.some.inj hk0)
  subst this; exact ⟨hy, hs⟩

theorem cewf_stepG : Rl cewf_C (fun _ s => cewf_C s) (activateThread : SMonad Z Unit) := by
  unfold activateThread
  refine Rl.bind (Q := fun a s => a = s.curThread ∧ cewf_C s)
    (Rl.gets _ (cewf_gets_R _ (fun _ _ _ => rfl)) (fun s hp => ⟨rfl, hp⟩)) fun th => ?_
  refine Rl.bind (Q := fun yt s => cewf_C s ∧ yt = none ∧ th = s.curThread)
    (cewf_threadGet (P := fun s => th = s.curThread ∧ cewf_C s) _ (fun _ _ => rfl) th (fun s tc hp hk => by
      rw [hp.1] at hk
      exact ⟨hp.2, (cewf_C_thread hp.2 hk).1, hp.1⟩)) fun yt => ?_
  refine Rl.bind (Q := fun _ s => cewf_C s ∧ th = s.curThread) ?_ fun _ => ?_
  · by_cases hy : yt = none
    · subst hy
      unfold NonDet.when
      rw [if_neg (fun h => h rfl)]
      exact Rl.pure () (fun s hp => ⟨hp.1, hp.2.2⟩)
    · exact Rl.vac (fun s hp => hy hp.2.1)
  · refine Rl.bind (Q := fun st s => cewf_C s ∧ st = ThreadState.idleThreadState)
      (cewf_threadGet (P := fun s => cewf_C s ∧ th = s.curThread) _ (fun _ _ => rfl) th (fun s tc hp hk => by
        rw [hp.2] at hk
        exact ⟨hp.1, (cewf_C_thread hp.1 hk).2⟩)) fun st => ?_
    by_cases hst : st = ThreadState.idleThreadState
    · subst hst; exact Rl.pure () (fun s hp => hp.1)
    · exact Rl.vac (fun s hp => hst hp.2)

/-- **The finish from a blocked current thread is lockstep**: `fl4Awaken; schedule; activateThread`. -/
theorem cewf_finish (hnd : numDomains = 1) :
    Rl cewf_B (fun _ s => cewf_C s) (fl4Awaken >>= fun _ => schedule >>= fun _ => activateThread : SMonad Z Unit) :=
  Rl.bind cewf_stepD fun _ => Rl.bind (cewf_stepE hnd) fun _ => cewf_stepG

/-- **`fl4CallKernel` is lockstep** once the event stage is lockstep and ends in `cewf_B` (the skeleton `.userLevelFault`, `.vmFaultEvent`,
`.unknownSyscall` reuse). -/
theorem cewf_call (hnd : numDomains = 1) {P : State Z → Prop} {ev : Event}
    (hE : Rl P (fun _ s => cewf_B s)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Z) true ev) (fun _ => withoutPreemption preemptionPath)))) :
    Rl P (fun _ s => cewf_C s) (fl4CallKernel true ev : SMonad Z Unit) := by
  unfold fl4CallKernel
  exact Rl.bind hE fun _ => cewf_finish hnd

end

/-- **Two-run confidentiality of a blocked-thread fault entry** (`Unit` outcomes, `aagWX`). -/
theorem cewf_pair_conf (hnd : numDomains = 1) {ev : Event} {P : State Unit → Prop}
    (hE : Rl P (fun _ s => cewf_B s)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true ev) (fun _ => withoutPreemption preemptionPath))))
    {s t : State Unit} (hR : cewx2_R s t) (hP : P s) (x : DetExt) :
    ∀ a ∈ ((fl4CallKernel true ev : SMonad Unit Unit) s).1, ∀ b ∈ ((fl4CallKernel true ev : SMonad Unit Unit) t).1,
      ReadsEquivX aagWX (liftX a.2 x) (liftX b.2 x) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 x) (liftX b.2 x) := by
  intro a ha b hb
  obtain ⟨-, hR', hC⟩ := cewf_call hnd hE s t hR hP a ha b hb
  exact ⟨cewxc_reads hR' x hC.D.fpu, cewxc_affects hR' x hC.D.fpu⟩

end

end Fl4Proofs.P4
