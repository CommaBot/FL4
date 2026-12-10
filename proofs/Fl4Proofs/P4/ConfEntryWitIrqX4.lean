/-
P4 (DESIGN.md §9), x86_64 confidentiality **W11 S4: the interrupt entry's skeleton** (`ConfEntryWitIrqX4`, over `ConfEntryWitClosedX`).

`cewx4_K` is the invariant of the root-thread witness along the entry (action `resumeCurThread`, empty release queue, no bound notification, no FPU owner,
the current thread running with no yield partner). The event stage, `schedule` and `activateThread` are run in lockstep (`Rl`): the arms the witness never
takes (budget exhaustion, IRQ signal / reserved, thread switch, restart) are excluded by `cewx4_K` and the two named [P] premises
(`Suf`: the budget is sufficient after the clock read, `Irq`: the oracle's line is the unmasked timer line).
Named premises: [P] `cewx4_Hyp` (clock and IRQ line, twin of A64 `ConfEntryIrqA`'s `hL`/`WClock`). No [J]/[W].
-/
import Fl4Proofs.P4.ConfEntryWitClosedX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- **The invariant of the witness along the entry** (module docstring). -/
def cewx4_K (s : State Z) : Prop :=
  s.schedulerAction = .resumeCurThread ∧ s.releaseQueue = [] ∧ s.archState.x64CurrentFpuOwner = none ∧
  (∀ q tc, s.kheap q = some (.tcb tc) → tc.tcbBoundNotification = none) ∧
  ∃ tc, s.kheap s.curThread = some (.tcb tc) ∧ tc.tcbYieldTo = none ∧ tc.tcbState = .running

theorem cewx4_K_F {s s' : State Z} (h : cewx4_K s) (hf : cewx3_F s s') : cewx4_K s' := by
  obtain ⟨a1, a2, a3, a4, tc, hk, hy, hs⟩ := h
  obtain ⟨c, act, rq, tcbs, arch⟩ := hf
  refine ⟨by rw [act]; exact a1, by rw [rq]; exact a2, by rw [arch]; exact a3, fun q tc' h => a4 q tc' ((tcbs q tc').1 h), tc, ?_, hy, hs⟩
  rw [c]; exact (tcbs _ _).2 hk

variable {α : Type}

/-- A program that is lockstep (`Rlt`) and frame-preserving (`Pr`) is `Rl` for the invariant, with any single-run post-condition. -/
theorem Rl.of_rlt_pr {m : SMonad Z α} {P : State Z → Prop} {Q : α → State Z → Prop} (hr : Rlt m) (hp : Pr m)
    (hP : ∀ s, P s → cewx4_K s) (hs : ∀ s, P s → ∀ x ∈ (m s).1, Q x.1 x.2) :
    Rl P (fun a s => cewx4_K s ∧ Q a s) m :=
  fun s t hR hPs x hx y hy =>
    let ⟨e, hR', _⟩ := hr s t hR trivial x hx y hy
    ⟨e, hR', cewx4_K_F (hP s hPs) (hp s x hx), hs s hPs x hx⟩

theorem cewx4_updTS_pr : Pr (updateTimeStamp : SMonad Z Unit) := by unfold updateTimeStamp; pres

/-- The budget is sufficient. -/
def cewx4_Suf (s : State Z) : Prop := readScRefillSufficient s.curSc s.consumedTime s = some true

/-- The oracle's line is the unmasked timer line. -/
def cewx4_Irq (s : State Z) : Prop :=
  ¬ cewxc_masked false s.machineState ∧ s.interruptStates (irqOracle (s.machineState.irqState + 1)) = .irqTimer ∧
    ¬ irqOracle (s.machineState.irqState + 1) > maxIRQ

/-- **The named [P] premise** at the entry state `s`: after the clock read the budget is sufficient and the IRQ line is the timer line. -/
def cewx4_Hyp (s : State Z) : Prop := cewx4_K s ∧ ∀ x ∈ (updateTimeStamp s).1, cewx4_Suf x.2 ∧ cewx4_Irq x.2

theorem cewx4_stepA : Rl cewx4_Hyp (fun _ s => cewx4_K s ∧ cewx4_Suf s ∧ cewx4_Irq s) (updateTimeStamp : SMonad Z Unit) :=
  Rl.of_rlt_pr cewxc_updateTimeStamp cewx4_updTS_pr (fun _ h => h.1) (fun _ h x hx => h.2 x hx)


theorem Rl.vac {m : SMonad Z α} {P : State Z → Prop} {Q : α → State Z → Prop} (h : ∀ s, ¬ P s) : Rl P Q m :=
  fun s _ _ hp => (h s hp).elim

theorem cewx4_kh_cases {s t : State Z} (h : cewx2_R s t) (p : ObjRef) :
    t.kheap p = s.kheap p ∨ ∃ tc tc', s.kheap p = some (.tcb tc) ∧ t.kheap p = some (.tcb tc') ∧ { tc' with tcbArch := tc.tcbArch } = tc := by
  by_cases hs : ∃ tc, s.kheap p = some (.tcb tc)
  · obtain ⟨tc, hs⟩ := hs
    obtain ⟨tc', ht, he⟩ := cewx2_kh_tcb h hs
    exact Or.inr ⟨tc, tc', hs, ht, he⟩
  · exact Or.inl (cewx2_kh_ntcb h (fun tc h' => hs ⟨tc, h'⟩))

/-- The invariant passes to the other world. -/
theorem cewx4_K_R {s t : State Z} (h : cewx2_R s t) (hK : cewx4_K s) : cewx4_K t := by
  obtain ⟨a1, a2, a3, a4, tc, hk, hy, hs⟩ := hK
  obtain ⟨a, r, rfl⟩ := h
  have hR : cewx2_R s (cewx2_Ψ a r s) := ⟨a, r, rfl⟩
  refine ⟨a1, a2, a3, ?_, ?_⟩
  · intro q tc' hq
    rcases cewx4_kh_cases hR q with he | ⟨tc0, tc1, h0, h1, he⟩
    · exact a4 q tc' (by rw [← he]; exact hq)
    · have e : tc' = tc1 := KernelObject.tcb.inj (Option.some.inj (hq.symm.trans h1))
      rw [e]
      have h4 := a4 q tc0 h0
      rw [← he] at h4
      exact h4
  · rcases cewx4_kh_cases hR s.curThread with he | ⟨tc0, tc1, h0, h1, he⟩
    · exact ⟨tc, he.trans hk, hy, hs⟩
    · rw [hk] at h0; cases h0
      exact ⟨tc1, h1, by rw [← he] at hy; exact hy, by rw [← he] at hs; exact hs⟩

/-- Replace a program by one with the same outcomes on the states of `P` (and on their `R`-partners). -/
theorem Rl.of_eq {m m' : SMonad Z α} {P : State Z → Prop} {Q : α → State Z → Prop} (hr : Rl P Q m')
    (hEq : ∀ s, P s → (m s).1 = (m' s).1) (hPR : ∀ s t, cewx2_R s t → P s → P t) : Rl P Q m :=
  fun s t hR hp x hx y hy => hr s t hR hp x (by rw [← hEq s hp]; exact hx) y (by rw [← hEq t (hPR s t hR hp)]; exact hy)

theorem cewx4_Suf_R {s t : State Z} (h : cewx2_R s t) (hs : cewx4_Suf s) : cewx4_Suf t := by
  obtain ⟨a, r, rfl⟩ := h
  have := cewx2_Rinv_suff (Z := Z) s.curSc s.consumedTime s (cewx2_Ψ a r s) ⟨a, r, rfl⟩
  unfold cewx4_Suf at *
  exact this ▸ hs

theorem cewx4_Irq_R {s t : State Z} (h : cewx2_R s t) (hs : cewx4_Irq s) : cewx4_Irq t := by
  obtain ⟨a, r, rfl⟩ := h
  exact hs

theorem cewx4_chk_eq {s : State Z} (h : cewx4_Suf s) :
    (checkBudget s).1 = {((!isCurDomainExpired s : Bool), s)} := by
  unfold cewx4_Suf at h
  ext x
  simp [checkBudget, getScRefillSufficient, NonDet.getsThe, NonDet.assertOpt, NonDet.bind, NonDet.gets, NonDet.pure,
    Bind.bind, Pure.pure, h]

theorem cewx4_stepB :
    Rl (fun s => cewx4_K s ∧ cewx4_Suf s ∧ cewx4_Irq s) (fun _ s => cewx4_K s ∧ cewx4_Irq s) (checkBudget : SMonad Z Bool) :=
  Rl.of_eq (m' := (NonDet.gets (fun s : State Z => !isCurDomainExpired s) : SMonad Z Bool))
    (Rl.gets _ (fun s t ⟨a, r, h⟩ => by subst h; rfl) (fun s hp => ⟨hp.1, hp.2.2⟩))
    (fun s hp => by rw [cewx4_chk_eq hp.2.1]; rfl)
    (fun s t hR hp => ⟨cewx4_K_R hR hp.1, cewx4_Suf_R hR hp.2.1, cewx4_Irq_R hR hp.2.2⟩)


/-! ### Step C: the timer interrupt -/

/-- The timer arm of `handleInterrupt`. -/
def cewx4_timerArm (irq : Irq) : SMonad Z Unit := do
  doMachineOp ackDeadlineIRQ
  NonDet.modify fun s : State Z => { s with reprogramTimer := true }
  doMachineOp (ackInterrupt irq)

theorem cewx4_timerArm_rlt (irq : Irq) : Rlt (cewx4_timerArm irq : SMonad Z Unit) := by unfold cewx4_timerArm; rlt
theorem cewx4_timerArm_pr (irq : Irq) : Pr (cewx4_timerArm irq : SMonad Z Unit) := by unfold cewx4_timerArm; pres

theorem cewx4_hi_eq {s : State Z} {irq : Irq} (hl : ¬ irq > maxIRQ) (hst : s.interruptStates irq = .irqTimer) :
    (handleInterrupt irq s).1 = (cewx4_timerArm irq s).1 := by
  unfold handleInterrupt cewx4_timerArm
  rw [if_neg hl]
  ext x
  simp [getIrqState, NonDet.gets, NonDet.bind, Bind.bind, hst, NonDet.pure, Pure.pure]

theorem cewx4_hi_K_R {s t : State Z} (h : cewx2_R s t) (irq : Irq) (hst : s.interruptStates irq = .irqTimer) :
    t.interruptStates irq = .irqTimer := by
  obtain ⟨a, r, rfl⟩ := h; exact hst

theorem cewx4_stepHI (irq : Irq) :
    Rl (fun s => cewx4_K s ∧ s.interruptStates irq = .irqTimer ∧ ¬ irq > maxIRQ) (fun _ s => cewx4_K s ∧ s.reprogramTimer = true)
      (handleInterrupt irq : SMonad Z Unit) := by
  by_cases hl : irq > maxIRQ
  · exact Rl.vac (fun s hp => hp.2.2 hl)
  · exact Rl.of_eq (m' := cewx4_timerArm irq)
      (Rl.of_rlt_pr (cewx4_timerArm_rlt irq) (cewx4_timerArm_pr irq) (fun _ h => h.1) (fun s _ x hx => by
        obtain ⟨y1, hy1, hx⟩ := hx
        obtain ⟨y2, hy2, hx⟩ := hx
        obtain ⟨ms', -, hx2⟩ := cewx2_dmo_mem hx
        obtain rfl := Set.mem_singleton_iff.1 hy2
        rw [hx2]))
      (fun s hp => cewx4_hi_eq hl hp.2.1)
      (fun s t hR hp => ⟨cewx4_K_R hR hp.1, cewx4_hi_K_R hR irq hp.2.1, hp.2.2⟩)

theorem cewx4_irq_spec {s : State Z} (hp : cewx4_K s ∧ cewx4_Irq s) :
    ∀ x ∈ (doMachineOp (getActiveIRQ false) : SMonad Z (Option Irq)) s |>.1,
      ∃ l, x.1 = some l ∧ x.2.interruptStates l = .irqTimer ∧ ¬ l > maxIRQ := by
  intro x hx
  obtain ⟨ms', hm, hx2⟩ := cewx2_dmo_mem hx
  rcases cewxc_irq_out hm with ⟨hc, -⟩ | ⟨hc, hm2⟩
  · exact (hp.2.1 hc).elim
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hm2
    refine ⟨irqOracle (s.machineState.irqState + 1), ?_, ?_, hp.2.2.2⟩
    · rw [← h1]
    · rw [hx2]; exact hp.2.2.1

theorem cewx4_stepC :
    Rl (fun s => cewx4_K s ∧ cewx4_Irq s) (fun _ s => cewx4_K s ∧ s.reprogramTimer = true) (maybeHandleInterrupt false : SMonad Z Unit) := by
  unfold maybeHandleInterrupt
  refine Rl.bind (Q := fun r s => cewx4_K s ∧ ∃ l, r = some l ∧ s.interruptStates l = .irqTimer ∧ ¬ l > maxIRQ)
    (Rl.of_rlt_pr (Q := fun r s => ∃ l, r = some l ∧ s.interruptStates l = .irqTimer ∧ ¬ l > maxIRQ)
      (cewxc_dmo_irq false) (Pr.dmo _) (fun _ h => h.1) (fun s hp x hx => cewx4_irq_spec hp x hx)) fun r => ?_
  cases r with
  | none => exact Rl.vac (fun s hp => by obtain ⟨-, l, h, -⟩ := hp; cases h)
  | some irq =>
    refine Rl.mono (cewx4_stepHI irq) (fun s hp => ?_) (fun a s h => h)
    obtain ⟨hK, l, h, h1, h2⟩ := hp
    have : l = irq := (Option.some.inj h).symm
    subst this
    exact ⟨hK, h1, h2⟩

/-! ### Step D: the TCB timers; step E: `schedule`; step G: `activateThread` -/

theorem cewx4_awaken_fires {s : State Z} (hK : cewx4_K s) (hrt : s.reprogramTimer = true) :
    ∀ x ∈ (fl4Awaken s).1, x = ((), s) := by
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
      · rw [hK.2.2.2.1 t tc hk] at hb; cases hb
  exact Prod.ext (Subsingleton.elim _ _) (key x.2 hx)

theorem cewx4_stepD :
    Rl (fun s => cewx4_K s ∧ s.reprogramTimer = true) (fun _ s => cewx4_K s) (fl4Awaken : SMonad Z Unit) := by
  intro s t hR ⟨hK, hrt⟩ x hx y hy
  have hKt := cewx4_K_R hR hK
  have hrt' : t.reprogramTimer = true := by obtain ⟨a, r, rfl⟩ := hR; exact hrt
  obtain rfl := cewx4_awaken_fires hK hrt x hx
  obtain rfl := cewx4_awaken_fires hKt hrt' y hy
  exact ⟨rfl, hR, hK⟩

theorem cewx4_awaken_out {s : State Z} (hrq : s.releaseQueue = []) : ∀ x ∈ (awaken s).1, x = ((), s) := by
  intro x hx
  have e : readReleaseQNonEmptyAndReady s = some false := by
    unfold readReleaseQNonEmptyAndReady
    simp [Bind.bind, ReaderT.bind, Lookup.asks, Lookup.oreturn, hrq]
  have hc : ¬ (the (readReleaseQNonEmptyAndReady s) = true) := by rw [e]; simp [the]
  have hx' : NonDet.WhileResults _ _ () s x := hx
  cases hx' with
  | done _ => rfl
  | step hc' _ _ => exact absurd hc' hc

theorem cewx4_stepAw : Rl cewx4_K (fun _ s => cewx4_K s) (awaken : SMonad Z Unit) := by
  intro s t hR hK x hx y hy
  have hKt := cewx4_K_R hR hK
  obtain rfl := cewx4_awaken_out hK.2.1 x hx
  obtain rfl := cewx4_awaken_out hKt.2.1 y hy
  exact ⟨rfl, hR, hK⟩

theorem cewx4_stepCdt (hnd : numDomains = 1) : Rl cewx4_K (fun _ s => cewx4_K s) (checkDomainTime : SMonad Z Unit) := by
  intro s t hR hK x hx y hy
  have hKt := cewx4_K_R hR hK
  obtain rfl := Set.mem_singleton_iff.1 ((outs_checkDomainTime (s := s) hnd x).1 hx)
  obtain rfl := Set.mem_singleton_iff.1 ((outs_checkDomainTime (s := t) hnd y).1 hy)
  exact ⟨rfl, hR, hK⟩

theorem cewx4_scs {s t : State Z} (h : cewx2_R s t) (q : ObjRef) : scsOf t q = scsOf s q := by
  unfold scsOf scsOfKh optMap
  rcases cewx4_kh_cases h q with he | ⟨tc, tc', hs, ht, -⟩
  · rw [he]
  · rw [hs, ht]; rfl

theorem cewx4_sched {s t : State Z} (h : cewx2_R s t) (p : ObjRef) : schedulable p s = schedulable p t := by
  have hrq : t.releaseQueue = s.releaseQueue := by obtain ⟨a, r, rfl⟩ := h; rfl
  have hS : scsOf t = scsOf s := funext (cewx4_scs h)
  have hT : tcbsOf t p = tcbsOf s p ∨ ∃ tc tc', tcbsOf s p = some tc ∧ tcbsOf t p = some tc' ∧
      tc'.tcbState = tc.tcbState ∧ tc'.tcbSchedContext = tc.tcbSchedContext := by
    rcases cewx4_kh_cases h p with he | ⟨tc, tc', hs, ht, he⟩
    · left; unfold tcbsOf tcbsOfKh optMap; rw [he]
    · right
      refine ⟨tc, tc', ?_, ?_, ?_, ?_⟩
      · unfold tcbsOf tcbsOfKh optMap; rw [hs]; rfl
      · unfold tcbsOf tcbsOfKh optMap; rw [ht]; rfl
      · rw [← he]
      · rw [← he]
  unfold schedulable
  rw [decide_eq_decide, hrq]
  rcases hT with h1 | ⟨tc, tc', hs, ht, h3, h4⟩
  · simp only [optPred, optMapSome, optMap, h1, hS]
  · simp only [optPred, optMapSome, optMap, hs, ht, h3, h4, hS]

theorem cewx4_stepE (hnd : numDomains = 1) : Rl cewx4_K (fun _ s => cewx4_K s) (schedule : SMonad Z Unit) := by
  unfold schedule
  refine Rl.bind cewx4_stepAw fun _ => ?_
  refine Rl.bind (cewx4_stepCdt hnd) fun _ => ?_
  refine Rl.bind (Q := fun a s => a = s.curThread ∧ cewx4_K s)
    (Rl.gets _ (fun s t ⟨a, r, h⟩ => by subst h; rfl) (fun s hp => ⟨rfl, hp⟩)) fun ct => ?_
  refine Rl.bind (Q := fun _ s => cewx4_K s) (Rl.gets _ (fun s t hR => cewx4_sched hR ct) (fun s hp => hp.2)) fun _ => ?_
  refine Rl.bind (Q := fun a s => a = .resumeCurThread ∧ cewx4_K s)
    (Rl.gets _ (fun s t ⟨a, r, h⟩ => by subst h; rfl) (fun s hp => ⟨hp.1, hp⟩)) fun a => ?_
  cases a with
  | resumeCurThread =>
    exact Rl.mono (Rl.of_rlt_pr (P := cewx4_K) (Q := fun _ _ => True) cewxc_scAndTimer cewx3_scAndTimer (fun s h => h) (fun _ _ _ _ => trivial))
      (fun s hp => hp.2) (fun a s h => h.1)
  | chooseNewThread => exact Rl.vac (fun s hp => by cases hp.1)
  | switchThread c => exact Rl.vac (fun s hp => by cases hp.1)

theorem cewx4_K_thread {s : State Z} (hK : cewx4_K s) {tc : Tcb} (hk : s.kheap s.curThread = some (.tcb tc)) :
    tc.tcbYieldTo = none ∧ tc.tcbState = .running := by
  obtain ⟨-, -, -, -, tc0, hk0, hy, hs⟩ := hK
  rw [hk] at hk0
  have := KernelObject.tcb.inj (Option.some.inj hk0)
  subst this; exact ⟨hy, hs⟩

theorem cewx4_stepG : Rl cewx4_K (fun _ s => cewx4_K s) (activateThread : SMonad Z Unit) := by
  unfold activateThread
  refine Rl.bind (Q := fun a s => a = s.curThread ∧ cewx4_K s)
    (Rl.gets _ (fun s t ⟨a, r, h⟩ => by subst h; rfl) (fun s hp => ⟨rfl, hp⟩)) fun th => ?_
  refine Rl.bind (Q := fun yt s => cewx4_K s ∧ yt = none ∧ th = s.curThread)
    (Rl.of_rlt_pr (P := fun s => th = s.curThread ∧ cewx4_K s) (Q := fun yt s => yt = none ∧ th = s.curThread)
      (Rlt.threadGet _ (fun _ _ => rfl) th) (Pr.threadGet _ th) (fun s hp => hp.2) (fun s hp x hx => by
        obtain ⟨tc, hk, hx2⟩ := cewx2_threadGet_mem hx
        rw [hp.1] at hk
        rw [hx2]; exact ⟨(cewx4_K_thread hp.2 hk).1, hp.1⟩)) fun yt => ?_
  refine Rl.bind (Q := fun _ s => cewx4_K s ∧ th = s.curThread) ?_ fun _ => ?_
  · by_cases hy : yt = none
    · subst hy
      unfold NonDet.when
      rw [if_neg (fun h => h rfl)]
      exact Rl.pure () (fun s hp => ⟨hp.1, hp.2.2⟩)
    · exact Rl.vac (fun s hp => hy hp.2.1)
  · refine Rl.bind (Q := fun st s => cewx4_K s ∧ st = ThreadState.running)
      (Rl.of_rlt_pr (P := fun s => cewx4_K s ∧ th = s.curThread) (Q := fun st _ => st = ThreadState.running)
        (Rlt.threadGet _ (fun _ _ => rfl) th) (Pr.threadGet _ th) (fun s hp => hp.1) (fun s hp x hx => by
          obtain ⟨tc, hk, hx2⟩ := cewx2_threadGet_mem hx
          rw [hp.2] at hk
          rw [hx2]; exact (cewx4_K_thread hp.1 hk).2)) fun st => ?_
    by_cases hst : st = ThreadState.running
    · subst hst; exact Rl.pure () (fun s hp => hp.1)
    · exact Rl.vac (fun s hp => hst hp.2)

/-! ### The whole entry -/

theorem cewx4_event : Rl cewx4_Hyp (fun _ s => cewx4_K s ∧ s.reprogramTimer = true)
    ((updateTimeStamp >>= fun _ => checkBudget >>= fun _ => maybeHandleInterrupt false : SMonad Z Unit)) :=
  Rl.bind cewx4_stepA fun _ => Rl.bind cewx4_stepB fun _ => cewx4_stepC

theorem cewx4_run_mem {β : Type} {m : SMonad Z β} {h : Unit → NonDetE (State Z) Unit β} {s : State Z} {x : Except Unit β × State Z}
    (hx : x ∈ ((ExceptT.run (NonDetE.handleE (NonDetE.liftE m : NonDetE (State Z) Unit β) h)) s).1) :
    ∃ z ∈ (m s).1, x = (Except.ok z.1, z.2) := by
  obtain ⟨y1, hy1, hx⟩ := hx
  obtain ⟨z, hz, hy1⟩ := hy1
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain rfl := Set.mem_singleton_iff.1 hx
  exact ⟨z, hz, rfl⟩

theorem cewx4_runLift {β : Type} {m : SMonad Z β} {h : Unit → NonDetE (State Z) Unit β} {P : State Z → Prop}
    {Q : β → State Z → Prop} (hm : Rl P Q m) :
    Rl P (fun r s => ∃ a, r = Except.ok a ∧ Q a s) (ExceptT.run (NonDetE.handleE (NonDetE.liftE m : NonDetE (State Z) Unit β) h)) := by
  intro s t hR hp x hx y hy
  obtain ⟨z, hz, rfl⟩ := cewx4_run_mem hx
  obtain ⟨z', hz', rfl⟩ := cewx4_run_mem hy
  obtain ⟨e, hR', hq⟩ := hm s t hR hp z hz z' hz'
  exact ⟨by simp only []; rw [e], hR', z.1, rfl, hq⟩

/-- **The interrupt entry is lockstep** from two `R`-related states, given the invariant and the two [P] premises at the first. -/
theorem cewx4_call (hnd : numDomains = 1) :
    Rl cewx4_Hyp (fun _ s => cewx4_K s) (fl4CallKernel true .interrupt : SMonad Z Unit) := by
  unfold fl4CallKernel
  refine Rl.bind (Q := fun r s => ∃ a, r = Except.ok a ∧ cewx4_K s ∧ s.reprogramTimer = true)
    (cewx4_runLift cewx4_event) fun r => ?_
  refine Rl.bind (Q := fun _ s => cewx4_K s) (Rl.mono cewx4_stepD (fun s hp => ?_) (fun a s h => h)) fun _ => ?_
  · obtain ⟨a, -, hq⟩ := hp; exact hq
  · exact Rl.bind (cewx4_stepE hnd) fun _ => cewx4_stepG

end

end

/-- **Two-run confidentiality of the interrupt entry at the spec level** (`Unit` outcomes, `aagWX`). -/
theorem cewx4_pair_conf (hnd : numDomains = 1) {s t : State Unit} (hR : cewx2_R s t) (hH : cewx4_Hyp s) (x : DetExt) :
    ∀ a ∈ ((fl4CallKernel true .interrupt : SMonad Unit Unit) s).1, ∀ b ∈ ((fl4CallKernel true .interrupt : SMonad Unit Unit) t).1,
      ReadsEquivX aagWX (liftX a.2 x) (liftX b.2 x) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 x) (liftX b.2 x) := by
  intro a ha b hb
  obtain ⟨-, hR', hK⟩ := cewx4_call hnd s t hR hH a ha b hb
  exact ⟨cewxc_reads hR' x hK.2.2.1, cewxc_affects hR' x hK.2.2.1⟩

end Fl4Proofs.P4
