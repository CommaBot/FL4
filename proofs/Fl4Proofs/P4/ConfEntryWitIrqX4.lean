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
    · have : tc' = tc1 := KernelObject.tcb.inj (Option.some.inj (hq.symm.trans h1))
      subst this
      have := a4 q tc0 h0
      rw [← he]; exact this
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
        rw [hx2]; exact rfl))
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

end

end

end Fl4Proofs.P4
