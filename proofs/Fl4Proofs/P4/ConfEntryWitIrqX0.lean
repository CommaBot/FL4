/-
P4 (DESIGN.md §9), x86_64 confidentiality **W11 S4 spike S0** (`ConfEntryWitIrqX0`): the non-vacuous three-label policy `aagWX` on the root-thread
witness pair (`σ1D`, `σ1hD` of `ConfEntryWitX`) and the first exact-outcome-set (`Outs`, `Z`-generic, no `Nt`) steps of the interrupt entry.
* `aagWX` (`lo` observer, `mid` = every object but the idle thread and context, `hi` = those two; `lo` reads `mid`; `domainAbs _ = univ`):
  `PolicyWf`, `lo` reads exactly `{lo, mid}`, the idle thread is unreadable and the root thread readable, and
  `ReadsEquivX` / `AffectsEquivX` of the two worlds (their `kheap`s differ only at the `hi` idle TCB).
* `Outs` combinators and `FinPreX` (the start state of the finish), `outs_awaken`, `outs_checkDomainTime` at `σ1D`.
Named premises: none (`numDomains = 1` is a hypothesis of `outs_checkDomainTime`, discharged by P3's `u40_w1I1`). No [J]/[W].
-/
import Fl4Proofs.P4.ConfEntryWitX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

/-! ## The policy -/

/-- `lo` reads `mid` and every label its own authority. -/
def cewx_gD : AuthGraph ExL := {x | x.1 = x.2.2 ∨ x = (ExL.lo, Auth.read, ExL.mid)}

def aagWX : PASX ExL where
  objAbs := fun p => if p = idleThreadPtr ∨ p = idleScPtr then ExL.hi else ExL.mid
  asidAbs := fun _ => ExL.mid
  irqAbs := fun _ => ExL.mid
  policy := cewx_gD
  subject := ExL.lo
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun _ => Set.univ
  replyGrantLabels := ∅

theorem cewx_wf : aagWX.PolicyWf := by
  unfold PAS.PolicyWf
  repeat' apply And.intro
  all_goals intros
  all_goals simp_all [aagWX, cewx_gD]

theorem cewx_reads {d : ExL} (h : SubjectReads cewx_gD ExL.lo d) : d = ExL.lo ∨ d = ExL.mid := by
  induction h <;> first | (simp_all [cewx_gD]; done) | aesop (add norm simp cewx_gD)

theorem cewx_idle_hi : aagWX.objAbs idT.bv = ExL.hi := by
  simp only [aagWX]; exact if_pos (Or.inl idT_bv)

theorem cewx_rT_mid : aagWX.objAbs rT.bv = ExL.mid := by
  have h : ¬ (rT.bv = idleThreadPtr ∨ rT.bv = idleScPtr) := by decide
  simp only [aagWX]; exact if_neg h

/-- The idle thread is unreadable, the root thread readable. -/
theorem cewx_silent : ¬ aagWX.canRead idT.bv ∧ aagWX.canRead rT.bv := by
  refine ⟨fun r => ?_, ?_⟩
  · have e := cewx_reads (d := aagWX.objAbs idT.bv) r
    rw [cewx_idle_hi] at e
    rcases e with e | e <;> cases e
  · show SubjectReads cewx_gD ExL.lo (aagWX.objAbs rT.bv)
    rw [cewx_rT_mid]; exact SubjectReads.read (Or.inr rfl)

/-! ## The initial relation -/

theorem cewx_states (P : ExL → Prop) (hP : ∀ l, P l → l = ExL.lo ∨ l = ExL.mid) : StatesEquivForLabelsX aagWX P σ1D σ1hD := by
  have ne : ∀ p, P (aagWX.objAbs p) → p ≠ idT.bv := fun p hp e => by
    subst e
    rw [cewx_idle_hi] at hp
    rcases hP _ hp with e | e <;> cases e
  exact
    { kheap := fun p hp => σ1D_kheap (ne p hp), machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩, cdt := fun _ _ => rfl,
      cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl, irqNode := fun _ _ => rfl,
      x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl, readyQueues := fun _ _ => rfl,
      asids := fun a _ _ => ⟨rfl, fun p _ => ⟨by rw [σ1D_pool p], fun q q' h h' => by
        rw [σ1D_pool p, h'] at h; exact (congrArg (fun q => q (asidLowBitsOf a)) (Option.some.inj h)).symm⟩⟩,
      releaseQueue := rfl, fpu := fun _ _ => rfl }

theorem cewx_readsEq : ReadsEquivX aagWX σ1D σ1hD :=
  { states := fun d hd => cewx_states _ (fun l e => by subst e; exact cewx_reads hd), curThread := rfl, curDomain := rfl,
    schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
    curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
    idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl }

theorem cewx_affectsEq : AffectsEquivX aagWX ExL.lo σ1D σ1hD := fun _ => cewx_states _ (fun _ x => cewx_reads x)

/-! ## Exact outcome sets (`Z`-generic) -/

section
variable {Z : Type} [StateExt Z]

/-- The outcomes of `m` from `s` are exactly `S`. -/
def Outs {α : Type} (m : NonDet (State Z) α) (s : State Z) (S : Set (α × State Z)) : Prop := ∀ x, x ∈ (m s).1 ↔ x ∈ S

theorem Outs.pure' {α : Type} (a : α) (s : State Z) : Outs (NonDet.pure a) s {(a, s)} := fun _ => Iff.rfl

theorem Outs.gets' {α : Type} (f : State Z → α) (s : State Z) : Outs (NonDet.gets f) s {(f s, s)} := fun _ => Iff.rfl

theorem Outs.bind1 {α β : Type} {m : NonDet (State Z) α} {f : α → NonDet (State Z) β} {s s' : State Z} {a : α}
    {S : Set (β × State Z)} (hm : Outs m s {(a, s')}) (hf : Outs (f a) s' S) : Outs (NonDet.bind m f) s S := by
  intro y
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain rfl := Set.mem_singleton_iff.1 ((hm x).1 hx)
    exact (hf y).1 hy
  · intro hy
    exact ⟨(a, s'), (hm _).2 rfl, (hf y).2 hy⟩

theorem Outs.when_false {c : Prop} [Decidable c] (hc : ¬ c) {m : NonDet (State Z) Unit} (s : State Z) :
    Outs (NonDet.when c m) s {((), s)} := by
  unfold NonDet.when; rw [if_neg hc]; exact Outs.pure' _ _

/-- **The facts about the state the finish starts from** (S1 adds the reprogram flag, `consumedTime` and the root TCB and SC). -/
structure FinPreX (s : State Z) : Prop where
  ct : s.curThread = rT.bv
  cs : s.curSc = rS.bv
  rq : s.releaseQueue = []
  act : s.schedulerAction = .resumeCurThread
  nb : ∀ t tc, s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none

theorem outs_awaken {s : State Z} (h : FinPreX s) : Outs (awaken : SMonad Z Unit) s {((), s)} := by
  intro x
  have e : readReleaseQNonEmptyAndReady s = some false := by
    unfold readReleaseQNonEmptyAndReady
    simp [Bind.bind, ReaderT.bind, Lookup.asks, Lookup.oreturn, h.rq]
  have hc : ¬ (the (readReleaseQNonEmptyAndReady s) = true) := by rw [e]; simp [the]
  show NonDet.WhileResults _ _ () s x ↔ x = ((), s)
  constructor
  · intro hw
    cases hw with
    | done _ => rfl
    | step hc' _ _ => exact absurd hc' hc
  · rintro rfl; exact NonDet.WhileResults.done hc

theorem outs_checkDomainTime {s : State Z} (hnd : numDomains = 1) :
    Outs (checkDomainTime : SMonad Z Unit) s {((), s)} := by
  unfold checkDomainTime
  refine Outs.bind1 (Outs.gets' _ _) (Outs.when_false ?_ _)
  simp [isCurDomainExpired, hnd]

end

theorem cewx_finPre : FinPreX σ1D where
  ct := σ1_cur
  cs := σ1_curSc
  rq := σ1_rel
  act := σ1_act'
  nb := fun t tc h => by
    rcases kh1_tcb_of (show kh1 t = some (.tcb tc) from h) with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      first | rfl | simp [rootTcbV, idleTcbV]

theorem cewx_awaken : Outs (awaken : SMonad DetExt Unit) σ1D {((), σ1D)} := outs_awaken cewx_finPre

end

end Fl4Proofs.P4
