/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for Slice B (time and budget) at `DetExt`**, one-label policy `wAag gF ExL.lo`.

The state `wtS o` is `fixF (emb (wuS o))`: the subject's thread `1` current and running with the scheduling context `7` (`scW 1`: one ready, sufficient refill)
bound to it, the hidden notification `0` differing between the runs (`o = nIdle` / `nAct`), and the environment fields the base state leaves unspecified fixed:
`curSc = 7`, `consumedTime = 0`, `domainTime = 1`, an empty release queue, every IRQ masked. `fixF` keeps `ReadsEquiv` / `AffectsEquiv` (the fields it sets are equal in the two runs).
-/
import Fl4ProofsA64.P4.ConfWitScArm
import Fl4ProofsA64.P4.ConfPreempt2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The environment fields the witness fixes. -/
def fixF (σ : State DetExt) : State DetExt :=
  { σ with curSc := 7, consumedTime := 0, domainTime := 1, releaseQueue := [],
           machineState := { σ.machineState with irqMasks := fun _ => true } }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem fixF (h : StatesEquivFor P Q R S s t) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.fixF s) (Fl4ProofsA64.P4.fixF t) where
  kheap := h.kheap
  machine := ⟨h.machine.1, h.machine.2⟩
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := rfl

end StatesEquivFor

theorem ReadsEquiv.fixF {L : Type} {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) :
    ReadsEquiv aag (Fl4ProofsA64.P4.fixF s) (Fl4ProofsA64.P4.fixF t) :=
  { h with states := fun d hd => (h.states d hd).fixF, curSc := fun _ => rfl, consumedTime := rfl, domainTime := rfl, irqMasks := rfl, releaseQueue := rfl }

theorem AffectsEquiv.fixF {L : Type} {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.fixF s) (Fl4ProofsA64.P4.fixF t) := fun hc => StatesEquivFor.fixF (h hc)

/-- **A fully specified scheduling context** (no `Classical.ofNonempty` field): period `10`, one ready refill of `MIN_BUDGET`, two refills at most, bound to thread `1`,
nothing consumed. Exported for the later witnesses (`ConfWitSched`, `ConfWitTopCall`). -/
def scT : SchedContext :=
  { scPeriod := 10, scBudget := MIN_BUDGET, scConsumed := 0, scTcb := some 1, scNtfn := none,
    scRefills := [{ rTime := 0, rAmount := MIN_BUDGET }], scRefillMax := 2, scBadge := 0, scYieldFrom := none, scReplies := [], scSporadic := false }

theorem scT_obj : WitObj 7 (.schedContext scT 0) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨scT, 0, rfl, by decide, (fun t h => by simp [scT] at h; subst h; decide),
    (fun r hr => by simp [scT] at hr), rfl⟩)))))

theorem scT_refills : scT.scRefills ≠ [] := by simp [scT]
theorem scT_period : scT.scPeriod ≠ 0 := by simp [scT]
theorem scT_tcb : scT.scTcb = some 1 := rfl

/-- The witness state: `wuS` with the context `7` replaced by `scT`, the environment fields fixed. -/
def wtS (o : Notification) : State DetExt := fixF (updK (emb (wuS o)) 7 (.schedContext scT 0))

theorem wt_equiv : ReadsEquiv (wAag gF ExL.lo) (wtS nIdle) (wtS nAct) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (wtS nIdle) (wtS nAct) := by
  have w := write2_equiv wuS_equiv.1 wuS_equiv.2 7 (NonArch.schedContext scT 0) (NonArch.schedContext scT 0) fun _ => rfl
  exact ⟨w.1.fixF, w.2.fixF⟩

section
variable (o : Notification)

theorem wt_k7 : (wtS o).kheap 7 = some (.schedContext scT 0) := by
  show (updK (emb (wuS o)) 7 (.schedContext scT 0)).kheap 7 = _
  simp [updK_kheap]

theorem wt_k1 : (wtS o).kheap 1 = some (.tcb { tcbF .running none with tcbSchedContext := some 7 }) := by
  show (updK (emb (wuS o)) 7 (.schedContext scT 0)).kheap 1 = _
  rw [updK_kheap, Function.update_of_ne (by decide)]; exact wuS_k1 o

theorem wt_k0 : (wtS o).kheap 0 = some (.notification o) := by
  show (updK (emb (wuS o)) 7 (.schedContext scT 0)).kheap 0 = _
  rw [updK_kheap, Function.update_of_ne (by decide)]; exact wuS_k0 o

theorem wt_curSc : (wtS o).curSc = 7 := rfl
theorem wt_curThread : (wtS o).curThread = 1 := rfl
theorem wt_sa : (wtS o).schedulerAction = .resumeCurThread := rfl
theorem wt_rq : (wtS o).releaseQueue = [] := rfl
theorem wt_cons : (wtS o).consumedTime = 0 := rfl

end

theorem wt_ne : wtS nIdle ≠ wtS nAct := fun h => by
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [wt_k0] at this
  simp [nIdle, nAct] at this

end

end Fl4ProofsA64.P4
