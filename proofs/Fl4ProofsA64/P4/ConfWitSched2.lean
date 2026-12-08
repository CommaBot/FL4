/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for Slice C, part 2** on the pair `sS true` / `sS false` of `ConfWitSched`: `scAndTimer`.

`scAndTimer_witness`: on the pair, the current context `7` is the thread's own, nothing is to be reprogrammed: both runs leave the state alone, and `scAndTimer_rr` holds there.
-/
import Fl4ProofsA64.P4.ConfWitSched

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem getObj_mem {σ : State DetExt} {p : ObjRef} {ko : KernelObject} (hk : σ.kheap p = some ko) :
    (ko, σ) ∈ ((getObject p : SMonad DetExt KernelObject) σ).1 := by
  unfold getObject NonDet.getsThe readObject
  rw [hk]
  exact Set.mem_singleton _

theorem gSc_mem {σ : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext c n)) :
    (c, σ) ∈ ((getSchedContext p : SMonad DetExt SchedContext) σ).1 := by
  unfold getSchedContext
  exact bind_mem' ⟨(.schedContext c n, σ), getObj_mem hk, Set.mem_singleton _⟩

theorem bm {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} {x : β × σ}
    (h : ∃ y ∈ (m s).1, x ∈ (f y.1 y.2).1) : x ∈ ((m >>= f) s).1 := h

/-- Every machine-op lift has an outcome (`ignoreFailure` returns the unchanged state when the op has none). -/
theorem ml_ex (f : MachineRestMonad Unit) (ms : MachineState) : ∃ y, y ∈ ((machineOpLift f : MachineMonad Unit) ms).1 := by
  unfold machineOpLift machineRestLift
  have hs : ∃ z, z ∈ ((ignoreFailure f) ms.machineStateRest).1 := by
    unfold ignoreFailure
    by_cases h : (f ms.machineStateRest).1 = ∅
    · rw [if_pos h]; exact ⟨_, Set.mem_singleton _⟩
    · rw [if_neg h]; exact Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨z, hz⟩ := hs
  exact ⟨((), { ms with machineStateRest := z.2 }), bm ⟨(ms.machineStateRest, ms), Set.mem_singleton _,
    bm ⟨(z, ms), ⟨hz, rfl⟩, bm ⟨((), { ms with machineStateRest := z.2 }), Set.mem_singleton _, Set.mem_singleton _⟩⟩⟩⟩

theorem dl_ex (d : Word64) (σ : State DetExt) : ∃ y, y ∈ ((doMachineOp (setDeadline d : MachineMonad Unit) : SMonad DetExt Unit) σ).1 := by
  obtain ⟨y0, hy0⟩ := ml_ex (setDeadlineImpl d) σ.machineState
  exact ⟨((), { σ with machineState := y0.2 }), bm ⟨(σ.machineState, σ), Set.mem_singleton _,
    bm ⟨(y0, σ), ⟨hy0, rfl⟩, bm ⟨((), { σ with machineState := y0.2 }), Set.mem_singleton _, Set.mem_singleton _⟩⟩⟩⟩

theorem gt_mem {α : Type} {σ : State DetExt} {f : State DetExt → Option α} {a : α} (h : f σ = some a) :
    (a, σ) ∈ ((NonDet.getsThe f : SMonad DetExt α) σ).1 := by
  unfold NonDet.getsThe; rw [h]; exact Set.mem_singleton _

theorem rsa_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext sc n)) :
    readScActive (Z := DetExt) p σ = some (scActive sc) := by
  unfold readScActive
  simp only [Bind.bind, ReaderT.bind, Option.bind]
  have : readSchedContext (Z := DetExt) p σ = some sc := by
    unfold readSchedContext readObject; simp [Bind.bind, ReaderT.bind, Option.bind, hk, Lookup.oreturn]
  rw [this]; simp [Lookup.oreturn]

theorem act_sc : scActive scL = true := by decide

theorem ex_bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} {σ : State DetExt} (y : α × State DetExt) (hy : y ∈ (m σ).1)
    (h : ∃ z, z ∈ (f y.1 y.2).1) : ∃ z, z ∈ ((m >>= f) σ).1 := h.imp fun _ hz => bind_mem' ⟨y, hy, hz⟩

theorem idle7 : (7 : ObjRef) ≠ idleScPtr := fun h => ne4 (Or.inr rfl) (Or.inr (Or.inr (Or.inr h)))

/-- The state after `commitTime` on a state whose current context is `7` and no time was consumed. -/
def cmS (σ : State DetExt) : State DetExt :=
  { updK σ 7 (.schedContext { scL with scConsumed := scL.scConsumed + 0 } 0) with consumedTime := 0 }

theorem commit_mem {σ : State DetExt} (hk7 : σ.kheap 7 = some (.schedContext scL 0)) (hcs : σ.curSc = 7) (hcons : σ.consumedTime = 0) :
    ((), cmS σ) ∈ ((commitTime : SMonad DetExt Unit) σ).1 := by
  unfold commitTime
  refine bind_mem' ⟨(σ.curSc, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [hcs]
  have ha : readScActive (Z := DetExt) 7 σ = some true := (rsa_eq hk7).trans (congrArg some act_sc)
  refine bind_mem' ⟨(true, σ), gt_mem ha, ?_⟩
  dsimp only
  refine bind_mem' ⟨((), updK σ 7 (.schedContext { scL with scConsumed := scL.scConsumed + 0 } 0)), ?_, Set.mem_singleton _⟩
  unfold NonDet.when
  simp only [show (true = true ∧ (7 : ObjRef) ≠ idleScPtr) from ⟨rfl, idle7⟩, ↓reduceIte]
  refine bind_mem' ⟨(σ.consumedTime, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [hcons]
  refine bind_mem' ⟨((), σ), ?_, ?_⟩
  · have h0 : ¬ ((0 : Ticks) < 0) := by simp [BitVec.lt_def]
    simp only [h0, ↓reduceIte]
    exact Set.mem_singleton _
  · dsimp only
    rw [updateSchedContext_eq _ hk7]
    exact Set.mem_singleton _

def swT (σ : State DetExt) : State DetExt := { cmS σ with curSc := 7 }

theorem sw_mem2 {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb tLo)) (hk7 : σ.kheap 7 = some (.schedContext scL 0)) (hct : σ.curThread = 1)
    (hcs : σ.curSc = 7) (hr : σ.reprogramTimer = true) (hcons : σ.consumedTime = 0) :
    ((), swT σ) ∈ ((switchSchedContext : SMonad DetExt Unit) σ).1 := by
  unfold switchSchedContext
  have hk : σ.kheap σ.curThread = some (.tcb tLo) := by rw [hct]; exact hk1
  refine bind_mem' ⟨(σ.curSc, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(σ.curThread, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(tLo.tcbSchedContext, σ), by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(7, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [hcs]
  refine bind_mem' ⟨(scL, σ), gSc_mem hk7, ?_⟩
  dsimp only
  refine bind_mem' ⟨((), σ), ?_, ?_⟩
  · unfold NonDet.when
    simp only [show ¬ ((7 : ObjRef) ≠ 7) from not_not.mpr rfl, ↓reduceIte]
    exact Set.mem_singleton _
  · dsimp only
    refine bind_mem' ⟨(σ.reprogramTimer, σ), Set.mem_singleton _, ?_⟩
    dsimp only
    refine bind_mem' ⟨((), cmS σ), ?_, Set.mem_singleton _⟩
    unfold NonDet.when
    simp only [hr, ↓reduceIte]
    exact commit_mem hk7 hcs hcons

/-- The queue premise of `setNextInterrupt`: empty, or the hidden thread `3` with a context holding a refill. -/
def RqOk (σ : State DetExt) : Prop :=
  σ.releaseQueue = [] ∨ (σ.releaseQueue = [3] ∧ ∃ tc sc8 n8, σ.kheap 3 = some (.tcb tc) ∧ tc.tcbSchedContext = some 8 ∧
    σ.kheap 8 = some (.schedContext sc8 n8) ∧ sc8.scRefills ≠ [])

theorem sni_ex {σ : State DetExt} {sc : SchedContext} {n : Nat} (hk1 : σ.kheap 1 = some (.tcb tLo)) (hct : σ.curThread = 1)
    (hk7 : σ.kheap 7 = some (.schedContext sc n)) (hne : sc.scRefills ≠ []) (hq : RqOk σ) :
    ∃ z, z ∈ ((setNextInterrupt : SMonad DetExt Unit) σ).1 := by
  have hh : readRefillHead (Z := DetExt) 7 σ = some (refillHd sc) := by rw [readRefillHead_eq hk7, if_neg hne]
  have hk : σ.kheap σ.curThread = some (.tcb tLo) := by rw [hct]; exact hk1
  unfold setNextInterrupt
  refine ex_bind (σ.curTime, σ) (Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (σ.curThread, σ) (Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (tLo.tcbSchedContext, σ) (by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (7, σ) (Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (refillHd sc, σ) (gt_mem hh) ?_
  dsimp only
  refine ex_bind (_, σ) (Set.mem_singleton _) ?_
  dsimp only
  by_cases hnd : numDomains > 1 <;> simp only [hnd, ↓reduceIte]
  on_goal 1 =>
    refine ex_bind (σ.domainTime, σ) (Set.mem_singleton _) ?_
    dsimp only
    refine ex_bind (_, σ) (Set.mem_singleton _) ?_
  on_goal 2 => refine ex_bind (_, σ) (Set.mem_singleton _) ?_
  all_goals
    dsimp only
    refine ex_bind (σ.releaseQueue, σ) (Set.mem_singleton _) ?_
    dsimp only
    rcases hq with hq | ⟨hq, tc, sc8, n8, hk3, hs3, hk8, hne8⟩
    · simp only [hq, ↓reduceIte]
      refine ex_bind (_, σ) (Set.mem_singleton _) ?_
      exact dl_ex _ _
    · have hne3 : ¬ ([3] : List ObjRef) = [] := by simp
      simp only [hq, hne3, ↓reduceIte, List.head?_cons, the_someA]
      refine ex_bind (tc.tcbSchedContext, σ) (by rw [getTcbObjRef_eq hk3]; exact Set.mem_singleton _) ?_
      dsimp only
      refine ex_bind (8, σ) (by rw [hs3]; exact Set.mem_singleton _) ?_
      dsimp only
      refine ex_bind (refillHd sc8, σ) (gt_mem (by rw [readRefillHead_eq hk8, if_neg hne8])) ?_
      dsimp only
      refine ex_bind (_, σ) (Set.mem_singleton _) ?_
      exact dl_ex _ _

theorem swS_k {σ : State DetExt} {p : ObjRef} (hp : p ≠ 7) : (swT σ).kheap p = σ.kheap p := by
  show Function.update σ.kheap 7 _ p = σ.kheap p
  exact Function.update_of_ne hp _ _

theorem sc_ex {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb tLo)) (hk7 : σ.kheap 7 = some (.schedContext scL 0)) (hct : σ.curThread = 1)
    (hcs : σ.curSc = 7) (hr : σ.reprogramTimer = true) (hcons : σ.consumedTime = 0) (hq : RqOk σ) :
    ∃ z, z ∈ ((scAndTimer : SMonad DetExt Unit) σ).1 := by
  unfold scAndTimer
  refine ex_bind ((), swT σ) (sw_mem2 hk1 hk7 hct hcs hr hcons) ?_
  dsimp only
  refine ex_bind ((swT σ).reprogramTimer, swT σ) (Set.mem_singleton _) ?_
  dsimp only
  have hr' : (swT σ).reprogramTimer = true := hr
  unfold NonDet.when
  simp only [hr', ↓reduceIte]
  obtain ⟨y, hy⟩ := sni_ex (σ := swT σ) (sc := { scL with scConsumed := scL.scConsumed + 0 }) (n := 0)
    ((swS_k (by decide)).trans hk1) hct (by simp [swT, cmS, updK_kheap]) (by simp [scL, scT])
    (hq.imp (fun h => h) fun ⟨h, tc, sc8, n8, a, b, c, d⟩ => ⟨h, tc, sc8, n8, (swS_k (by decide)).trans a, b, (swS_k (by decide)).trans c, d⟩)
  exact ⟨_, bind_mem' ⟨y, hy, Set.mem_singleton _⟩⟩

end

end Fl4ProofsA64.P4
