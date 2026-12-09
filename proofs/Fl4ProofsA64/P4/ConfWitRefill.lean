/-
P4 (DESIGN.md §9), confidentiality **C7-A1 S1b, `ConfWitRefill`**: the witness of the retired `scSporadic` premise.

On the pair `sS true` / `sS false` (the two runs differ in the hidden context `8`), the thread `1`'s context `7` is `scT` (**constant bandwidth**, `scSporadic = false`, one ready refill) and
the current context is a different readable one `9` (inactive): `scp ≠ curSc`, so `switchSchedContext` runs the unblock check for real (`updateRefillHd`, the overlap loop, `reprogramTimer`),
`commitTime` on `9`, `curSc := 7`, `setNextInterrupt`. `refill_scAndTimer_witness`: both runs have outcomes, and `scAndTimer_rr` (no sporadic premise) gives `SchedEq`/`AffectsEquiv`.
No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitSched2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The inactive current context `9`. -/
def sc9 : SchedContext := { scT with scTcb := none, scRefillMax := 0 }

/-- The context `7` after the unblock check: the head refill is released at the clock `10`. -/
def scT' : SchedContext := { scT with scRefills := [{ rTime := 10, rAmount := MIN_BUDGET }] }

/-- The pair: context `7` = `scT`, current context `9`, flag set, nothing consumed. -/
def σW (b : Bool) : State DetExt :=
  updF (updK (updK (sS b) 7 (.schedContext scT 0)) 9 (.schedContext sc9 0)) true 0 9 s0.machineState.machineStateRest

theorem ifcb_mem {σ : State DetExt} (hk7 : σ.kheap 7 = some (.schedContext scT 0)) (hc : σ.curTime = 10) :
    ((), { updK σ 7 (.schedContext scT' 0) with reprogramTimer := true }) ∈ ((ifConstantBandwidthRefillUnblockCheck (some 7) : SMonad DetExt Unit) σ).1 := by
  unfold ifConstantBandwidthRefillUnblockCheck ifCondRefillUnblockCheck NonDet.maybeM
  refine bind_mem' ⟨(scT, σ), gSc_mem hk7, ?_⟩
  dsimp only
  refine bind_mem' ⟨(σ.curSc, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(_, σ), Set.mem_singleton _, ?_⟩
  unfold NonDet.when
  rw [if_pos (show _ ∧ _ from ⟨by simp [scT], fun h => by cases h⟩), if_pos (fun h => by cases h)]
  unfold refillUnblockCheck
  refine bind_mem' ⟨(false, σ), ?_, ?_⟩
  · unfold isRoundRobin
    exact bind_mem' ⟨(scT, σ), gSc_mem hk7, by simp [scT]⟩
  dsimp only
  refine bind_mem' ⟨(true, σ), gt_mem (by rw [readScRefillReady_eq hk7, if_neg (by simp [scT]), hc]; decide), ?_⟩
  dsimp only
  unfold NonDet.when
  rw [if_pos (by decide)]
  refine bind_mem' ⟨(σ.curTime, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨((), updK σ 7 (.schedContext scT' 0)), ?_, ?_⟩
  · unfold updateRefillHd
    rw [updateSchedContext_eq _ hk7]
    simp [scT', scT, hc, scRefillsUpdate, the_someA]
  refine bind_mem' ⟨((), { updK σ 7 (.schedContext scT' 0) with reprogramTimer := true }), Set.mem_singleton _, ?_⟩
  refine (whileLoop_stop (fun h => ?_)).2 rfl
  have hk' : ({ updK σ 7 (.schedContext scT' 0) with reprogramTimer := true } : State DetExt).kheap 7 = some (.schedContext scT' 0) := by simp
  have := refillHeadOverlapping_eq (σ := { updK σ 7 (.schedContext scT' 0) with reprogramTimer := true }) hk'
  rw [this] at h
  simp [scT', scT, the_someA] at h

theorem commit9 {ρ : State DetExt} (hk9 : ρ.kheap 9 = some (.schedContext sc9 0)) (hcs : ρ.curSc = 9) :
    ((), { ρ with consumedTime := 0 }) ∈ ((commitTime : SMonad DetExt Unit) ρ).1 := by
  unfold commitTime
  refine bind_mem' ⟨(ρ.curSc, ρ), Set.mem_singleton _, ?_⟩
  dsimp only
  have ha : readScActive (Z := DetExt) ρ.curSc ρ = some false := by
    rw [hcs]; exact (rsa_eq hk9).trans (congrArg some (by decide))
  refine bind_mem' ⟨(false, ρ), gt_mem ha, ?_⟩
  dsimp only
  refine bind_mem' ⟨((), ρ), ?_, Set.mem_singleton _⟩
  unfold NonDet.when
  rw [if_neg (by simp)]
  exact Set.mem_singleton _

theorem sw_mem3 {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb tLo)) (hk7 : σ.kheap 7 = some (.schedContext scT 0))
    (hk9 : σ.kheap 9 = some (.schedContext sc9 0)) (hct : σ.curThread = 1) (hcs : σ.curSc = 9) (hc : σ.curTime = 10) :
    ((), { { { updK σ 7 (.schedContext scT' 0) with reprogramTimer := true } with consumedTime := 0 } with curSc := 7 }) ∈ ((switchSchedContext : SMonad DetExt Unit) σ).1 := by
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
  refine bind_mem' ⟨(sc9, σ), gSc_mem hk9, ?_⟩
  dsimp only
  refine bind_mem' ⟨((), { updK σ 7 (.schedContext scT' 0) with reprogramTimer := true }), ?_, ?_⟩
  · unfold NonDet.when
    rw [if_pos (show (7 : ObjRef) ≠ 9 by decide)]
    exact bind_mem' ⟨((), { σ with reprogramTimer := true }), Set.mem_singleton _, ifcb_mem (σ := { σ with reprogramTimer := true }) hk7 hc⟩
  · dsimp only
    refine bind_mem' ⟨(true, _), Set.mem_singleton _, ?_⟩
    dsimp only
    refine bind_mem' ⟨((), { { updK σ 7 (.schedContext scT' 0) with reprogramTimer := true } with consumedTime := 0 }), ?_, Set.mem_singleton _⟩
    unfold NonDet.when
    rw [if_pos rfl]
    exact commit9 (by simpa using hk9) hcs

theorem scn_ex {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb tLo)) (hk7 : σ.kheap 7 = some (.schedContext scT 0))
    (hk9 : σ.kheap 9 = some (.schedContext sc9 0)) (hct : σ.curThread = 1) (hcs : σ.curSc = 9) (hc : σ.curTime = 10) (hq : RqOk σ) :
    ∃ z, z ∈ ((scAndTimer : SMonad DetExt Unit) σ).1 := by
  have hP : ∀ p, p ≠ 7 → ({ { { updK σ 7 (.schedContext scT' 0) with reprogramTimer := true } with consumedTime := 0 } with curSc := 7 } : State DetExt).kheap p = σ.kheap p :=
    fun p hp => Function.update_of_ne hp _ _
  unfold scAndTimer
  refine ex_bind _ (sw_mem3 hk1 hk7 hk9 hct hcs hc) ?_
  dsimp only
  refine ex_bind (true, _) (Set.mem_singleton _) ?_
  dsimp only
  unfold NonDet.when
  rw [if_pos rfl]
  obtain ⟨y, hy⟩ := sni_ex (σ := { { { updK σ 7 (.schedContext scT' 0) with reprogramTimer := true } with consumedTime := 0 } with curSc := 7 }) (sc := scT') (n := 0)
    ((hP 1 (by decide)).trans hk1) hct (by simp) (by simp [scT', scT])
    (by
      unfold RqOk at hq ⊢
      rcases hq with h | ⟨h, tc, sc8, n8, a, b, c, d⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, tc, sc8, n8, (hP 3 (by decide)).trans a, b, (hP 8 (by decide)).trans c, d⟩)
  exact ⟨_, bind_mem' ⟨y, hy, Set.mem_singleton _⟩⟩

theorem σW_k (b : Bool) {p : ObjRef} (h7 : p ≠ 7) (h9 : p ≠ 9) : (σW b).kheap p = (sS b).kheap p := by
  show Function.update (Function.update (sS b).kheap 7 _) 9 _ p = _
  rw [Function.update_of_ne h9, Function.update_of_ne h7]

theorem lo9 : wAagS.canRead 9 := by
  show SubjectReads wAagS.policy wAagS.subject (wAagS.objAbs 9)
  rw [show wAagS.objAbs 9 = ExL.lo by
    show (if (9 : ObjRef) = 3 ∨ (9 : ObjRef) = 8 ∨ (9 : ObjRef) = idleThreadPtr ∨ (9 : ObjRef) = idleScPtr then ExL.hi else ExL.lo) = ExL.lo
    exact if_neg (by decide)]
  exact SubjectReads.lrefl

/-- **The retired premise, witnessed**: `scp = 7` (constant bandwidth) differs from the current context `9`; both runs of `scAndTimer` have outcomes (the unblock check, `commitTime`,
`setNextInterrupt` really run) and `scAndTimer_rr` relates them. -/
theorem refill_scAndTimer_witness : PolicyWfNI wAagS ∧ scT.scSporadic = false ∧ (σW true).curSc ≠ 7 ∧
    ∃ x y : Unit × State DetExt, x ∈ ((scAndTimer : SMonad DetExt Unit) (σW true)).1 ∧ y ∈ ((scAndTimer : SMonad DetExt Unit) (σW false)).1 ∧
      SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 := by
  have k1 : ∀ b, (σW b).kheap 1 = some (.tcb tLo) := fun b => (σW_k b (by decide) (by decide)).trans (sS_k1 b)
  have k7 : ∀ b, (σW b).kheap 7 = some (.schedContext scT 0) := fun b => by simp [σW, updK_kheap]
  have k9 : ∀ b, (σW b).kheap 9 = some (.schedContext sc9 0) := fun b => by simp [σW, updK_kheap]
  have ex : ∀ b, ∃ z, z ∈ ((scAndTimer : SMonad DetExt Unit) (σW b)).1 := fun b =>
    scn_ex (k1 b) (k7 b) (k9 b) rfl rfl rfl (Or.inr ⟨sS_rq b, tHi, scH b, 0, (σW_k b (by decide) (by decide)).trans (sS_k3 b), rfl,
      (σW_k b (by decide) (by decide)).trans (sS_k8 b), by simp [scH, scT]⟩)
  obtain ⟨x, hx⟩ := ex true
  obtain ⟨y, hy⟩ := ex false
  have hr : ReadsEquiv wAagS (updK (updK (sS true) 7 (.schedContext scT 0)) 9 (.schedContext sc9 0)) (updK (updK (sS false) 7 (.schedContext scT 0)) 9 (.schedContext sc9 0)) :=
    (sS_equiv.1.write_same 7 (fun _ h => KernelObject.noConfusion h)).write_same 9 (fun _ h => KernelObject.noConfusion h)
  have ha : AffectsEquiv wAagS ExL.lo (updK (updK (sS true) 7 (.schedContext scT 0)) 9 (.schedContext sc9 0)) (updK (updK (sS false) 7 (.schedContext scT 0)) 9 (.schedContext sc9 0)) :=
    (sS_equiv.2.write_same 7 (fun _ h => KernelObject.noConfusion h)).write_same 9 (fun _ h => KernelObject.noConfusion h)
  have hS : SchedEq wAagS (σW true) (σW false) := hr.sched.updF true true rfl (fun _ => rfl) _ _
  have hA : AffectsEquiv wAagS ExL.lo (σW true) (σW false) := ha.updF true true 0 0 9 9 _ _
  have := scAndTimer_rr wAagS ExL.lo hS hA (k1 true) (k1 false) rfl rfl (Or.inl ⟨rfl, canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩)
    (Or.inl ⟨lo9, rfl⟩) ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩ hx hy
  exact ⟨wAagS_wfNI, rfl, by decide, x, y, hx, hy, this.1, this.2.1⟩

end

end Fl4ProofsA64.P4
