/-
P4 (DESIGN.md §9), confidentiality **C7-A1, `ConfRefill`** (l4v `refill_unblock_check` under `if_constant_bandwidth_refill_unblock_check`).

Retires the `scSporadic = true` premise of `ConfSchedSc`/`ConfSchedMain` (`unblock_noop`). The check reads the context at `p`, `curSc` (for no test: the guard is `¬scSporadic`) and
`curTime`, writes only the context at `p` (`updateRefillHd`, the overlap loop) and sets `reprogramTimer := true`: **no new channel** (the clock is a shared input of `ReadsEquiv`).
`ifCB_sc`: on a state with `reprogramTimer = true` and clock `ct`, the run is `updK ρ p (.schedContext sc' n)` for a deterministic `sc'` (a relation on the context alone).
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedCtx
import Fl4ProofsA64.P4.AcIpcPush

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem refillHeadOverlapping_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext sc n)) :
    refillHeadOverlapping (Z := DetExt) p σ = some (decide (sc.scRefills.length > 1 ∧
      (the sc.scRefills.tail.head?).rTime ≤ (refillHd sc).rTime + (refillHd sc).rAmount)) := by
  unfold refillHeadOverlapping
  have : readSchedContext (Z := DetExt) p σ = some sc := by
    unfold readSchedContext readObject; simp [Bind.bind, ReaderT.bind, Option.bind, hk, Lookup.oreturn]
  simp [Bind.bind, ReaderT.bind, Option.bind, this, Lookup.oreturn]

theorem scEx_overlapLoop (p : ObjRef) : ScEx p (refillHeadOverlappingLoop p : SMonad DetExt Unit) := by
  unfold refillHeadOverlappingLoop
  refine ScEx.whileLoop (fun _ sc => the (some (decide (sc.scRefills.length > 1 ∧
    (the sc.scRefills.tail.head?).rTime ≤ (refillHd sc).rTime + (refillHd sc).rAmount))) = true) ?_
    (fun _ => (by unfold mergeOverlappingRefills; scx)) ()
  intro a σ sc n hk
  rw [refillHeadOverlapping_eq hk]

theorem readScRefillReady_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext sc n)) :
    readScRefillReady (Z := DetExt) p σ = if sc.scRefills = [] then none else some (refillReady σ.curTime (refillHd sc)) := by
  unfold readScRefillReady
  by_cases hr : sc.scRefills = [] <;>
    simp [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq hk, hr, Lookup.asks, Lookup.oreturn]

theorem rpT (σ : State DetExt) (h : σ.reprogramTimer = true) : { σ with reprogramTimer := true } = σ := by rw [← h]

/-- **The constant-bandwidth unblock check on a context**: a deterministic relation on the context alone (given the clock `ct`), when `reprogramTimer` is already set. -/
theorem ifCB_sc (p : ObjRef) (ct : Time) : ∃ R : SchedContext → SchedContext → Prop, (∀ a b c, R a b → R a c → b = c) ∧
    ∀ (ρ : State DetExt) sc n, ρ.kheap p = some (.schedContext sc n) → ρ.curTime = ct → ρ.reprogramTimer = true →
      ∀ z ∈ ((ifConstantBandwidthRefillUnblockCheck (some p) : SMonad DetExt Unit) ρ).1,
        ∃ sc', R sc sc' ∧ z.2 = updK ρ p (.schedContext sc' n) := by
  obtain ⟨RU, hRU⟩ := scEx_updateRefillHd p (fun r => { r with rTime := ct })
  obtain ⟨RL, hRL⟩ := scEx_overlapLoop p
  let c : SchedContext → Prop := fun sc => ¬sc.scSporadic = true ∧ sc.scRefills ≠ [] ∧ refillReady ct (refillHd sc) = true ∧ sc.scPeriod ≠ 0
  refine ⟨fun sc sc' => (c sc ∧ ∃ sc1, RU sc () sc1 ∧ RL sc1 () sc') ∨ (¬c sc ∧ sc' = sc), ?_, ?_⟩
  · rintro a b d (⟨ha, s1, r1, r2⟩ | ⟨ha, e1⟩) (⟨hb, s2, r3, r4⟩ | ⟨hb, e2⟩)
    · obtain ⟨-, rfl⟩ := hRU.det _ _ _ _ _ r1 r3
      exact (hRL.det _ _ _ _ _ r2 r4).2
    · exact absurd ha hb
    · exact absurd hb ha
    · exact e1.trans e2.symm
  intro ρ sc n hk hct hrp z hz
  have idle : z = ((), ρ) → ¬c sc → ∃ sc', ((c sc ∧ ∃ sc1, RU sc () sc1 ∧ RL sc1 () sc') ∨ (¬c sc ∧ sc' = sc)) ∧ z.2 = updK ρ p (.schedContext sc' n) :=
    fun e hc => ⟨sc, Or.inr ⟨hc, rfl⟩, by rw [e]; exact (updK_same hk).symm⟩
  unfold ifConstantBandwidthRefillUnblockCheck ifCondRefillUnblockCheck NonDet.maybeM at hz
  obtain ⟨a1, ha1, h1⟩ := bind_mem hz
  have e1 : a1 = (sc, ρ) := by rw [getSchedContext_eq' hk] at ha1; exact Set.mem_singleton_iff.mp ha1
  rw [e1] at h1
  obtain ⟨a2, ha2, h2⟩ := bind_mem h1
  have e2 : a2 = (ρ.curSc, ρ) := ha2
  rw [e2] at h2
  dsimp only at h2
  obtain ⟨a3, ha3, h3⟩ := bind_mem h2
  have e3 := pure_mem ha3
  rw [e3] at h3
  dsimp only at h3
  rcases when_memS h3 with ⟨hc, hb⟩ | ⟨hc, e⟩
  swap
  · exact idle e fun hcc => hc ⟨hcc.1, fun h => by cases h⟩
  rcases when_memS hb with ⟨-, hb2⟩ | ⟨hc2, -⟩
  swap
  · exact (hc2 fun h => by cases h).elim
  unfold refillUnblockCheck at hb2
  obtain ⟨r1, hr1, h4⟩ := bind_mem hb2
  have er1 : r1 = (decide (sc.scPeriod = 0), ρ) := by
    unfold isRoundRobin at hr1; rw [nd_bind_one (getSchedContext_eq' hk)] at hr1; exact Set.mem_singleton_iff.mp hr1
  rw [er1] at h4
  obtain ⟨r2, hr2, h5⟩ := bind_mem h4
  obtain ⟨hr2a, hr2b⟩ := getsThe_mem' (show r2 ∈ ((NonDet.getsThe (readScRefillReady p) : SMonad DetExt Bool) ρ).1 from hr2)
  rw [readScRefillReady_eq hk] at hr2a
  by_cases hnil : sc.scRefills = []
  · rw [if_pos hnil] at hr2a; cases hr2a
  rw [if_neg hnil] at hr2a
  have er2 : r2.1 = refillReady ρ.curTime (refillHd sc) := (Option.some.inj hr2a).symm
  rw [hr2b] at h5
  dsimp only at h5
  rcases when_memS h5 with ⟨hc3, hb3⟩ | ⟨hc3, e⟩
  swap
  · refine idle e fun hcc => hc3 ⟨?_, ?_⟩
    · rw [er2, hct]; exact hcc.2.2.1
    · simp; exact hcc.2.2.2
  have hcsc : c sc := ⟨hc.1, hnil, by rw [← hct, ← er2]; exact hc3.1, by have := hc3.2; simp at this; exact this⟩
  obtain ⟨a4, ha4, h6⟩ := bind_mem hb3
  have e4 : a4 = (ρ.curTime, ρ) := ha4
  rw [e4] at h6
  dsimp only at h6
  obtain ⟨u, hu, h7⟩ := bind_mem h6
  rw [hct] at hu
  obtain ⟨sc1, hsc1, eu⟩ := hRU.step ρ sc n hk u hu
  obtain ⟨m, hm, h8⟩ := bind_mem h7
  have em : m = ((), { u.2 with reprogramTimer := true }) := hm
  rw [em] at h8
  dsimp only at h8
  have hk1 : ({ u.2 with reprogramTimer := true } : State DetExt).kheap p = some (.schedContext sc1 n) := by rw [eu]; simp [updK]
  obtain ⟨sc2, hsc2, ez⟩ := hRL.step _ sc1 n hk1 z h8
  refine ⟨sc2, Or.inl ⟨hcsc, sc1, hsc1, hsc2⟩, ?_⟩
  rw [ez, eu]
  show { updK (updK ρ p (.schedContext sc1 n)) p (.schedContext sc2 n) with reprogramTimer := true } = _
  rw [updK_updK_sc]
  exact rpT _ hrp

theorem getSC_mem {σ : State DetExt} {p : ObjRef} {a : SchedContext × State DetExt} (h : a ∈ ((getSchedContext p : SMonad DetExt SchedContext) σ).1) :
    ∃ n, σ.kheap p = some (.schedContext a.1 n) := by
  unfold getSchedContext at h
  obtain ⟨y, hy, h2⟩ := bind_mem h
  have hk : σ.kheap p = some y.1 := (getsThe_mem' (show y ∈ ((NonDet.getsThe (readObject p) : SMonad DetExt KernelObject) σ).1 from hy)).1
  obtain ⟨ko, σ'⟩ := y
  cases ko <;> first | (exact absurd (show a ∈ (∅ : Set (SchedContext × State DetExt)) from h2) (Set.notMem_empty _)) | skip
  rename_i sc n
  have : a = (sc, σ') := h2
  rw [this]
  exact ⟨n, hk⟩

theorem ifCB_ex {ρ : State DetExt} {p : ObjRef} {z : Unit × State DetExt}
    (hz : z ∈ ((ifConstantBandwidthRefillUnblockCheck (some p) : SMonad DetExt Unit) ρ).1) : ∃ sc n, ρ.kheap p = some (.schedContext sc n) := by
  unfold ifConstantBandwidthRefillUnblockCheck ifCondRefillUnblockCheck NonDet.maybeM at hz
  obtain ⟨a1, ha1, -⟩ := bind_mem hz
  obtain ⟨n, hk⟩ := getSC_mem ha1
  exact ⟨_, n, hk⟩

/-- The relation of `ifCB_sc`, chosen once. -/
def ubR (p : ObjRef) (ct : Time) : SchedContext → SchedContext → Prop := (ifCB_sc p ct).choose

theorem ubR_det (p : ObjRef) (ct : Time) : ∀ a b c, ubR p ct a b → ubR p ct a c → b = c := (ifCB_sc p ct).choose_spec.1

theorem ubR_run (p : ObjRef) (ct : Time) : ∀ (ρ : State DetExt) sc n, ρ.kheap p = some (.schedContext sc n) → ρ.curTime = ct → ρ.reprogramTimer = true →
    ∀ z ∈ ((ifConstantBandwidthRefillUnblockCheck (some p) : SMonad DetExt Unit) ρ).1,
      ∃ sc', ubR p ct sc sc' ∧ z.2 = updK ρ p (.schedContext sc' n) := (ifCB_sc p ct).choose_spec.2

end

end Fl4ProofsA64.P4
