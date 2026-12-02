import Fl4ProofsA64.P3.ScCfgEntryA
import Fl4ProofsA64.P3.ScCfgResumeA
import Fl4ProofsA64.P3.ScYieldFrameA

/-! The current-SC, offset, and action obligations at the end of ConfigureFlags. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxRecDepth 2048 in
theorem cfgKeepStatesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ τ : State Unit}
    (H : SchedSRN st Z m κ s σ) (T : StEqA Z.T (L.mem s) σ)
    (W : MFrA (st := st) Z m s s' σ τ)
    (htcb : ∀ u x, τ.kheap u = some (.tcb x) → σ.kheap u = some (.tcb x)) :
    StEqA Z.T (L.mem s') τ := by
  intro t ht x hk
  rw [stA_eq]
  have ha : Aligned (core.num.U64.wrapping_add t 3328#u64) :=
    field_aligned (H.core.tcbs t ht) (by decide : (3328#u64 : U64).val < 4096)
      (by decide : (3328#u64 : U64).val % 8 = 0)
  rw [W.wr.mem_eq ha (yieldTcbNotMWrA H ht (Or.inl rfl))]
  simpa only [stA_eq] using T t ht x (htcb _ _ hk)

theorem cfgScFrameA {Z : XSetsA} {m : McState} {s s' : S} {σ : State Unit} {sc : U64}
    {x y : SchedContext} {n : Nat} (hc : sc ∈ Z.C)
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (w : WritesIn st s s' (ScObjA sc n)) :
    MFrA (st := st) Z m s s' σ (updKSc σ (scNameA m sc) (.schedContext y n)) :=
  cfgPrepFrameA hc hk rfl (w.mono fun _ b => Or.inl ⟨sc, hc, x, n, hk, b⟩)

theorem cfgSchedulableA {σ : State Unit} {u p : ObjRef} {t : Tcb} {x : SchedContext} {n : Nat}
    (ht : σ.kheap u = some (.tcb t)) (hb : t.tcbSchedContext = some p)
    (hs : σ.kheap p = some (.schedContext x n)) (hr : runnable t.tcbState = true)
    (ha : scActive x = true) (hQ : u ∉ σ.releaseQueue) : schedulable u σ = true := by
  classical
  unfold schedulable
  apply decide_eq_true
  simp [tcbsOfKh, scsOfKh, optPred, optMap, optMapSome, tcbOf, scOf, ht, hb, hs, hr, ha, hQ]

theorem cfgTimingAfterA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ τ : State Unit}
    (H : SchedSRA st Z m κ s σ)
    (I : CurInvA σ) (O : OffOKA σ) (R : OffReadyA σ) (Ac : ActIdleA σ)
    {p : ObjRef} {x y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (Hk : τ.kheap = (updKSc σ p (.schedContext y n)).kheap)
    (hBind : ∀ u t, x.scTcb = some u → σ.kheap u = some (.tcb t) → t.tcbSchedContext = some p)
    (hni : p ≠ idleScPtr) (hy : scActive y = true)
    (ht : τ.curThread = σ.curThread) (hi : τ.idleThread = σ.idleThread) (hc : τ.curSc = σ.curSc)
    (hTime : τ.curTime = σ.curTime)
    (hUsed : τ.consumedTime = if σ.curSc = p then 0 else σ.consumedTime)
    (hCurrent : σ.curSc = p → refillReady σ.curTime (refillHd y) = true)
    (hReady : refillReady σ.curTime (refillHd x) = true → refillReady σ.curTime (refillHd y) = true)
    (hRel : ∀ u ∈ τ.releaseQueue, u ∈ σ.releaseQueue ∨ x.scTcb = some u)
    (hLate : ∀ u, x.scTcb = some u → u ∈ τ.releaseQueue → refillReady σ.curTime (refillHd y) ≠ true)
    (hAct : ∀ u, τ.schedulerAction = .switchThread u →
      σ.schedulerAction = .switchThread u ∨ ∃ t, σ.kheap u = some (.tcb t) ∧
        t.tcbSchedContext = some p ∧ runnable t.tcbState = true ∧ u ∉ τ.releaseQueue) :
    CurInvA τ ∧ OffOKA τ ∧ OffReadyA τ ∧ ActIdleA τ := by
  have keep (u : ObjRef) (t : Tcb) : τ.kheap u = some (.tcb t) ↔ σ.kheap u = some (.tcb t) := by
    rw [Hk]
    exact cfgTcbKeepA hk u t
  have atp : τ.kheap p = some (.schedContext y n) := Hk ▸ updKSc_same _ _ _
  have far (u : ObjRef) (h : u ≠ p) : τ.kheap u = σ.kheap u := by
    rw [Hk, updKSc_kheap, Function.update_of_ne h]
  obtain ⟨t, hkt, htc, htipc⟩ := I.tcb
  have noCurrent : τ.curThread ∉ τ.releaseQueue := by
    rw [ht]
    intro h
    rcases hRel _ h with h' | h'
    · exact I.notRel h'
    · have e := Option.some.inj (htc.symm.trans (hBind _ _ h' hkt))
      exact hLate _ h' h (hCurrent e)
  have scCurrent : ∃ z j, τ.kheap τ.curSc = some (.schedContext z j) := by
    rw [hc]
    by_cases e : σ.curSc = p
    · exact ⟨y, n, e.symm ▸ atp⟩
    · rw [far _ e]
      exact I.sc
  have activeCurrent : τ.curSc ≠ idleScPtr →
      ∀ z j, τ.kheap τ.curSc = some (.schedContext z j) → scActive z = true := by
    rw [hc]
    intro ne z j hz
    by_cases e : σ.curSc = p
    · rw [e, atp] at hz
      cases hz
      exact hy
    · rw [far _ e] at hz
      exact I.active ne _ _ hz
  have offOK : OffOKA τ := by
    by_cases e : σ.curSc = p
    · intro h
      rw [hUsed, if_pos e] at h
      exact (BitVec.lt_irrefl _ h).elim
    · exact O.congr hc hTime (hUsed.trans (if_neg e)) (far _ e)
  have offReady : OffReadyA τ := by
    intro z j hz
    rw [hc] at hz
    rw [hTime, hUsed]
    by_cases e : σ.curSc = p
    · rw [e, atp] at hz
      cases hz
      rw [if_pos e]
      have h := hCurrent e
      change decide ((refillHd y).rTime + (0 : Ticks) ≤ σ.curTime) = true at h
      have hzero : (refillHd y).rTime + (0 : Ticks) = (refillHd y).rTime := by bv_omega
      rw [hzero] at h
      have hLe := of_decide_eq_true h
      rw [BitVec.le_def] at hLe
      simpa using hLe
    · rw [if_neg e]
      rw [far _ e] at hz
      exact R _ _ hz
  refine ⟨⟨⟨t, by rw [ht]; exact (keep _ _).2 hkt, by rw [hc]; exact htc, htipc⟩,
    scCurrent, activeCurrent, noCurrent⟩, offOK, offReady, ?_, ?_⟩
  · intro u hu
    rcases hAct u hu with ho | ⟨z, hz, hzb, hr, hQ⟩
    · have hs := Ac.1 u ho
      obtain ⟨z, q, hz, hzb, -, -⟩ := H.actReady u ho hs
      obtain ⟨v, j, hv, hvo⟩ := H.inv.back _ _ _ hz hzb
      have parts := schedulable_partsA hs
      have hr := parts.1 _ hz
      have hvA : scActive v = true := by
        unfold schedulable at hs
        simp only [decide_eq_true_eq] at hs
        simpa [tcbsOfKh, scsOfKh, optPred, optMap, tcbOf, scOf, hz, hzb, hv] using hs.2.1
      have hQ : u ∉ τ.releaseQueue := by
        intro hQ
        rcases hRel u hQ with h | h
        · exact parts.2 h
        · have e := Option.some.inj (hzb.symm.trans (hBind _ _ h hz))
          subst q
          rw [hk] at hv
          cases hv
          exact hLate _ h hQ (hReady (H.rd _ _ hz (Or.inl hr) _ _ _ _ hz hzb hk hvA parts.2).1)
      by_cases e : q = p
      · exact cfgSchedulableA ((keep _ _).2 hz) (hzb.trans (congrArg some e)) atp hr hy hQ
      · exact cfgSchedulableA ((keep _ _).2 hz) hzb ((far _ e).trans hv) hr hvA hQ
    · exact cfgSchedulableA ((keep _ _).2 hz) hzb atp hr hy hQ
  · obtain ⟨z, hz, hzb, hiS, hiR⟩ := Ac.2
    rw [hi]
    refine ⟨z, (keep _ _).2 hz, hzb, hiS, fun h => ?_⟩
    rcases hRel _ h with h' | h'
    · exact hiR h'
    · exact hni (Option.some.inj ((hBind _ _ h' hz).symm.trans hzb))

end

end Fl4ProofsA64.P3.Sched
