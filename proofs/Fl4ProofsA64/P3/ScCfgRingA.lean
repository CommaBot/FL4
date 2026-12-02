import Fl4ProofsA64.P3.ScCfgStateA

/-! ConfigureFlags' two refill paths under the local scheduler relation. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem cfgReadyWordA (h : sporadic.Refill) (now : U64) :
    refillReady now.bv (toRefillA h) = decide (h.time ≤ now) := by
  change decide (h.time.bv + (0 : Ticks) ≤ now.bv) = _
  have e : h.time.bv + (0 : Ticks) = h.time.bv := by bv_omega
  rw [e]
  exact decide_eq_decide.2 (u64_le_bvA _ _).symm

private theorem cfgNewRing_mapA (now b p : U64) :
    (cfgNewRingA now b p).map toRefillA = cfgNewRefillsA now.bv b.bv p.bv := by
  have e : p.bv = 0 ↔ p = 0#u64 := ⟨fun h => eq_of_bv h, fun h => h ▸ rfl⟩
  unfold cfgNewRingA cfgNewRefillsA
  by_cases h : p = 0#u64
  · rw [if_pos h, if_pos (e.2 h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h (e.1 h'))]; rfl

private theorem cfgUpdatedRing_mapA (h : sporadic.Refill) (now p b : U64) :
    (cfgUpdatedRingA h now p b).map toRefillA = cfgUpdatedRefillsA (toRefillA h) now.bv p.bv b.bv := by
  have hd : cfgUpdateHeadA (toRefillA h) now.bv = toRefillA (cfgUpdateHeadWordA h now) := by
    unfold cfgUpdateHeadA cfgUpdateHeadWordA
    rw [cfgReadyWordA]
    by_cases e : h.time ≤ now
    · simp only [e, decide_true, ↓reduceIte]; rfl
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold cfgUpdatedRefillsA cfgUpdatedRingA cfgUpdateListA
  rw [hd]
  dsimp only
  generalize cfgUpdateHeadWordA h now = h'
  have bp : b ≤ h'.amount ↔ b.bv ≤ (toRefillA h').rAmount := u64_le_bvA _ _
  have ep : p.bv = 0 ↔ p = 0#u64 := ⟨fun h => eq_of_bv h, fun h => h ▸ rfl⟩
  by_cases h1 : b ≤ h'.amount
  · rw [if_pos h1, if_pos (bp.1 h1)]
    by_cases h2 : p = 0#u64
    · rw [if_pos h2, if_pos (ep.2 h2)]; rfl
    · rw [if_neg h2, if_neg (fun h => h2 (ep.1 h))]; rfl
  · rw [if_neg h1, if_neg (fun h => h1 (bp.2 h))]
    simp [toRefillA, core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq]

/-- Replacing the period, size and ring keeps the rest of the SC related. -/
private theorem cfgRingRelA {s s' : S} {sc : U64} {ii : Prop} {x : SchedContext} {n : Nat}
    (R : ScRelWA st ii s sc x n) (p b m : U64) (r : List Refill)
    (H : RefillsWF st s' sc (n + minSchedContextBits))
    (hp : L.rperiod s' sc = p) (hm : L.rmax s' sc = m) (hr : r = (L.refills s' sc).map toRefillA)
    (hh : ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 0 → K.val ≠ 72 → K.val ≠ 80 → K.val ≠ 88 →
      L.mem s' (scWA sc K) = L.mem s (scWA sc K)) :
    ScRelWA st ii s' sc (cfgUpdateScA x r p.bv b.bv m.val) n := by
  have hn : (L.rmax s' sc).val ≠ 0 := by
    have e : 2 ≤ (L.rmax s' sc).val := by simpa using H.min_le
    omega
  have hper : (cfgUpdateScA x r p.bv b.bv m.val).scPeriod = (L.rperiod s' sc).bv := by rw [hp]; rfl
  have hc : x.scConsumed = (L.mem s' (scWA sc 8#u64)).bv := by rw [hh _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact R.consumed
  have ht : x.scTcb = optRefS (L.mem s' (scWA sc 24#u64)) := by rw [hh _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact R.tcb
  have hpR : x.scReplies.head? = optRefS (L.mem s' (scWA sc 32#u64)) := by rw [hh _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact R.reply
  have hnt : x.scNtfn = optRefS (L.mem s' (scWA sc 40#u64)) := by rw [hh _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact R.ntfn
  have hb : x.scBadge = (L.mem s' (scWA sc 48#u64)).bv := by rw [hh _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact R.badge
  have hy : x.scYieldFrom = optRefS (L.mem s' (scWA sc 56#u64)) := by rw [hh _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact R.yieldFrom
  have hs : x.scSporadic = decide (L.mem s' (scWA sc 64#u64) ≠ 0#u64) := by rw [hh _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact R.sporadic
  have hmax : (L.rmax s' sc).val = m.val := congrArg (fun v : U64 => v.val) hm
  exact ⟨R.pl, hper, hc, ht, hpR, hnt, hb, hy, hs, fun _ => hn, fun _ => hn, hmax,
    fun _ => ⟨H, hper, hc, ht, hpR, hnt, hb, hy, hs, hmax, hr⟩⟩

private theorem cfgTimeWordA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) :
    Aligned (L.nodeA s layout.node.CUR_TIME) ∧ ¬ ScObjA sc n (L.nodeA s layout.node.CUR_TIME) := by
  obtain ⟨nn, -, hn, hm⟩ := H.csN
  have c := (hm _).1 H.sch.cpuCs
  have off : layout.node.CUR_TIME.val = 48 := by unfold layout.node.CUR_TIME; rfl
  have hr : (L.cpu s).val < 128 := by omega
  have e := nodeAt_valSc (s := s) H.ksFit hr
    (by rw [off]; decide : layout.node.CUR_TIME.val < 4288)
  have a := H.ksb_al
  change Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) ∧ _
  refine ⟨by unfold Aligned; rw [e, off]; omega, ?_⟩
  intro ha
  have b := (H.scp.out sc hc x n hk _ ha).2
  unfold LawfulStore.nodeA at b
  rw [e, off] at b
  unfold ksSizeA at b
  omega

theorem cfg_refill_new_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {u : ObjRef} (H : SchedSRB st Z m κ s σ u) {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ho : x.scTcb = none ∨ x.scTcb = some u) (hn : u ∉ σ.releaseQueue)
    (max b p : U64) (h2 : 2 ≤ max.val) (hmax : max.val ≤ absMax (n + minSchedContextBits))
    (hb : MIN_BUDGET ≤ b.bv) :
    sporadic.refill_new st s sc max b p ⦃ s' =>
      let y := cfgNewScA x σ.curTime max.val b.bv p.bv
      SchedSRB st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext y n)) u ∧
      WritesIn st s s' (ScObjA sc n) ⦄ := by
  obtain ⟨x0, n0, hk0, R⟩ := H.scr.sc sc hc
  rw [hk] at hk0; cases hk0
  refine WP.spec_mono (cfg_refill_new_wordsA R.pl max b p h2 hmax (cfgTimeWordA H.toSchedSRN hc hk)) ?_
  rintro s' ⟨hw, wf, hp, hm, hl, hh⟩
  have hr : cfgNewRefillsA σ.curTime b.bv p.bv = (L.refills s' sc).map toRefillA := by
    rw [hl, cfgNewRing_mapA, H.sch.time]
  have hcore : L.mem s' (scCoreA sc) = L.mem s (scCoreA sc) := by
    rw [show scCoreA sc = scWA sc 16#u64 by unfold scCoreA scWA layout.sc.CORE; rfl]
    exact hh 16#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hp', hr'⟩ := cfgNewSc_okA x σ.curTime max.val p.bv hb
  exact ⟨H.scReconfA hc hk hw (cfgRingRelA R p b max _ wf hp hm hr hh) rfl ho hn hp' hr' hcore, hw⟩

theorem cfg_refill_update_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {u : ObjRef} (H : SchedSRB st Z m κ s σ u) {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : scActive x = true)
    (ho : x.scTcb = none ∨ x.scTcb = some u) (hn : u ∉ σ.releaseQueue)
    (p b max : U64) (h2 : 2 ≤ max.val) (hmax : max.val ≤ absMax (n + minSchedContextBits))
    (hp0 : p.bv ≠ 0) (hb : MIN_BUDGET ≤ b.bv) (hx : MIN_BUDGET ≤ (refillHd x).rAmount) :
    sporadic.refill_update st s sc p b max ⦃ s' =>
      let y := cfgUpdatedScA x σ.curTime p.bv b.bv max.val
      SchedSRB st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext y n)) u ∧
      WritesIn st s s' (ScObjA sc n) ⦄ := by
  obtain ⟨x0, n0, hk0, R⟩ := H.scr.sc sc hc
  rw [hk] at hk0; cases hk0
  have R1 := R.strong ha
  refine WP.spec_mono (cfg_refill_update_wordsA R1.wf p b max h2 hmax (cfgTimeWordA H.toSchedSRN hc hk)) ?_
  rintro s' ⟨hw, wf, hp, hm, hl, hh⟩
  have hr : cfgUpdatedRefillsA (refillHd x) σ.curTime p.bv b.bv = (L.refills s' sc).map toRefillA := by
    rw [hl, cfgUpdatedRing_mapA, refillHd_eqA R1.wf R1.refills, H.sch.time]
  have hcore : L.mem s' (scCoreA sc) = L.mem s (scCoreA sc) := by
    rw [show scCoreA sc = scWA sc 16#u64 by unfold scCoreA scWA layout.sc.CORE; rfl]
    exact hh 16#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hpos := cfgUpdateSc_okA x σ.curTime max.val hx hb hp0
  exact ⟨H.scReconfA hc hk hw (cfgRingRelA R p b max _ wf hp hm hr hh) rfl ho hn
    (fun _ => hpos) (fun h => (hp0 h).elim) hcore, hw⟩

end

end Fl4ProofsA64.P3.Sched
